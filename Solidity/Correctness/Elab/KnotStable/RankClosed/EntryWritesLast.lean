import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementCalls
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementPush
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementWrites
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementMemoryInitGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementSliceBaseGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementStorageInitGeneralOrder

/-! HEADER -/
namespace Solidity.ElabKnotLaws.RankClosed.EntryWritesLast
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional
open DispatchReserve
open ElabAgree.StmtDecreases (LoopPrepared Prepared Passed Pushes Left Reaches Rewrites bind_ok isCall stepOp CallBelow lift_ok)
open HoistCallTailDecreases (Requests Output Callee powerBlock)
open LoopCodings (most peak peaks most_le peaks_le peak_le)
open LoopPreparationPeak
open EntryStatementWrites (Charges Suits headed Covers)
open FreshCallValue (refined)
open ElabNarrowBounds (obs_pure obs_any)
local infix:50 " ≺ " => WellFoundedRelation.rel

/-! ## The component -/
/-- Weights that count the assignments and compound assignments nested in an expression, and nothing else. -/
abbrev nesting : ExprWeights := ⟨0, 0, fun _ => 0, 0, 1, fun _ => 1, fun _ => 0, 0, 0⟩
/-- **The depth**: the most assignments on one path of an expression. -/
abbrev depth (e : RawExpr) : Nat := exprPotential nesting e

section Level
variable [FreshNames]
/-- `FreshNames` reads the name as one that it makes. -/
def fresh (x : String) : Bool := (FreshNames.parse x).isSome
/-- The variable that a target writes to, through its members and elements, is fresh. -/
def freshTarget : RawExpr → Bool
  | .name x => fresh x
  | .field a _ | .index a _ => freshTarget a
  | _ => false
/-- What a declaration of `x` adds: nothing at a fresh name or for the copy of a name. -/
def declared (x : String) : Option RawExpr → Nat
  | none | some (.name _) => 0
  | some _ => if fresh x then 0 else 1
/-- **What a statement adds to its depth**: one at a write to a source name, two at a compound assignment and
at a call statement, three at a compound or step update of a push. -/
def bonus : RawStmt → Nat
  | .assign l _ => if freshTarget l then 0 else 1
  | .declMemory (.named "#sliceBase") _ (some _) => 1
  | .decl _ x e | .declStorage _ x e | .declMemory _ x e => declared x e
  | .opAssign .. | .call .. => 2
  | .pushOpAssign .. | .pushIncDec .. => 3
  | _ => 0
/-- The largest `bonus` of a statement and of those nested in it. -/
def mark (s : RawStmt) : Nat := (s.flatMapDeep fun t => [bonus t]).foldr max 0
/-- **The component.** It reads neither the contract nor the scope. -/
def level : Call → ElabScope → Nat
  | .hoist e, _ => 2 * depth e
  | .callRet _ as .., _ => 2 * most depth as
  | .stmt s, _ => 2 * peak depth s + mark s
/-- **The rank for the write statements**: `level` between the components `d` and a base `t`. -/
abbrev closed {α : Type} (d : Call → ElabScope → α) (t : Call → ElabScope → Nat) : Call → ElabScope → (α × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair d level) t
end Level

variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop} {c : Charges} {t : Call → ElabScope → Nat}
  {sc sc' : ElabScope} {s : RawStmt} {i j : Call} {n k : Nat} {e : RawExpr}

/-! ## When a drop of the base stays one -/
/-- **The exact condition**: where `d` ties, a drop of the base `t` is a drop of the rank exactly if `level`
does not rise. -/
theorem keeps_iff {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α} (tie : d i sc = d j sc')
    (drop : t i sc < t j sc') : closed d t i sc ≺ closed d t j sc' ↔ level i sc ≤ level j sc' := by
  have irrefl (a : α) : ¬ a ≺ a :=
    WellFoundedRelation.wf.induction (C := fun a => ¬ a ≺ a) a fun a ih h => ih a h h
  change Prod.Lex (Prod.Lex _ _) _ _ _ ↔ _
  simp only [Prod.lex_def, Prod.mk.injEq, tie, irrefl, false_or, true_and]
  change (level i sc < level j sc' ∨ level i sc = level j sc' ∧ t i sc < t j sc') ↔ _
  omega
/-- **At the charges `c`**, where neither rises: the rank drops exactly if, at a tie of both charges, `level`
drops, or ties and the base drops. -/
theorem closed_iff (low : ∀ p, value (headed c p) i sc ≤ value (headed c p) j sc') :
    closed (StatementLexLift.pair (value (headed c .leading)) (value (headed c .payment))) t i sc ≺
      closed (StatementLexLift.pair (value (headed c .leading)) (value (headed c .payment))) t j sc' ↔
    ((∀ p, value (headed c p) i sc = value (headed c p) j sc') →
      level i sc < level j sc' ∨ level i sc = level j sc' ∧ t i sc < t j sc') := by
  have a := low .leading; have b := low .payment
  have both : (∀ p, value (headed c p) i sc = value (headed c p) j sc') ↔
      value (headed c .leading) i sc = value (headed c .leading) j sc' ∧
        value (headed c .payment) i sc = value (headed c .payment) j sc' :=
    ⟨fun h => ⟨h _, h _⟩, fun h p => p.casesOn h.2 h.1⟩
  rw [both]
  change Prod.Lex (Prod.Lex (Prod.Lex _ _) _) _ _ _ ↔ _
  simp only [Prod.lex_def, Prod.mk.injEq]
  change (((value _ i sc < value _ j sc' ∨ _ ∧ value _ i sc < value _ j sc') ∨ _ ∧ level i sc < level j sc') ∨
    _ ∧ t i sc < t j sc') ↔ _
  omega
/-- **The definition for the final rank**: the leading count, the payment, `level`, then a base `t`. -/
abbrev final (c : Charges) (t : Call → ElabScope → Nat) : Call → ElabScope → ((Nat × Nat) × Nat) × Nat :=
  closed (StatementLexLift.pair (value (headed c .leading)) (value (headed c .payment))) t

/-! ## The depth under the passes -/
omit [FreshNames] in
private theorem most_depth (es : List RawExpr) : exprPotentials nesting es = most depth es := by
  induction es <;> simp_all [exprPotentials, most]
/-- Compute depths: no name and no operator counts. -/
local macro "weigh" : tactic => `(tactic| (
  simp only [depth, peak, peaks, most, RawStmt.exprs, Option.toList, exprPotential, exprPotentials] at *
  try omega))
omit [FreshNames] in
private theorem args_le {as bs : List RawExpr} (le : ArgsLE depth bs as) :
    exprPotentials nesting bs ≤ exprPotentials nesting as := by
  induction le <;> simp only [depth, exprPotentials] at * <;> omega
omit [FreshNames] in
private theorem constructors : Constructors depth := by
  constructor
  case call | named | tuple => intros; have := args_le ‹_›; simp only [depth, exprPotential]; omega
  all_goals intros; simp only [depth, exprPotential] at *; omega
omit [FreshNames] in
private theorem selected (f : String) (ns ps : List String) (args : List RawExpr) :
    depth (.call f (ps.map fun p => (lookupBy p (ns.zip args)).getD (.num 0))) ≤ depth (.named f ns args) := by
  have := named_selection_potential nesting ps ns args; simp only [depth, exprPotential] at this ⊢; omega
private theorem functionTerms {Γ : ECtx} : FunctionTerms C Γ depth where
  receiver e r f hm := by
    unfold extMember? extRecv? at hm
    repeat' split at hm
    all_goals simp only [Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hm
    all_goals obtain ⟨rfl, rfl⟩ := hm; weigh
  projectAddress _ _ := by weigh
  project m e _ := by dsimp only; split <;> weigh
  member _ _ _ := by weigh
  bytes24 _ := by weigh
  cast T a b run := by rcases FreshBounds.encodeCallArg_primitive run with rfl | ⟨rfl, -⟩ <;> weigh
  singleton _ := by weigh
omit [FreshNames] in
private theorem byteCasts : ByteCasts depth where
  literal _ _ := Nat.zero_le _
  widen m n e _ := by unfold widenBytes; weigh
private theorem byteTerms {Γ : ECtx} : ByteTerms C Γ depth where
  wrap _ := by weigh
  erase _ _ _ := by weigh
  fixed f n o a out _ run := by
    refine Nat.le_trans (m := depth a) ?_ (by weigh)
    cases lit : o.bytesLit? with
    | some bs => simp only [lit] at run; obtain ⟨_, _, run⟩ := bind_ok run; cases run; exact Nat.zero_le _
    | none =>
      simp only [lit, pure_bind] at run
      split at run <;> cases run
      · weigh
      · repeat' split
        all_goals first | exact byteCasts.widen _ _ _ ‹_› | weigh
  mark _ _ := by weigh
  byteIndex n b i y run := by
    unfold bytesAt at run
    repeat' split at run
    all_goals cases run <;> weigh
  hash _ := by weigh
  complement _ _ := by weigh
private theorem narrowNode (unc : Bool) (Γ : ECtx) (e : RawExpr) :
    ElabNarrowBounds.Obs (narrowWrapNode C unc Γ e) (depth · ≤ depth e) := by
  unfold narrowWrapNode; dsimp only
  repeat' first
    | cases ‹RawExpr.binop _ _ _ = .binop .shl _ _›
    | with_reducible exact obs_pure (Nat.le_refl _)
    | (with_reducible refine obs_pure ?_; (repeat' split) <;> weigh; done)
    | (intro _ run; cases run; done)
    | rw [pure_bind]
    | with_reducible refine iteInduction (motive := (ElabNarrowBounds.Obs · _)) (fun _ => ?_) fun _ => ?_
    | with_reducible refine obs_any fun _ => ?_
    | split
omit [FreshNames] in
private theorem mapM_args {g : RawExpr → Nat} {F : RawExpr → Except String RawExpr} : {as bs : List RawExpr} →
    (∀ a ∈ as, ∀ b, F a = .ok b → g b ≤ g a) → as.mapM F = .ok bs → ArgsLE g bs as
  | [], _, _, run => by cases run; exact .nil
  | a :: as, _, keep, run => by
    rw [List.mapM_cons] at run
    obtain ⟨b, hb, run⟩ := bind_ok run
    obtain ⟨bs, hs, run⟩ := bind_ok run
    cases run
    exact .cons (keep a (.head _) b hb) (mapM_args (fun a h => keep a (.tail _ h)) hs)
private theorem narrow_keep (unc : Bool) (Γ : ECtx) (e out : RawExpr) (run : narrowPure C unc Γ e = .ok out) :
    depth out ≤ depth e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr) (hb : narrowPure C unc Γ a = .ok b) :=
    narrow_keep unc Γ a b hb
  have many {as bs : List RawExpr} (small : ∀ a ∈ as, a.nodes < e.nodes)
      (hs : as.mapM (narrowPure C unc Γ) = .ok bs) : exprPotentials nesting bs ≤ exprPotentials nesting as :=
    args_le (mapM_args (fun a ha b hb => ih a (small a ha) b hb) hs)
  obtain ⟨num, name, bool, env, tuple, assign, opAssign⟩ := narrowPure_other C unc Γ
  cases e <;> simp only [RawExpr.nodes] at ih many
  all_goals simp only [num, name, bool, env, tuple, assign, opAssign, narrowPure_binop, narrowPure_unop,
    narrowPure_field, narrowPure_index, narrowPure_ternary, narrowPure_incDec, narrowPure_newArr,
    narrowPure_call, narrowPure_modular, narrowPure_named] at run
  case' index a k =>
    replace run : (do pure (RawExpr.index (← narrowPure C unc Γ a) (← narrowPure C unc Γ k))) = Except.ok out := by
      repeat' split at run
      · exact (bind_ok run).choose_spec.2
      all_goals simpa only [pure_bind] using run
  all_goals
    repeat' first
      | (obtain ⟨b, hb, run⟩ := bind_ok run; have := ih _ (by omega) b hb)
      | (obtain ⟨bs, hs, run⟩ := bind_ok run
         have := many (fun a ha => by have := RawExpr.nodes_lt_of_mem ha; omega) hs)
    clear ih many num name bool env tuple assign opAssign
    first
      | (have := narrowNode _ _ _ _ run; weigh)
      | (cases run; weigh)
termination_by e.nodes
decreasing_by assumption
/-- **No pass raises the depth**: `Prepared` runs all four, `Passed` the first three. -/
theorem prepared_depth {Γ : ECtx} {s' : RawStmt} (prep : Prepared C sc Γ s s' ∨ Passed C sc Γ s s')
    (h : e ∈ s'.exprs) : depth e ≤ peak depth s := by
  have three {t} (h : LoopPrepared C sc Γ s t) : peak depth t ≤ peak depth s :=
    passesKeep constructors ⟨fun f op a b k _ => by weigh, fun f ns args ps => selected f ns ps args⟩
      functionTerms byteCasts byteTerms sc s t h
  rcases prep with ⟨a, b, m, h₁, h₂, h₃, run⟩ | prep
  · refine Nat.le_trans ?_ (three ⟨a, b, h₁, h₂, h₃⟩)
    have low := (peak_le.mp (Nat.le_refl (peak depth m))).1
    simpa only [Nat.one_mul, Nat.add_zero] using RawStmt.mapExprsM_own_bound _ m s' run e h depth 1 0 _
      (Nat.le_refl 1) low fun x z hz => by
        simpa only [Nat.one_mul, Nat.add_zero] using narrow_keep _ Γ x z hz
  · exact (peak_le.mp (three prep)).1 e h

/-! ## What a statement or a hoist requests -/
/-- `t` is a compound assignment or an assignment that hoisting an assignment writes. -/
def compound : RawStmt → Bool
  | .assign .. | .opAssign .. => true
  | _ => false
/-- **Every request but a statement that declares or assigns a source name in place of a capture.** -/
def Quiet (i : Call) : Prop := ∀ t, i = .stmt t → mark t = 0 ∨ compound t = true
/-- What `level` owes at a request below the depth `n`: at most one more, and none if the request is `Quiet`. -/
def Bound (n : Nat) (i : Call) (sc : ElabScope) : Prop :=
  level i sc ≤ 2 * n + 1 ∧ (Quiet i → level i sc ≤ 2 * n)
theorem Bound.mono {m : Nat} (h : Bound n i sc) (le : n ≤ m) : Bound m i sc :=
  ⟨by have := h.1; omega, fun q => by have := h.2 q; omega⟩
private theorem mark_nil {t : RawStmt} (h : t.blocks = []) : mark t = bonus t := by
  simp [mark, RawStmt.flatMapDeep_eq, h]
omit [FreshNames] in
private theorem foldr_max_append (as bs : List Nat) :
    (as ++ bs).foldr max 0 = max (as.foldr max 0) (bs.foldr max 0) := by
  induction as with
  | nil => simp
  | cons a as ih => simp only [List.cons_append, List.foldr_cons, ih]; omega
private theorem mark_ite (g : RawExpr) (a b : RawStmt) :
    mark (.ite g [a] [b]) = max (mark a) (mark b) := by
  unfold mark
  rw [RawStmt.flatMapDeep_eq]
  simp only [RawStmt.blocks, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.singleton_append,
    List.foldr_cons, foldr_max_append, show bonus (.ite g [a] [b]) = 0 from rfl, Nat.zero_max]
/-- A statement of depth at most `n` that adds at most one. -/
private theorem bound_stmt {t : RawStmt} (deep : peak depth t ≤ n) (one : mark t ≤ 1)
    (own : compound t = false) : Bound n (.stmt t) sc :=
  ⟨by simp only [level]; omega, fun q => by
    have := (q t rfl).resolve_right (by simp [own]); simp only [level]; omega⟩
private theorem declared_le (x : String) (e : Option RawExpr) : declared x e ≤ 1 := by
  unfold declared; repeat' split
  all_goals omega
private theorem assign_le (l r : RawExpr) : bonus (.assign l r) ≤ 1 := by
  simp only [bonus]; split <;> omega
private theorem decl_le (T : RawTy) (x : String) (e : Option RawExpr) : bonus (.decl T x e) ≤ 1 ∧
    bonus (.declStorage T x e) ≤ 1 ∧ bonus (.declMemory T x e) ≤ 1 := by
  refine ⟨declared_le x e, declared_le x e, ?_⟩
  unfold bonus; split <;> first
    | exact Nat.le_refl _ | exact Nat.zero_le _ | exact declared_le _ _ | (rename_i h; cases h)
private theorem bound_decl {T : RawTy} {x : String} {e : Option RawExpr} {t : RawStmt}
    (deep : ∀ a, e = some a → depth a ≤ n)
    (h : t = .decl T x e ∨ t = .declMemory T x e ∨ t = .declStorage T x e) : Bound n (.stmt t) sc := by
  have := decl_le T x e
  have low : most depth e.toList ≤ n := by cases e <;> simp [most]; exact deep _ rfl
  rcases h with rfl | rfl | rfl <;>
    exact bound_stmt low (by rw [mark_nil rfl]; omega) rfl
omit [FreshNames] in
private theorem output_depth (keep : ∀ e a, R e a → depth a ≤ depth e) {a b : RawExpr} (h : Output R a b) :
    depth b ≤ depth a := h.elim (fun ⟨_, eq⟩ => eq ▸ Nat.zero_le _) (keep _ _)
omit [FreshNames] in
private theorem nums (ns : List Nat) : exprPotentials nesting (ns.map .num) = 0 := by
  induction ns <;> simp_all [exprPotentials, exprPotential]
omit [FreshNames] in
private theorem names (ys : List String) : exprPotentials nesting (ys.map .name) = 0 := by
  induction ys <;> simp_all [exprPotentials, exprPotential]
private theorem power_tail (ps : List Nat) (r i : String) (a b : RawExpr) :
    let t : RawStmt := .ite (.binop .le a (.num 1)) [.assign (.name r) (.ternary (.binop .eqB b (.num 0)) (.num 1) a)]
      [.ite (.binop .lt b (.num 256)) [] [.revertRaw (.bytesLit ps)], .decl (.named "uint") i (some (.num 0)),
        .whileLoop {} (.binop .lt (.name i) b)
          [.assign (.name r) (.binop .mul (.name r) a), .assign (.name i) (.binop .add (.name i) (.num 1))]]
    peak depth t ≤ max (depth a) (depth b) ∧ mark t ≤ 1 := by
  dsimp only
  constructor
  · simp only [depth, peak, peaks, RawStmt.exprs, RawLoopSpec.exprs, List.flatMap_nil, Option.toList, most,
      List.nil_append, List.append_nil, exprPotential, exprPotentials, RawExpr.bytesLit, nums]
    omega
  · simp only [mark, RawStmt.flatMapDeep_eq, RawStmt.blocks, bonus, freshTarget, declared, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.singleton_append, List.cons_append, List.nil_append, List.foldr_cons,
      List.foldr_nil]
    repeat' split
    all_goals omega
/-- **The step from a hoist to a statement that it generates**, and to every other request of the hoist. -/
theorem requests_bound (keep : ∀ e a, R e a → depth a ≤ depth e) (h : Requests C R e i) :
    Bound (depth e) i sc := by
  induction h with
  | call f args => exact ⟨Nat.le_add_right _ _, fun _ => Nat.le_refl _⟩
  | named f ns args =>
    have := selected f ns ((C.structFields f).map (·.1)) args
    exact ⟨by simp only [level]; omega, fun _ => by simp only [level]; omega⟩
  | @operand e a _ ha _ ih =>
    refine ih.mono ?_
    cases e <;> simp only [HoistCallTailDecreases.operands, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
      (try rcases ha with rfl | rfl | rfl) <;> (try subst ha) <;> weigh
  | @generated e t g =>
    cases g with
    | @power a b a' b' _ T r i ha hb hs =>
      have := output_depth keep ha; have := output_depth keep hb
      simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact bound_decl (fun _ h => by cases h; exact Nat.zero_le _) (.inl rfl)
      · have ⟨deep, one⟩ := power_tail ((encodePanic 0x11).map UInt8.toNat) r i a' b'
        exact bound_stmt (Nat.le_trans deep (by clear deep one; weigh)) one rfl
    | @shortCircuit op a b a' _ x _ ha hs =>
      have := keep _ _ ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact bound_decl (fun _ h => by cases h; weigh) (.inl rfl)
      · refine bound_stmt ?_ ?_ rfl
        · split <;> weigh
        · have := assign_le (.name x) b
          simp only [mark, RawStmt.flatMapDeep_eq, RawStmt.blocks, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.singleton_append, List.foldr_cons, List.foldr_nil, show bonus (.ite _ _ _) = 0 from rfl]
          omega
    | @ternary c a b c' _ T x hc hs =>
      have := keep _ _ hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact bound_decl (e := none) nofun (.inr (.inl rfl))
      · exact bound_decl (e := none) nofun (.inl rfl)
      · refine bound_stmt ?_ ?_ rfl
        · weigh
        · rw [mark_ite, mark_nil rfl, mark_nil rfl]; have := assign_le (.name x); simp only [Nat.max_le, this, and_self]
    | @assign l r r' hr =>
      have := output_depth keep hr; have := assign_le l r'
      have : level (.stmt (.assign l r')) sc ≤ 2 * depth (.assign l r) := by
        rw [level, mark_nil rfl]; weigh
      exact ⟨by omega, fun _ => this⟩
    | opAssign op l r =>
      have : level (.stmt (.opAssign op l r)) sc ≤ 2 * depth (.opAssign op l r) := by
        rw [level, mark_nil rfl, show bonus (.opAssign op l r) = 2 from rfl]; weigh
      exact ⟨by omega, fun _ => this⟩
/-- What a right-hand side may request, its late copy included. -/
theorem reaches_bound (keep : ∀ e a, R e a → depth a ≤ depth e) (h : Reaches C R e i) : Bound (depth e) i sc := by
  rcases h with h | ⟨f, args, rfl, ⟨a, ha, h⟩ | ⟨T, y, x, rfl⟩⟩
  · exact requests_bound keep h
  · refine (requests_bound keep h).mono ?_
    have := argument_le nesting ha; weigh
  · exact bound_decl (fun _ h => by cases h; exact Nat.zero_le _) (.inr (.inl rfl))
omit [FreshNames] in
private theorem prepared_args (keep : ∀ e a, R e a → depth a ≤ depth e) {as bs : List RawExpr}
    (h : HoistCallTailDecreases.Prepared R as bs) : most depth bs ≤ most depth as := by
  refine most_le.mpr fun b hb => ?_
  have own {a} (ha : a ∈ as) : depth a ≤ most depth as := most_le.mp (Nat.le_refl _) a ha
  rcases h b hb with h | ⟨a, ha, h⟩
  · exact own h
  · exact Nat.le_trans (output_depth keep h) (own ha)
omit [FreshNames] in
/-- A call left on the right is no deeper than the right-hand side. -/
theorem left_depth (keep : ∀ e a, R e a → depth a ≤ depth e) {f : String} {as : List RawExpr}
    (h : Left R e (.call f as)) : most depth as ≤ depth e := by
  rcases h with ⟨_, h⟩ | ⟨⟨⟩⟩ | ⟨g, args, _, rfl, ⟨⟩, prep, _⟩
  · have := keep _ _ h; rw [← most_depth]; simp only [depth, exprPotential] at *; omega
  · have := prepared_args keep prep; simp only [exprPotential, most_depth] at *; omega
/-- **The captures and the dispatch chain** of a call, now that writes cost more as the smaller request too. -/
theorem called_bound {f : String} {as : List RawExpr} :
    CallBelow C sc f as (Bound (most depth as) · sc) := by
  have own {a} (ha : a ∈ as) : depth a ≤ most depth as := most_le.mp (Nat.le_refl _) a ha
  have operand {h rest a} (callee : Callee sc f as h rest) (ha : a = h ∨ a ∈ rest ∨ ∃ z, a = .name z) :
      depth a ≤ most depth as := by
    rcases callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases ha with rfl | ha | ⟨z, rfl⟩ <;>
      first | exact Nat.zero_le _ | exact own (by simp_all)
  refine ⟨fun _ _ => ⟨Nat.le_add_right _ _, fun _ => Nat.le_refl _⟩, fun h rest callee T y a s ha hs => ?_,
    fun h rest callee tag dst fail ys cands ht _ len known hf => ?_⟩
  · have := operand callee ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> first
      | exact bound_decl (e := none) nofun (.inr (.inl rfl))
      | exact bound_decl (fun _ h => by cases h; exact this) (.inl rfl)
      | exact bound_decl (fun _ h => by cases h; exact this) (.inr (.inl rfl))
      | exact bound_decl (fun _ h => by cases h; exact this) (.inr (.inr rfl))
  · have tagged := operand callee ht
    have names : exprPotentials nesting (ys.map .name) = 0 := names ys
    have fine : peak depth fail = 0 ∧ mark fail = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact ⟨rfl, mark_nil rfl⟩
      · exact ⟨by simp only [depth, peak, peaks, RawStmt.exprs, RawStmt.blocks, most, RawExpr.bytesLit, exprPotential, nums]; rfl,
          mark_nil rfl⟩
    have chain : peak depth (CallArm.memoryChain tag dst (ys.map .name) fail cands) ≤ most depth as ∧
        mark (CallArm.memoryChain tag dst (ys.map .name) fail cands) ≤ 1 := by
      clear len known
      induction cands with
      | nil => exact ⟨by simp only [CallArm.memoryChain, List.foldr_nil, fine, Nat.zero_le],
          by simp only [CallArm.memoryChain, List.foldr_nil, fine, Nat.zero_le]⟩
      | cons a cands ih =>
        have ⟨low, one⟩ := ih
        refine ⟨?_, ?_⟩
        · change peak depth (.ite (.binop .eqB tag (.num a.2)) [.assign (.name dst) (.call a.1 (ys.map .name))]
            [CallArm.memoryChain tag dst (ys.map .name) fail cands]) ≤ _
          simp only [depth, peak, peaks, RawStmt.exprs, most, exprPotential, names] at *; omega
        · change mark (.ite _ [_] [CallArm.memoryChain tag dst (ys.map .name) fail cands]) ≤ 1
          rw [mark_ite, mark_nil rfl]; exact Nat.max_le.mpr ⟨assign_le _ _, one⟩
    cases cands with
    | nil =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> exact bound_stmt chain.1 chain.2 rfl
    | cons => exact bound_stmt chain.1 chain.2 rfl

/-! ## Fresh names -/
/-- A name that `freshCapture` makes at one of its eight bases is fresh, at every `FreshNames`. -/
theorem capture_fresh {b : String} (h : b ∈ ["se", "sp", "ie", "mv", "cnt", "brk", "first", "ret"]) (k : Nat) :
    fresh (toString (Var.fresh b k)) = true := by
  simp only [fresh, show toString (Var.fresh b k) = FreshNames.name b k from rfl, FreshNames.roundTrip b h k,
    Option.isSome_some]
/-- **On fresh names each statement that hoisting writes for a structural node adds nothing.** -/
theorem written_quiet {x y : String} (hx : fresh x = true) (hy : fresh y = true) (T : RawTy) (a b g : RawExpr) :
    (∀ u ∈ powerBlock T x y a b, mark u = 0) ∧ (∀ v, mark (.decl T x v) = 0) ∧
      mark (.ite g [.assign (.name x) a] []) = 0 ∧ mark (.ite g [.assign (.name x) a] [.assign (.name x) b]) = 0 := by
  have decl v : declared x v = 0 ∧ declared y v = 0 := by
    constructor <;> (unfold declared; split <;> simp [hx, hy])
  refine ⟨?_, fun v => ?_, ?_, ?_⟩ <;>
    simp [powerBlock, mark, RawStmt.flatMapDeep_eq, RawStmt.blocks, bonus, freshTarget, hx, hy, decl]
/-- **Nor do the captures, the dispatch chain, and the array, struct and byte literal writes.** -/
theorem literal_quiet {x : String} (hx : fresh x = true) (T : RawTy) (f : String) (as : List RawExpr) (bs : List Nat)
    (tag : RawExpr) (cands : List (String × Nat)) : (∀ u ∈ inlineArrayBody T as x, mark u = 0) ∧
      (∀ u ∈ bytesLiteralBody bs x, mark u = 0) ∧ (∀ u ∈ ElabV3.StructLiterals.writes C f as x, mark u = 0) ∧
      ∀ fail, mark fail = 0 → mark (CallArm.memoryChain tag x as fail cands) = 0 := by
  have at_ (k v) : mark (.assign (.index (.name x) k) v) = 0 := (mark_nil rfl).trans (by simp [bonus, freshTarget, hx])
  refine ⟨?_, ?_, ?_, fun fail none => ?_⟩
  · simp only [inlineArrayBody, List.mem_cons, List.mem_map]
    exact fun | _, .inl rfl => mark_nil rfl | _, .inr ⟨_, _, rfl⟩ => at_ _ _
  · simp only [bytesLiteralBody, List.mem_cons, List.mem_map]
    exact fun | _, .inl rfl => (mark_nil rfl).trans (by simp [bonus, declared, hx]) | _, .inr ⟨_, _, rfl⟩ => at_ _ _
  · simp only [ElabV3.StructLiterals.writes, List.mem_cons, List.mem_map]
    exact fun | _, .inl rfl => (mark_nil rfl).trans (by simp [bonus, declared])
              | _, .inr ⟨_, _, rfl⟩ => (mark_nil rfl).trans (by simp [bonus, freshTarget, hx])
  · induction cands with
    | nil => exact none
    | cons a cands ih =>
      change mark (.ite _ [_] [CallArm.memoryChain tag x as fail cands]) = 0
      rw [mark_ite, ih, mark_nil rfl]; simp [bonus, freshTarget, hx]

/-! ## The comparisons -/
/-- **What is left to the base**: nothing at a `Quiet` request of a statement that adds; else a drop, and
the request must not be a source write below a statement that adds nothing. -/
def Rest (t : Call → ElabScope → Nat) (s : RawStmt) (sc : ElabScope) (i : Call) : Prop :=
  0 < mark s ∧ Quiet i ∨ (0 < mark s ∨ Quiet i) ∧ t i sc < t (.stmt s) sc
/-- Below a statement that adds two the base does nothing. -/
theorem outright (low : ∀ p, value (headed c p) i sc ≤ value (headed c p) (.stmt s) sc)
    (b : Bound (peak depth s) i sc) (two : 2 ≤ mark s) : final c t i sc ≺ final c t (.stmt s) sc :=
  (closed_iff low).mpr fun _ => .inl (by have := b.1; simp only [level] at *; omega)
theorem falls (low : ∀ p, value (headed c p) i sc ≤ value (headed c p) (.stmt s) sc)
    (b : Bound (peak depth s) i sc) (rest : Rest t s sc i) : final c t i sc ≺ final c t (.stmt s) sc :=
  (closed_iff low).mpr fun _ => by
    have one := b.1; have none := b.2
    change level i sc < 2 * _ + _ ∨ level i sc = 2 * _ + _ ∧ _
    rcases rest with ⟨own, quiet⟩ | ⟨own | quiet, drop⟩
    · have := none quiet; omega
    · omega
    · have := none quiet; omega
omit [FreshNames] in
private theorem own_depth (h : e ∈ s.exprs) : depth e ≤ peak depth s := (peak_le.mp (Nat.le_refl _)).1 e h
omit [FreshNames] in
private theorem own_low {p : Part} (h : e ∈ s.exprs) :
    exprPotential (headed c p sc).w e ≤ value (headed c p) (.stmt s) sc :=
  Nat.le_trans ((weight_le.mp (Nat.le_refl _)).1 e h) (Nat.le_add_right _ _)
private theorem returned {p : Part} {f as res w a b rn sf} (h : exprPotential (headed c p sc).w (.call f as) ≤ n) :
    value (headed c p) (.callRet f as res w a b rn sf) sc ≤ n :=
  Nat.le_trans (hoist_callRet_iff.mpr (Nat.le_of_eq ((scheme_call f).2.trans (scheme_call f).1.symm))) h
section Sites
variable (H : Suits R c) (keep : ∀ e a, R e a → depth a ≤ depth e) {Γ : ECtx} {s' : RawStmt}
include H keep
/-- **Every request of an expression that the passes leave**: `declInitLow`, `assignLow`, `storageWhole`,
`storageArgument`, `storageLateCopy` and `memoryLow` of `StatementClosed.Own`. -/
theorem reached (prep : Prepared C sc Γ s s') (he : e ∈ s'.exprs) (h : Reaches C R e i) (rest : Rest t s sc i) :
    final c t i sc ≺ final c t (.stmt s) sc :=
  falls (fun _ => Nat.le_trans (EntryStatementWrites.reaches_low H h) (EntryStatementWrites.prepared_low H (.inl prep) he))
    ((reaches_bound keep h).mono (prepared_depth (.inl prep) he)) rest
/-- **The `.callRet` of a call left there**: `declInitCalled`, and `assignCalled` without a dispatch. -/
theorem result (prep : Prepared C sc Γ s s') (he : e ∈ s'.exprs) {f as} (left : Left R e (.call f as))
    (res w a b rn sf) (rest : Rest t s sc (.callRet f as res w a b rn sf)) :
    final c t (.callRet f as res w a b rn sf) sc ≺ final c t (.stmt s) sc :=
  falls (fun _ => returned (Nat.le_trans (EntryStatementWrites.left_low H left)
      (EntryStatementWrites.prepared_low H (.inl prep) he)))
    (Bound.mono ⟨Nat.le_add_right _ _, fun _ => Nat.le_refl _⟩
      (Nat.le_trans (left_depth keep left) (prepared_depth (.inl prep) he))) rest
omit keep in
/-- The result, the captures and the dispatch of a call that the statement `s` pays for. -/
private theorem paid {f as} (cost : ∀ p, exprPotential (headed c p sc).w (.call f as) ≤ value (headed c p) (.stmt s) sc)
    (deep : most depth as ≤ peak depth s) (cover : Covers c sc f) (rest : CallBelow C sc f as (Rest t s sc)) :
    CallBelow C sc f as fun i => final c t i sc ≺ final c t (.stmt s) sc := by
  have A (p) := EntryStatementWrites.called_low (C := C) (p := p) H cover (cost p)
  have B := called_bound (C := C) (sc := sc) (f := f) (as := as)
  exact ⟨fun res w => falls (fun p => (A p).result res w) ((B.result res w).mono deep) (rest.result res w),
    fun _ _ k T y _ _ he hs => falls (fun p => (A p).capture _ _ k T y _ _ he hs)
      ((B.capture _ _ k T y _ _ he hs).mono deep) (rest.capture _ _ k T y _ _ he hs),
    fun _ _ k _ dst _ ys _ ht len n known hf => falls (fun p => (A p).tree _ _ k _ dst _ ys _ ht len n known hf)
      ((B.tree _ _ k _ dst _ ys _ ht len n known hf).mono deep) (rest.tree _ _ k _ dst _ ys _ ht len n known hf)⟩
/-- **All that binding such a call requests**: `assignCalled` and, by weakening, `memoryCalled`. -/
theorem called (prep : Prepared C sc Γ s s') (he : e ∈ s'.exprs) {f as} (left : Left R e (.call f as))
    (cover : Covers c sc f) (rest : CallBelow C sc f as (Rest t s sc)) :
    CallBelow C sc f as fun i => final c t i sc ≺ final c t (.stmt s) sc :=
  paid H (fun _ => Nat.le_trans (EntryStatementWrites.left_low H left) (EntryStatementWrites.prepared_low H (.inl prep) he))
    (Nat.le_trans (left_depth keep left) (prepared_depth (.inl prep) he)) cover rest
/-- `storageResult`: the outer call of an initializer after hoisting. -/
theorem storageResult {T : RawTy} {x : String} {r r' : RawExpr}
    (prep : Prepared C sc Γ (.declStorage T x (some r)) (.declStorage T x (some r'))) {f as}
    (h : StatementStorageInitGeneralOrder.ResultCall R sc r' f as) (res w a b rn sf)
    (rest : Rest t (.declStorage T x (some r)) sc (.callRet f as res w a b rn sf)) :
    final c t (.callRet f as res w a b rn sf) sc ≺ final c t (.stmt (.declStorage T x (some r))) sc := by
  cases h with
  | retained known _ prepared len => exact result H keep prep (.head _) (.inr (.inr ⟨_, _, _, rfl, rfl, prepared, len⟩)) _ _ _ _ _ _ rest
  | ordinary _ out =>
    have deep := keep _ _ out
    exact falls (fun p => returned (Nat.le_trans (H.keep p sc _ _ out) (EntryStatementWrites.prepared_low H (.inl prep) (.head _))))
      (Bound.mono ⟨Nat.le_add_right _ _, fun _ => Nat.le_refl _⟩ (Nat.le_trans (by
        rw [← most_depth]; simp only [depth, exprPotential] at *; omega) (prepared_depth (.inl prep) (.head _)))) rest
/-- **`opAssignOther`, with no premise on the base**: both operands and the rewritten assignment. -/
theorem opAssignOther : StatementOpAssignGeneralOrder.SiteComparisons C R (final c t) := by
  have two (op l r) : 2 ≤ mark (.opAssign op l r) := by rw [mark_nil rfl]; exact Nat.le_refl _
  have operand {op : BinOp} {l r l' r' : RawExpr} {Γ sc i a} (prep : Prepared C sc Γ (.opAssign op l r) (.opAssign op l' r'))
      (ha : a ∈ [l', r']) (h : Requests C R a i) : final c t i sc ≺ final c t (.stmt (.opAssign op l r)) sc :=
    outright (fun _ => Nat.le_trans (EntryStatementWrites.requests_low H h)
      (EntryStatementWrites.prepared_low H (.inl prep) ha))
      ((requests_bound keep h).mono (prepared_depth (.inl prep) ha)) (two ..)
  refine ⟨fun _ _ _ _ _ _ _ _ prep _ h => operand prep (.head _) h,
    fun _ _ _ _ _ _ _ _ prep _ h => operand prep (.tail _ (.head _)) h,
    fun op l r sc Γ l' r' _ rewrites prep l₂ r₂ Γ' e hl hr run _ => ?_⟩
  have left := prepared_depth (.inl prep) (e := l') (.head _)
  have right := prepared_depth (.inl prep) (e := r') (.tail _ (.head _))
  have := keep _ _ hl; have := output_depth keep hr; have node := narrowNode _ _ _ _ run
  simp only [depth, exprPotential] at node
  refine (closed_iff fun _ => EntryStatementWrites.rewritten_low H rewrites hl hr run
    (EntryStatementWrites.prepared_low H (.inl prep) (.head _))
    (EntryStatementWrites.prepared_low H (.inl prep) (.tail _ (.head _)))).mpr fun _ => .inl ?_
  have := assign_le l₂ e; have := two op l r
  simp only [level, mark_nil (t := .assign l₂ e) rfl, show peak depth (.assign l₂ e) = max (depth l₂) (max (depth e) 0) from rfl]
  simp only [depth, exprPotential] at *; omega
omit keep in
private theorem pushes {op : BinOp} {b r : RawExpr} {u : RawStmt} (h : Pushes op b r u) (power : op ≠ .pow)
    (three : 3 ≤ mark s) (cb : ∀ p, exprPotential (headed c p sc).w b ≤ value (headed c p) (.stmt s) sc)
    (cr : ∀ p, exprPotential (headed c p sc).w r ≤ value (headed c p) (.stmt s) sc)
    (hb : depth b ≤ peak depth s) (hr : depth r ≤ peak depth s) :
    final c t (.stmt u) sc ≺ final c t (.stmt s) sc := by
  refine (closed_iff fun p => EntryStatementWrites.pushes_low H h power (cb p) (cr p)).mpr fun _ => .inl ?_
  have arg {v : RawExpr} (h : StmtDecreases.Operand r v) : depth v ≤ peak depth s := by
    rcases h with ⟨a, m, rfl⟩ | ⟨y, rfl⟩ <;> weigh
  have : peak depth u ≤ peak depth s ∧ mark u ≤ 2 := by
    cases h with
    | capture q n y =>
      have := (decl_le (.named (tyName q n)) y (some r)).1
      exact ⟨by simp only [peak, RawStmt.exprs, Option.toList, most] at *; omega, by rw [mark_nil rfl]; omega⟩
    | push v =>
      refine ⟨?_, Nat.le_of_eq (mark_nil rfl)⟩
      cases v with
      | same h | zero h | signed _ h | unsigned _ h =>
        have := arg h; simp only [depth, peak, RawStmt.exprs, most, exprPotential] at *; omega
      | num | neg | other => simp only [depth, peak, RawStmt.exprs, most, exprPotential] at *; omega
  simp only [level]; omega
omit keep in
/-- **`pushOpAssign` in an unchecked scope, with no premise on the base**, at every operator but `**`. -/
theorem pushOpAssign {op : BinOp} {b r b' r' : RawExpr} (power : op ≠ .pow)
    (prep : Passed C sc Γ (.pushOpAssign op b r) (.pushOpAssign op b' r')) {u} (h : Pushes op b' r' u) :
    final c t (.stmt u) sc ≺ final c t (.stmt (.pushOpAssign op b r)) sc :=
  pushes H h power (by rw [mark_nil rfl]; exact Nat.le_refl _)
    (fun _ => EntryStatementWrites.prepared_low H (.inr prep) (.head _))
    (fun _ => EntryStatementWrites.prepared_low H (.inr prep) (.tail _ (.head _)))
    (prepared_depth (.inr prep) (.head _)) (prepared_depth (.inr prep) (.tail _ (.head _)))
omit keep in
/-- **`pushIncDec` in an unchecked scope**, likewise. -/
theorem pushIncDec {step : IncDec} {b b' : RawExpr}
    (prep : Passed C sc Γ (.pushIncDec step b) (.pushIncDec step b')) {u} (h : Pushes (stepOp step) b' (.num 1) u) :
    final c t (.stmt u) sc ≺ final c t (.stmt (.pushIncDec step b)) sc :=
  pushes H h (by cases step <;> exact nofun) (by rw [mark_nil rfl]; exact Nat.le_refl _)
    (fun _ => EntryStatementWrites.prepared_low H (.inr prep) (.head _))
    (fun p => Nat.le_trans (Nat.le_of_eq (by cases p <;> rfl)) (Nat.zero_le _))
    (prepared_depth (.inr prep) (.head _)) (Nat.zero_le _)
/-- **`sliceBase`**: the base, and the initializer that production declares at the hoisted value. -/
theorem sliceBase (cover : ∀ sc f, Covers c sc f) (rest : ∀ x e sc i, ¬ Quiet i →
      t i sc < t (.stmt (.declMemory (.named "#sliceBase") x (some e))) sc) :
    StatementSliceBaseGeneralOrder.SliceBaseComparisons C R (final c t) := by
  have left x e sc i : Rest t (.declMemory (.named "#sliceBase") x (some e)) sc i := by
    have own : 0 < mark (.declMemory (.named "#sliceBase") x (some e)) := by rw [mark_nil rfl]; exact Nat.one_pos
    exact (Classical.em (Quiet i)).elim (fun q => .inl ⟨own, q⟩) fun q => .inr ⟨.inl own, rest x e sc i q⟩
  refine ⟨fun x e sc i h => falls (fun _ => Nat.le_trans (EntryStatementWrites.requests_low H h) (own_low (.head _)))
    ((requests_bound keep h).mono (own_depth (.head _))) (left ..), fun x e sc Γ v hv E path _ r prep => ?_⟩
  have cost (p) : exprPotential (headed c p sc).w r ≤
      value (headed c p) (.stmt (.declMemory (.named "#sliceBase") x (some e))) sc :=
    Nat.le_trans (EntryStatementWrites.prepared_low H (.inl prep) (.head _)) <| Nat.le_trans
      (Fits.value ⟨rfl, weight_le.mpr ⟨fun a ha => by cases List.mem_singleton.mp ha; exact H.keep p sc _ _ hv,
        Nat.zero_le _, nofun⟩⟩) (own_low (.head _))
  have deep : depth r ≤ peak depth (.declMemory (.named "#sliceBase") x (some e)) := by
    have := prepared_depth (.inl prep) (.head _); have := keep _ _ hv
    simp only [peak, RawStmt.exprs, Option.toList, most] at *; omega
  have reach {i} (h : Reaches C R r i) := falls (t := t) (fun p => Nat.le_trans (EntryStatementWrites.reaches_low H h) (cost p))
    ((reaches_bound keep h).mono deep) (left x e sc i)
  refine ⟨fun a ha i h => reach (.inl ?_), fun f as eq _ a ha i h => reach (.inr ⟨f, as, eq, .inl ⟨a, ha, h⟩⟩),
    fun f as eq _ _ _ T y z => reach (.inr ⟨f, as, eq, .inr ⟨T, y, z, rfl⟩⟩), fun f as h => ?_⟩
  · cases r <;> simp only [StatementSliceBaseGeneralOrder.initializerHoist] at ha
    case newArr => cases ha; exact .operand (by simp [HoistCallTailDecreases.operands]) h
    case call => split at ha <;> cases ha; exact h
    all_goals cases ha; exact h
  · have A := paid (C := C) (t := t) H (fun p => Nat.le_trans (EntryStatementWrites.left_low H h) (cost p))
      (Nat.le_trans (left_depth keep h) deep) (cover sc f)
      ⟨fun _ _ => left .., fun _ _ _ _ _ _ _ _ _ => left .., fun _ _ _ _ _ _ _ _ _ _ _ _ _ => left ..⟩
    exact ⟨fun res w _ => A.result res w, fun _ _ k T y _ _ he hs _ => A.capture _ _ k T y _ _ he hs,
      fun _ _ k _ dst _ ys _ ht len n known hf _ => A.tree _ _ k _ dst _ ys _ ht len n known hf⟩
end Sites
/-! ## Call statements -/
/-- **`EntryStatementPush.Last` holds at `level`** at every `b.push(…);` and `b.pop(…);`, so at `x.push(f());` and
`x.pop(f());` too, where `trailing C` does not drop (`EntryStatementPush.trailing_stuck`). -/
theorem push_last (keep : ∀ e a, R e a → depth a ≤ depth e) {V W : Call → ElabScope → Nat} {m : String} {b : RawExpr}
    {args : List RawExpr} : EntryStatementPush.Last C R V W level m b args sc := by
  intro i ask _ _
  suffices h : Bound (peak depth (EntryStatementPush.own m b args)) i sc by
    have := h.1; have two : mark (EntryStatementPush.own m b args) = 2 := mark_nil rfl
    simp only [level] at *; omega
  have deep {Γ r args' a} (prep : Prepared C sc Γ (EntryStatementPush.own m b args) (EntryStatementPush.own m r args'))
      (ha : a ∈ r :: args') : depth a ≤ peak depth (EntryStatementPush.own m b args) := by
    rcases List.mem_cons.mp ha with rfl | ha
    · have := prepared_depth (.inl prep) (e := .field a m) (.head _); simp only [depth, exprPotential] at *; omega
    · exact prepared_depth (.inl prep) (.tail _ ha)
  have inner {g : String} {as : List RawExpr} : most depth as ≤ depth (.call g as) := by
    simp only [exprPotential, most_depth] at *; omega
  have getter {g : String} {as : List RawExpr} {n : Nat} (h : most depth as ≤ n) :
      Bound n (ReceiverPushDecreases.getterCall g as) sc := ⟨by simp only [level]; omega, fun _ => by simp only [level]; omega⟩
  cases ask with
  | copy | late => exact bound_decl (fun _ h => by cases h; exact Nat.zero_le _) (.inr (.inl rfl))
  | getterArgument p he q => exact (requests_bound keep q).mono (Nat.le_trans (Nat.le_trans
      (most_le.mp (Nat.le_refl _) _ he) inner) (deep p (.head _)))
  | ordinary p _ he q => exact (requests_bound keep q).mono (deep p he)
  | getter p _ _ out _ => exact getter (Nat.le_trans (prepared_args keep out) (Nat.le_trans inner (deep p (.head _))))
  | hoistedGetter p _ _ to => exact getter (Nat.le_trans inner (Nat.le_trans (keep _ _ to) (deep p (.head _))))
  | argument p _ q => exact (requests_bound keep q).mono (deep p (.tail _ (.head _)))
  | hoistedArgument p _ _ _ low q =>
    exact (requests_bound keep q).mono (Nat.le_trans (keep _ _ low) (deep p (.tail _ (.head _))))
/-- **`EntryStatementCalls.Last` holds at `level`**, for any callee and charges of names, so at `abi.encode();` too,
where `refined C` fails (`EntryStatementCalls.member_fails`). -/
theorem member_last (keep : ∀ e a, R e a → depth a ≤ depth e) {U : Part → ElabScope → String → Nat} {Γ : ECtx}
    {args : List RawExpr} : EntryStatementCalls.Last C R U level (.call e args) sc Γ := by
  have two : mark (.call e args) = 2 := mark_nil rfl
  have order := orderNamed_keep constructors ⟨fun f op a b k _ => by weigh, fun f ns args ps => selected f ns ps args⟩ sc.funs
  have fn := fnPure_keep (C := C) (Γ := Γ) constructors byteCasts functionTerms
  have many {F : RawExpr → Except String RawExpr} (k : ∀ a b, F a = .ok b → depth b ≤ depth a) {as bs : List RawExpr}
      (run : as.mapM F = .ok bs) : most depth bs ≤ most depth as := by
    rw [← most_depth, ← most_depth]; exact args_le (mapM_args (fun a _ b h => k a b h) run)
  have bytes {as bs} := many (as := as) (bs := bs) (bytesPure_keep (C := C) (Γ := Γ) constructors byteCasts byteTerms)
  have narrow {as bs} := many (as := as) (bs := bs) (narrow_keep (C := C) sc.unchecked Γ)
  have routed {as : List RawExpr} {e' args'} (he : e.orderNamed sc.funs = .ok e')
      (ha : args.mapM (RawExpr.orderNamed sc.funs) = .ok args') (h : entryValue (entryBuiltin C (.call e' args')) = .eval as ∨
        entryValue (entryBuiltin C (.call e' args')) = .call (.name callValueName) as) :
      most depth as ≤ peak depth (.call e args) := by
    have a := order _ _ he; have b := many order ha
    have d : depth e ≤ peak depth (.call e args) := own_depth (.head _)
    have ds : most depth args ≤ peak depth (.call e args) := most_le.mpr fun _ h => own_depth (.tail _ h)
    rcases EntryStatementCalls.routes (C := C) e' args' with ⟨g, eq⟩ | eq | eq <;> rw [eq] at h <;>
      rcases h with h | h <;> cases h <;> simp only [most, exprPotential, most_depth] at * <;> omega
  constructor
  · intro as es prep a ha i req _
    obtain ⟨_, _, _, _, _, _, h₁, path, h₂, h₃, h₄⟩ := prep
    obtain ⟨e', he, h₁⟩ := bind_ok h₁; obtain ⟨args', hs, h₁⟩ := bind_ok h₁; cases h₁
    obtain ⟨h₂, _⟩ := lift_ok (sc := sc) h₂
    obtain ⟨_, k₂, eq⟩ := bind_ok h₂; cases eq; obtain ⟨_, h₃, eq⟩ := bind_ok h₃; cases eq
    obtain ⟨_, k₃, eq⟩ := bind_ok h₃; cases eq; obtain ⟨_, k₄, eq⟩ := bind_ok h₄; cases eq
    have := (requests_bound (sc := sc) keep req).1; have : depth a ≤ most depth es := most_le.mp (Nat.le_refl _) a ha
    have := narrow k₄; have := bytes k₃; have := many fn k₂; have := routed he hs (.inl path)
    simp only [level] at *; omega
  · intro as es prep bs out i eq _
    subst eq
    obtain ⟨_, _, _, _, _, _, h₁, path, h₂, h₃, h₄⟩ := prep
    obtain ⟨e', he, h₁⟩ := bind_ok h₁; obtain ⟨args', hs, h₁⟩ := bind_ok h₁; cases h₁
    have from_ := routed he hs (.inr path)
    unfold entryFn at h₂; simp only [beq_self_eq_true, if_true] at h₂
    change ((ElabM.lift (fnPure C Γ (.call callValueName as)) >>= fun v =>
      match v with
      | .call _ xs => pure (.call (.name callValueName) xs)
      | _ => pure (.call (.name callValueName) as)) : ElabM RawStmt) sc _ _ = _ at h₂
    cases hv : fnPure C Γ (.call callValueName as) with
    | error _ => rw [hv] at h₂; cases h₂
    | ok v =>
      obtain ⟨xs, rfl⟩ := EntryStatementCalls.fnPure_value hv
      have typed := fn _ _ hv
      rw [hv] at h₂; cases h₂; obtain ⟨_, h₃, eq⟩ := bind_ok h₃; cases eq
      simp only [RawStmt.mapExprsM, (bytesPure_other C Γ).2.1, pure_bind] at h₃
      obtain ⟨_, k₃, eq⟩ := bind_ok h₃; cases eq
      simp only [RawStmt.mapExprsM, (narrowPure_other C _ Γ).2.1, pure_bind] at h₄
      obtain ⟨_, k₄, eq⟩ := bind_ok h₄; cases eq
      have := narrow k₄; have := bytes k₃; have := prepared_args keep out
      simp only [level, depth, exprPotential, most_depth] at *; omega
end Solidity.ElabKnotLaws.RankClosed.EntryWritesLast
