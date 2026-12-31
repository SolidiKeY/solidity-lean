import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryEnumNames
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementCore
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopPrepareReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopLowerReserve

/-!
# The wide-call count at a statement: passes, nested statements and loops

`EntryEnumNames.repaired` puts `spread`, the largest count `wide` of calls with two arguments or more along a
path, between the leading count and the payment. By `EntryEnumNames.insert` an old comparison passes where
`spread` does not rise. This file shows that for a first part of the requests whose parent is a statement, at
every charge `D` of names that meets the premise written at each theorem.

* **The passes do not raise `wide` in the expressions** of a statement and of those nested in it, where the names
  that they write (`TryPushCodings.Written`) are free: the four preprocessing passes (`prepared_peak`) and the
  preparation of a loop (`passes_keep`). This is no bound on `spread`, which also counts the calls that call
  statements make (`DispatchReserve.roots`).
* **Level** (`spread` does not rise): a statement of a branch, a body, a block, a `checked` block or a clause of a
  `try` (`nested`), and, where the names that the passes write are free, the statements that a source loop is
  lowered to (`loop`).
* **Level where no name costs more than `#callValue`**: the statements of `unchecked { … }` (`unchecked`).

Not treated here: the other statements. Nothing here proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.StmtDecreases LoopPreparationPeak
open EntryEnumNames (wide wides spread call_le)
open TryPushCodings (Written)
open LoopCodings (most peak most_le peak_le peaks_le PassesKeep)
open DispatchReserve (roots)

variable {c : String → Nat} {n : Nat} {as bs : List RawExpr} {f : String}

theorem wides_most : wides c as = most (wide c) as := by induction as <;> simp_all [wides, most]
theorem wide_mem {a : RawExpr} (h : a ∈ as) : wide c a ≤ wides c as :=
  wides_most (c := c) ▸ most_le.mp (Nat.le_refl _) a h
theorem wides_le : wides c as ≤ n ↔ ∀ a ∈ as, wide c a ≤ n := by rw [wides_most, most_le]

private theorem aligned (le : ArgsLE (wide c) bs as) : bs.length = as.length ∧ wides c bs ≤ wides c as := by
  induction le with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons => simp only [wides, List.length_cons] at *; omega

theorem constructors : Constructors (wide c) := by
  constructor
  case call | named | tuple =>
    intros; have := aligned ‹_›; simp only [wide, this.1]; omega
  all_goals intros; simp only [wide] at *; omega

theorem selected_le (ps ns : List String) (args : List RawExpr) :
    wides c (ps.map fun p => (lookupBy p (ns.zip args)).getD (.num 0)) ≤ wides c args := by
  refine wides_le.mpr fun a ha => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
  cases h : lookupBy p (ns.zip args) with
  | none => exact Nat.zero_le _
  | some b => exact wide_mem (List.of_mem_zip (lookupBy_eq_some_mem h)).2

theorem orderTerms : OrderTerms (wide c) where
  modular f op a b k _ := by simp only [wide, wides]; omega
  select f ns args ps := by
    have := selected_le (c := c) ps ns args
    simp only [wide]; split <;> omega

variable [FreshNames] {C : Contract} {Γ : ECtx}
local macro "weigh" h:term : tactic => `(tactic| (
  have type := fun p m => $h _ (.type p m); have mark := fun m => $h _ (.mark m); have pre := fun m => $h _ (.bytePrefix m)
  have uint := $h _ (.fixed (f := "uint") (by decide)); have int := $h _ (.fixed (f := "int") (by decide))
  have index := $h _ (.fixed (f := bytesIndexName) (by decide))
  simp [wide, wides, type, mark, pre, uint, int, index] <;> try omega))

theorem functionTerms (h : ∀ f, Written f → c f = 0) : FunctionTerms C Γ (wide c) where
  receiver e r f hm := by
    unfold extMember? extRecv? at hm
    repeat' split at hm
    all_goals simp only [Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq,
      reduceCtorEq] at hm
    all_goals obtain ⟨rfl, rfl⟩ := hm; weigh h
  projectAddress _ _ := by weigh h
  project m e _ := by dsimp only; split <;> weigh h
  member _ _ _ := by weigh h
  bytes24 _ := by weigh h
  cast T a b run := by
    rcases FreshBounds.encodeCallArg_primitive run with rfl | ⟨rfl, hT⟩
    · exact Nat.le_refl _
    · weigh h
  singleton _ := by weigh h

omit [FreshNames] in
theorem byteCasts : ByteCasts (wide c) where
  literal _ _ := Nat.zero_le _
  widen m n e _ := by unfold widenBytes; simp [wide, wides]

theorem byteTerms (h : ∀ f, Written f → c f = 0) : ByteTerms C Γ (wide c) where
  wrap _ := by weigh h
  erase _ _ _ := by weigh h
  fixed f n o a out hf run := by
    refine Nat.le_trans (m := wide c a) ?_ (by weigh h)
    cases lit : o.bytesLit? with
    | some bs =>
      simp only [lit] at run
      obtain ⟨_, _, run⟩ := bind_ok run
      cases run; exact Nat.zero_le _
    | none =>
      simp only [lit, pure_bind] at run
      split at run <;> cases run
      · weigh h
      · repeat' split
        all_goals first | exact byteCasts.widen _ _ _ ‹_› | weigh h
  mark _ _ := by weigh h
  byteIndex n b i y run := by
    unfold bytesAt at run
    repeat' split at run
    all_goals cases run <;> weigh h
  hash _ := by weigh h
  complement _ _ := by weigh h

omit [FreshNames] in
private theorem obs_ite {α : Type} {p : Prop} [Decidable p] {x y : Except String α} {Q : α → Prop}
    (yes : ElabNarrowBounds.Obs x Q) (no : ElabNarrowBounds.Obs y Q) :
    ElabNarrowBounds.Obs (if p then x else y) Q := by split <;> assumption

theorem narrowNode_keep (h : ∀ f, Written f → c f = 0) (unc : Bool) (e : RawExpr) :
    ElabNarrowBounds.Obs (narrowWrapNode C unc Γ e) (wide c · ≤ wide c e) := by
  unfold narrowWrapNode
  dsimp only
  repeat' first
    | cases ‹RawExpr.binop _ _ _ = .binop .shl _ _›
    | with_reducible exact ElabNarrowBounds.obs_pure (Nat.le_refl _)
    | (with_reducible refine ElabNarrowBounds.obs_pure ?_; (repeat' split) <;> weigh h; done)
    | (intro _ run; cases run; done)
    | rw [pure_bind]
    | with_reducible refine obs_ite ?_ ?_
    | with_reducible refine ElabNarrowBounds.obs_any fun _ => ?_
    | split

theorem narrowPure_keep (h : ∀ f, Written f → c f = 0) (unc : Bool) (e out : RawExpr)
    (run : narrowPure C unc Γ e = .ok out) : wide c out ≤ wide c e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr) (hb : narrowPure C unc Γ a = .ok b) :=
    narrowPure_keep h unc a b hb
  have many (n : Nat) (hn : n < e.nodes) {as bs : List RawExpr} (small : RawExpr.nodesList as ≤ n)
      (hs : as.mapM (narrowPure C unc Γ) = .ok bs) : bs.length = as.length ∧ wides c bs ≤ wides c as := by
    induction as generalizing bs with
    | nil => cases hs; exact ⟨rfl, Nat.le_refl _⟩
    | cons a as step =>
      simp only [RawExpr.nodesList] at small
      rw [List.mapM_cons] at hs
      obtain ⟨b, hb, rest⟩ := bind_ok hs
      obtain ⟨cs, tail, eq⟩ := bind_ok rest
      cases eq
      have := ih a (by omega) b hb
      have := step (by omega) tail
      simp only [wides, List.length_cons]; omega
  obtain ⟨num, name, bool, env, tuple, assign, opAssign⟩ := narrowPure_other C unc Γ
  cases e <;> simp only [RawExpr.nodes] at ih many
  all_goals simp only [num, name, bool, env, tuple, assign, opAssign, narrowPure_binop,
    narrowPure_unop, narrowPure_field, narrowPure_index, narrowPure_ternary, narrowPure_incDec,
    narrowPure_newArr, narrowPure_call, narrowPure_modular, narrowPure_named] at run
  case' index a k =>
    replace run : (do pure (RawExpr.index (← narrowPure C unc Γ a) (← narrowPure C unc Γ k))) =
        Except.ok out := by
      repeat' split at run
      · exact (bind_ok run).choose_spec.2
      all_goals simpa only [pure_bind] using run
  all_goals
    repeat' first
      | (obtain ⟨b, hb, run⟩ := bind_ok run; have := ih _ (by omega) b hb)
      | (obtain ⟨bs, hs, run⟩ := bind_ok run; have := many _ (by omega) (Nat.le_refl _) hs)
    first
      | (refine Nat.le_trans (narrowNode_keep h unc _ _ run) ?_
         simp only [wide] at *; grind)
      | (cases run; simp only [wide] at *; grind)
termination_by e.nodes
decreasing_by assumption
/-! ## The component of a statement -/
section Component
omit [FreshNames]
variable {D : ElabScope → String → Nat} {sc sc' : ElabScope} {s t : RawStmt}

/-- **`spread` read at one level**: the expressions, the calls that the statement makes, and its blocks. -/
theorem stmt_le : spread D (.stmt s) sc ≤ n ↔ (∀ e ∈ s.exprs, wide (D sc) e ≤ n) ∧
    (∀ e ∈ roots s, wide (D sc) e ≤ n) ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, spread D (.stmt t) sc ≤ n := by
  simp only [spread, DispatchReserve.charged, most_le]
  rw [RawStmt.flatMapDeep_eq]; simp only [List.mem_append, List.mem_flatMap]; grind

/-- **Branches, bodies, blocks, `checked` and the clauses of a `try`**: a nested statement never costs more, at
a reader with the same charges. -/
theorem nested {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) (same : D sc' = D sc) :
    spread D (.stmt t) sc' ≤ spread D (.stmt s) sc := by
  have := (stmt_le.mp (Nat.le_refl (spread D (.stmt s) sc))).2.2 b hb t ht
  simpa only [spread, same] using this

theorem split_le : spread D (.stmt s) sc ≤ n ↔
    peak (wide (D sc)) s ≤ n ∧ most (wide (D sc)) (s.flatMapDeep roots) ≤ n := by
  generalize hk : CalleeKernel.stmtWeight s = k
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    have step b (hb : b ∈ s.blocks) t (ht : t ∈ b) := ih _ (by
      have := (mem_le ht).2.2; have := (block_le hb).2.2; omega) (s := t) rfl
    rw [stmt_le, peak_le, most_le, RawStmt.flatMapDeep_eq]
    simp only [List.mem_append, List.mem_flatMap, most_le, peaks_le] at step ⊢; grind

theorem most_wide (h : ∀ e ∈ as, wide c e ≤ n) : most (wide c) as ≤ n := most_le.mpr h

/-! ## `unchecked` -/

/-- `wide` meets the conditions of the `unchecked` rewrite with no premise. -/
theorem conditions : StatementCodings.Conditions (wide c) where
  literal _ _ := ⟨Nat.zero_le _, Nat.zero_le _⟩
  part e a ha := by
    cases e
    case call | named | tuple => have := wide_mem (c := c) ha; simp only [wide, RawExpr.parts] at *; omega
    all_goals (simp only [RawExpr.parts, List.mem_cons, List.not_mem_nil, or_false] at ha) <;> simp only [wide] <;> grind
  rebuilt e e' same low := by
    have args {as bs : List RawExpr} (len : List.replicate bs.length (RawExpr.num 0) = List.replicate as.length (.num 0))
        (low : ∀ p ∈ bs.zip as, wide c p.1 ≤ wide c p.2) : bs.length = as.length ∧ wides c bs ≤ wides c as := by
      have len : bs.length = as.length := by simpa using congrArg List.length len
      refine ⟨len, ?_⟩
      induction as generalizing bs with
      | nil => cases bs <;> first | exact Nat.le_refl _ | cases len
      | cons a as ih =>
        cases bs with
        | nil => cases len
        | cons b bs =>
          simp only [List.zip_cons_cons, List.forall_mem_cons, List.length_cons, wides] at *
          have := ih (by simp_all) low.2 (by omega); omega
    cases e <;> cases e' <;> simp only [StatementCodings.frame, RawExpr.call.injEq, RawExpr.named.injEq,
      RawExpr.tuple.injEq, reduceCtorEq] at same
    case call.call | named.named | tuple.tuple =>
      simp only [RawExpr.parts] at low; have := args (by first | exact same | exact same.2 | exact same.2.2) low
      simp only [wide]; grind
    all_goals
      simp only [RawExpr.parts, List.zip_cons_cons, List.zip_nil_left, List.forall_mem_cons] at low <;>
      simp only [wide] <;> grind
  named fs f ns args _ := by have := selected_le (c := c) fs ns args; simp only [wide]; split <;> omega

theorem root_top (top : ∀ f, c f ≤ c callValueName) {e : RawExpr} :
    ∀ r ∈ roots (.call e as), wide c r ≤ wide c (.call callValueName (e :: as)) := by
  have low f : wide c (.call f as) ≤ wide c (.call callValueName (e :: as)) :=
    call_le (top f) (Nat.le_succ _) (Nat.le_max_right _ _)
  intro r hr; unfold roots at hr
  split at hr <;> (try cases ‹RawStmt.call _ _ = _›) <;> (try split at hr) <;> (try split at hr) <;>
    simp only [List.mem_singleton, List.not_mem_nil] at hr <;> subst hr <;> first | exact low _ | exact Nat.le_refl _

private theorem fold_leaf {e : RawExpr} (h : e.constRat? = none) : e.foldConst = .ok e := by
  unfold RawExpr.foldConst; rw [h]; rfl

/-- The rewrite keeps a name, a member, and the name whose member it is. -/
private theorem uncheck_callee : (∀ x, (RawExpr.name x).uncheck = .ok (.name x)) ∧
    (∀ x m, (RawExpr.field (.name x) m).uncheck = .ok (.field (.name x) m)) ∧
    ∀ a m e, (RawExpr.field a m).uncheck = .ok e → ∃ a', e = .field a' m := by
  have fuel (e : RawExpr) : ∃ k, RawExpr.mapMSlack + e.fuel = k + 2 :=
    ⟨_, (Nat.sub_add_cancel (by simp only [RawExpr.mapMSlack]; omega)).symm⟩
  refine ⟨fun x => ?_, fun x m => ?_, fun a m e run => ?_⟩
  · obtain ⟨k, eq⟩ := fuel (.name x)
    unfold RawExpr.uncheck RawExpr.mapM; rw [eq, RawExpr.mapMFuel_succ, fold_leaf (by rfl)]; rfl
  · obtain ⟨k, eq⟩ := fuel (.field (.name x) m)
    unfold RawExpr.uncheck RawExpr.mapM
    rw [eq, RawExpr.mapMFuel_succ, fold_leaf (by rfl)]; simp only [bind, Except.bind, pure, Except.pure]
    rw [RawExpr.mapMFuel_succ, fold_leaf (by rfl)]; rfl
  · obtain ⟨k, eq⟩ := fuel (.field a m)
    unfold RawExpr.uncheck RawExpr.mapM at run
    rw [eq, RawExpr.mapMFuel_succ, fold_leaf (by rfl)] at run
    obtain ⟨b, h, run⟩ := bind_ok run; cases h; obtain ⟨a', _, run⟩ := bind_ok run; cases run; exact ⟨a', rfl⟩

private theorem maps_le {F : RawExpr → Except String RawExpr} (keep : ∀ a b, F a = .ok b → wide c b ≤ wide c a)
    (run : as.mapM F = .ok bs) : bs.length = as.length ∧ wides c bs ≤ wides c as := by
  induction as generalizing bs with
  | nil => cases run; exact ⟨rfl, Nat.le_refl _⟩
  | cons a as ih =>
    rw [List.mapM_cons] at run
    obtain ⟨b, hb, run⟩ := bind_ok run; obtain ⟨cs, hs, run⟩ := bind_ok run; cases run
    have := keep a b hb; have := ih hs; simp only [wides, List.length_cons]; omega

/-- **The call that a call statement makes** costs no more after a rewrite that does not raise a cost and keeps a
name, a member and the name whose member it is, where no name costs more than `#callValue`. -/
theorem map_roots {F : RawExpr → Except String RawExpr} (top : ∀ f, c f ≤ c callValueName)
    (shape : (∀ x, F (.name x) = .ok (.name x)) ∧ (∀ x m, F (.field (.name x) m) = .ok (.field (.name x) m)) ∧
      ∀ a m e, F (.field a m) = .ok e → ∃ a', e = .field a' m)
    (keep : ∀ a b, F a = .ok b → wide c b ≤ wide c a) {e e' : RawExpr} (he : F e = .ok e') (ha : as.mapM F = .ok bs) :
    most (wide c) (roots (.call e' bs)) ≤ most (wide c) (roots (.call e as)) := by
  obtain ⟨len, low⟩ := maps_le keep ha
  have callee := keep _ _ he
  have same f : wide c (.call f bs) ≤ wide c (.call f as) := call_le (Nat.le_refl _) (Nat.le_of_eq len) low
  have both : wide c (.call callValueName (e' :: bs)) ≤ wide c (.call callValueName (e :: as)) :=
    call_le (Nat.le_refl _) (by simp [len]) (by simp only [wides]; omega)
  have whole : most (wide c) (roots (.call e' bs)) ≤ wide c (.call callValueName (e :: as)) :=
    Nat.le_trans (most_wide (root_top top)) (call_le (Nat.le_refl _) (by simp [len])
      (by simp only [wides]; omega))
  obtain ⟨name, base, member⟩ := shape
  cases e with
  | name x => rw [name] at he; cases he; simpa [roots, most] using same x
  | field a m =>
    by_cases b : ∃ n, a = .name n
    · obtain ⟨n, rfl⟩ := b; rw [base] at he; cases he
      simp only [roots]; split
      · simpa [most] using same _
      · split
        · exact Nat.le_refl _
        · simpa [most] using both
    · obtain ⟨a', rfl⟩ := member _ _ _ he
      have shape : roots (.call (.field a m) as) = if ["push", "pop", "transfer"].contains m then []
          else [.call callValueName (.field a m :: as)] := by
        cases a <;> first | exact absurd ⟨_, rfl⟩ b | rfl
      rw [shape]; split
      · rename_i own
        have none n : builtinMember n m = false := by
          simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at own
          rcases own with rfl | rfl | rfl <;> simp [builtinMember]
        cases a' <;> simp only [roots, own, none, if_true, Bool.false_eq_true, if_false, most, Nat.le_refl]
      · simpa [most] using whole
  | _ => simpa [roots, most] using whole

attribute [local irreducible] RawExpr.uncheck in
/-- **`unchecked { … }`**: no rewritten statement costs more than the block, at a reader with the same
charges and where no name costs more than `#callValue`. -/
theorem unchecked {ss body : List RawStmt} (top : ∀ f, D sc f ≤ D sc callValueName) (same : D sc' = D sc)
    (run : uncheckStmts ss = .ok body) : ∀ t ∈ body, spread D (.stmt t) sc' ≤ spread D (.stmt (.unchecked ss)) sc := by
  intro t ht
  have sub s (hs : s ∈ ss) := split_le.mp (nested (D := D) (s := .unchecked ss) (.head _) hs (sc := sc) rfl)
  simp only [spread, same]
  refine split_le.mpr ⟨Nat.le_trans (peaks_le.mp (StatementCodings.uncheckStmts_peaks conditions ss body run) t ht)
    (peaks_le.mpr fun s hs => (sub s hs).1), RaisedStatementCore.uncheck_deep ?_ ss body run (fun s hs => (sub s hs).2) t ht⟩
  intro s s' run
  cases s
  case call e as =>
    rw [uncheckStmts.eq_def] at run
    simp only [RawStmt.mapExprsM, bind_assoc, pure_bind] at run
    obtain ⟨_, he, run⟩ := bind_ok run; obtain ⟨_, ha, run⟩ := bind_ok run
    obtain ⟨_, _, run⟩ := bind_ok run; cases run
    exact map_roots top uncheck_callee (StatementCodings.uncheck_le conditions) he ha
  all_goals
    try cases ‹OFMode›
    all_goals
      rw [uncheckStmts.eq_def] at run
      simp only [RawStmt.mapExprsM, bind_assoc, pure_bind] at run
      first
        | (cases run; done)
        | (repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)
           cases run; exact Nat.zero_le _)
end Component

/-! ## The passes at a statement, and source loops -/
section Prepared
variable {D : ElabScope → String → Nat} {sc : ElabScope} {s s' : RawStmt}

/-- **The passes before loop lowering do not raise `wide`** in the expressions of any statement, where the
names that they write are free. -/
theorem passes_keep (h : ∀ f, Written f → c f = 0) (sc : ElabScope) (s : RawStmt) : PassesKeep C (wide c) sc Γ s :=
  passesKeep constructors orderTerms (functionTerms h) byteCasts (byteTerms h) sc s

/-- The three passes after the named arguments, on the statement's own expressions and its blocks. -/
theorem rest_kept (h : ∀ f, Written f → c f = 0) {unc : Bool} {s₁ s₂ : RawStmt} (fn : s.mapExprsM (fnPure C Γ) = .ok s₁)
    (bytes : bytesStmt C Γ s₁ = .ok s₂) (narrow : s₂.mapExprsM (narrowPure C unc Γ) = .ok s') : PassCodings.Kept (wide c) s s' := by
  refine ((PassCodings.mapExprsM_kept (fnPure_keep constructors byteCasts (functionTerms h)) fn).trans
    ⟨RawStmt.bytesStmt_blocks C Γ _ _ bytes, ?_⟩).trans (PassCodings.mapExprsM_kept (narrowPure_keep h _) narrow)
  unfold bytesStmt at bytes; obtain ⟨mid, step, finish⟩ := bind_ok bytes
  refine Nat.le_trans ?_ (PassCodings.mapExprsM_kept (bytesPure_keep constructors byteCasts (byteTerms h)) step).2
  split at finish
  case h_5 => cases finish; exact Nat.le_refl _
  all_goals
    obtain ⟨z, conv, ⟨⟩⟩ := bind_ok finish; have := toBytesAt_keep (byteCasts (c := c)) _ _ _ _ conv
    simp only [RawStmt.exprs, Option.toList_some, most]; omega

/-- **Nor do the four passes**, in the expressions of the statement and of those nested in it, under the same premise. -/
theorem prepared_peak (h : ∀ f, Written f → c f = 0) (prep : Prepared C sc Γ s s') : peak (wide c) s' ≤ peak (wide c) s :=
  have ⟨_, _, _, order, fn, bytes, narrow⟩ := prep
  ((PassCodings.mapExprsM_kept (orderNamed_keep constructors orderTerms _) order).trans (rest_kept h fn bytes narrow)).peak

/-- **A source loop**: no statement that it is lowered to costs more, where the names that the passes write are free. -/
theorem loop {ss : List RawStmt} (h : ∀ f, Written f → D sc f = 0) (source : sourceLoop s = true)
    (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) :
    ∀ t ∈ ss, spread D (.stmt t) sc ≤ spread D (.stmt s) sc := fun t ht => by
  obtain ⟨own, calls⟩ := split_le.mp (Nat.le_refl (spread D (.stmt s) sc))
  refine split_le.mpr ⟨Nat.le_trans (LoopCodings.lowers_peak ?_ low t ht) (Nat.le_trans (passes_keep h sc s s' prep) own),
    most_le.mpr fun r hr => most_le.mp calls r ?_⟩
  · constructor <;> intros <;> simp [wide]
  · rw [← StatementLoopPrepareReserve.roots_prepared source prep]
    exact StatementLoopLowerReserve.lowers_roots low t ht r hr
end Prepared

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.passes_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms passes_keep
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.prepared_peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prepared_peak
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.unchecked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unchecked
end Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement
