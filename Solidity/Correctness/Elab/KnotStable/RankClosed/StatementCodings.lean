import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLexLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushCodings

/-!
# Nested statements and own requests against a count of calls

For an arbitrary `g : RawExpr → Nat`, `LoopCodings.peak g s` is the largest value of `g` at an
expression of the statement `s` or of a statement nested in it. Let `Reads d G`: the first
component `d` of a rank is that maximum at a statement and `G` itself at a hoisted expression, for
a `G` that the readers of the fields keep. For every field of `StmtDecreases.StmtBounds` but
`loop` (see `LoopCodings.loop_step`), the theorem of the same name shows that `d` drops or is
equal (`StatementLexLift.Stays`): `block`, `branch`, `body`, `checked` and `message` for every
`G`; `unchecked` if `Conditions (G sc)`; `clause` and `own` if `Conditions (G sc)` and
`PassesKeep`; `reason` if `PassesKeep`. `PassesKeep` says that the pure passes raise no own
expression above the maximum. The lifts `StatementLexLift.Potential` ask for `Stays`; those of
`StatementLexLift.Stmt` ask for `Falls`: where `d` is equal, the second part drops (`Falls.of_stays`).

* **The deepest path** (`count`): `Conditions` holds whatever each name costs (`count_conditions`),
  and `codings` meets every premise (`codings_conditions`, `codings_kept`, `reads_codings`).
* **The sum over subexpressions** (`calls`): `Conditions` holds for any names (`calls_conditions`),
  and the readers keep those of `codings` (`reads_calls`). But `PassesKeep` fails at some
  statements: a sum that counts `abi.decode` **rises** at `own` and `clause` (`sum_raised`). At
  `reason` a sum does not rise if it does not count literals of bytes (`reason_calls`).
  At own expressions that are calls, `PassesKeep` is the weakest correction (`own_iff`).

No strict decrease is proved, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementCodings
open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases OutputCodings
open LoopCodings (most peak peaks most_le peaks_le peak_le calls callsList)
open StatementLexLift (Stays stays_nat_iff)
open TryPushCodings (le_most peak_child asked)

variable {g : RawExpr → Nat} {n : Nat} {d : Call → ElabScope → Nat}

theorem expr_le {s : RawStmt} {e : RawExpr} (h : e ∈ s.exprs) : g e ≤ peak g s :=
  (peak_le.mp (Nat.le_refl _)).1 e h

/-! ## The conditions -/
/-- The checked operator of a wrapping one. -/
def checkedOp : BinOp → BinOp
  | .addW => .add | .subW => .sub | .mulW => .mul | .powW => .pow | op => op
/-- An expression with a literal for each of its parts and its operator checked: what the
wrapping rewrite of `unchecked` keeps of a node. -/
def frame : RawExpr → RawExpr
  | .field _ f => .field (.num 0) f
  | .index _ _ => .index (.num 0) (.num 0)
  | .binop op _ _ => .binop (checkedOp op) (.num 0) (.num 0)
  | .unop op _ => .unop op (.num 0)
  | .ternary _ _ _ => .ternary (.num 0) (.num 0) (.num 0)
  | .incDec op _ => .incDec op (.num 0)
  | .newArr T _ => .newArr T (.num 0)
  | .call f as => .call f (List.replicate as.length (.num 0))
  | .modular op _ _ _ => .modular op (.num 0) (.num 0) (.num 0)
  | .named f ns as => .named f ns (List.replicate as.length (.num 0))
  | .tuple as => .tuple (List.replicate as.length (.num 0))
  | .assign _ _ => .assign (.num 0) (.num 0)
  | .opAssign op _ _ => .opAssign (checkedOp op) (.num 0) (.num 0)
  | e => e
/-- **What the fields need of `g`.** -/
structure Conditions (g : RawExpr → Nat) : Prop where
  /-- The literals that `uncheckStmts` writes, for a folded constant and for the `1` of `x++;`. -/
  literal : ∀ n e, g (.num n) ≤ g e ∧ g (.unop .neg (.num n)) ≤ g e
  /-- The parts of an operator, which `requests` enters, and of a loop's variant tuple. It is
  asked of every constructor. -/
  part : ∀ e, ∀ a ∈ e.parts, g a ≤ g e
  /-- A node, a call among them, that `uncheckStmts` rebuilds over parts valued no more, its
  operator checked or wrapping. -/
  rebuilt : ∀ e e', frame e' = frame e → (∀ p ∈ e'.parts.zip e.parts, g p.1 ≤ g p.2) → g e' ≤ g e
  /-- The positional call that `requests` makes of `f({x: a, …})`, for distinct members `fs`. -/
  named : ∀ (fs : List String) f ns args, fs.Nodup →
    g (.call f (fs.map fun x => (lookupBy x (ns.zip args)).getD (.num 0))) ≤ g (.named f ns args)

/-! ## The wrapping rewrite of `unchecked` -/
private theorem mapM_zip {F : RawExpr → Except String RawExpr}
    (hf : ∀ a b, F a = .ok b → g b ≤ g a) (args out : List RawExpr) (run : args.mapM F = .ok out) :
    out.length = args.length ∧ ∀ p ∈ out.zip args, g p.1 ≤ g p.2 := by
  induction args generalizing out with
  | nil => cases run; simp
  | cons a args ih =>
    simp only [List.mapM_cons] at run
    obtain ⟨b, hb, run⟩ := StmtDecreases.bind_ok run
    obtain ⟨bs, hs, run⟩ := StmtDecreases.bind_ok run
    cases run
    have := ih bs hs
    simp only [List.length_cons, this.1, List.zip_cons_cons, List.forall_mem_cons, true_and]
    exact ⟨hf a b hb, this.2⟩
private theorem most_append (xs ys : List RawExpr) :
    most g (xs ++ ys) = max (most g xs) (most g ys) := by
  induction xs <;> simp_all [most, Nat.max_assoc]
section Uncheck
variable (h : Conditions g)
include h
/-- A rewrite of single nodes that never raises `g` keeps that through a traversal. -/
private theorem mapMFuel_le {F : RawExpr → Except String RawExpr}
    (hf : ∀ a b, F a = .ok b → g b ≤ g a) (fuel : Nat) (e out : RawExpr)
    (run : e.mapMFuel F fuel = .ok out) : g out ≤ g e := by
  induction fuel generalizing e out with
  | zero => cases run
  | succ fuel ih =>
    rw [RawExpr.mapMFuel_succ] at run
    obtain ⟨mid, hm, run⟩ := StmtDecreases.bind_ok run
    refine Nat.le_trans (h.rebuilt mid out ?_ ?_) (hf e mid hm) <;> cases mid <;>
      simp only [] at run
    all_goals
      repeat' first
        | (obtain ⟨_, hb, run⟩ := StmtDecreases.bind_ok run; have := ih _ _ hb; clear hb)
        | (obtain ⟨_, hs, run⟩ := StmtDecreases.bind_ok run
           obtain ⟨len, low⟩ := mapM_zip ih _ _ hs; clear hs)
      cases run; first
        | rfl
        | (simp only [frame, len]; done)
        | exact low
        | (simp only [RawExpr.parts, List.zip_cons_cons, List.zip_nil_left, List.forall_mem_cons,
             List.not_mem_nil, false_implies, implies_true, and_true]
           try simp only [*, and_self])
theorem uncheck_le (e out : RawExpr) (run : e.uncheck = .ok out) : g out ≤ g e := by
  refine mapMFuel_le h (fun a b hab => ?_) _ e out run
  obtain ⟨mid, hm, hab⟩ := StmtDecreases.bind_ok hab
  have fold : g mid ≤ g a := by
    rcases ElabHoist.foldConst_same_or_lit a mid hm with rfl | lit
    · exact Nat.le_refl _
    · unfold RawExpr.isLit at lit; split at lit <;>
        first | exact (h.literal _ a).1 | exact (h.literal _ a).2 | cases lit
  refine Nat.le_trans ?_ fold
  cases mid <;> simp only [] at hab <;> cases hab
  case binop.refl op a b | opAssign.refl op a b =>
    refine h.rebuilt _ _ (by cases op <;> rfl) (by simp [RawExpr.parts])
  all_goals exact Nat.le_refl _
/-- Rewriting a statement's own expressions. -/
private theorem mapExprs_le (s out : RawStmt) (run : s.mapExprsM RawExpr.uncheck = .ok out) :
    peak g out ≤ peak g s := by
  refine peak_le.mpr ⟨fun e he => ?_, ?_⟩
  · obtain ⟨e₀, h₀, rfl | rewritten⟩ := RawStmt.mapExprsM_origin _ s out run e he
    · exact expr_le h₀
    · exact Nat.le_trans (uncheck_le h _ _ rewritten) (expr_le h₀)
  · rw [RawStmt.mapExprsM_blocks _ s out run]
    exact (peak_le.mp (Nat.le_refl _)).2
private theorem unchecks_le (es out : List RawExpr) (run : es.mapM RawExpr.uncheck = .ok out) :
    most g out ≤ most g es :=
  mapExprs_le h (.eval es) (.eval out) (by simp only [RawStmt.mapExprsM, run]; rfl)
private theorem option_le (e out : Option RawExpr) (run : e.mapM RawExpr.uncheck = .ok out) :
    most g out.toList ≤ most g e.toList :=
  mapExprs_le h (.ret e) (.ret out) (by simp only [RawStmt.mapExprsM, run]; rfl)
/-- Read the stages of a successful rewrite, then compare what they keep. `rest` bounds the
rewrite of a shorter list. -/
local macro "compare_stages " run:ident h:ident rest:term : tactic => `(tactic| (
  try simp only [pure_bind] at $run:ident
  repeat' (
    obtain ⟨_, hx, next⟩ := StmtDecreases.bind_ok $run
    clear $run; have $run := next; clear next
    first
      | with_reducible replace hx := uncheck_le $h _ _ hx
      | with_reducible replace hx := unchecks_le $h _ _ hx
      | with_reducible replace hx := option_le $h _ _ hx
      | with_reducible replace hx := mapExprs_le $h _ _ hx
      | replace hx := $rest hx (by simp only [CalleeKernel.stmtWeight]; omega))
  cases $run:ident
  refine Nat.max_le.mpr ⟨Nat.le_trans ?_ (Nat.le_max_left ..),
    Nat.le_trans (by assumption) (Nat.le_max_right ..)⟩
  first
    | with_reducible assumption
    | (simp only [peak, RawStmt.exprs, most, most_append]
       first
         | (repeat' with_reducible first
              | assumption | exact Nat.le_refl _
              | refine Nat.max_le.mpr ⟨Nat.le_trans ?_ (Nat.le_max_left ..),
                  Nat.le_trans ?_ (Nat.le_max_right ..)⟩
            done)
         | omega)))
attribute [local irreducible] RawExpr.uncheck in
/-- **Under `Conditions`, a successful `uncheckStmts` does not raise the maximum.** -/
theorem uncheckStmts_peaks (ss out : List RawStmt) (run : uncheckStmts ss = .ok out) :
    peaks g out ≤ peaks g ss := by
  generalize size : CalleeKernel.listWeight ss = n
  induction n using Nat.strongRecOn generalizing ss out with
  | ind n ih =>
    subst size
    cases ss with
    | nil => rw [uncheckStmts.eq_def] at run; cases run; exact Nat.le_refl _
    | cons s ss =>
    have rest {b out : List RawStmt} (run : uncheckStmts b = .ok out)
        (hb : CalleeKernel.listWeight b < CalleeKernel.stmtWeight s + CalleeKernel.listWeight ss) :
        peaks g out ≤ peaks g b := ih _ hb b out run rfl
    clear ih; have pos := CalleeKernel.stmtWeight_pos s
    rw [uncheckStmts.eq_def] at run
    cases s
    case assignIncDec => cases run
    case checked o b => cases o <;> first | (cases run; done) | compare_stages run h rest
    case incDec op l => have := (h.literal 1 l).1; compare_stages run h rest
    all_goals compare_stages run h rest
end Uncheck
/-- **What `requests` lists for an expression** is valued no more than it, under `Conditions`. -/
theorem requests_le {C : Contract} (h : Conditions g) (e : RawExpr) :
    ∀ r ∈ requests C e, g r ≤ g e := by
  fun_induction requests C e <;> intro r hr
  case case1 => cases List.mem_singleton.mp hr; exact Nat.le_refl _
  case case2 f ns args =>
    cases List.mem_singleton.mp hr; exact h.named _ f ns args (TailCodings.members_nodup C f)
  all_goals
    try simp only [List.mem_append] at hr
    first
      | (cases hr; done)
      | (refine have ⟨a, ha, low⟩ := (?_ : ∃ a ∈ RawExpr.parts _, g r ≤ g a)
           Nat.le_trans low (h.part _ a ha)
         simp only [RawExpr.parts, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
           exists_eq_left]
         grind)
/-- The requests of conjoined clauses are those of the clauses. -/
private theorem andAll_le {C : Contract} {es : List RawExpr} {c : RawExpr}
    (h : ∀ e, e ∈ es ∨ e = c → ∀ r ∈ requests C e, g r ≤ n) :
    ∀ r ∈ requests C (RawExpr.andAll es c), g r ≤ n := by
  induction es with
  | nil => exact h c (.inr rfl)
  | cons e es ih =>
    simp only [RawExpr.andAll, List.foldr_cons, requests, List.mem_append]
    exact fun r hr => hr.elim (h e (by simp) r) (ih (fun e he => h e (he.imp_left (.tail _))) r)
/-- Under `Conditions`, what the condition and the clauses of a lowered loop request is valued no
more than its own expressions. Conjoined invariants may be none of them; `requests` enters them. -/
theorem loopHoists_le {C : Contract} (h : Conditions g) (a' : RawLoopSpec) (c') :
    ∀ e ∈ loopHoists a' c', ∀ r ∈ requests C e, g r ≤ most g (a'.exprs ++ [c']) := by
  have mine {e : RawExpr} (he : e ∈ a'.exprs ++ [c']) r (hr : r ∈ requests C e) :
      g r ≤ most g (a'.exprs ++ [c']) :=
    Nat.le_trans (requests_le h e r hr) (le_most he)
  have clauses (inv : List RawExpr) (hi : ∀ i ∈ inv, i ∈ a'.inv ∨ i = .bool true) :
      ∀ e ∈ clauseHoists { a' with inv }, ∀ r ∈ requests C e, g r ≤ most g (a'.exprs ++ [c']) := by
    intro e he; simp only [clauseHoists, List.mem_append] at he
    rcases he with he | he | he
    · cases inv with
      | nil => cases he
      | cons i is =>
        cases List.mem_singleton.mp he
        refine andAll_le fun e he => ?_
        have mem : e ∈ i :: is := he.elim (List.dropLast_subset _ ·) fun eq => by
          rw [eq, List.getLast?_eq_getLast (List.cons_ne_nil i is)]
          exact List.getLast_mem _
        rcases hi e mem with he | rfl
        · exact mine (by simp [RawLoopSpec.exprs, he])
        · exact fun _ hr => nomatch hr
    · split at he
      · rename_i ds dec
        exact fun r hr => Nat.le_trans (requests_le h e r hr) (Nat.le_trans
          (h.part (.tuple ds) e he) (le_most (by simp [RawLoopSpec.exprs, dec])))
      · exact mine (by simp only [RawLoopSpec.exprs, List.mem_append]; exact .inl (.inr he))
    · exact mine (by simp only [RawLoopSpec.exprs, List.mem_append]; exact .inl (.inl (.inr he)))
  intro e he; rcases List.mem_cons.mp he with rfl | he
  · exact mine (by simp)
  · unfold loopNormal at he
    split at he <;> exact clauses _ (by simp +contextual) e he

/-! ## The fields -/
section Fields
/-- The first component `d` of a rank reads `G` at statements and at hoisted expressions, and the
readers of the fields keep `G`. Nothing is said of `d` at other calls. -/
structure Reads (d : Call → ElabScope → Nat) (G : ElabScope → RawExpr → Nat) : Prop where
  stmt : ∀ s sc, d (.stmt s) sc = peak (G sc) s
  hoist : ∀ e sc, d (.hoist e) sc = G sc e
  top : ∀ sc, G {sc with top := false} = G sc
  unchecked : ∀ sc, G {sc with unchecked := true, top := false} = G sc
  checked : ∀ o sc, G {sc with overflow := some o, top := false} = G sc
variable {G : ElabScope → RawExpr → Nat} (R : Reads d G)
include R
private theorem Reads.below {sc sc' : ElabScope} {s t : RawStmt} (same : G sc' = G sc)
    (low : peak (G sc) t ≤ peak (G sc) s) : Stays d (.stmt t) sc' (d (.stmt s) sc) :=
  stays_nat_iff.mpr (by rw [R.stmt, R.stmt, same]; exact low)
/-- **`StmtBounds.block`.** -/
theorem block (ss : List RawStmt) (sc : ElabScope) :
    ∀ t ∈ ss, Stays d (.stmt t) {sc with top := false} (d (.stmt (.block ss)) sc) :=
  fun _ ht => R.below (R.top sc) (peak_child (.head _) ht)
/-- **`StmtBounds.branch`.** -/
theorem branch (c : RawExpr) (t e : List RawStmt) (sc : ElabScope) : ∀ s, s ∈ t ∨ s ∈ e →
    Stays d (.stmt s) {sc with top := false} (d (.stmt (.ite c t e)) sc) :=
  fun _ hs => R.below (R.top sc) (hs.elim (peak_child (s := .ite c t e) (.head _))
    (peak_child (s := .ite c t e) (.tail _ (.head _))))
/-- **`StmtBounds.body`.** -/
theorem body (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt) (sc : ElabScope) :
    ∀ t ∈ ss, Stays d (.stmt t) {sc with top := false} (d (.stmt (.loop a c ss)) sc) :=
  fun _ ht => R.below (R.top sc) (peak_child (.head _) ht)
/-- **`StmtBounds.checked`.** -/
theorem checked (o : OFMode) (ss : List RawStmt) (sc : ElabScope) :
    sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss,
    Stays d (.stmt t) {sc with overflow := some o, top := false} (d (.stmt (.checked o ss)) sc) :=
  fun _ _ ht => R.below (R.checked o sc) (peak_child (.head _) ht)
/-- **`StmtBounds.unchecked`**, under `Conditions`. -/
theorem unchecked (ss body : List RawStmt) (sc : ElabScope) (h : Conditions (G sc)) :
    uncheckStmts ss = .ok body → ∀ t ∈ body,
      Stays d (.stmt t) {sc with unchecked := true, top := false} (d (.stmt (.unchecked ss)) sc) :=
  fun run t ht => R.below (R.unchecked sc) (peaks_le.mp (uncheckStmts_peaks h ss body run) t ht)
/-- **`StmtBounds.message`**: the generated revert holds no expression. -/
theorem message (c : RawExpr) (m : String) (sc : ElabScope) :
    Stays d (.stmt (.revertMsg m)) {sc with top := false} (d (.stmt (.requireMsg c m)) sc) :=
  R.below (R.top sc) (Nat.zero_le _)
variable [FreshNames] {C : Contract} {sc : ElabScope} {Γ : ECtx}
/-- The pure passes raise no own expression of the statement `s` above its maximum. It holds of
`codings` (`codings_kept`), not always of a sum that counts `abi.decode` (`sum_raised`). For
`count u`, `prepared_le` needs `u` free of written names. `LoopCodings.PassesKeep` is for the passes before lowering, without
`narrowPure`, and also bounds the nested statements. -/
def PassesKeep (C : Contract) (g : RawExpr → Nat) (sc : ElabScope) (Γ : ECtx) (s : RawStmt) :
    Prop := ∀ s', Prepared C sc Γ s s' → most g s'.exprs ≤ peak g s
/-- **`StmtBounds.own`**, under `Conditions` and `PassesKeep`. -/
theorem own (s s' : RawStmt) (Γ : ECtx) (sc : ElabScope) (h : Conditions (G sc))
    (keep : PassesKeep C (G sc) sc Γ s) : ownHoisted s = true → Prepared C sc Γ s s' →
      ∀ e ∈ s'.exprs, quiet e = true → ∀ r ∈ requests C e,
        Stays d (.hoist r) sc (d (.stmt s) sc) := by
  refine fun _ prep e he _ r hr => stays_nat_iff.mpr ?_
  rw [R.hoist, R.stmt]
  exact Nat.le_trans (requests_le h e r hr) (Nat.le_trans (le_most he) (keep s' prep))
/-- **`StmtBounds.clause`**, under `Conditions` and `PassesKeep`. -/
theorem clause (a a' : RawLoopSpec) (c c' : RawExpr) (ss : List RawStmt) (Γ : ECtx) (sc : ElabScope)
    (h : Conditions (G sc)) (keep : PassesKeep C (G sc) sc Γ (.loop a c ss)) :
    Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
      ∀ e ∈ loopHoists a' c', quiet e = true → ∀ r ∈ requests C e,
        Stays d (.hoist r) sc (d (.stmt (.loop a c ss)) sc) := by
  refine fun prep e he _ r hr => stays_nat_iff.mpr ?_
  rw [R.hoist, R.stmt]
  exact Nat.le_trans (loopHoists_le h a' c' e he r hr) (keep _ prep)
/-- **`StmtBounds.reason`**, under `PassesKeep`. -/
theorem reason (c c' m m' : RawExpr) (Γ : ECtx) (sc : ElabScope)
    (keep : PassesKeep C (G sc) sc Γ (.requireReason c m)) :
    Prepared C sc Γ (.requireReason c m) (.requireReason c' m') → m'.bytesLit?.isSome = true →
    Stays d (.stmt (.revertReason m')) {sc with top := false} (d (.stmt (.requireReason c m)) sc) :=
  fun prep _ => R.below (R.top sc) (Nat.le_trans
    (Nat.max_le.mpr ⟨le_most (by simp [RawStmt.exprs]), Nat.zero_le _⟩) (keep _ prep))
end Fields

/-! ## Counts of calls -/
/-- A value that adds what a node costs by itself to its parts' values, joined by `op`. -/
private theorem conditions_of {s : List RawExpr → Nat} (op : Nat → Nat → Nat)
    (split : ∀ e, g e = g (frame e) + s e.parts)
    (zero : ∀ n, g (.num n) = 0 ∧ g (.unop .neg (.num n)) = 0)
    (cons : ∀ a as, s (a :: as) = op (g a) (s as))
    (grows : ∀ a b c d, a ≤ op a b ∧ b ≤ op a b ∧ (a ≤ c → b ≤ d → op a b ≤ op c d))
    (named : ∀ (fs : List String) f ns as, fs.Nodup →
      g (.call f (fs.map fun x => (lookupBy x (ns.zip as)).getD (.num 0))) ≤ g (.named f ns as)) :
    Conditions g where
  literal n e := by simp only [zero, Nat.zero_le, and_self]
  part e a ha := by
    have mem (as : List RawExpr) (h : a ∈ as) : g a ≤ s as := by
      induction as with
      | nil => cases h
      | cons b as ih => have := grows (g b) (s as) 0 0; grind
    rw [split e]
    exact Nat.le_trans (mem _ ha) (Nat.le_add_left _ _)
  rebuilt e e' same low := by
    have len (e : RawExpr) : e.parts.length = (frame e).parts.length := by
      cases e <;> simp [frame, RawExpr.parts]
    have mono (as bs : List RawExpr) (len : bs.length = as.length)
        (low : ∀ p ∈ bs.zip as, g p.1 ≤ g p.2) : s bs ≤ s as := by
      induction as generalizing bs with
      | nil => cases List.eq_nil_of_length_eq_zero len; exact Nat.le_refl _
      | cons a as ih =>
        obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_length_eq_add_one len
        rw [cons, cons]; exact (grows _ _ _ _).2.2 (low (b, a) List.mem_cons_self)
          (ih bs (Nat.succ.inj len) fun p hp => low p (List.mem_cons_of_mem _ hp))
    rw [split e, split e', same]
    exact Nat.add_le_add_left (mono _ _ (by rw [len e', len e, same]) low) _
  named := named
/-- Selection by distinct names takes each argument once at most. -/
private theorem selected_calls (u : String → Bool) (l : List (String × RawExpr)) (fs : List String)
    (distinct : fs.Nodup) : callsList u (fs.map fun x => (lookupBy x l).getD (.num 0)) ≤
      callsList u (l.map (·.2)) := by
  induction l with
  | nil => clear distinct; induction fs <;> simp_all [callsList, calls, lookupBy]
  | cons p l ih =>
    refine Nat.le_trans ?_ (Nat.add_le_add_left ih (calls u p.2))
    clear ih; induction fs with
    | nil => exact Nat.zero_le _
    | cons x fs ih =>
      obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp distinct; have := ih distinct
      simp only [List.map_cons, callsList, lookupBy]
      split
      · rename_i eq
        rw [List.map_congr_left fun y hy => by rw [if_neg fun e : y = p.1 => fresh (eq ▸ e ▸ hy)]]
        simp only [Option.getD_some]; omega
      · simp only [lookupBy] at this; omega
/-- **A count of calls, summed over subexpressions, meets the conditions**, for any names. -/
theorem calls_conditions (p : String → Bool) : Conditions (calls p) := by
  have zeros (n : Nat) : callsList p (List.replicate n (.num 0)) = 0 := by
    induction n <;> simp_all [List.replicate_succ, callsList, calls]
  refine conditions_of (s := callsList p) (· + ·) (fun e => ?_) (fun n => ⟨rfl, rfl⟩)
    (fun _ _ => rfl) (by intros; dsimp only; omega) fun fs f ns args distinct => ?_
  · cases e <;> simp only [frame, RawExpr.parts, calls, callsList, zeros] <;> omega
  · refine Nat.add_le_add_left (Nat.le_trans (selected_calls p _ fs distinct) ?_) _
    clear distinct; induction ns generalizing args with
    | nil => exact Nat.zero_le _
    | cons n ns ih =>
      cases args <;> first | exact Nat.zero_le _ | exact Nat.add_le_add_left (ih _) _
/-- **The landed count along the deepest path meets the conditions**, whatever each name costs. -/
theorem count_conditions (u : String → Nat) : Conditions (count u) := by
  have zeros (n : Nat) : exprPotentials (callWeights u) (List.replicate n (.num 0)) = 0 := by
    induction n <;> simp_all [List.replicate_succ, exprPotentials, exprPotential, callWeights]
  simp only [callWeights] at zeros
  refine conditions_of (s := exprPotentials (callWeights u)) max (fun e => ?_)
    (fun n => ⟨rfl, rfl⟩) (fun _ _ => rfl) (by omega) fun fs f ns args _ => ?_
  · cases e <;> simp only [count, frame, RawExpr.parts, exprPotential, exprPotentials,
      callWeights, zeros] <;> omega
  · have := named_selection_potential (callWeights u) fs ns args
    simp only [count, exprPotential, callWeights] at this ⊢; omega
/-- The count of encoder and decoder calls meets the conditions, in every scope. -/
theorem codings_conditions (sc : ElabScope) : Conditions (codings sc) := count_conditions _
/-- **The readers of the fields keep the names that `codings` counts**: it reads the scope's
functions only, and no reader changes them. -/
theorem reads_codings : Reads (fun i sc => asked (codings sc) i) codings :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
/-- The same names, summed over subexpressions. -/
theorem reads_calls : Reads (fun i sc => asked (calls (codingCost sc · != 0)) i)
    fun sc => calls (codingCost sc · != 0) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- No name that the passes write is an encoder or a decoder. -/
theorem written_free (sc : ElabScope) (f : String) (w : TryPushCodings.Written f) :
    codingCost sc f = 0 := by
  suffices f ∉ coders by simp [codingCost, this]
  cases w with
  | primitive h =>
    rcases h with h | h | rfl | rfl <;>
      first | decide | exact fun hf => coder_not_silent hf (by simp [Silent, h])
  | fixed h => revert f; decide
  | type p n =>
    unfold tyName; split <;> cases p <;>
      simp [coders, String.ext_iff, abiDecodeName, PrimTy.toStr, toString]
  | _ => simp [coders, String.ext_iff, abiDecodeName, abiBytesMark, toString]
/-- **The passes keep `codings`**, at every statement: the landed `TryPushCodings.prepared_le`. -/
theorem codings_kept [FreshNames] (C : Contract) (sc : ElabScope) (Γ : ECtx) (s : RawStmt) :
    PassesKeep C (codings sc) sc Γ s := fun _ prep =>
  Nat.le_trans (TryPushCodings.prepared_le (TryPushCodings.count_conditions (written_free sc)) prep)
    (most_le.mpr fun _ => expr_le)
/-- A literal of bytes holds no counted call if its own name, `bytesLitName`, is not counted. -/
theorem literal_calls {p : String → Bool} (free : p bytesLitName = false) {m : RawExpr}
    (lit : m.bytesLit?.isSome = true) : calls p m = 0 := by
  obtain ⟨bs, lit⟩ := Option.isSome_iff_exists.mp lit
  rw [bytesLit_shape m bs lit, RawExpr.bytesLit, calls, free, if_neg nofun, Nat.zero_add]
  clear lit; induction bs <;> simp_all [callsList, calls]
/-- **The sum does not rise at `reason` if it does not count literals of bytes**, `bytesLitName`:
`PassesKeep` is not needed. -/
theorem reason_calls {p : String → Bool} (free : p bytesLitName = false) (c m m' : RawExpr)
    (lit : m'.bytesLit?.isSome = true) :
    peak (calls p) (.revertReason m') ≤ peak (calls p) (.requireReason c m) := by
  simp [peak, RawStmt.exprs, most, literal_calls free lit]
/-- **A sum that counts `abi.decode` rises at `own` and at `clause`**, at one contract and scope.
With two parameters of one name, which solc refuses but a scope can hold, `orderNamed` makes
`f(d, d)` of `f({p: d, p: 0})`, for `d` a call of `abi.decode`. The `.eval` arm hoists it for
`emit E(f({…}));`, and the `.loop` arm as a condition: the request has two calls of `abi.decode`,
the statement one. `fnPure` also writes `h` twice for `h.selector` (no theorem here). -/
theorem sum_raised [FreshNames] : ∃ (C : Contract) (sc : ElabScope) (e r : RawExpr),
    codingCost sc "abi.decode" = 1 ∧ quiet r = true ∧ r ∈ requests C r ∧
    Prepared C sc [] (.eval [e]) (.eval [r]) ∧ Prepared C sc [] (.loop {} e []) (.loop {} r []) ∧
    ∀ p, p "abi.decode" = true →
      peak (calls p) (.eval [e]) < calls p r ∧ peak (calls p) (.loop {} e []) < calls p r := by
  let C : Contract := { vars := [] }; let d : RawExpr := .call "abi.decode" []
  let sc : ElabScope := { funs := [("f", { params := [("p", .uint), ("p", .uint)], body := [] })] }
  let r : RawExpr := .call "f" [d, d]
  have same {F : RawExpr → Except String RawExpr} (one : F d = .ok d) :
      [d, d].mapM F = .ok [d, d] := by simp only [List.mapM_cons, List.mapM_nil, one]; rfl
  have fn : fnPure C [] r = .ok r := by
    rw [fnPure_call_cons C [] _ _ _ (by decide) (by decide) (by decide)]
    simp only [List.mapM_cons, List.mapM_nil, d, fnPure_call_nil]; rfl
  have bytes {f : String} (h : f = "abi.decode" ∨ f = "f") {as : List RawExpr}
      (all : as.mapM (bytesPure C []) = .ok as) :
      bytesPure C [] (.call f as) = .ok (.call f as) := by
    have first {p : String} (hp : 0 < p.endPos.byteIdx) (ne : f.get 0 ≠ p.get 0) :=
      HoistConditional.prefix_first_ne_export f p hp ne
    have none : bytesTy? f = none := by
      unfold bytesTy?; rw [first (by decide) (by rcases h with rfl | rfl <;> decide)]; rfl
    rw [bytesPure_call _ _ _ _ (by rcases h with rfl | rfl <;> decide),
      first (p := "#bytesPrefix") (by decide) (by rcases h with rfl | rfl <;> decide), none, all]
    rcases h with rfl | rfl <;> rfl
  have bytes : bytesPure C [] r = .ok r := bytes (.inr rfl) (same (bytes (.inl rfl) rfl))
  have narrow : narrowPure C sc.unchecked [] r = .ok r := by
    rw [narrowPure_call, same (by rw [narrowPure_call]; rfl)]; rfl
  refine ⟨C, sc, .named "f" ["p", "p"] [d, .num 0], r, rfl, rfl, .head _,
    ⟨.eval [r], .eval [r], .eval [r], rfl, ?_, ?_, ?_⟩,
    ⟨.loop {} r [], .loop {} r [], .loop {} r [], rfl, ?_, ?_, ?_⟩, fun p hp => ?_⟩
  all_goals first
    | (simp only [bytesStmt, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, fn, bytes, narrow]
       rfl)
    | simp [d, r, calls, callsList, peak, peaks, most, hp, RawStmt.exprs, RawLoopSpec.exprs]
/-- **The weakest correction where own expressions are calls**, so request themselves: the requests
are below a bound exactly when the passes left the expressions below it. -/
theorem own_iff {C : Contract} {s' : RawStmt} (h : Conditions g)
    (self : ∀ e ∈ s'.exprs, e ∈ requests C e) :
    (∀ e ∈ s'.exprs, ∀ r ∈ requests C e, g r ≤ n) ↔ most g s'.exprs ≤ n :=
  ⟨fun k => most_le.mpr fun e he => k e he e (self e he),
    fun k e he r hr => Nat.le_trans (requests_le h e r hr) (most_le.mp k e he)⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementCodings.clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms clause
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementCodings.calls_conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms calls_conditions
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementCodings.codings_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codings_kept
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementCodings.sum_raised' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sum_raised

end Solidity.ElabKnotLaws.RankClosed.StatementCodings
