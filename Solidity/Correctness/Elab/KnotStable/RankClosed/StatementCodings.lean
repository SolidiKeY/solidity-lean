import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputCodings
import Solidity.Correctness.Elab.KnotStable.StmtDecreases

/-!
# Nested statements and own requests do not raise a count of calls

For an arbitrary `g : RawExpr → Nat`, `peak g s` is the largest value of `g` at an expression of
the statement `s` or of a statement nested in it. A rank may put it before another component
where production goes from `s` to a statement or a request that is valued no more. This module
shows that, with `≤` for `<`, for every field of `StmtDecreases.StmtBounds` but `loop`, which
belongs to `et3r-rank-closed-loop-codings`:

* `block`, `branch`, `body`, `checked`, `message`: for every `g`.
* `unchecked`: `uncheckStmts` does not raise the maximum (`uncheckStmts_peaks`), if `Conditions g`.
* `clause`, `own`: no request exceeds the source statement, if `Conditions g` and `PassesKeep`.
* `reason`: if `PassesKeep`.

`PassesKeep`, that the pure passes before a statement do not raise its maximum, is assumed and
not proved here: `et3r-rank-closed-pass-codings` supplies it and `et3r-rank-closed-stmt`
discharges it.

`Conditions g` holds of a count of calls by name, whatever each name costs: of the sum over all
subexpressions (`calls_conditions`), and of the landed count along the deepest path
(`count_conditions`), so of `codings sc` (`codings_conditions`). `codings sc` reads the functions
in scope, which the readers of these fields keep (`codings_readers`). No field raises such a count.

No potential is defined, no strict decrease is proved, and `Solidity.Goals.elabKernelTotal`
stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementCodings
open Semantics ElabV3 ElabAgree StmtDecreases OutputCodings

/-! ## The maximum over a statement -/

/-- The largest value of `g` in a list. -/
def most (g : RawExpr → Nat) : List RawExpr → Nat
  | [] => 0
  | e :: es => max (g e) (most g es)

mutual
/-- The largest value of `g` at an expression (`RawStmt.exprs`) of `s` or of a statement nested
in `s`. The call that a statement `f(a);` makes is not among its expressions. -/
def peak (g : RawExpr → Nat) : RawStmt → Nat
  | .ite c t e => max (g c) (max (peaks g t) (peaks g e))
  | .unchecked b | .checked _ b | .block b => peaks g b
  | .tryCall r _ as _ ok err _ pnc other =>
    max (most g (r :: as)) (max (peaks g ok) (max (peaks g err) (max (peaks g pnc) (peaks g other))))
  | .whileLoop a c b | .doWhile a b c | .loop a c b => max (most g (a.exprs ++ [c])) (peaks g b)
  | .forLoop a i c u b =>
    max (most g (a.exprs ++ c.toList)) (max (peaks g i) (max (peaks g b) (peaks g u)))
  | s => most g s.exprs
termination_by structural s => s
/-- The largest `peak` in a list of statements. -/
def peaks (g : RawExpr → Nat) : List RawStmt → Nat
  | [] => 0
  | s :: ss => max (peak g s) (peaks g ss)
termination_by structural ss => ss
end

variable {g : RawExpr → Nat} {n : Nat}

theorem most_le {es : List RawExpr} : most g es ≤ n ↔ ∀ e ∈ es, g e ≤ n := by
  induction es <;> simp_all [most, Nat.max_le]

theorem peaks_le {ss : List RawStmt} : peaks g ss ≤ n ↔ ∀ s ∈ ss, peak g s ≤ n := by
  induction ss <;> simp_all [peaks, Nat.max_le]

/-- `peak` bounds the statement's own expressions and its blocks, and nothing else. -/
theorem peak_le {s : RawStmt} :
    peak g s ≤ n ↔ (∀ e ∈ s.exprs, g e ≤ n) ∧ ∀ b ∈ s.blocks, peaks g b ≤ n := by
  cases s <;> simp only [peak, RawStmt.exprs, RawStmt.blocks, Nat.max_le, most_le,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]

theorem expr_le {s : RawStmt} {e : RawExpr} (h : e ∈ s.exprs) : g e ≤ peak g s :=
  (peak_le.mp (Nat.le_refl _)).1 e h

theorem child_le {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) :
    peak g t ≤ peak g s :=
  peaks_le.mp ((peak_le.mp (Nat.le_refl _)).2 b hb) t ht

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
      cases run
      first
        | rfl
        | (simp only [frame, len]; done)
        | exact low
        | (simp only [RawExpr.parts, List.zip_cons_cons, List.zip_nil_left, List.forall_mem_cons,
             List.not_mem_nil, false_implies, implies_true, and_true]
           try simp only [*, and_self])

theorem uncheck_le (e out : RawExpr) (run : e.uncheck = .ok out) : g out ≤ g e := by
  refine mapMFuel_le h ?_ _ e out run
  intro a b hab
  obtain ⟨mid, hm, hab⟩ := StmtDecreases.bind_ok hab
  have fold : g mid ≤ g a := by
    rcases ElabHoist.foldConst_same_or_lit a mid hm with rfl | lit
    · exact Nat.le_refl _
    · unfold RawExpr.isLit at lit
      split at lit
      · exact (h.literal _ a).1
      · exact (h.literal _ a).2
      · cases lit
  refine Nat.le_trans ?_ fold
  cases mid <;> simp only [] at hab <;> cases hab
  case binop.refl op a b | opAssign.refl op a b =>
    refine h.rebuilt _ _ (by cases op <;> rfl) ?_
    simp [RawExpr.parts]
  all_goals exact Nat.le_refl _

private theorem unchecks_le (es out : List RawExpr) (run : es.mapM RawExpr.uncheck = .ok out) :
    most g out ≤ most g es := by
  induction es generalizing out with
  | nil => cases run; exact Nat.le_refl _
  | cons e es ih =>
    simp only [List.mapM_cons] at run
    obtain ⟨_, he, run⟩ := StmtDecreases.bind_ok run
    obtain ⟨_, hs, run⟩ := StmtDecreases.bind_ok run
    cases run
    have := uncheck_le h _ _ he
    have := ih _ hs
    simp only [most]
    omega

private theorem option_le (e out : Option RawExpr) (run : e.mapM RawExpr.uncheck = .ok out) :
    most g out.toList ≤ most g e.toList := by
  cases e with
  | none => cases run; exact Nat.le_refl _
  | some e =>
    cases he : e.uncheck with
    | error => simp only [Option.mapM, he, Functor.map, Except.map] at run; cases run
    | ok b =>
      simp only [Option.mapM, he, Functor.map, Except.map] at run
      cases run
      have := uncheck_le h e b he
      simp only [Option.toList, most]
      omega

/-- Rewriting a statement's own expressions. -/
private theorem mapExprs_le (s out : RawStmt) (run : s.mapExprsM RawExpr.uncheck = .ok out) :
    peak g out ≤ peak g s := by
  refine peak_le.mpr ⟨fun e he => ?_, ?_⟩
  · obtain ⟨e₀, h₀, rfl | rewritten⟩ := RawStmt.mapExprsM_origin _ s out run e he
    · exact expr_le h₀
    · exact Nat.le_trans (uncheck_le h _ _ rewritten) (expr_le h₀)
  · rw [RawStmt.mapExprsM_blocks _ s out run]
    exact (peak_le.mp (Nat.le_refl _)).2

omit h in
private theorem most_append (xs ys : List RawExpr) :
    most g (xs ++ ys) = max (most g xs) (most g ys) := by
  induction xs with
  | nil => simp [most]
  | cons x xs ih => simp only [List.cons_append, most, ih, Nat.max_assoc]

omit h in
private theorem max_mono {a b a' b' : Nat} (ha : a ≤ a') (hb : b ≤ b') :
    max a b ≤ max a' b' := by omega

attribute [local irreducible] RawExpr.uncheck in
/-- **A successful `uncheckStmts` does not raise the maximum.** -/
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
    clear ih
    have pos := CalleeKernel.stmtWeight_pos s
    rw [uncheckStmts.eq_def] at run
    cases s
    case assignIncDec => cases run
    case checked o b =>
      cases o
      · cases run
      · simp only [pure_bind] at run
        obtain ⟨_, hb, run⟩ := StmtDecreases.bind_ok run
        obtain ⟨_, hs, run⟩ := StmtDecreases.bind_ok run
        cases run
        have := rest hb (by simp only [CalleeKernel.stmtWeight]; omega)
        have := rest hs (by omega)
        simp only [peaks, peak]
        omega
    case incDec op l =>
      simp only [pure_bind] at run
      obtain ⟨_, hl, run⟩ := StmtDecreases.bind_ok run
      obtain ⟨_, hs, run⟩ := StmtDecreases.bind_ok run
      cases run
      have := uncheck_le h _ _ hl
      have := (h.literal 1 l).1
      have := rest hs (by omega)
      simp only [peaks, peak, RawStmt.exprs, most]
      omega
    case opAssign | pushOpAssign | pushIncDec | ite | unchecked | block | tryCall |
        whileLoop | doWhile | loop | forLoop =>
      simp only [pure_bind] at run
      repeat' (
        obtain ⟨_, hx, next⟩ := StmtDecreases.bind_ok run
        clear run
        have run := next
        clear next
        first
          | (have := by with_reducible exact uncheck_le h _ _ hx
             clear hx)
          | (have := by with_reducible exact unchecks_le h _ _ hx
             clear hx)
          | (have := by with_reducible exact option_le h _ _ hx
             clear hx)
          | (have := rest hx (by simp only [CalleeKernel.stmtWeight]; omega); clear hx))
      cases run
      simp only [peaks, peak, RawStmt.exprs, most, most_append]
      repeat' with_reducible first
        | assumption | exact Nat.le_refl _ | apply max_mono
    all_goals
      obtain ⟨_, hx, run⟩ := StmtDecreases.bind_ok run
      obtain ⟨_, hs, run⟩ := StmtDecreases.bind_ok run
      cases run
      have := mapExprs_le h _ _ hx
      have := rest hs (by omega)
      simp only [peaks]
      omega

end Uncheck

/-! ## Requests -/

/-- The members of a struct have distinct names. -/
private theorem fields_nodup (C : Contract) (f : String) :
    ((C.structFields f).map (·.1)).Nodup := by
  have found {β : Type} (l : List (String × β)) (k v) (h : (k, v) ∈ l) : lookupBy k l ≠ none := by
    induction l <;> grind [lookupBy, List.not_mem_nil]
  have keys {β : Type} (l : List (String × β)) (h : nodupKeysB l = true) : (l.map (·.1)).Nodup := by
    induction l with
    | nil => exact List.nodup_nil
    | cons p l ih =>
      simp only [nodupKeysB, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      refine List.nodup_cons.mpr ⟨fun mem => ?_, ih h.2⟩
      obtain ⟨⟨k, v⟩, hv, eq⟩ := List.mem_map.mp mem
      cases eq
      exact found l _ v hv h.1
  unfold Contract.structFields
  split
  · exact keys _ (structDef_nodup _)
  · exact List.nodup_nil

/-- **What hoisting an expression hands to the knot** is valued no more than the expression. -/
theorem requests_le {C : Contract} (h : Conditions g) (e : RawExpr) :
    ∀ r ∈ requests C e, g r ≤ g e := by
  fun_induction requests C e <;> intro r hr
  case case1 => cases List.mem_singleton.mp hr; exact Nat.le_refl _
  case case2 f ns args =>
    cases List.mem_singleton.mp hr
    exact h.named _ f ns args (fields_nodup C f)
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
private theorem requests_andAll {C : Contract} {es : List RawExpr} {c r : RawExpr}
    (hr : r ∈ requests C (RawExpr.andAll es c)) : ∃ e, (e ∈ es ∨ e = c) ∧ r ∈ requests C e := by
  induction es with
  | nil => exact ⟨c, .inr rfl, hr⟩
  | cons e es ih =>
    simp only [RawExpr.andAll, List.foldr_cons, requests, List.mem_append] at hr
    rcases hr with hr | hr
    · exact ⟨e, .inl List.mem_cons_self, hr⟩
    · obtain ⟨e', he, hr⟩ := ih hr
      exact ⟨e', he.imp_left (List.mem_cons_of_mem _), hr⟩

/-- Every request of a lowered loop's condition and clauses is valued no more than the loop. The
conjunction of the invariants is no expression of the loop, but `requests` enters it. -/
private theorem hoists_le {C : Contract} (h : Conditions g) (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt) :
    ∀ e ∈ loopHoists a c, ∀ r ∈ requests C e, g r ≤ peak g (.loop a c ss) := by
  have own {e r : RawExpr} (he : e ∈ a.exprs ++ [c]) (hr : r ∈ requests C e) :
      g r ≤ peak g (.loop a c ss) :=
    Nat.le_trans (requests_le h e r hr) (expr_le (s := .loop a c ss) he)
  have clauses (inv : List RawExpr) (hi : ∀ i ∈ inv, i ∈ a.inv ∨ i = .bool true) :
      ∀ e ∈ clauseHoists { a with inv }, ∀ r ∈ requests C e, g r ≤ peak g (.loop a c ss) := by
    intro e he r hr
    simp only [clauseHoists, List.mem_append] at he
    rcases he with he | he | he
    · cases inv with
      | nil => cases he
      | cons i is =>
        cases List.mem_singleton.mp he
        obtain ⟨e, he, hr⟩ := requests_andAll hr
        have mem : e ∈ i :: is := by
          rcases he with he | rfl
          · exact List.dropLast_subset _ he
          · rw [List.getLast?_eq_getLast (List.cons_ne_nil i is)]
            exact List.getLast_mem _
        rcases hi e mem with he | rfl
        · exact own (by simp [RawLoopSpec.exprs, he]) hr
        · cases hr
    · split at he
      · rename_i ds dec
        refine Nat.le_trans (requests_le h e r hr) (Nat.le_trans (h.part (.tuple ds) e he) ?_)
        exact expr_le (s := .loop a c ss) (by simp [RawStmt.exprs, RawLoopSpec.exprs, dec])
      · exact own (by simp only [RawLoopSpec.exprs, List.mem_append]; exact .inl (.inr he)) hr
    · exact own (by simp only [RawLoopSpec.exprs, List.mem_append]; exact .inl (.inl (.inr he))) hr
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact fun r => own (by simp)
  · unfold loopNormal at he
    split at he
    · exact clauses _ (by simp) e he
    · exact clauses a.inv (fun _ => .inl) e he

/-! ## The fields -/

/-- **`StmtBounds.block`.** -/
theorem block (ss : List RawStmt) : ∀ t ∈ ss, peak g t ≤ peak g (.block ss) :=
  fun _ => child_le (s := .block ss) List.mem_cons_self

/-- **`StmtBounds.branch`.** -/
theorem branch (c : RawExpr) (t e : List RawStmt) :
    ∀ s, s ∈ t ∨ s ∈ e → peak g s ≤ peak g (.ite c t e) := fun _ hs =>
  hs.elim (child_le (s := .ite c t e) (by simp [RawStmt.blocks]))
    (child_le (s := .ite c t e) (by simp [RawStmt.blocks]))

/-- **`StmtBounds.body`.** -/
theorem body (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt) :
    ∀ t ∈ ss, peak g t ≤ peak g (.loop a c ss) :=
  fun _ => child_le (s := .loop a c ss) List.mem_cons_self

/-- **`StmtBounds.checked`**, whether or not the nesting is refused. -/
theorem checked (o : OFMode) (ss : List RawStmt) :
    ∀ t ∈ ss, peak g t ≤ peak g (.checked o ss) :=
  fun _ => child_le (s := .checked o ss) List.mem_cons_self

/-- **`StmtBounds.unchecked`.** -/
theorem unchecked (h : Conditions g) {ss body : List RawStmt} (lowered : uncheckStmts ss = .ok body) :
    ∀ t ∈ body, peak g t ≤ peak g (.unchecked ss) :=
  peaks_le.mp (uncheckStmts_peaks h ss body lowered)

/-- **`StmtBounds.message`**: the generated revert holds no expression. -/
theorem message (c : RawExpr) (m : String) :
    peak g (.revertMsg m) ≤ peak g (.requireMsg c m) := Nat.zero_le _

section Prepared
variable [FreshNames] {C : Contract} {sc : ElabScope} {Γ : ECtx}

/-- The pure passes do not raise the maximum at the statement `s`. **Assumed here**:
`et3r-rank-closed-pass-codings` supplies it for the counts of calls, and `et3r-rank-closed-stmt`
discharges it at the final potential. -/
def PassesKeep (C : Contract) (g : RawExpr → Nat) (sc : ElabScope) (Γ : ECtx) (s : RawStmt) : Prop :=
  ∀ s', Prepared C sc Γ s s' → peak g s' ≤ peak g s

/-- **`StmtBounds.own`**, for every statement and whether or not the expression is `quiet`, if the
passes keep the maximum (`PassesKeep`: supplied by `et3r-rank-closed-pass-codings`, discharged by
`et3r-rank-closed-stmt`). -/
theorem own (h : Conditions g) {s s' : RawStmt} (keep : PassesKeep C g sc Γ s)
    (prep : Prepared C sc Γ s s') : ∀ e ∈ s'.exprs, ∀ r ∈ requests C e, g r ≤ peak g s :=
  fun e he r hr => Nat.le_trans (requests_le h e r hr) (Nat.le_trans (expr_le he) (keep s' prep))

/-- **`StmtBounds.clause`**, whether or not the expression is `quiet`, if the passes keep the
maximum (`PassesKeep`: supplied by `et3r-rank-closed-pass-codings`, discharged by
`et3r-rank-closed-stmt`). -/
theorem clause (h : Conditions g) {a a' : RawLoopSpec} {c c' : RawExpr} {ss : List RawStmt}
    (keep : PassesKeep C g sc Γ (.loop a c ss))
    (prep : Prepared C sc Γ (.loop a c ss) (.loop a' c' ss)) :
    ∀ e ∈ loopHoists a' c', ∀ r ∈ requests C e, g r ≤ peak g (.loop a c ss) :=
  fun e he r hr => Nat.le_trans (hoists_le h a' c' ss e he r hr) (keep _ prep)

/-- **`StmtBounds.reason`**, for any prepared reason, if the passes keep the maximum
(`PassesKeep`: supplied by `et3r-rank-closed-pass-codings`, discharged by
`et3r-rank-closed-stmt`). -/
theorem reason {c c' m m' : RawExpr} (keep : PassesKeep C g sc Γ (.requireReason c m))
    (prep : Prepared C sc Γ (.requireReason c m) (.requireReason c' m')) :
    peak g (.revertReason m') ≤ peak g (.requireReason c m) :=
  Nat.le_trans (Nat.max_le.mpr ⟨expr_le (s := .requireReason c' m') (by simp [RawStmt.exprs]),
    Nat.zero_le _⟩) (keep _ prep)

end Prepared

/-! ## Counts of calls -/

mutual
/-- The calls in `e`, over all subexpressions, a call of `f` counting `u f`. -/
def calls (u : String → Nat) : RawExpr → Nat
  | .num _ | .name _ | .bool _ | .env _ => 0
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => calls u a
  | .index a b | .binop _ a b | .assign a b | .opAssign _ a b => calls u a + calls u b
  | .ternary a b c | .modular _ a b c => calls u a + calls u b + calls u c
  | .call f as | .named f _ as => u f + callsList u as
  | .tuple as => callsList u as
termination_by structural e => e
/-- The calls in a list. -/
def callsList (u : String → Nat) : List RawExpr → Nat
  | [] => 0
  | a :: as => calls u a + callsList u as
termination_by structural as => as
end

/-- A value that adds what a node costs by itself to a value of its parts. -/
private theorem conditions_of {s : List RawExpr → Nat}
    (split : ∀ e, g e = g (frame e) + s e.parts)
    (zero : ∀ n, g (.num n) = 0 ∧ g (.unop .neg (.num n)) = 0)
    (mem : ∀ as, ∀ a ∈ as, g a ≤ s as)
    (mono : ∀ as bs, bs.length = as.length → (∀ p ∈ bs.zip as, g p.1 ≤ g p.2) → s bs ≤ s as)
    (named : ∀ (fs : List String) f ns args, fs.Nodup →
      g (.call f (fs.map fun x => (lookupBy x (ns.zip args)).getD (.num 0))) ≤ g (.named f ns args)) :
    Conditions g where
  literal n e := by simp only [zero, Nat.zero_le, and_self]
  part e a ha := by rw [split e]; exact Nat.le_trans (mem _ a ha) (Nat.le_add_left _ _)
  rebuilt e e' same low := by
    have len (e : RawExpr) : e.parts.length = (frame e).parts.length := by
      cases e <;> simp [frame, RawExpr.parts]
    rw [split e, split e', same]
    exact Nat.add_le_add_left (mono _ _ (by rw [len e', len e, same]) low) _
  named := named

/-- Selection by distinct names takes each argument once at most. -/
private theorem selected_calls (u : String → Nat) (l : List (String × RawExpr)) (fs : List String)
    (distinct : fs.Nodup) : callsList u (fs.map fun x => (lookupBy x l).getD (.num 0)) ≤
      callsList u (l.map (·.2)) := by
  induction l with
  | nil =>
    clear distinct
    induction fs with
    | nil => exact Nat.le_refl _
    | cons x fs ih => simpa [callsList, calls, lookupBy] using ih
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    refine Nat.le_trans ?_ (Nat.add_le_add_left ih (calls u v))
    clear ih
    induction fs with
    | nil => exact Nat.zero_le _
    | cons x fs ih =>
      obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp distinct
      simp only [List.map_cons, callsList]
      by_cases same : x = k
      · subst same
        have rest : (fs.map fun y => (lookupBy y ((x, v) :: l)).getD (.num 0)) =
            fs.map fun y => (lookupBy y l).getD (.num 0) :=
          List.map_congr_left fun y hy => by
            simp only [lookupBy, if_neg fun eq : y = x => fresh (eq ▸ hy)]
        rw [rest]
        simp only [lookupBy, if_true, Option.getD_some]
        omega
      · have := ih distinct
        simp only [lookupBy, if_neg same] at this ⊢
        omega

/-- **A count of calls, summed over subexpressions, meets the conditions**, whatever each name
costs. -/
theorem calls_conditions (u : String → Nat) : Conditions (calls u) := by
  have zeros (n : Nat) : callsList u (List.replicate n (.num 0)) = 0 := by
    induction n <;> simp_all [List.replicate_succ, callsList, calls]
  refine conditions_of (s := callsList u) (fun e => ?_) (fun n => ⟨rfl, rfl⟩) (fun as => ?_)
    (fun as => ?_) fun fs f ns args distinct => ?_
  · cases e <;> simp only [frame, RawExpr.parts, calls, callsList, zeros] <;> omega
  · induction as <;> grind [callsList, List.not_mem_nil]
  · induction as with
    | nil => intro bs len _; cases bs <;> simp_all
    | cons a as ih =>
      intro bs len low
      cases bs with
      | nil => cases len
      | cons b bs =>
        have := ih bs (Nat.succ.inj len) fun p hp => low p (List.mem_cons_of_mem _ hp)
        have : calls u b ≤ calls u a := low (b, a) List.mem_cons_self
        simp only [callsList]
        omega
  · refine Nat.add_le_add_left (Nat.le_trans (selected_calls u _ fs distinct) ?_) (u f)
    clear distinct
    induction ns generalizing args with
    | nil => exact Nat.zero_le _
    | cons n ns ih =>
      cases args with
      | nil => exact Nat.zero_le _
      | cons a args => exact Nat.add_le_add_left (ih args) _

/-- **The landed count along the deepest path meets the conditions**, whatever each name costs. -/
theorem count_conditions (u : String → Nat) : Conditions (count u) := by
  have free : (callWeights u).atom = 0 ∧ (callWeights u).unary = 0 ∧ (∀ op, (callWeights u).binary op = 0) ∧
      (callWeights u).ternary = 0 ∧ (callWeights u).assignment = 0 ∧
      (∀ op, (callWeights u).compound op = 0) ∧ (callWeights u).named = 0 ∧ (callWeights u).tuple = 0 :=
    ⟨rfl, rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩
  have zeros (n : Nat) : exprPotentials (callWeights u) (List.replicate n (.num 0)) = 0 := by
    induction n <;> simp_all [List.replicate_succ, exprPotentials, exprPotential]
  refine conditions_of (s := exprPotentials (callWeights u)) (fun e => ?_) (fun n => ⟨rfl, rfl⟩)
    (fun as => ?_) (fun as => ?_) fun fs f ns args _ => ?_
  · cases e <;> simp only [count, frame, RawExpr.parts, exprPotential, exprPotentials, zeros,
      free] <;> omega
  · induction as <;> grind [exprPotentials, List.not_mem_nil]
  · induction as with
    | nil => intro bs len _; cases bs <;> simp_all
    | cons a as ih =>
      intro bs len low
      cases bs with
      | nil => cases len
      | cons b bs =>
        have := ih bs (Nat.succ.inj len) fun p hp => low p (List.mem_cons_of_mem _ hp)
        have : exprPotential (callWeights u) b ≤ exprPotential (callWeights u) a := low (b, a) List.mem_cons_self
        simp only [exprPotentials]
        omega
  · have := named_selection_potential (callWeights u) fs ns args
    simp only [count, exprPotential, free] at this ⊢
    omega

/-- The count of encoder and decoder calls meets the conditions, in every scope. -/
theorem codings_conditions (sc : ElabScope) : Conditions (codings sc) := count_conditions _

/-- **The readers of these fields keep the names that `codings` counts**: it reads the scope's
functions only, and no reader changes them. `clause` and `own` keep the reader itself. -/
theorem codings_readers (sc : ElabScope) (o : OFMode) :
    codings { sc with top := false } = codings sc ∧
      codings { sc with unchecked := true, top := false } = codings sc ∧
      codings { sc with overflow := some o, top := false } = codings sc := ⟨rfl, rfl, rfl⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementCodings.unchecked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unchecked
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementCodings.own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms own
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementCodings.clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms clause
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementCodings.calls_conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms calls_conditions
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementCodings.codings_conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codings_conditions

end Solidity.ElabKnotLaws.RankClosed.StatementCodings
