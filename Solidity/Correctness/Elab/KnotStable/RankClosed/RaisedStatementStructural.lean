import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve

/-!
# Structural statement comparisons at the raised rank

`DispatchReserve.value` at the two `raised` schemes, `lead K` for the leading count and `paid K` for
the payment, does not rise from a statement to the children of the fields `block`, `branch`, `body`,
`checked` and `unchecked` of `StmtBoundsV2`, at the reader and under the guard of each field.

* `fields`: the five comparisons at any scheme that reads the functions of the scope only
  (`ReadsFuns`) and meets `Keeps`, for any root function that meets `Rewritten` and any `q` that is
  `charge rs` at statements. The first four are `nested_charge`, that is
  `DispatchReserve.nested_le` for any root function, at the same scheme (`ReadsFuns.readers`).
  The overflow guard of `checked` is kept in the statement and not needed.
* `unchecked_charge`: a successful `uncheckStmts` does not raise what a statement is charged: its
  expressions, its call roots and its source loops. For the roots, `uncheck_roots` takes any
  function `rs` from statements to lists of calls that meets `KeepsRoots`, at one measure.
  `Rewritten` gives this where the rewrite raises no expression (`Rewritten.keeps`), and names no
  charge: each root of a rewritten statement calls the same name as a root of the statement, on
  rewritten arguments. So the head is the same, and no reserve is used.
* `roots_rewritten`: `DispatchReserve.roots` meets `Rewritten`. `Rewritten.append` joins two such
  functions, for a component that charges more calls.
* `raised_fields`, `raised_rank`: the two components, and the pair of them, for every `K`. The
  proofs use no premise on `K`; `DispatchReserve.Callable` is the instance checked below.

These are bounds `≤`: the strict drop of a last component where the pair is equal is not treated.
`Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementStructural
open Semantics ElabV2 ElabV3 ElabAgree
open RankPotential (bind_ok)
open ElabLoopMeasure (stmtCount listCount)
open LoopCodings (most peak peaks most_le peaks_le peak_le)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open StatementLexLift (pair Stays)
open DispatchReserve

variable {S : ElabScope → Scheme} {R : Scheme} {n : Nat} {p : Part}
  {rs rs' : RawStmt → List RawExpr} {q : Call → ElabScope → Nat}

/-! ## One statement under the wrapping rewrite -/

/-- `s'` is what a successful `uncheckStmts` writes for the statement `s`. -/
def Unchecks (s s' : RawStmt) : Prop := uncheckStmts [s] = .ok [s']

section Uncheck
attribute [local irreducible] RawExpr.uncheck

/-- Read the stages of a successful rewrite, once its statement is known. -/
local macro "stages " h:ident : tactic => `(tactic| (
  try simp only [pure_bind] at $h:ident
  repeat' (obtain ⟨_, _, next⟩ := bind_ok $h; clear $h; have $h := next; clear next)
  cases $h:ident))

/-- A successful rewrite of a list rewrites its head and its tail. -/
private theorem uncheck_cons {s : RawStmt} {ss out : List RawStmt}
    (run : uncheckStmts (s :: ss) = .ok out) :
    ∃ s' ss', out = s' :: ss' ∧ Unchecks s s' ∧ uncheckStmts ss = .ok ss' := by
  have nil : uncheckStmts [] = .ok [] := by rw [uncheckStmts.eq_def]; rfl
  unfold Unchecks
  rw [uncheckStmts.eq_def] at run
  cases s <;> try cases ‹OFMode›
  all_goals first
    | (cases run; done)
    | (stages run
       refine ⟨_, _, rfl, ?_, by assumption⟩
       rw [uncheckStmts.eq_def]
       simp only [*]; rfl)

/-- **Every rewritten statement comes from one statement of the list.** -/
theorem uncheck_origin {ss out : List RawStmt} (run : uncheckStmts ss = .ok out) :
    ∀ t ∈ out, ∃ s ∈ ss, Unchecks s t := by
  induction ss generalizing out with
  | nil => rw [uncheckStmts.eq_def] at run; cases run; exact nofun
  | cons s ss ih =>
    obtain ⟨s', ss', rfl, head, tail⟩ := uncheck_cons run
    refine List.forall_mem_cons.mpr ⟨⟨s, .head _, head⟩, fun t ht => ?_⟩
    obtain ⟨x, hx, h⟩ := ih tail t ht
    exact ⟨x, .tail _ hx, h⟩

/-- **Every block of a rewritten statement is the rewrite of one of its blocks.** -/
theorem uncheck_blocks {s s' : RawStmt} (h : Unchecks s s') :
    ∀ b' ∈ s'.blocks, ∃ b ∈ s.blocks, uncheckStmts b = .ok b' := by
  unfold Unchecks at h
  rw [uncheckStmts.eq_def] at h
  cases s <;> try cases ‹OFMode›
  all_goals first
    | (cases h; done)
    | (obtain ⟨_, run, h⟩ := bind_ok h
       obtain ⟨_, _, h⟩ := bind_ok h
       cases h
       rw [RawStmt.mapExprsM_blocks _ _ _ run]; exact nofun)
    | (stages h
       simp_all [RawStmt.blocks])

/-! ## The call roots, for any function from statements to lists of calls -/

/-- **The condition on a root function `rs`**: each root of a rewritten statement calls what a root
of the statement calls, on the rewrites of its arguments. It names no charge. -/
def Rewritten (rs : RawStmt → List RawExpr) : Prop :=
  ∀ s s', Unchecks s s' → ∀ x ∈ rs s', ∃ f as as',
    .call f as ∈ rs s ∧ x = .call f as' ∧ as.mapM RawExpr.uncheck = .ok as'

/-- What `uncheck_roots` uses of a root function at a measure `g`: at one statement, whose blocks
do not count, the rewrite does not raise the largest root. -/
def KeepsRoots (g : RawExpr → Nat) (rs : RawStmt → List RawExpr) : Prop :=
  ∀ s s', Unchecks s s' → most g (rs s') ≤ most g (rs s)

/-- Two root functions that meet the condition meet it together. -/
theorem Rewritten.append (a : Rewritten rs) (b : Rewritten rs') :
    Rewritten fun s => rs s ++ rs' s := fun s s' h x hx =>
  (List.mem_append.mp hx).elim
    (fun hx => have ⟨f, as, as', mem, eq⟩ := a s s' h x hx
      ⟨f, as, as', List.mem_append_left _ mem, eq⟩)
    (fun hx => have ⟨f, as, as', mem, eq⟩ := b s s' h x hx
      ⟨f, as, as', List.mem_append_right _ mem, eq⟩)

/-- **A root costs its head and its arguments, and only the arguments are rewritten.** -/
theorem Rewritten.keeps (cond : Rewritten rs)
    (expr : ∀ a b, a.uncheck = .ok b → exprPotential R.w b ≤ exprPotential R.w a) :
    KeepsRoots R.root rs := fun s s' h => most_le.mpr fun x hx => by
  obtain ⟨f, as, as', mem, rfl, args⟩ := cond s s' h x hx
  exact Nat.le_trans (Nat.add_le_add_left (mapM_potentials R.w _ expr as as' args) _)
    (most_le.mp (Nat.le_refl (most R.root (rs s))) _ mem)

/-- The roots in a statement: its own and those in its blocks. -/
private theorem deep_le {g : RawExpr → Nat} {s : RawStmt} : most g (s.flatMapDeep rs) ≤ n ↔
    most g (rs s) ≤ n ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, most g (t.flatMapDeep rs) ≤ n := by
  rw [RawStmt.flatMapDeep_eq]
  simp only [most_le, List.mem_append, List.mem_flatMap]
  grind

/-- **A successful `uncheckStmts` does not raise the largest root**, at any depth. -/
theorem uncheck_roots {g : RawExpr → Nat} (keeps : KeepsRoots g rs) {ss body : List RawStmt}
    (run : uncheckStmts ss = .ok body) (low : ∀ s ∈ ss, most g (s.flatMapDeep rs) ≤ n) :
    ∀ t ∈ body, most g (t.flatMapDeep rs) ≤ n := by
  generalize size : CalleeKernel.listWeight ss = k
  induction k using Nat.strongRecOn generalizing ss body with
  | ind k ih =>
    intro t ht
    obtain ⟨s, hs, h⟩ := uncheck_origin run t ht
    obtain ⟨own, blocks⟩ := deep_le.mp (low s hs)
    refine deep_le.mpr ⟨Nat.le_trans (keeps s t h) own, fun b' hb' => ?_⟩
    obtain ⟨b, hb, run'⟩ := uncheck_blocks h b' hb'
    have := (mem_le hs).2.2
    have := (block_le hb).2.2
    exact ih _ (by omega) run' (blocks b hb) rfl

/-! ## The landed root function -/

/-- Neither a name nor a member. -/
private def Plain (e : RawExpr) : Prop := (∀ x, e ≠ .name x) ∧ ∀ a m, e ≠ .field a m

private theorem name_kept {F : RawExpr → Except String RawExpr}
    (node : ∀ a b, F a = .ok b → b = a ∨ Plain a ∧ Plain b) {fuel : Nat} {e e' : RawExpr}
    (run : e.mapMFuel F fuel = .ok e') (x : String) : e' = .name x ↔ e = .name x := by
  cases fuel with
  | zero => cases run
  | succ fuel =>
    rw [RawExpr.mapMFuel_succ] at run
    obtain ⟨mid, hm, run⟩ := bind_ok run
    have same : mid = .name x ↔ e = .name x := by
      rcases node e mid hm with rfl | ⟨a, b⟩
      · rfl
      · exact ⟨fun h => absurd h (b.1 x), fun h => absurd h (a.1 x)⟩
    rw [← same]
    clear hm same
    cases mid <;> simp only [] at run <;>
      (repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)) <;>
      cases run <;> simp only [reduceCtorEq]

/-- **The rewrite keeps the callee as `roots` reads it**: a name; a member, whose base is the same
name or no name; or neither. -/
private theorem callee_kept {e e' : RawExpr} (run : e.uncheck = .ok e') :
    (∃ x, e = .name x ∧ e' = .name x) ∨
    (∃ a a' m, e = .field a m ∧ e' = .field a' m ∧ ∀ x, a' = .name x ↔ a = .name x) ∨
    Plain e ∧ Plain e' := by
  have at_fuel {F : RawExpr → Except String RawExpr}
      (node : ∀ a b, F a = .ok b → b = a ∨ Plain a ∧ Plain b) {fuel : Nat}
      (run : e.mapMFuel F fuel = .ok e') : (∃ x, e = .name x ∧ e' = .name x) ∨
      (∃ a a' m, e = .field a m ∧ e' = .field a' m ∧ ∀ x, a' = .name x ↔ a = .name x) ∨
      Plain e ∧ Plain e' := by
    cases fuel with
    | zero => cases run
    | succ fuel =>
      rw [RawExpr.mapMFuel_succ] at run
      obtain ⟨mid, hm, run⟩ := bind_ok run
      have from_mid := node e mid hm
      clear hm
      cases mid <;> simp only [] at run
      case name x =>
        cases run
        exact from_mid.elim (fun h => .inl ⟨x, h.symm, rfl⟩) fun h => absurd rfl (h.2.1 x)
      case field a m =>
        obtain ⟨a', ha, run⟩ := bind_ok run
        cases run
        exact from_mid.elim (fun h => .inr (.inl ⟨a, a', m, h.symm, rfl, name_kept node ha⟩))
          fun h => absurd rfl (h.2.2 a m)
      all_goals
        (repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)) <;>
          cases run <;>
          exact .inr (.inr ⟨from_mid.elim (· ▸ ⟨nofun, nofun⟩) (·.1), nofun, nofun⟩)
  unfold RawExpr.uncheck at run
  refine at_fuel (fun a b h => ?_) run
  obtain ⟨mid, hm, h⟩ := bind_ok h
  have fold : mid = a ∨ Plain a ∧ Plain mid := by
    rcases ElabHoist.foldConst_same_or_lit a mid hm with same | lit
    · exact .inl same
    · cases a
      case name | field => cases hm; exact .inl rfl
      all_goals
        exact .inr ⟨⟨nofun, nofun⟩, by constructor <;> intros <;> rintro rfl <;> cases lit⟩
  cases mid <;> simp only [] at h <;> cases h <;>
    first | exact fold | exact .inr ⟨fold.elim (· ▸ ⟨nofun, nofun⟩) (·.1), nofun, nofun⟩

/-- **`DispatchReserve.roots` meets the condition.** -/
theorem roots_rewritten : Rewritten roots := by
  intro s s' h
  unfold Unchecks at h
  rw [uncheckStmts.eq_def] at h
  cases s <;> try cases ‹OFMode›
  case call e as =>
    obtain ⟨_, run, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    cases h
    obtain ⟨e', he, run⟩ := bind_ok run
    obtain ⟨as', ha, run⟩ := bind_ok run
    cases run
    have both : (e :: as).mapM RawExpr.uncheck = .ok (e' :: as') := by
      rw [List.mapM_cons, he]; simp only [ha]; rfl
    rcases callee_kept he with ⟨x, rfl, rfl⟩ | ⟨a, a', m, rfl, rfl, base⟩ | ⟨p, p'⟩
    · intro r hr
      cases List.mem_singleton.mp hr
      exact ⟨x, as, as', .head _, rfl, ha⟩
    · have member {r : RawExpr} (hr : r ∈ [RawExpr.call callValueName (.field a' m :: as')]) :
          ∃ f bs bs', .call f bs ∈ [RawExpr.call callValueName (.field a m :: as)] ∧
            r = .call f bs' ∧ bs.mapM RawExpr.uncheck = .ok bs' :=
        ⟨_, _, _, .head _, List.mem_singleton.mp hr, both⟩
      by_cases named : ∃ n, a = .name n
      · obtain ⟨n, rfl⟩ := named
        cases (base n).mpr rfl
        simp only [roots]
        repeat' split
        · exact fun r hr => ⟨_, as, as', .head _, List.mem_singleton.mp hr, ha⟩
        · exact nofun
        · exact fun r => member
      · have field {b : RawExpr} {bs : List RawExpr} (h : ∀ n, b ≠ .name n) :
            roots (.call (.field b m) bs) = if ["push", "pop", "transfer"].contains m then []
              else [.call callValueName (.field b m :: bs)] := by
          cases b <;> first | exact absurd rfl (h _) | rfl
        rw [field fun n h => named ⟨n, h⟩, field fun n h => named ⟨n, (base n).mp h⟩]
        split
        · exact nofun
        · exact fun r => member
    · have plain {b : RawExpr} {bs : List RawExpr} (h : Plain b) :
          roots (.call b bs) = [.call callValueName (b :: bs)] := by
        cases b <;> first | exact absurd rfl (h.1 _) | exact absurd rfl (h.2 _ _) | rfl
      rw [plain p, plain p']
      exact fun r hr => ⟨_, _, _, .head _, List.mem_singleton.mp hr, both⟩
  all_goals first
    | (cases h; done)
    | (obtain ⟨_, run, h⟩ := bind_ok h
       stages h
       stages run
       exact nofun)
    | (stages h
       exact nofun)

end Uncheck

/-! ## From `unchecked` to a rewritten statement -/

/-- What a scheme charges a statement whose call roots `rs` lists: the largest expression or root,
and the source loops. At `DispatchReserve.roots` this is `DispatchReserve.value`. -/
def charge (rs : RawStmt → List RawExpr) (R : Scheme) (s : RawStmt) : Nat :=
  max (peak (exprPotential R.w) s) (most R.root (s.flatMapDeep rs)) + R.unit * stmtCount s

/-- **What `unchecked` uses of a scheme**: the rewrite raises neither the charge of an expression
nor the largest expression of a list together with its loop units. -/
structure Keeps (R : Scheme) : Prop where
  expr : ∀ a b, a.uncheck = .ok b → exprPotential R.w b ≤ exprPotential R.w a
  exprs : ∀ ss body, uncheckStmts ss = .ok body → ∀ t ∈ body,
    peak (exprPotential R.w) t + R.unit * stmtCount t ≤
      peaks (exprPotential R.w) ss + R.unit * listCount ss

/-- **Both components keep it**, at any charges of calls and heads. -/
theorem scheme_keeps (c h : String → Nat) (p : Part) : Keeps (scheme c h p) := by
  cases p with
  | payment =>
    refine ⟨LoopPaymentCharges.uncheck_cost, fun ss body run t ht => ?_⟩
    have := StatementLexLift.stays_nat_iff.mp
      (LoopPaymentCharges.unchecked_stays (u := c) ss body { funs := [] } run t ht)
    simpa only [scheme, Nat.one_mul] using this
  | leading =>
    have conditions := StatementCodings.count_conditions c
    refine ⟨StatementCodings.uncheck_le conditions, fun ss body run t ht => ?_⟩
    have := peaks_le.mp (StatementCodings.uncheckStmts_peaks conditions ss body run) t ht
    simpa only [scheme, Nat.zero_mul, Nat.add_zero] using this

/-- **A statement in a block is charged no more than the statement**, for any root function. At
`DispatchReserve.roots` this is `DispatchReserve.nested_le`. -/
theorem nested_charge {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) :
    charge rs R t ≤ charge rs R s := by
  have exprs := TryPushCodings.peak_child (g := exprPotential R.w) hb ht
  have roots := (deep_le.mp (Nat.le_refl (most R.root (s.flatMapDeep rs)))).2 b hb t ht
  have count := Nat.mul_le_mul_left R.unit (Nat.le_trans (mem_le ht).1 (block_le hb).1)
  simp only [charge]
  omega

/-- **A successful wrapping rewrite does not raise the charge of a statement**, for any root
function whose largest root it does not raise. -/
theorem unchecked_charge (keeps : Keeps R) (cond : KeepsRoots R.root rs) {ss body : List RawStmt}
    (run : uncheckStmts ss = .ok body) :
    ∀ t ∈ body, charge rs R t ≤ charge rs R (.unchecked ss) := by
  intro t ht
  have exprs := keeps.exprs ss body run t ht
  have roots := uncheck_roots cond run
    ((deep_le.mp (Nat.le_refl (most R.root ((RawStmt.unchecked ss).flatMapDeep rs)))).2 ss
      (.head _)) t ht
  have own : peaks (exprPotential R.w) ss ≤ peak (exprPotential R.w) (.unchecked ss) :=
    (peak_le.mp (Nat.le_refl _)).2 ss (.head _)
  have count : R.unit * stmtCount t ≤ R.unit * listCount ss := Nat.mul_le_mul_left _ <|
    Nat.le_trans (mem_le ht).1 (Nat.le_of_eq (uncheckStmts_loopCount ss body run))
  simp only [charge, show stmtCount (.unchecked ss) = listCount ss from rfl]
  omega

/-! ## The five fields -/

/-- **A relation `P` from each structural child to its statement**, for the children, the readers
and the guards of the fields `block`, `branch`, `body`, `checked` and `unchecked` of
`StmtBoundsV2`. -/
structure Fields (P : RawStmt → ElabScope → RawStmt → ElabScope → Prop) : Prop where
  block : ∀ ss sc, ∀ t ∈ ss, P t {sc with top := false} (.block ss) sc
  branch : ∀ c t e sc, ∀ s, s ∈ t ∨ s ∈ e → P s {sc with top := false} (.ite c t e) sc
  body : ∀ a c ss sc, ∀ t ∈ ss, P t {sc with top := false} (.loop a c ss) sc
  checked : ∀ o ss sc, sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss,
    P t {sc with overflow := some o, top := false} (.checked o ss) sc
  unchecked : ∀ ss body sc, uncheckStmts ss = .ok body → ∀ t ∈ body,
    P t {sc with unchecked := true, top := false} (.unchecked ss) sc

/-- The value of a child is at most that of its parent. -/
abbrev NoRise (q : Call → ElabScope → Nat) (t : RawStmt) (sc' : ElabScope) (s : RawStmt)
    (sc : ElabScope) : Prop := q (.stmt t) sc' ≤ q (.stmt s) sc

/-- The scheme reads the functions of the scope only. -/
def ReadsFuns (S : ElabScope → Scheme) : Prop :=
  ∀ sc sc' : ElabScope, sc'.funs = sc.funs → S sc' = S sc

/-- **The scheme is the same at the readers of the five fields.** -/
theorem ReadsFuns.readers (reads : ReadsFuns S) (sc : ElabScope) :
    S {sc with top := false} = S sc ∧
    (∀ o, S {sc with overflow := some o, top := false} = S sc) ∧
    S {sc with unchecked := true, top := false} = S sc :=
  ⟨reads _ _ rfl, fun _ => reads _ _ rfl, reads _ _ rfl⟩

/-- **The five comparisons at any scheme and root function that meet the premises**, for a `q` that
is `charge rs` at statements. -/
theorem fields (reads : ReadsFuns S) (keeps : ∀ sc, Keeps (S sc)) (cond : Rewritten rs)
    (stmt : ∀ s sc, q (.stmt s) sc = charge rs (S sc) s) : Fields (NoRise q) := by
  have nested {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b)
      {sc sc' : ElabScope} (same : S sc' = S sc) : NoRise q t sc' s sc := by
    simp only [NoRise, stmt, same]
    exact nested_charge hb ht
  exact {
    block := fun ss sc _ ht => nested (s := .block ss) (.head _) ht (reads.readers sc).1
    branch := fun c t e sc _ hs => hs.elim
      (nested (s := .ite c t e) (.head _) · (reads.readers sc).1)
      (nested (s := .ite c t e) (.tail _ (.head _)) · (reads.readers sc).1)
    body := fun a c ss sc _ ht => nested (s := .loop a c ss) (.head _) ht (reads.readers sc).1
    checked := fun o ss sc _ _ ht =>
      nested (s := .checked o ss) (.head _) ht ((reads.readers sc).2.1 o)
    unchecked := fun ss body sc run t ht => by
      simp only [NoRise, stmt, (reads.readers sc).2.2]
      exact unchecked_charge (keeps sc) (cond.keeps (keeps sc).expr) run t ht }

/-- Behind a component that does not rise, one that does not rise makes a pair that does not. -/
theorem Fields.pair {c m : Call → ElabScope → Nat} (first : Fields (NoRise c))
    (second : Fields (NoRise m)) : Fields fun t sc' s sc =>
      Stays (pair c m) (.stmt t) sc' (pair c m (.stmt s) sc) := by
  have both {t sc' s sc} (h : NoRise c t sc' s sc) (h' : NoRise m t sc' s sc) :
      Stays (StatementLexLift.pair c m) (.stmt t) sc' (StatementLexLift.pair c m (.stmt s) sc) :=
    NestedOrdinaryOutside.stays_pair_iff.mpr (.inr ⟨h, h'⟩)
  constructor <;> intros
  · exact both (first.block _ _ _ ‹_›) (second.block _ _ _ ‹_›)
  · exact both (first.branch _ _ _ _ _ ‹_›) (second.branch _ _ _ _ _ ‹_›)
  · exact both (first.body _ _ _ _ _ ‹_›) (second.body _ _ _ _ _ ‹_›)
  · exact both (first.checked _ _ _ ‹_› _ ‹_›) (second.checked _ _ _ ‹_› _ ‹_›)
  · exact both (first.unchecked _ _ _ ‹_› _ ‹_›) (second.unchecked _ _ _ ‹_› _ ‹_›)

/-! ## The raised rank -/

variable (K : String → Prop)

/-- The leading component of the raised rank: a reserve of one over `LeadingCount.lead`. -/
noncomputable abbrev lead : ElabScope → Scheme := raised K 1 LeadingCount.lead .leading
/-- The payment of the raised rank: a reserve of three over `sliced hoistWeights.call`. -/
noncomputable abbrev paid : ElabScope → Scheme :=
  raised K 3 (fun _ => sliced hoistWeights.call) .payment

/-- **Both schemes read the functions of the scope only.** -/
theorem raised_reads : ReadsFuns (lead K) ∧ ReadsFuns (paid K) := by
  refine ⟨fun sc sc' h => ?_, fun _ _ _ => rfl⟩
  have : LeadingCount.lead sc' = LeadingCount.lead sc := by
    have coding : CallCodings.coding sc' = CallCodings.coding sc := by
      funext f; simp only [CallCodings.coding, h]
    funext f; simp only [LeadingCount.lead, LeadingCount.counted, coding]
  simp only [lead, raised, this]

/-- **No structural child has a larger component**, for every `K`. -/
theorem raised_fields :
    Fields (NoRise (value (lead K))) ∧ Fields (NoRise (value (paid K))) :=
  ⟨fields (raised_reads K).1 (fun _ => scheme_keeps ..) roots_rewritten fun _ _ => rfl,
    fields (raised_reads K).2 (fun _ => scheme_keeps ..) roots_rewritten fun _ _ => rfl⟩

/-- **The raised rank does not rise at a structural child.** -/
theorem raised_rank : Fields fun t sc' s sc =>
    Stays (pair (value (lead K)) (value (paid K))) (.stmt t) sc'
      (pair (value (lead K)) (value (paid K)) (.stmt s) sc) :=
  (raised_fields K).1.pair (raised_fields K).2

/-- The working instance contains `#callValue` and no name that the passes write. -/
example : (Callable callValueName ∧ ∀ f, TryPushCodings.Written f → ¬ Callable f) ∧
    Fields fun t sc' s sc => Stays (pair (value (lead Callable)) (value (paid Callable))) (.stmt t)
      sc' (pair (value (lead Callable)) (value (paid Callable)) (.stmt s) sc) :=
  ⟨⟨.inl rfl, callable_written⟩, raised_rank Callable⟩

-- The rewrite succeeds on call statements, three of them in a block.
#guard uncheckStmts [.call (.name "f") [.binop .add (.name "a") (.name "b")],
    .block [.call (.field (.name "x") "g") [.name "a"], .call (.field (.name "x") "push") [],
      .call (.index (.name "h") (.binop .mul (.name "a") (.num 2))) []]] matches
  .ok [.call (.name "f") [.binop .addW (.name "a") (.name "b")],
    .block [.call (.field (.name "x") "g") [.name "a"], .call (.field (.name "x") "push") [],
      .call (.index (.name "h") (.binop .mulW (.name "a") (.num 2))) []]]

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementStructural.uncheck_roots' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms uncheck_roots
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementStructural.roots_rewritten' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms roots_rewritten
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementStructural.fields' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fields
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementStructural.raised_rank' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_rank

end Solidity.ElabKnotLaws.RankClosed.RaisedStatementStructural
