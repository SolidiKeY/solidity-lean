import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementStructuralCharges

/-!
# The structural children of a statement at the raised rank

`Child t sc' s sc` lists the statements that the fields `block`, `branch`, `body`, `checked` and
`unchecked` of `StmtBoundsV2` request, each at the reader and under the guard of its field.
`NoRise q` says that `q` does not rise from a statement to such a child.

* `raised_noRise`: `DispatchReserve.value` at `raised K r u p`, for every `K` and `r` and every `u`
  that reads only the functions of the scope (`FunsOnly`; `lead_funs` for `LeadingCount.lead`).
* `raised_decreases`: the five strict fields, `StatementStructuralCharges.Decreases`, with the
  leading count at reserve 1, the payment at reserve 3 and `potential C` last. An example has
  `K := Callable`.

**The rewrite of `unchecked`.** A successful `uncheckStmts` keeps the head that a call statement
calls (`uncheck_head`), so no head is compared with that of another name: neither `#callValue` in
`K` nor any inequality between a head and a call is a premise. `UncheckedStays` is none either:
`rewrites_scheme` uses `LoopPaymentCharges.unchecked_stays`, which has it for every charge.

**Any list of roots.** `DispatchReserve.roots` is unfolded only in `roots_call` and `keeps_roots`.
`uncheck_deep` and `nested_deep` hold for any list `x` of the calls that a statement makes, the
first where the rewrite of one statement does not raise the charge of its own list (`Keeps`). `Adds
q S x` says that `q` is `value S` with the roots `x` added, and `adds_noRise` is `NoRise` for such
a `q`, given `Keeps`; the list `x` does not read the scope. `keeps_self` is `Keeps` for the list
with the call of a `tryCall` and the `receive` call of a send of all the gas. No component with
that list is defined here.

Loops as sources, the requests of own expressions and the arms of `try` are not treated, and
`Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementCore
open Semantics ElabV2 ElabV3 ElabAgree
open RankPotential (bind_ok)
open ElabLoopMeasure (stmtCount)
open LoopCodings (most peak most_le peaks_le)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open StatementStructuralCharges (Decreases)
open DispatchReserve

variable {R : Scheme} {S : ElabScope → Scheme} {q : Call → ElabScope → Nat}
  {x : RawStmt → List RawExpr} {g : RawExpr → Nat} {n : Nat} {p : Part}

/-! ## The children and their readers -/

/-- **The structural children**: `t` read at `sc'` is requested by `s` at `sc`. -/
inductive Child : RawStmt → ElabScope → RawStmt → ElabScope → Prop
  | block {ss t} (sc) (ht : t ∈ ss) : Child t {sc with top := false} (.block ss) sc
  | branch {c ys ns t} (sc) (ht : t ∈ ys ∨ t ∈ ns) :
    Child t {sc with top := false} (.ite c ys ns) sc
  | body {a c ss t} (sc) (ht : t ∈ ss) : Child t {sc with top := false} (.loop a c ss) sc
  | checked {o ss t} (sc : ElabScope) (mode : sc.overflow = none ∨ sc.overflow = some o)
    (ht : t ∈ ss) : Child t {sc with overflow := some o, top := false} (.checked o ss) sc
  | unchecked {ss body t} (sc) (run : uncheckStmts ss = .ok body) (ht : t ∈ body) :
    Child t {sc with unchecked := true, top := false} (.unchecked ss) sc

/-- `q` does not rise from a statement to a structural child. -/
def NoRise (q : Call → ElabScope → Nat) : Prop :=
  ∀ {t sc' s sc}, Child t sc' s sc → q (.stmt t) sc' ≤ q (.stmt s) sc

/-- What is read of a scope depends only on its functions. -/
def FunsOnly {α : Type} (S : ElabScope → α) : Prop :=
  ∀ sc sc' : ElabScope, sc'.funs = sc.funs → S sc' = S sc

/-- **Every reader of a child keeps such a scheme**: `top := false`, also with the overflow mode or
the `unchecked` flag set. -/
theorem Child.same {t s : RawStmt} {sc' sc : ElabScope} (h : Child t sc' s sc)
    (funs : FunsOnly S) : S sc' = S sc := by
  cases h <;> exact funs _ _ rfl

/-- The leading charge reads only the functions. -/
theorem lead_funs : FunsOnly LeadingCount.lead := fun sc sc' h => by
  have coding : CallCodings.coding sc' = CallCodings.coding sc := by
    funext f; simp only [CallCodings.coding, h]
  funext f; simp only [LeadingCount.lead, LeadingCount.counted, coding]

/-! ## The rewrite of one statement of an `unchecked` block -/

/-- The stages of a successful rewrite; a refused statement has none. -/
local macro "stages " run:ident : tactic => `(tactic| (
  rw [uncheckStmts.eq_def] at $run:ident
  simp only [RawStmt.mapExprsM, bind_assoc, pure_bind] at $run:ident
  first
    | (cases $run:ident; done)
    | (repeat' (obtain ⟨_, _, next⟩ := bind_ok $run
                clear $run; have $run := next; clear next)
       cases $run:ident)))

private theorem uncheck_nil : uncheckStmts [] = .ok [] := by rw [uncheckStmts.eq_def]; rfl

attribute [local irreducible] RawExpr.uncheck in
/-- A successful rewrite of a list rewrites its first statement alone, then the others. -/
private theorem uncheck_cons {s : RawStmt} {ss out : List RawStmt}
    (run : uncheckStmts (s :: ss) = .ok out) :
    ∃ s' ss', out = s' :: ss' ∧ uncheckStmts [s] = .ok [s'] ∧ uncheckStmts ss = .ok ss' := by
  cases s <;> try cases ‹OFMode›
  all_goals
    stages run <;> (
      refine ⟨_, _, rfl, ?_, ‹uncheckStmts ss = _›⟩
      rw [uncheckStmts.eq_def]
      simp only [RawStmt.mapExprsM, pure_bind, uncheck_nil, *]
      rfl)

attribute [local irreducible] RawExpr.uncheck in
/-- **The blocks of a rewritten statement** are blocks of the source, kept or rewritten. -/
private theorem uncheck_blocks {s s' : RawStmt} (run : uncheckStmts [s] = .ok [s']) :
    ∀ b' ∈ s'.blocks, ∃ b ∈ s.blocks, b' = b ∨ uncheckStmts b = .ok b' := by
  cases s <;> try cases ‹OFMode›
  all_goals stages run <;> simp_all [RawStmt.blocks]

/-! ## Any list of roots -/

/-- A maximum over a statement: its own list and its blocks. -/
private theorem deep_le {s : RawStmt} : most g (s.flatMapDeep x) ≤ n ↔
    most g (x s) ≤ n ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, most g (t.flatMapDeep x) ≤ n := by
  rw [RawStmt.flatMapDeep_eq]
  simp only [most_le, List.forall_mem_append, List.mem_flatMap]
  grind

/-- **The largest root does not rise to a statement of a block**, for any list. -/
theorem nested_deep {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) :
    most g (t.flatMapDeep x) ≤ most g (s.flatMapDeep x) :=
  (deep_le.mp (Nat.le_refl _)).2 b hb t ht

/-- **The rewrite of one statement does not raise the charge of its own list** `x`. -/
def Keeps (g : RawExpr → Nat) (x : RawStmt → List RawExpr) : Prop :=
  ∀ s s', uncheckStmts [s] = .ok [s'] → most g (x s') ≤ most g (x s)

/-- **A successful `uncheckStmts` does not raise the largest root at any depth**, for any list
whose own charge the rewrite of one statement keeps. -/
theorem uncheck_deep (keep : Keeps g x) (ss out : List RawStmt) (run : uncheckStmts ss = .ok out)
    (low : ∀ s ∈ ss, most g (s.flatMapDeep x) ≤ n) : ∀ t ∈ out, most g (t.flatMapDeep x) ≤ n := by
  generalize size : CalleeKernel.listWeight ss = k
  induction k using Nat.strongRecOn generalizing ss out with
  | ind k ih =>
    subst size
    cases ss with
    | nil => rw [uncheckStmts.eq_def] at run; cases run; exact low
    | cons s ss =>
      obtain ⟨s', ss', rfl, head, tail⟩ := uncheck_cons run
      obtain ⟨hs, rest⟩ := List.forall_mem_cons.mp low
      obtain ⟨own, blocks⟩ := deep_le.mp hs
      have pos := CalleeKernel.stmtWeight_pos s
      refine List.forall_mem_cons.mpr ⟨deep_le.mpr ⟨Nat.le_trans (keep s s' head) own, ?_⟩,
        ih _ (by simp only [CalleeKernel.listWeight]; omega) ss ss' tail rest rfl⟩
      intro b' hb'
      obtain ⟨b, hb, rfl | run⟩ := uncheck_blocks head b' hb'
      · exact blocks b' hb
      · have := (block_le hb).2.2
        exact ih _ (by simp only [CalleeKernel.listWeight]; omega) b b' run (blocks b hb) rfl

/-! ## The head of a call statement -/

/-- The call that `roots` reads off a callee: its name, and whether the callee is an argument. -/
private def head : RawExpr → Option (String × Bool)
  | .name f => some (f, false)
  | .field (.name b) m =>
    if builtinMember b m then some (b ++ "." ++ m, false)
    else if ["push", "pop", "transfer"].contains m then none else some (callValueName, true)
  | .field _ m =>
    if ["push", "pop", "transfer"].contains m then none else some (callValueName, true)
  | _ => some (callValueName, true)

/-- **`roots` at a call statement**, by the head of its callee. -/
private theorem roots_call (e : RawExpr) (as : List RawExpr) : roots (.call e as) =
    ((head e).map fun (f, own) => RawExpr.call f (if own then e :: as else as)).toList := by
  cases e
  case field b m =>
    cases b <;> simp only [roots, head] <;> repeat' split
    all_goals rfl
  all_goals rfl

section Traversal
variable {F : RawExpr → Except String RawExpr}

/-- A node that is neither a name nor a member. -/
private def Plain (e : RawExpr) : Prop := (∀ f, e ≠ .name f) ∧ ∀ a m, e ≠ .field a m

/-- A traversal that changes only plain nodes, to plain ones, keeps names. -/
private theorem mapMFuel_name (node : ∀ a b, F a = .ok b → b = a ∨ Plain b ∧ Plain a)
    (fuel : Nat) (e out : RawExpr) (run : e.mapMFuel F fuel = .ok out) (f : String) :
    out = .name f ↔ e = .name f := by
  cases fuel with
  | zero => cases run
  | succ fuel =>
    rw [RawExpr.mapMFuel_succ] at run
    obtain ⟨mid, hm, run⟩ := bind_ok run
    have same : mid = .name f ↔ e = .name f := by
      rcases node e mid hm with rfl | ⟨hb, ha⟩
      · rfl
      · exact ⟨fun h => absurd h (hb.1 f), fun h => absurd h (ha.1 f)⟩
    rw [← same]
    clear hm same
    cases mid <;> simp only [] at run <;>
      (repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)) <;>
      cases run <;> simp

private theorem head_plain {e : RawExpr} (h : Plain e) : head e = some (callValueName, true) := by
  cases e <;> first | rfl | exact absurd rfl (h.1 _) | exact absurd rfl (h.2 _ _)

private theorem head_field {a b : RawExpr} (m : String) (h : ∀ f, b = .name f ↔ a = .name f) :
    head (.field b m) = head (.field a m) := by
  by_cases name : ∃ f, a = .name f
  · obtain ⟨f, rfl⟩ := name; rw [(h f).mpr rfl]
  · have other {e : RawExpr} (ne : ∀ f, e ≠ .name f) : head (.field e m) =
        if ["push", "pop", "transfer"].contains m then none else some (callValueName, true) := by
      cases e <;> first | rfl | exact absurd rfl (ne _)
    rw [other fun f eq => name ⟨f, eq⟩, other fun f eq => name ⟨f, (h f).mp eq⟩]

private theorem mapMFuel_head (node : ∀ a b, F a = .ok b → b = a ∨ Plain b ∧ Plain a)
    (fuel : Nat) (e out : RawExpr) (run : e.mapMFuel F fuel = .ok out) : head out = head e := by
  cases fuel with
  | zero => cases run
  | succ fuel =>
    rw [RawExpr.mapMFuel_succ] at run
    obtain ⟨mid, hm, run⟩ := bind_ok run
    have same : head mid = head e := by
      rcases node e mid hm with rfl | ⟨hb, ha⟩
      · rfl
      · rw [head_plain hb, head_plain ha]
    rw [← same]
    clear hm same
    cases mid <;> simp only [] at run
    case field a m =>
      obtain ⟨a', ha, run⟩ := bind_ok run
      cases run
      exact head_field m (mapMFuel_name node fuel a a' ha)
    all_goals
      (repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)) <;>
      cases run <;> rfl

end Traversal

/-- **The wrapping rewrite keeps the head of a call statement**: it changes constants and
operators, never a name or a member. -/
private theorem uncheck_head {e out : RawExpr} (run : e.uncheck = .ok out) :
    head out = head e := by
  refine mapMFuel_head (fun a b hab => ?_) _ e out run
  obtain ⟨mid, hm, hab⟩ := bind_ok hab
  have fold : mid = a ∨ Plain mid ∧ Plain a := by
    rcases ElabHoist.foldConst_same_or_lit a mid hm with same | lit
    · exact .inl same
    · refine Classical.or_iff_not_imp_left.mpr fun ne => ⟨?_, ?_⟩
      · constructor <;> intros <;> rintro rfl <;> cases lit
      · constructor <;> intros <;> rintro rfl <;> cases hm <;> exact ne rfl
  cases mid <;> simp only [] at hab <;> cases hab <;>
    first | exact fold | exact .inr ⟨⟨nofun, nofun⟩, fold.elim (· ▸ ⟨nofun, nofun⟩) (·.2)⟩

/-! ## What the rewrite keeps -/

/-- **What the comparison asks of the weights of a scheme**: the rewrite raises neither the charge
of an expression nor the largest one in a statement, with the loop units. -/
structure Rewrites (R : Scheme) : Prop where
  expr : ∀ a b : RawExpr, a.uncheck = .ok b → exprPotential R.w b ≤ exprPotential R.w a
  exprs : ∀ ss body, uncheckStmts ss = .ok body → ∀ t ∈ body,
    peak (exprPotential R.w) t + R.unit * stmtCount t ≤
      peak (exprPotential R.w) (.unchecked ss) + R.unit * stmtCount (.unchecked ss)

/-- The loop units of a rewritten statement are among those of the block. -/
private theorem uncheck_count {ss body : List RawStmt} (run : uncheckStmts ss = .ok body)
    {t : RawStmt} (ht : t ∈ body) : stmtCount t ≤ stmtCount (.unchecked ss) :=
  Nat.le_trans (mem_le ht).1 (Nat.le_of_eq (uncheckStmts_loopCount ss body run))

/-- **Both components meet it**, at any charges of calls and heads. -/
theorem rewrites_scheme (c k : String → Nat) : Rewrites (scheme c k p) where
  expr a b run := by
    cases p
    · exact LoopPaymentCharges.uncheck_cost a b run
    · exact StatementCodings.uncheck_le (StatementCodings.count_conditions c) a b run
  exprs ss body run t ht := by
    cases p with
    | payment =>
      have := StatementLexLift.stays_nat_iff.mp
        (LoopPaymentCharges.unchecked_stays (u := c) ss body { funs := [] } run t ht)
      simpa only [scheme, Nat.one_mul] using this
    | leading =>
      exact Nat.add_le_add (peaks_le.mp (StatementCodings.uncheckStmts_peaks
        (StatementCodings.count_conditions c) ss body run) t ht)
        (Nat.mul_le_mul_left _ (uncheck_count run ht))

attribute [local irreducible] RawExpr.uncheck in
/-- **The call that a call statement makes costs no more after the rewrite**: the head is the same
and no argument costs more. -/
theorem keeps_roots (low : Rewrites R) : Keeps R.root roots := by
  intro s s' run
  cases s
  case call e as =>
    stages run
    rename_i e' he as' ha _
    have own := low.expr e e' he
    have args := mapM_potentials R.w RawExpr.uncheck low.expr as as' ha
    rw [roots_call, roots_call, uncheck_head he]
    rcases head e with _ | ⟨f, _ | _⟩ <;>
      simp only [Option.map, Option.toList, most, Scheme.root, exprPotentials, if_true,
        Bool.false_eq_true, if_false] <;> omega
  all_goals
    try cases ‹OFMode›
    all_goals stages run <;> exact Nat.zero_le _

attribute [local irreducible] RawExpr.uncheck in
/-- **The same for the self calls**: that of a `tryCall`, and that of `receive` at a send of all
the gas. -/
theorem keeps_self (low : Rewrites R) : Keeps R.root fun
    | .tryCall _ g args .. => [.call g args]
    | .send _ _ _ a true => [.call "receive" [a]]
    | _ => [] := by
  intro s s' run
  cases s
  case tryCall e g as _ _ _ _ _ _ =>
    stages run
    have := mapM_potentials R.w RawExpr.uncheck low.expr as _ ‹as.mapM _ = _›
    simp only [most, Scheme.root]; omega
  case send _ _ _ a all =>
    stages run
    have := low.expr a _ ‹a.uncheck = _›
    cases all <;> simp only [most, Scheme.root, exprPotentials] <;> omega
  all_goals
    try cases ‹OFMode›
    all_goals stages run <;> exact Nat.zero_le _

/-! ## The comparison -/

/-- `q` is `value S` with the roots `x` added to those of a statement. -/
def Adds (q : Call → ElabScope → Nat) (S : ElabScope → Scheme) (x : RawStmt → List RawExpr) :
    Prop := ∀ s sc n, q (.stmt s) sc ≤ n ↔ value S (.stmt s) sc ≤ n ∧
  most (S sc).root (s.flatMapDeep x) + (S sc).unit * stmtCount s ≤ n

/-- `value S` adds no root. -/
theorem adds_none : Adds (value S) S fun _ => [] := fun s sc n => by
  have none : most (S sc).root (s.flatMapDeep fun _ => []) ≤ 0 := by
    generalize size : CalleeKernel.stmtWeight s = k
    induction k using Nat.strongRecOn generalizing s with
    | ind k ih =>
      refine deep_le.mpr ⟨Nat.le_refl _, fun b hb t ht => ih _ ?_ t rfl⟩
      have := (mem_le ht).2.2
      have := (block_le hb).2.2
      omega
  simp only [value]; omega

/-- **From `unchecked { … }` to a rewritten statement**, at one scheme. -/
theorem unchecked_le (low : ∀ sc, Rewrites (S sc)) {ss body : List RawStmt}
    (run : uncheckStmts ss = .ok body) {t : RawStmt} (ht : t ∈ body) {sc sc' : ElabScope}
    (same : S sc' = S sc) : value S (.stmt t) sc' ≤ value S (.stmt (.unchecked ss)) sc := by
  obtain ⟨exprs, root⟩ := statement_le_iff.mp (Nat.le_refl (value S (.stmt (.unchecked ss)) sc))
  refine statement_le_iff.mpr ?_
  rw [same]
  exact ⟨Nat.le_trans ((low sc).exprs ss body run t ht) exprs, Nat.le_trans
    (Nat.add_le_add (uncheck_deep (keeps_roots (low sc)) ss body run
      (fun s hs => nested_deep (s := .unchecked ss) (.head _) hs) t ht)
      (Nat.mul_le_mul_left _ (uncheck_count run ht))) root⟩

/-- **No structural child has a larger value with roots added**, where the scheme reads only the
functions of the scope and the rewrite raises neither its weights nor the added roots. -/
theorem adds_noRise (adds : Adds q S x) (funs : FunsOnly S) (low : ∀ sc, Rewrites (S sc))
    (keep : ∀ sc, Keeps (S sc).root x) : NoRise q := by
  intro t sc' s sc h
  have same := h.same funs
  obtain ⟨base, more⟩ := (adds s sc _).mp (Nat.le_refl _)
  refine (adds t sc' _).mpr ?_
  rw [same]
  have nested {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) :
      value S (.stmt t) sc' ≤ q (.stmt s) sc ∧
        most (S sc).root (t.flatMapDeep x) + (S sc).unit * stmtCount t ≤ q (.stmt s) sc :=
    ⟨Nat.le_trans (nested_le hb ht same) base, Nat.le_trans (Nat.add_le_add (nested_deep hb ht)
      (Nat.mul_le_mul_left _ (Nat.le_trans (mem_le ht).1 (block_le hb).1))) more⟩
  cases h with
  | block _ ht | body _ ht | checked _ _ ht => exact nested (.head _) ht
  | branch _ ht => exact ht.elim (nested (.head _)) (nested (.tail _ (.head _)))
  | @unchecked ss body _ _ run ht =>
    exact ⟨Nat.le_trans (unchecked_le low run ht same) base, Nat.le_trans
      (Nat.add_le_add (uncheck_deep (keep sc) ss body run
        (fun s hs => nested_deep (s := .unchecked ss) (.head _) hs) t ht)
        (Nat.mul_le_mul_left _ (uncheck_count run ht))) more⟩

/-- The same for `value S` itself. -/
theorem value_noRise (funs : FunsOnly S) (low : ∀ sc, Rewrites (S sc)) : NoRise (value S) :=
  adds_noRise adds_none funs low fun _ _ _ _ => Nat.le_refl _

/-! ## At the raised rank -/

/-- **The raised component does not rise at a structural child**, for every `K`, every reserve and
every charge that reads only the functions of the scope. -/
theorem raised_noRise (K : String → Prop) (r : Nat) {u : ElabScope → String → Nat}
    (funs : FunsOnly u) (p : Part) : NoRise (value (raised K r u p)) :=
  value_noRise (fun sc sc' h => by rw [funs sc sc' h])
    fun _ => rewrites_scheme _ _

/-- **Two components that do not rise make the five strict fields** before `potential C`. -/
theorem noRise_decreases {leading payment : Call → ElabScope → Nat} (first : NoRise leading)
    (second : NoRise payment) (C : Contract) : Decreases leading payment C := by
  have stays {t sc' s sc} (h : Child t sc' s sc) : StatementLexLift.Stays
      (StatementLexLift.pair leading payment) (.stmt t) sc'
      (leading (.stmt s) sc, payment (.stmt s) sc) :=
    NestedOrdinaryOutside.stays_pair_iff.mpr (.inr ⟨first h, second h⟩)
  open StatementLexLift.Potential in
  exact ⟨fun ss sc => block C ss sc fun _ ht => stays (.block sc ht),
    fun c t e sc => branch C c t e sc fun _ hs => stays (.branch sc hs),
    fun a c ss sc => body C a c ss sc fun _ ht => stays (.body sc ht),
    fun o ss sc => checked C o ss sc fun mode _ ht => stays (.checked sc mode ht),
    fun ss body sc => unchecked C ss body sc fun run _ ht => stays (.unchecked sc run ht)⟩

/-- **The five structural fields at the raised rank**, for every `K`. -/
theorem raised_decreases (K : String → Prop) (C : Contract) :
    Decreases (value (raised K 1 LeadingCount.lead .leading))
      (value (raised K 3 (fun _ => sliced hoistWeights.call) .payment)) C :=
  noRise_decreases (raised_noRise K 1 lead_funs .leading)
    (raised_noRise K 3 (fun _ _ _ => rfl) .payment) C

/-- The working instance. -/
example (C : Contract) : Decreases (value (raised Callable 1 LeadingCount.lead .leading))
    (value (raised Callable 3 (fun _ => sliced hoistWeights.call) .payment)) C :=
  raised_decreases Callable C

-- The rewrite succeeds on nested call statements: heads stay, operators wrap.
#guard uncheckStmts [.whileLoop {} (.bool true) [.call (.field (.name "x") "g")
    [.binop .add (.name "a") (.name "b")], .call (.name callValueName) [.name "f"]]] matches
  .ok [.whileLoop _ (.bool true) [.call (.field (.name "x") "g")
    [.binop .addW (.name "a") (.name "b")], .call (.name "#callValue") [.name "f"]]]

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCore.adds_noRise' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms adds_noRise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCore.keeps_self' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms keeps_self
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCore.raised_noRise' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_noRise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCore.raised_decreases' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_decreases

end Solidity.ElabKnotLaws.RankClosed.RaisedStatementCore
