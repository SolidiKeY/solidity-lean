import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.AnyHoist

/-! The last component of the common rank at `b.push(…);` and `b.pop(…);`, for the fields `receiverPush`,
`pushValue`, `pushEmpty`, `pushMany` and `pop` of `StatementCasesV2.StatementFamilies`: a parameter `q`,
compared where the two components of `DispatchReserve` tie (`Tied`, `Last`).

`Site` lists the requests, read off `hoistStmtWith`, `elabStmt1With`, `elabCallReceiverWith` and
`elabCallReceiverPushWith`. That a run makes no other is not proved here; the landed entries of
`receiverPush`, `pushValue` and `pushMany` bound their requests. All read the scope of the statement,
after the four passes (`Prepared`). A getter call as receiver gives `late`, `getterArgument` and, where
`Calls` holds, `getter` and `argument`; any other gives `receiver` and `argument` and, where hoisting it
returns a call and `Calls` holds, `hoistedGetter` and `hoistedArgument`.

* **Drops.** `last_of` has `Last` from `sub`, that hoisting returns nothing heavier, `owed`, that a tied
  site costs less than the statement (or as much, with `slack`), and the transfers `carry` and `written`.
  `Kept.low` gives `owed` with no tie, and `Kept.drops` (under `sub`) the drop of `refined C`, where what
  the passes leave is light (`Kept`). `light_kept` has this for a receiver `x` or `f()` in all five
  fields, as at `x.push(y ? 1 : 2);` (`choice_through`).
* **Statements.** No request is a call statement or contains one (`Site.statement`). For
  `q = k * refined C + extra`, `written_iff` is the exact condition at a request that is a statement.
* **No drop.** Each `Stuck` request ties and `refined C` does not drop, so `Last` fails for `refined C`
  and asks `q` to be smaller at the request than at the statement (`Stuck.owes`); under `sub`, `owed`
  fails there. `call_stuck`, at `argument`: `s.push(f());` (`pushValue`), with more arguments
  (`pushMany`), `s.pop(f());` (`pop`), for `f` declared and returning no `bytesN`. `getter_stuck`, at
  `getter`: `f(x[y] == b)` before `.push(0)` (`receiverPush`), `.push()` (`pushEmpty`) and `.pop()`
  (`pop`), at `byteCtx`, for `K` with `f` and no `Written` name: the passes raise `x[y]`. That a run gets
  there is not claimed. The landed `ReceiverPush.getter_fails` has such failures at `potential C`.

`light_kept`, `call_stuck` and `getter_stuck` assume that `C` has no function `m`. `Tied` and `sub` are
hypotheses. No comparison before `q`, no field and no `Solidity.Goals.elabKernelTotal` is proved here. -/
namespace Solidity.ElabKnotLaws.RankClosed.EntryPushLast

open Semantics ElabV2 ElabV3 ElabAgree RankPotential FreshCallValue RefinedPotential
open ElabAgree.StmtDecreases (Prepared)
open ElabAgree.HoistCallTailDecreases (Requests)
open ElabAgree.ReceiverPushDecreases (getterCall)
open RankPotential.ReceiverPush (request_cost callCost_lt_weight callCost_le prepared_weights)
open TryPushCodings (Written)
open DispatchReserve (value raised)
open SlicePayment (sliced)
open LoopPayment (hoistWeights)

/-- `b.m(args);`, for `m` one of `push` and `pop`. -/
abbrev own (m : String) (b : RawExpr) (args : List RawExpr) : RawStmt := .call (.field b m) args

/-- The receiver is no call, so production hoists it whole. -/
abbrev Plain (r : RawExpr) : Prop := ∀ g as, r ≠ .call g as

/-- The argument lists at which the final arm calls a getter; it refuses the others first. -/
def Calls (m : String) (args : List RawExpr) : Prop := args = [] ∨ m = "push" ∧ ∃ a, args = [a]

section Sites
variable [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (Γ : ECtx) (m : String)
  (b : RawExpr) (args : List RawExpr) (sc : ElabScope)

/-- **The request sites of `b.m(args);`**, each with a cost that bounds the request (`Site.le`). The
reader is `sc`, the one of the statement; `Γ` is its typing context; `r` and `args'` are what the pure
passes leave. `R a a'` says that hoisting `a` may return `a'`. -/
inductive Site : Call → Nat → Prop
  /-- The late copy of a storage argument of a getter. -/
  | late {g as args'} (T : RawTy) (y x : String) : Prepared C sc Γ (own m b args) (own m (.call g as) args') →
      Site (.stmt (.declMemory T y (some (.name x)))) 2
  /-- Hoisting an argument of a getter call. -/
  | getterArgument {g as args' e i} : Prepared C sc Γ (own m b args) (own m (.call g as) args') →
      e ∈ as → Requests C R e i → Site i (hoistCost C e)
  /-- Hoisting any other receiver. -/
  | receiver {r args' i} : Prepared C sc Γ (own m b args) (own m r args') → Plain r →
      Requests C R r i → Site i (weight C r - 1)
  /-- Hoisting an argument: after another receiver, or the pushed one after a getter call. -/
  | argument {r args' e i} : Prepared C sc Γ (own m b args) (own m r args') →
      (Plain r ∨ Calls m args) → e ∈ args' → Requests C R e i → Site i (hoistCost C e)
  /-- The getter call, at its hoisted arguments. -/
  | getter {g as as' args'} : Prepared C sc Γ (own m b args) (own m (.call g as) args') →
      Calls m args → as'.length = as.length → HoistCallTailDecreases.Prepared R as as' →
      Site (getterCall g as') (callCost C sc g as)
  /-- The getter call that hoisting another receiver returned. -/
  | hoistedGetter {r args' g as} : Prepared C sc Γ (own m b args) (own m r args') →
      Calls m args → Plain r → R r (.call g as) → Site (getterCall g as) (weight C r - 1)
  /-- The pushed argument after that call: hoisted already, and hoisted again. -/
  | hoistedArgument {r a a' g as i} : Prepared C sc Γ (own m b args) (own m r [a]) →
      Calls m args → Plain r → R r (.call g as) → R a a' → Requests C R a' i → Site i (weight C a)
end Sites

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {Γ : ECtx} {m : String} {b : RawExpr}
  {args : List RawExpr} {sc : ElabScope} {i : Call} {c : Nat}

/-- What the statement costs in `potential C`. -/
theorem own_cost : stmtCost C sc (own m b args) =
    1 + max (1 + weight C b) (charges C sc true args) := congrArg (1 + ·) (Nat.max_zero _)

section Drops
variable [FreshNames]
/-- **What suffices of the passes** at `Γ`: the prepared receiver weighs no more than the one written,
and a prepared argument less than the statement costs. -/
structure Kept (C : Contract) (Γ : ECtx) (m : String) (b : RawExpr) (args : List RawExpr)
    (sc : ElabScope) : Prop where
  receiver : ∀ r args', Prepared C sc Γ (own m b args) (own m r args') → weight C r ≤ weight C b
  argument : ∀ r args', Prepared C sc Γ (own m b args) (own m r args') → ∀ a ∈ args',
    weight C a < stmtCost C sc (own m b args)

theorem Kept.low (k : Kept C Γ m b args sc) (s : Site C R Γ m b args sc i c) :
    c < stmtCost C sc (own m b args) := by
  have room : weight C b + 2 ≤ stmtCost C sc (own m b args) := by rw [own_cost]; omega
  have := weight_pos (C := C) b
  cases s with
  | late => omega
  | @getterArgument g as _ e _ prep he _ =>
    have := k.receiver _ _ prep; have := hoistCost_le (C := C) e
    have := weight_le_weights (C := C) he; rw [call_weight] at *; omega
  | receiver prep | hoistedGetter prep => have := k.receiver _ _ prep; omega
  | argument prep _ he _ => exact Nat.lt_of_le_of_lt (hoistCost_le _) (k.argument _ _ prep _ he)
  | @getter g as _ _ prep =>
    have := k.receiver _ _ prep; have := callCost_lt_weight (C := C) (sc := sc) g as; omega
  | hoistedArgument prep => exact k.argument _ _ prep _ List.mem_cons_self

variable (sub : ∀ e e', R e e' → Within C e e')
include sub

/-- **The cost of a site bounds its request**, where hoisting returns nothing heavier. -/
theorem Site.le (s : Site C R Γ m b args sc i c) : potential C i sc ≤ c := by
  have cost {e i} (q : Requests C R e i) := request_cost (sc := sc) (TailLexLift.requests_mono sub q)
  cases s with
  | late => exact Nat.le_refl 2
  | getterArgument _ _ q | argument _ _ _ q => exact (cost q).1
  | receiver _ plain q =>
    exact Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le ((cost q).2 plain) (hoistCost_le _))
  | getter _ _ same out =>
    exact callCost_le same (prepared_weights (TailLexLift.prepared_mono sub out))
  | hoistedGetter _ _ _ to =>
    exact Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (callCost_lt_weight _ _) (sub _ _ to))
  | hoistedArgument _ _ _ _ to q =>
    exact Nat.le_trans (cost q).1 (Nat.le_trans (hoistCost_le _) (sub _ _ to))

/-- **The drop at one site**: its cost is below that of the statement, or equal to it at a request
with `slack`. -/
theorem Site.drops (s : Site C R Γ m b args sc i c)
    (low : c < stmtCost C sc (own m b args) + slack i sc) :
    refined C i sc < refined C (.stmt (own m b args)) sc :=
  (stmt_iff rfl).mpr (Nat.lt_of_le_of_lt (s.le sub) low)

/-- **`refined C` drops at every site of a statement that the passes keep light**, without a tie. -/
theorem Kept.drops (k : Kept C Γ m b args sc) (s : Site C R Γ m b args sc i c) :
    refined C i sc < refined C (.stmt (own m b args)) sc :=
  s.drops sub (Nat.lt_of_lt_of_le (k.low s) (Nat.le_add_right _ _))
end Drops

/-- A statement itself, where it is a call statement. -/
def callOf : RawStmt → List RawStmt | .call f as => [.call f as] | _ => []

/-- **No request of a hoist is a call statement**, or has one nested in it. -/
theorem written_calls {e : RawExpr} {t : RawStmt} (q : Requests C R e (.stmt t)) :
    t.flatMapDeep callOf = [] := by
  generalize same : Call.stmt t = i at q
  induction q with
  | call | named => cases same
  | operand _ _ ih => exact ih same
  | generated g =>
    cases same
    cases g with
    | power _ _ _ _ _ hs | shortCircuit _ _ _ hs | ternary _ _ _ hs =>
      simp only [HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;>
        simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, callOf]
    | assign | opAssign => simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, callOf]

/-- **No request of `b.m(args);` is a call statement**, or has one nested in it. -/
theorem Site.statement [FreshNames] {t : RawStmt} (s : Site C R Γ m b args sc (.stmt t) c) :
    t.flatMapDeep callOf = [] := by
  cases s with
  | late => simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, callOf]
  | getterArgument _ _ q | receiver _ _ q | argument _ _ _ q | hoistedArgument _ _ _ _ _ q =>
    exact written_calls q

/-- Neither component of `DispatchReserve` tells the request from the statement. -/
def Tied (K : String → Prop) (i : Call) (s : RawStmt) (sc : ElabScope) : Prop :=
  value (raised K 1 LeadingCount.lead .leading) i sc =
      value (raised K 1 LeadingCount.lead .leading) (.stmt s) sc ∧
    value (raised K 3 (fun _ => sliced hoistWeights.call) .payment) i sc =
      value (raised K 3 (fun _ => sliced hoistWeights.call) .payment) (.stmt s) sc

/-- What the last component `q` owes `b.m(args);`: a drop at every tied request. -/
def Last [FreshNames] (K : String → Prop) (C : Contract) (R : RawExpr → RawExpr → Prop) (Γ : ECtx)
    (m : String) (b : RawExpr) (args : List RawExpr) (sc : ElabScope) (q : Call → ElabScope → Nat) :
    Prop :=
  ∀ i c, Site C R Γ m b args sc i c → Tied K i (own m b args) sc →
    q i sc < q (.stmt (own m b args)) sc

variable {K : String → Prop} {q : Call → ElabScope → Nat}

/-- **The drops of `q`**, from those of `refined C`. `owed` compares costs at the tied sites, `carry` is
the transfer of a drop at a request that is no statement, and `written` that at a statement. -/
theorem last_of [FreshNames] (sub : ∀ e e', R e e' → Within C e e')
    (owed : ∀ i c, Site C R Γ m b args sc i c → Tied K i (own m b args) sc →
      c < stmtCost C sc (own m b args) + slack i sc)
    (carry : ∀ i c, Site C R Γ m b args sc i c → (∀ t, i ≠ .stmt t) → refined C i sc < refined C (.stmt (own m b args)) sc →
      q i sc < q (.stmt (own m b args)) sc)
    (written : ∀ t c, Site C R Γ m b args sc (.stmt t) c → t.flatMapDeep callOf = [] →
      refined C (.stmt t) sc < refined C (.stmt (own m b args)) sc →
      q (.stmt t) sc < q (.stmt (own m b args)) sc) : Last K C R Γ m b args sc q := by
  intro i c s tie
  have drop := s.drops sub (owed i c s tie)
  by_cases h : ∃ t, i = .stmt t
  · obtain ⟨t, rfl⟩ := h; exact written t c s s.statement drop
  · exact carry i c s (fun t same => h ⟨t, same⟩) drop

/-- **`written` for `q = k * refined C + extra`**: `extra` may rise by less than `k` times the drop. -/
theorem written_iff {k : Nat} {extra : Call → ElabScope → Nat} {t s : RawStmt}
    (drop : refined C (.stmt t) sc < refined C (.stmt s) sc) :
    k * refined C (.stmt t) sc + extra (.stmt t) sc < k * refined C (.stmt s) sc + extra (.stmt s) sc ↔
      extra (.stmt t) sc < k * (refined C (.stmt s) sc - refined C (.stmt t) sc) + extra (.stmt s) sc := by
  have := Nat.mul_le_mul_left k (Nat.le_of_lt drop)
  rw [Nat.mul_sub]; omega

private theorem fueled {F : RawExpr → Except String RawExpr} {e : RawExpr} {o : Except String RawExpr}
    (h : ∀ q, RawExpr.mapMFuel F (q + 6) e = o) : e.mapM F = o := by
  unfold RawExpr.mapM
  rw [← Nat.sub_add_cancel (n := RawExpr.mapMSlack + e.fuel) (m := 6)
    (by unfold RawExpr.mapMSlack; omega)]
  exact h _

/-- Ordering named arguments keeps the calls of `f` below, whether `f` is declared or not. -/
private theorem call_order {l : List RawExpr} (m : String) (h : l = [] ∨ l = [byteTest (.name "y")]) :
    (RawExpr.call "f" l).orderNamed sc.funs = pure (.call "f" l) ∧
      (RawExpr.field (.call "f" l) m).orderNamed sc.funs = pure (.field (.call "f" l) m) := by
  have call {F : RawExpr → Except String RawExpr} (q) (hF : F (.call "f" l) = pure (.call "f" l))
      (hl : l.mapM (RawExpr.mapMFuel F (q + 4)) = pure l) :
      RawExpr.mapMFuel F (q + 5) (.call "f" l) = pure (.call "f" l) := by
    rw [RawExpr.mapMFuel_succ, hF, pure_bind]; simp only [hl, pure_bind]
  constructor <;> refine fueled fun q => ?_
  · exact call (q + 1) (by dsimp only; split <;> rfl) (by rcases h with rfl | rfl <;> rfl)
  · exact Eq.trans (congrArg (· >>= fun e => pure (RawExpr.field e m))
      (call q (by dsimp only; split <;> rfl) (by rcases h with rfl | rfl <;> rfl))) rfl

private theorem mapM_same {F : RawExpr → Except String RawExpr} {e e' : RawExpr} (h : F e = pure e') :
    ∀ n, (List.replicate n e).mapM F = pure (List.replicate n e')
  | 0 => rfl
  | n + 1 => by simp only [List.replicate_succ, List.mapM_cons, h, mapM_same h n, pure_bind]

private theorem tied_of (out : ∀ f, Written f → ¬ K f)
    (h : ∀ r u p, (raised K r u p sc).w.call "uint8" = 0 →
      (raised K r u p sc).w.call bytesIndexName = 0 →
      value (raised K r u p) i sc = value (raised K r u p) (.stmt (own m b args)) sc) :
    Tied K i (own m b args) sc := by
  have zero {g r u p} (hg : g ∈ TryPushCodings.fixedNames) (h : u sc g = 0) :
      (raised K r u p sc).w.call g = 0 := by
    simp only [raised, DispatchReserve.scheme_call, DispatchReserve.charge, if_neg (out _ (.fixed hg)), h]
  exact ⟨h _ _ _ (zero (by decide) (LeadingCount.lead_other (by decide)))
      (zero (by decide) (LeadingCount.lead_other (by decide))),
    h _ _ _ (zero (by decide) (by decide)) (zero (by decide) (by decide))⟩

/-- The value of `b.m(args);` where the statement makes no call of its own. -/
private theorem own_value {S : ElabScope → DispatchReserve.Scheme}
    (none : DispatchReserve.roots (own m b args) = []) : value S (.stmt (own m b args)) sc =
      LoopCodings.most (exprPotential (S sc).w) (.field b m :: args) := by
  show max _ (LoopCodings.most _ (RawStmt.flatMapDeep _ _)) + _ * 0 = _
  rw [RawStmt.flatMapDeep_eq, none]
  simp [RawStmt.blocks, LoopCodings.most, LoopCodings.peak, RawStmt.exprs]

private theorem most_same {g : RawExpr → Nat} (e : RawExpr) :
    ∀ n, LoopCodings.most g (List.replicate (n + 1) e) = g e
  | 0 => Nat.max_zero _
  | n + 1 => by rw [List.replicate_succ, LoopCodings.most, most_same e n, Nat.max_self]

private theorem own_low (e : RawExpr) (n : Nat) : stmtCost C sc (own m b (List.replicate n e)) ≤
    1 + max (1 + weight C b) (charge C sc true e) := by
  have : charges C sc true (List.replicate n e) ≤ charge C sc true e :=
    charges_le.mpr fun a ha => by rw [List.eq_of_mem_replicate ha]; exact Nat.le_refl _
  rw [own_cost]; omega

private theorem raised_cost : weight C (byteAt (.name "y")) = 7 * unit C + 1 := by
  show unit C * 1 + 0 + (unit C * 6 + 0 + 1) = _; omega

section Passes
variable [FreshNames]

/-- The passes at one operand, from `e` to `e'`, where a push converts nothing. -/
structure Through (C : Contract) (sc : ElabScope) (Γ : ECtx) (e e' : RawExpr) : Prop where
  order : e.orderNamed sc.funs = pure e
  fn : fnPure C Γ e = pure e
  bytes : ∃ d, bytesPure C Γ e = pure d ∧ narrowPure C sc.unchecked Γ d = pure e'
  word : bytesOf? C Γ e = none
  text : e.bytesLit? = none

private theorem Through.keep {e e' w : RawExpr} (h : Through C sc Γ e e') (n) :
    toBytesAt? C Γ n e w = pure w := by cases n <;> simp [toBytesAt?, toBytesAt, h.word, h.text]

/-- **The passes at `b.m(e, …, e);`**, where `C` has no function `m`, from what they do to the
operands. The receiver may be any that ordering named arguments keeps under the member. -/
theorem own_prepared {b' d e e' : RawExpr} (hm : m = "push" ∨ m = "pop") (free : lookupBy m C.funs = none)
    (order : (RawExpr.field b m).orderNamed sc.funs = pure (.field b m)) (fn : fnPure C Γ b = pure b)
    (bytes : bytesPure C Γ b = pure d) (narrow : narrowPure C sc.unchecked Γ d = pure b')
    (pass : Through C sc Γ e e') (n : Nat) :
    Prepared C sc Γ (own m b (List.replicate n e)) (own m b' (List.replicate n e')) := by
  obtain ⟨w, hw, hn⟩ := pass.bytes
  have ext : extMember? C Γ (.field b m) = none := by simp [extMember?, free]
  have callee : fnPure C Γ (.field b m) = pure (.field b m) := by
    rw [fnPure_field, if_neg (by rcases hm with rfl | rfl <;> decide)]
    simp only [extMember?_match_eq, ext, fn]; rfl
  refine ⟨own m b (List.replicate n e), own m b (List.replicate n e), own m d (List.replicate n w),
    ?_, ?_, ?_, ?_⟩
  · simp only [RawStmt.mapExprsM, order, mapM_same pass.order, pure_bind]; rfl
  · simp only [RawStmt.mapExprsM, callee, mapM_same pass.fn, pure_bind]; rfl
  · have all : (own m b (List.replicate n e)).mapExprsM (bytesPure C Γ) =
        pure (own m d (List.replicate n w)) := by
      simp only [RawStmt.mapExprsM, bytesPure_field C Γ b m (by rcases hm with rfl | rfl <;> decide), bytes, mapM_same hw, pure_bind]
    rw [bytesStmt, all, pure_bind]
    rcases hm with rfl | rfl <;> match n with
    | 0 | n + 2 => rfl
    | 1 =>
      first
        | rfl
        | (show (do pure (RawStmt.call (.field d "push") [← toBytesAt? C Γ _ e w])) = _
           rw [pass.keep]; rfl)
  · simp only [RawStmt.mapExprsM, narrowPure_field, narrow, mapM_same hn, pure_bind]; rfl

/-- **The proved class**: the passes return `b.m(args);` as it was, and the statement is charged each
argument in full. It leaves out an argument that is a call of a declared function, of `address` or of
byte literals (`call_stuck`). -/
theorem Kept.of_unchanged (same : Prepared C sc Γ (own m b args) (own m b args))
    (full : ∀ a ∈ args, charge C sc true a = weight C a) : Kept C Γ m b args sc := by
  have only {r args'} (h : Prepared C sc Γ (own m b args) (own m r args')) : r = b ∧ args' = args := by
    cases StmtDecreases.prepared_unique h same; exact ⟨rfl, rfl⟩
  refine ⟨fun r args' h => by rw [(only h).1]; exact Nat.le_refl _, fun r args' h a ha => ?_⟩
  rw [(only h).2] at ha
  have := charge_le_charges (C := C) (sc := sc) (d := true) ha; have := full a ha
  rw [own_cost]; omega

private theorem atom_through (Γ : ECtx) (n : Nat) : Through C sc Γ (.num n) (.num n) :=
  ⟨fueled fun _ => rfl, (fnPure_other C Γ).1 n,
    ⟨_, (bytesPure_other C Γ).1 n, (narrowPure_other C _ Γ).1 n⟩, rfl, rfl⟩

/-- The passes at `f()` and `f(e)`, whatever `C` declares as `f`. -/
private theorem call_passes {e e' : RawExpr} (pass : Through C sc Γ e e') {n : Nat} (small : n ≤ 1) :
    fnPure C Γ (.call "f" (List.replicate n e)) = pure (.call "f" (List.replicate n e)) ∧
      ∃ d, bytesPure C Γ (.call "f" (List.replicate n e)) = pure d ∧
        narrowPure C sc.unchecked Γ d = pure (.call "f" (List.replicate n e')) := by
  obtain ⟨w, hw, hn⟩ := pass.bytes
  constructor
  · match n with
    | 0 => exact fnPure_call_nil C Γ "f"
    | 1 =>
      show fnPure C Γ (.call "f" [e]) = _
      rw [fnPure_call_cons C Γ _ _ _ (by decide) (by
        simp [show encodeBuiltin "f" = false from by decide]) (by decide), pass.fn]; rfl
  · refine ⟨.call "f" (List.replicate n w), ?_, by rw [narrowPure_call, mapM_same hn]; rfl⟩
    rw [bytesPure_call C Γ _ _ (by decide)]
    have none : bytesTy? "f" = none := if_neg (by
      rw [HoistConditional.prefix_first_ne_export _ _ (by decide) (by decide)]; decide)
    have ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ : "f".startsWith "#bytesPrefix" = false ∧
      ("f" == "string.concat") = false ∧ ("f" == "bytes.concat") = false ∧ ("f" == "erc7201") = false ∧
      dynBytesTy "f" = false ∧ encodeBuiltin "f" = false := by decide
    simp only [h₁, h₂, h₃, h₄, h₅, h₆, none, mapM_same hw, Bool.false_and, Bool.false_eq_true, if_false,
      pure_bind]
    cases lookupBy "f" C.funs with
    | none => rfl
    | some d =>
      dsimp only
      split
      · rfl
      · rename_i same
        match n, d.params, same with
        | 0, [], _ => rfl
        | 1, [p], _ => simp [pass.keep]
        | 0, _ :: _, same | 1, [], same | 1, _ :: _ :: _, same => simp at same

/-- **The class at a receiver `x` or `f()`**, and any number of arguments `e` that the passes keep and
that the statement is charged in full. -/
theorem light_kept (hm : m = "push" ∨ m = "pop") (free : lookupBy m C.funs = none)
    (hb : (∃ x, b = .name x) ∨ b = .call "f" []) {e : RawExpr} (pass : Through C sc Γ e e)
    (full : charge C sc true e = weight C e) (n : Nat) : Kept C Γ m b (List.replicate n e) sc := by
  refine .of_unchanged ?_ fun a ha => by rw [List.eq_of_mem_replicate ha]; exact full
  rcases hb with ⟨x, rfl⟩ | rfl
  · exact own_prepared hm free (fueled fun _ => rfl) ((fnPure_other C Γ).2.1 x)
      ((bytesPure_other C Γ).2.1 x) ((narrowPure_other C _ Γ).2.1 x) pass n
  · have ⟨fn, _, bytes, narrow⟩ := call_passes pass (Nat.zero_le 1)
    exact own_prepared hm free (call_order m (.inl rfl)).2 fn bytes narrow pass n

/-- The argument `y ? 1 : 2` is one; hoisting it requests the statements of a conditional. -/
theorem choice_through (Γ : ECtx) : Through C sc Γ (.ternary (.name "y") (.num 1) (.num 2))
    (.ternary (.name "y") (.num 1) (.num 2)) where
  order := fueled fun _ => rfl
  fn := by simp only [fnPure_ternary, fnPure_other, pure_bind]
  bytes := ⟨_, by simp only [bytesPure_ternary, bytesPure_other, pure_bind]; rfl,
    by simp only [narrowPure_ternary, narrowPure_other, pure_bind]⟩
  word := by simp [bytesOf?_ternary, bytesOf?_other, joinBytes]
  text := rfl

/-- **A tied request that `refined C` does not lower**: there the last component needs another reason. -/
structure Stuck (K : String → Prop) (C : Contract) (R : RawExpr → RawExpr → Prop) (Γ : ECtx)
    (m : String) (b : RawExpr) (args : List RawExpr) (sc : ElabScope) (i : Call) : Prop where
  site : ∃ c, Site C R Γ m b args sc i c
  tied : Tied K i (own m b args) sc
  high : refined C (.stmt (own m b args)) sc ≤ refined C i sc

/-- **The inequality that the last component must meet there**, so `refined C` alone is none. -/
theorem Stuck.owes (h : Stuck K C R Γ m b args sc i) :
    (Last K C R Γ m b args sc q → q i sc < q (.stmt (own m b args)) sc) ∧
      ¬ Last K C R Γ m b args sc (refined C) :=
  have ⟨_, s⟩ := h.site
  ⟨fun last => last _ _ s h.tied, fun last => Nat.not_lt.mpr h.high (last _ _ s h.tied)⟩

/-- `x[y] == b` after the passes at `byteCtx`, where `x` is a `bytes32` and `b` a `bytes1`. -/
abbrev raisedTest : RawExpr := .binop .eqB (byteAt (.name "y")) (.name "b")

private theorem test_through : Through C sc byteCtx (byteTest (.name "y")) raisedTest where
  order := rfl
  fn := by simp only [byteTest, fnPure_binop, fnPure_index, (fnPure_other C byteCtx).2.1, pure_bind]
  bytes := by
    have ⟨x, b⟩ : bytesOf? C byteCtx (.name "x") = some 32 ∧ bytesOf? C byteCtx (.name "b") = some 1 := by
      constructor <;> (rw [bytesOf?_name]; simp [localBytes?, byteCtx, lookupBy, LocalTy.shape])
    refine ⟨raisedTest, ?_, ?_⟩
    · have one : bytesPure C byteCtx (.index (.name "x") (.name "y")) = pure (byteAt (.name "y")) := by
        rw [bytesPure_index]
        simp only [(bytesPure_other C byteCtx).2.1, x, RawExpr.hasIncDec, RawExpr.any, pure_bind]; rfl
      simp only [byteTest, bytesPure_binop, one, (bytesPure_other C byteCtx).2.1, bytesOf?_index, x, b,
        joinBytes, toBytesAt?, toBytesAt, pure_bind]; rfl
    · simp only [raisedTest, byteAt, narrowPure_call, narrowPure_binop, narrowWrapNode_eqB,
        List.mapM_cons, List.mapM_nil, (narrowPure_other C sc.unchecked byteCtx).1,
        (narrowPure_other C sc.unchecked byteCtx).2.1, pure_bind]
  word := rfl
  text := rfl

/-- **`s.push(f());`**, with one argument or more, and `s.pop(f());`, for a declared `f`: the passes
change nothing, but the whole call is hoisted and the statement is charged its arguments (`argument`). -/
theorem call_stuck (hm : m = "push" ∨ m = "pop") (free : lookupBy m C.funs = none)
    (declared : sc.funs.any (·.1 == "f") = true) (word : bytesOf? C Γ (.call "f" []) = none) (n : Nat) :
    Stuck K C R Γ m (.name "s") (List.replicate (n + 1) (.call "f" [])) sc (.hoist (.call "f" [])) where
  site := by
    have ⟨fn, bytes⟩ := call_passes (sc := sc) (atom_through (C := C) Γ 0) (Nat.zero_le 1)
    exact ⟨_, .argument (own_prepared hm free (fueled fun _ => rfl) ((fnPure_other C _).2.1 _)
      ((bytesPure_other C _).2.1 _) ((narrowPure_other C _ _).2.1 _)
      ⟨(call_order m (.inl rfl)).1, fn, bytes, word, rfl⟩ (n + 1))
      (.inl nofun) (List.mem_replicate.mpr ⟨by omega, rfl⟩) (.call _ _)⟩
  tied := by
    constructor <;> rw [own_value (by rcases hm with rfl | rfl <;> rfl), LoopCodings.most, most_same] <;>
      exact (Nat.zero_max _).symm
  high := by
    have := sixteen_le_unit (C := C)
    have low := own_low (C := C) (sc := sc) (m := m) (b := .name "s") (.call "f" []) (n + 1)
    have : weight C (.name "s") = 1 := rfl; have : charge C sc true (.call "f" []) = 2 := by
      unfold RankPotential.charge root
      exact (if_neg (by decide)).trans ((if_pos rfl).trans (if_pos (.inr declared)))
    have : hoistCost C (.call "f" []) = unit C * 1 + 0 + 0 := by
      unfold hoistCost
      exact (if_neg (by simp [RawExpr.bytesLit?, bytesLitName])).trans (call_weight _ _)
    refine Nat.not_lt.mp (mt (stmt_iff rfl).mp ?_)
    simp only [potential, slack, show "f" ≠ callValueName from by decide, false_and, if_false] at *
    omega

/-- **`f(x[y] == b).push();`, `f(x[y] == b).push(0);` and `f(x[y] == b).pop();`**, for `f` in `K`: the
getter call at its prepared argument costs more than the statement (`getter`). -/
theorem getter_stuck (hm : m = "push" ∨ m = "pop") (free : lookupBy m C.funs = none)
    (out : ∀ f, Written f → ¬ K f) (mem : K "f") {n : Nat} (calls : Calls m (List.replicate n (.num 0))) :
    Stuck K C R byteCtx m (.call "f" [byteTest (.name "y")]) (List.replicate n (.num 0)) sc
      (getterCall "f" [raisedTest]) where
  site := by
    have ⟨fn, _, bytes, narrow⟩ := call_passes (test_through (C := C) (sc := sc)) (Nat.le_refl 1)
    exact ⟨_, .getter (own_prepared hm free (call_order m (.inr rfl)).2 fn bytes narrow
      (atom_through byteCtx 0) n) calls rfl fun _ h => .inl h⟩
  tied := tied_of out fun r u p h₁ h₂ => by
    have ⟨a, b, c⟩ : (raised K r u p sc).w.atom = 0 ∧ (raised K r u p sc).w.unary = 0 ∧
        (raised K r u p sc).w.binary .eqB = 0 := by cases p <;> exact ⟨rfl, rfl, rfl⟩
    have zero : LoopCodings.most (exprPotential (raised K r u p sc).w) (List.replicate n (.num 0)) = 0 :=
      Nat.le_zero.mp (LoopCodings.most_le.mpr fun _ ha => by
        rw [List.eq_of_mem_replicate ha]; exact Nat.le_of_eq a)
    rw [own_value (by rcases hm with rfl | rfl <;> rfl), LoopCodings.most, zero]
    simp only [value, byteAt, byteTest, exprPotential, exprPotentials, a, b, c, h₁, h₂, Nat.max_self,
      Nat.zero_add, Nat.add_zero, Nat.max_zero]
    simp only [raised, DispatchReserve.scheme_call, DispatchReserve.charge, if_pos mem]
  high := by
    have := sixteen_le_unit (C := C)
    have low := own_low (C := C) (sc := sc) (m := m) (b := .call "f" [byteTest (.name "y")]) (.num 0) n
    have : weight C (.call "f" [byteTest (.name "y")]) = unit C * 1 + 0 + (4 + max (1 + 1) 1) := rfl
    have : charge C sc true (.num 0) = 1 := rfl; have := raised_cost (C := C)
    have : weights C [raisedTest] = 4 + max (weight C (byteAt (.name "y"))) 1 := rfl
    have : 1 + weights C [raisedTest] ≤ callCost C sc "f" [raisedTest] := by
      have := unit_le_reserve (C := C) "f" [raisedTest].length
      unfold callCost; rw [call_weight]; split <;> omega
    refine Nat.not_lt.mp (mt (stmt_iff rfl).mp ?_)
    simp only [potential, slack] at *; omega
end Passes
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPushLast.last_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms last_of
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPushLast.written_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms written_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPushLast.light_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms light_kept
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPushLast.choice_through' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms choice_through
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPushLast.Stuck.owes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Stuck.owes
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPushLast.call_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms call_stuck
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPushLast.getter_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms getter_stuck
end Solidity.ElabKnotLaws.RankClosed.EntryPushLast
