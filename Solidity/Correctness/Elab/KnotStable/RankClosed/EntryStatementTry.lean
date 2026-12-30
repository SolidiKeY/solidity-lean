import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputRelation
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementEffects
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential

/-!
# `try`/`catch` at the final common rank

The rank is `rank C A B`: a leading and a payment component, then `tried C`; each may read the scope.
`paid_tryCall` proves the field `tryCall` of `StatementCasesV2.StatementFamilies`, per statement, at the
charges `leadV2` with reserve 1 and `sliced hoistWeights.call` with reserve 3, for the components `paid`;
`final_tryCall` proves it for every `A` and `B` with `Follows` and `SelfPaid`; both ask two conditions of `K`.

* `request_le`: no earlier component rises. `SelfPaid` asks a statement to pay `due`, the head of `g` where
  the scope declares `g` and `try this.g(…)` can enter it; `paid` is `value` raised to that.
* `last_lt`: `tried C` drops at every request. It is `refined C`, which can fail to drop where both
  earlier components are `value` and tie (`refined_fails`), plus the largest `room` of a `try` in the
  statement. A drop of `refined C` carries over if that addition does not rise (`carries`).
* `arity_kept`: the passes after `orderNamed` return no call of `#callValue` with more arguments; `room`
  reads the operands ordered by the functions in scope. `narrowPure_keep` follows `PassPaymentCharges`.

Limits: `tried C` rises at a step of another arm (`external_rises`), where an earlier component has to drop.
It is not shown that the other arms decrease at this rank, among them `unchecked` blocks and loops around a
`try`, selector chains and steps to a scope with other functions, which can change `room`. `refined_fails`
refutes a comparison over `TryRequest`; that a run of production makes the request is not proved.
`Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementTry
open Semantics ElabV2 ElabV3 ElabAgree StatementLexLift LoopPreparationPeak
open RankPotential hiding roots charge
open ElabAgree.HoistCallTailDecreases (Requests)
open ElabAgree.StmtDecreases (Prepared)
open ElabAgree.TryDecreases (SimpleRaw DecodeCheck TryBoundsV2 tryCallV2)
open ElabNarrowBounds (obs_pure obs_any)
open FreshCallValue (refined)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open TryPushCodings (Written)
open TryPushPaymentCharges (TryRequest)
open DispatchReserve (Scheme Part scheme value roots charge)
open RaisedStatementEffects (Reads Meets SelfPaid Plain)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc sc' : ElabScope} {i : Call}
  {S : ElabScope → Scheme} {n : Nat} {e : RawExpr} {g : String} {args : List RawExpr}
  {rets : List (RawTy × String)} {ok err : List RawStmt} {code : Option String}
  {pnc other : List RawStmt}

/-- The statement at hand. -/
local notation "tryStmt" => RawStmt.tryCall e g args rets ok err code pnc other

/-- The call statements, `try`s and sends in a statement, at any depth. -/
def makers (s : RawStmt) : List RawStmt :=
  s.flatMapDeep fun | s@(.call ..) | s@(.tryCall ..) | s@(.send ..) => [s] | _ => []

/-- A plain statement holds none of them. -/
theorem makers_plain {s : RawStmt} (h : Plain R s) : makers s = [] :=
  RaisedStatementEffects.plain_none (fun s h => by cases s <;> first | rfl | exact absurd trivial h) h

/-- A request of an expression is a hoist or a plain statement. -/
private theorem request_plain {a : RawExpr} (h : Requests C R a i) :
    ∀ s, i = .stmt s → makers s = [] := by
  induction h with
  | operand _ _ ih => exact ih
  | generated g => rintro _ ⟨⟩; exact makers_plain (.generated g)
  | _ => exact nofun

/-- The largest `f m` over the makers `m` in a statement. -/
def deep (f : RawStmt → Nat) (s : RawStmt) : Nat := ((makers s).map f).foldr max 0

theorem deep_le {f : RawStmt → Nat} {s : RawStmt} : deep f s ≤ n ↔ ∀ m ∈ makers s, f m ≤ n := by
  unfold deep; induction makers s <;> simp_all [Nat.max_le]
theorem deep_quiet {f : RawStmt → Nat} {s : RawStmt} (h : makers s = []) : deep f s = 0 := by
  rw [deep, h]; rfl
theorem deep_child {f : RawStmt → Nat} {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks)
    (ht : t ∈ b) : deep f t ≤ deep f s := deep_le.mpr fun m hm => by
  refine deep_le.mp (Nat.le_refl _) m ?_
  rw [makers, RawStmt.flatMapDeep_eq]
  exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨t, ht, hm⟩⟩))
theorem deep_self {f : RawStmt → Nat} : f tryStmt ≤ deep f tryStmt :=
  deep_le.mp (Nat.le_refl _) _ (by rw [makers, RawStmt.flatMapDeep_eq]; exact .head _)

/-- **The charge that `try this.g(…)` has to pay**: the head of `g` in `S`, where `g` is among the functions
in scope and the contract lets an attempt enter it. The simple values passed are free. -/
def due (C : Contract) (funs : List (Name × FunDecl)) (S : Scheme) (g : String) : Nat :=
  if funs.any (·.1 == g) = true ∧ fnExternalEntry C g = true then S.head g else 0
/-- What is `due` at a `try`, whatever its receiver is. -/
def dues (C : Contract) (funs : List (Name × FunDecl)) (S : Scheme) : RawStmt → Nat
  | .tryCall _ g .. => due C funs S g
  | _ => 0
/-- `value S`, but a statement costs at least what is `due` at every `try` in it, for the functions `funs`. -/
def paidAt (C : Contract) (funs : List (Name × FunDecl)) (S : ElabScope → Scheme) : Call → ElabScope → Nat
  | .stmt s, sc => max (value S (.stmt s) sc) (deep (dues C funs (S sc)) s)
  | i, sc => value S i sc
/-- `paidAt` for the functions in scope. -/
def paid (C : Contract) (S : ElabScope → Scheme) (i : Call) (sc : ElabScope) : Nat := paidAt C sc.funs S i sc

/-- `A` has `RaisedStatementEffects.Reads` between scopes with the same functions, as in a `try`. -/
def Follows (R : RawExpr → RawExpr → Prop) (S : ElabScope → Scheme) (A : Call → ElabScope → Nat) : Prop :=
  ∀ funs, ∃ V, Reads R S V ∧ ∀ i sc, sc.funs = funs → A i sc = V i sc

theorem paid_follows (R : RawExpr → RawExpr → Prop) (S : ElabScope → Scheme) : Follows R S (paid C S) :=
  fun funs => ⟨paidAt C funs S, {
    hoist _ _ := rfl
    callRet _ _ _ _ _ _ _ _ _ := rfl
    plain s sc h := by
      rw [paidAt, deep_quiet (makers_plain h), Nat.max_zero, RaisedStatementEffects.plain_value h]
    peak s sc := Nat.le_trans ((RaisedStatementEffects.value_reads R S).peak s sc) (Nat.le_max_left _ _)
    nested s b t sc sc' hb ht same := by
      have := DispatchReserve.nested_le hb ht same
      have := deep_child (f := dues C funs (S sc)) hb ht
      simp only [paidAt, same] at *; omega }, fun _ _ eq => eq ▸ rfl⟩
/-- **`paid` pays the self call.** -/
theorem paid_self : SelfPaid C S (paid C S) g tryStmt sc := fun declared entry =>
  Nat.le_trans (Nat.le_of_eq (if_pos ⟨declared, entry⟩).symm) (Nat.le_trans
    (deep_self (f := dues C sc.funs (S sc))) (Nat.le_max_right _ _))

/-- **No request of a `try` costs more than the statement**, for a component that pays the self call. -/
theorem request_le [FreshNames] {A : Call → ElabScope → Nat} (reads : Follows R S A) (M : Meets C R S sc tryStmt)
    (same : S {sc with top := false} = S sc) (pays : SelfPaid C S A g tryStmt sc)
    (h : TryRequest C R e g args rets ok err code pnc other sc i sc') : A i sc' ≤ A (.stmt tryStmt) sc := by
  obtain ⟨V, reads, eq⟩ := reads sc.funs
  rw [eq i sc' (by cases h <;> rfl), eq _ _ rfl]
  exact RaisedStatementEffects.request_le reads M same (fun d t => eq _ _ rfl ▸ pays d t) h

mutual
/-- The largest number of arguments of a call of `#callValue` in an expression; at `f({n₁: e₁, …})` the
number of names, which is that of the arguments `RawExpr.orderNamed` writes. -/
def arity : RawExpr → Nat
  | .num _ | .name _ | .bool _ | .env _ => 0
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => arity a
  | .index a b | .binop _ a b | .assign a b | .opAssign _ a b => max (arity a) (arity b)
  | .ternary a b c | .modular _ a b c => max (arity a) (max (arity b) (arity c))
  | .call f as => max (if f = callValueName then as.length else 0) (arities as)
  | .named f ns as => max (if f = callValueName then ns.length else 0) (arities as)
  | .tuple as => arities as
/-- The largest `arity` in a list. -/
def arities : List RawExpr → Nat
  | [] => 0
  | a :: as => max (arity a) (arities as)
end
/-- What one level of `ElabCallHeight.height` weighs at most, but for the arguments of `#callValue`. -/
def level (C : Contract) : Nat := 3 * unit C + 40 + (C.structFields callValueName).length

private theorem reserve_le (f : String) (m : Nat)
    (h : (if f = callValueName then m else 0) ≤ (C.structFields callValueName).length + n) :
    callReserve C f m ≤ (level C + n) * ElabCallHeight.cost f := by
  have k : 1 ≤ ElabCallHeight.cost f := by
    unfold ElabCallHeight.cost; split <;> first | decide | (split <;> decide)
  have a := Nat.mul_le_mul_left ((C.structFields callValueName).length + n) k
  have b : level C + n = unit C + (2 * unit C + 40) + ((C.structFields callValueName).length + n) := by
    unfold level; omega
  rw [b, Nat.add_mul, Nat.add_mul, callReserve]; omega

/-- **The weight is at most a multiple of the height**, `n` bounding the arguments of `#callValue`. -/
theorem weight_height : (∀ e, arity e ≤ n → weight C e ≤ (level C + n) * ElabCallHeight.height e) ∧
    ∀ es, arities es ≤ n → weights C es ≤ (level C + n) * ElabCallHeight.heights es := by
  have reserve := reserve_le (C := C) (n := n)
  have room : 3 * unit C + 40 + (C.structFields callValueName).length ≤ level C + n := by
    unfold level; omega
  have bin (op) : binary C op ≤ 2 * unit C + 24 := by
    unfold binary; split <;> (try split) <;> omega
  apply arity.mutual_induct <;> intros <;>
    simp only [arity, arities, Nat.max_le, weight, weights, ElabCallHeight.height,
      ElabCallHeight.heights, Nat.mul_add, ← Nat.mul_max_mul_left] at * <;> grind

section Passes
private theorem args_le {as bs : List RawExpr} (le : ArgsLE arity bs as) :
    bs.length = as.length ∧ arities bs ≤ arities as := by
  induction le with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons => simp only [arities, List.length_cons] at *; omega
private theorem constructors : Constructors arity := by
  constructor
  case call | named | tuple => intros; have := args_le ‹_›; simp only [arity]; grind
  all_goals intros; simp only [arity] at *; omega
private theorem free {f : String} (h : Written f) : (f = "#callValue") = False :=
  eq_false fun eq => DispatchReserve.callable_written f h (.inl eq)

/-- Evaluate `arity`, no name that a pass writes being `#callValue`. -/
local macro "narrow_names" : tactic => `(tactic| (
  try simp only [arity, arities, callValueName, bytesIndexName, free (.type _ _), free (.mark _),
    free (.bytePrefix _), String.reduceEq, if_false] at *
  try omega))

variable [FreshNames] {Γ : ECtx}
private theorem functionTerms : FunctionTerms C Γ arity := by
  constructor
  case receiver =>
    intro e r f hm; unfold extMember? extRecv? at hm
    repeat' split at hm
    all_goals simp only [Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq,
      reduceCtorEq] at hm
    all_goals obtain ⟨rfl, rfl⟩ := hm; narrow_names
  case cast =>
    intro T a b run
    rcases FreshBounds.encodeCallArg_primitive run with rfl | ⟨rfl, hT⟩ <;> try exact Nat.le_refl _
    simp only [arity, arities, callValueName, free (.primitive hT), if_false]; omega
  case project => intro m e _; dsimp only; split <;> narrow_names
  all_goals intros; narrow_names
omit [FreshNames] in
private theorem byteCasts : ByteCasts arity where
  literal _ _ := Nat.zero_le _
  widen m n e _ := by unfold widenBytes; narrow_names
private theorem byteTerms : ByteTerms C Γ arity := by
  constructor
  case fixed =>
    intro f n o a out hf run
    refine Nat.le_trans (m := arity a) ?_ (by narrow_names)
    simp only [bind, Except.bind, pure, Except.pure, widenBytes] at run
    repeat' split at run
    all_goals cases run <;> (repeat' split) <;> narrow_names
  case byteIndex =>
    intro n b i y run; unfold bytesAt at run
    (repeat' split at run) <;> cases run <;> narrow_names
  all_goals intros; narrow_names
private theorem narrowNode_keep (unc : Bool) (e : RawExpr) :
    ElabNarrowBounds.Obs (narrowWrapNode C unc Γ e) (arity · ≤ arity e) := by
  unfold narrowWrapNode; dsimp only
  repeat' first
    | cases ‹RawExpr.binop _ _ _ = .binop .shl _ _›
    | with_reducible exact obs_pure (Nat.le_refl _)
    | (with_reducible refine obs_pure ?_; (repeat' split) <;> narrow_names; done)
    | (intro _ run; cases run; done)
    | rw [pure_bind]
    | (with_reducible refine iteInduction (motive := (ElabNarrowBounds.Obs · _)) ?_ ?_ <;> intro _)
    | with_reducible refine obs_any fun _ => ?_
    | split
private theorem narrowPure_keep (unc : Bool) (e out : RawExpr)
    (run : narrowPure C unc Γ e = .ok out) : arity out ≤ arity e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr) (hb : narrowPure C unc Γ a = .ok b) :=
    narrowPure_keep unc a b hb
  have many {as bs : List RawExpr} (small : RawExpr.nodesList as < e.nodes)
      (hs : as.mapM (narrowPure C unc Γ) = .ok bs) : bs.length = as.length ∧ arities bs ≤ arities as := by
    induction as generalizing bs with
    | nil => cases hs; exact ⟨rfl, Nat.le_refl _⟩
    | cons a as step =>
      simp only [RawExpr.nodesList] at small
      rw [List.mapM_cons] at hs
      obtain ⟨b, hb, rest⟩ := StmtDecreases.bind_ok hs
      obtain ⟨cs, tail, eq⟩ := StmtDecreases.bind_ok rest
      cases eq
      have := ih a (by omega) b hb
      have := step (by omega) tail
      simp only [arities, List.length_cons]; omega
  obtain ⟨num, name, bool, env, tuple, assign, opAssign⟩ := narrowPure_other C unc Γ
  cases e <;> simp only [RawExpr.nodes] at ih many
  all_goals simp only [num, name, bool, env, tuple, assign, opAssign, narrowPure_binop,
    narrowPure_unop, narrowPure_field, narrowPure_index, narrowPure_ternary, narrowPure_incDec,
    narrowPure_newArr, narrowPure_call, narrowPure_modular, narrowPure_named] at run
  case' index => repeat' split at run
  all_goals
    repeat' first
      | (obtain ⟨b, hb, run⟩ := StmtDecreases.bind_ok run; have := ih _ (by omega) b hb)
      | (obtain ⟨bs, hs, run⟩ := StmtDecreases.bind_ok run; have := many (by omega) hs)
      | simp only [pure_bind] at run
      | obtain ⟨_, _, run⟩ := StmtDecreases.bind_ok run
    first
      | (refine Nat.le_trans (narrowNode_keep unc _ _ run) ?_; simp only [arity]; grind)
      | (cases run; simp only [arity]; grind)
termination_by e.nodes
decreasing_by assumption
/-- **The passes after ordering return no call of `#callValue` with more arguments** than the largest one
in the ordered operands. -/
theorem arity_kept {s s₁ s' : RawStmt} (order : s.mapExprsM (RawExpr.orderNamed sc.funs) = .ok s₁)
    (prep : Prepared C sc Γ s s') {a : RawExpr} (ha : a ∈ s'.exprs) : arity a ≤ arities s₁.exprs := by
  obtain ⟨t, s₂, s₃, ordered, fn, bytes, narrow⟩ := prep
  cases ordered.symm.trans order
  have pass {F : RawExpr → Except String RawExpr} {s t : RawStmt} (run : s.mapExprsM F = .ok t)
      (keep : ∀ a b, F a = .ok b → arity b ≤ arity a)
      (low : ∀ a ∈ s.exprs, arity a ≤ arities s₁.exprs) : ∀ a ∈ t.exprs, arity a ≤ arities s₁.exprs :=
    fun a ha => by
    simpa using RawStmt.mapExprsM_own_bound F s t run a ha arity 1 0 _ (Nat.le_refl 1) low
      fun x z hz => by simpa using keep x z hz
  have low := pass fn (fnPure_keep constructors byteCasts functionTerms) (by
    generalize s₁.exprs = es
    induction es <;> simp_all [arities]; grind)
  refine pass narrow (narrowPure_keep _) ?_ a ha
  obtain ⟨mid, run, bytes⟩ := StmtDecreases.bind_ok bytes
  have low := pass run (bytesPure_keep constructors byteCasts byteTerms) low
  split at bytes; case h_5 => cases bytes; exact low
  all_goals
    obtain ⟨c, hc, ⟨⟩⟩ := StmtDecreases.bind_ok bytes
    have := toBytesAt_keep byteCasts _ _ _ _ hc
    simp only [RawStmt.exprs, Option.toList_some, List.forall_mem_cons] at low ⊢
    first | exact ⟨Nat.le_trans this low.1, low.2⟩ | exact ⟨low.1, Nat.le_trans this low.2.1, low.2.2⟩
end Passes

/-- The operands in the order that the first pass gives them, or none where it fails. -/
def ordered (funs : List (Name × FunDecl)) (s : RawStmt) : List RawExpr :=
  match s.mapExprsM (RawExpr.orderNamed funs) with | .ok t => t.exprs | .error _ => []

/-- What the last component adds for a `try`. -/
def room (C : Contract) (funs : List (Name × FunDecl)) : RawStmt → Nat
  | s@(.tryCall _ _ args ..) => 4 * ((level C + arities (ordered funs s)) *
      (2112 * ElabCallHeight.heights (ordered funs s) + 110) + 10 * unit C + args.length + 60)
  | _ => 0

/-- **The last component**: `refined C`, and at a statement the largest `room` of a `try` in it. -/
def tried (C : Contract) : Call → ElabScope → Nat
  | .stmt s, sc => refined C (.stmt s) sc + deep (room C sc.funs) s
  | i, sc => refined C i sc

/-- **A strict drop of `refined C` carries over** to a statement whose extra does not rise, and to
every hoist, `.callRet` and statement without a maker. -/
theorem carries {s : RawStmt} (low : refined C i sc' < refined C (.stmt s) sc)
    (keep : ∀ t, i = .stmt t → deep (room C sc'.funs) t ≤ deep (room C sc.funs) s) :
    tried C i sc' < tried C (.stmt s) sc := by
  cases i with
  | stmt t => exact Nat.add_lt_add_of_lt_of_le low (keep t rfl)
  | _ => exact Nat.lt_of_lt_of_le low (Nat.le_add_right _ _)

/-- A call without a maker drops if its landed potential fits in the `room`. -/
private theorem fits (quiet : ∀ s, i = .stmt s → makers s = [])
    (low : 4 * potential C i sc' ≤ room C sc.funs tryStmt) :
    tried C i sc' < tried C (.stmt tryStmt) sc := by
  have same : tried C i sc' = refined C i sc' := by
    cases i with
    | stmt s => rw [tried, deep_quiet (quiet s rfl), Nat.add_zero]
    | _ => rfl
  have small := RefinedPotential.refined_eq (C := C) i sc'
  have big := RefinedPotential.refined_eq (C := C) (.stmt tryStmt) sc
  have pos : 0 < potential C (.stmt tryStmt) sc := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right 1 _)
  have : _ ≤ deep (room C sc.funs) tryStmt := deep_self
  rw [same, tried]; omega

/-- **`tried C` drops strictly at every request of a `try`**, ties or not. -/
theorem last_lt [FreshNames] (sub : ∀ a b, R a b → Within C a b)
    (h : TryRequest C R e g args rets ok err code pnc other sc i sc') : tried C i sc' <
      tried C (.stmt tryStmt) sc := by
  cases h with
  | @operand Γ s' a _ prep ha hi =>
    refine fits (request_plain hi) ?_
    have low := Nat.le_trans (Try.request_le (sc := sc) (TailLexLift.requests_mono sub hi)) (hoistCost_le a)
    obtain ⟨s₁, s₂, s₃, h₁, h₂, h₃, h₄⟩ := prep
    have size := (weight_height (C := C)).1 a (arity_kept h₁ ⟨s₁, s₂, s₃, h₁, h₂, h₃, h₄⟩ ha)
    have rest := ElabV3.fnStmt_bytes_narrow_weighted_height_fresh C _ _ _ _ _ _ _ _ h₂ h₃ h₄
    have grow := Nat.mul_le_mul_left (level C + arities s₁.exprs) (show
      ElabCallHeight.height a ≤ 2112 * ElabCallHeight.heights s₁.exprs + 110 by
        have := ElabCallHeight.mem_height_le ha; omega)
    simp only [room, ordered, h₁]; exact Nat.mul_le_mul_left 4 (by omega)
  | @attempt raw targets declared entry len simple =>
    refine fits nofun ?_
    have simple : weights C raw ≤ 2 := weights_le.mpr fun a ha => by
      have := simple a ha
      unfold SimpleRaw at this
      split at this <;> first | exact this.elim | (simp only [weight]; omega)
    have := Nat.mul_le_mul_left (unit C) (call_cost_le g)
    have := unit_le_reserve (C := C) g raw.length
    simp only [potential, room, callCost, call_weight, callReserve] at this ⊢
    split at this <;> split <;> omega
  | check ht =>
    refine fits (fun s eq => by cases eq; exact makers_plain (R := R) (.check ht)) ?_
    have low : potential C (.stmt _) sc < unit C + 60 := Try.check_field.mpr (fun r _ => by
      simp only [inTyCond, if_true, potential, stmtCost, own, nested, ElabV3.statementCallExprs,
        RawStmt.exprs, direct, charges, RankPotential.charge, hoistCost, weight, binary, BinOp.shortCircuits,
        Bool.false_eq_true, if_false]
      omega) _ ht
    simp only [room]; omega
  | own ht =>
    refine carries (RefinedPotential.transfer_stmt rfl (Try.own_field _ ht)) fun t eq => ?_
    cases eq; rcases ht with ht | ⟨_, ht⟩ <;> exact deep_child (by simp [RawStmt.blocks]) ht
  | clause ht =>
    refine carries (RefinedPotential.transfer_stmt rfl (Try.clause_field _ ht)) fun t eq => ?_
    cases eq; rcases ht with ht | ht | ht <;> exact deep_child (by simp [RawStmt.blocks]) ht
  | binder ht =>
    refine carries (RefinedPotential.transfer_stmt rfl (Try.binder_field _ _ _ ht)) fun t eq => ?_
    cases eq; rw [deep_quiet (makers_plain (R := R) (.binder _ _))]; exact Nat.zero_le _

private theorem check_free {c k : ElabScope → String → Nat} {p : Part} {t : RawStmt}
    (h : DecodeCheck rets t) : value (fun sc => scheme (c sc) (k sc) p) (.stmt t) sc = 0 := by
  rw [RaisedStatementEffects.plain_value (R := fun _ _ => True) (.check h)]
  cases h <;> (try unfold inTyCond; split) <;> cases p <;> rfl

/-- **A tie does not rescue `refined C`**, in every contract and scope, at any charges and heads of the two
earlier components `value`: at `try this.g() returns (T x) {} catch {}` every decode check that
`TryRequest` allows ties in both (`check_free`), and one does not drop. `Try.attempt_fails` is the landed failure at the attempt. -/
theorem refined_fails [FreshNames] {c c' k k' : ElabScope → String → Nat} {p p' : Part} (T : RawTy)
    (x : String) :
    let s := Try.bare (.env .selfAddress) g [] [(T, x)]
    let V (c k : ElabScope → String → Nat) p sc := scheme (c sc) (k sc) p
    ¬ ∀ i sc', TryRequest C R (.env .selfAddress) g [] [(T, x)] [] [] none [] [] sc i sc' →
      value (V c k p) i sc' = value (V c k p) (.stmt s) sc →
      value (V c' k' p') i sc' = value (V c' k' p') (.stmt s) sc →
      refined C i sc' < refined C (.stmt s) sc := by
  intro s V h
  have zero (c k : ElabScope → String → Nat) (p) : value (V c k p) (.stmt s) sc = 0 := by
    cases p <;> simp [s, V, Try.bare, value, Scheme.weight, RawStmt.flatMapDeep, roots] <;>
      exact ⟨⟨rfl, rfl⟩, rfl⟩
  refine (Try.check_fails (C := C) (sc := sc) g x T).2.1 (Try.check_field.mp fun t ht => ?_)
  have low := h _ _ (.check ht) ((check_free ht).trans (zero ..).symm) ((check_free ht).trans (zero ..).symm)
  refine Nat.lt_of_lt_of_le ((RefinedPotential.stmt_iff rfl).mp low) (Nat.le_of_eq ?_)
  cases ht <;> rfl

/-- **`tried C` rises from `x.g()`**, a `.callRet` of `#callValue`, to the `try` that `callValueWith`
writes for it without a result, in every contract and scope. An earlier component has to drop there. -/
theorem external_rises (x : String) (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool) :
    tried C (.callRet callValueName [.field (.name x) g] res w t c rn sf) sc <
      tried C (.stmt (.tryCall (.name x) g [] rets [] [.revert] none [.revert] [.revert])) sc := by
  have parent := RefinedPotential.refined_eq (C := C)
    (.callRet callValueName [.field (.name x) g] res w t c rn sf) sc
  have cost : potential C (.callRet callValueName [.field (.name x) g] res w t c rn sf) sc =
      unit C * 9 + 1 + 2 - 1 := by
    simp only [potential, callCost, ne_eq, not_true_eq_false, false_and, if_false]; rfl
  have child := deep_self (f := room C sc.funs) (e := .name x) (g := g) (args := []) (rets := rets)
    (ok := []) (err := [.revert]) (code := none) (pnc := [.revert]) (other := [.revert])
  simp only [room, List.length_nil, level] at child
  generalize arities _ = a at child; generalize ElabCallHeight.heights _ = h at child
  have := Nat.mul_le_mul (Nat.le_add_right (3 * unit C + 40 + (C.structFields callValueName).length) a)
    (Nat.le_add_left 110 (2112 * h))
  simp only [tried]; omega

/-- The rank: the two earlier components, then `tried C`. -/
abbrev rank (C : Contract) (A B : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair A B) (tried C)
/-- The charges of the final rank: `leadV2` and `sliced hoistWeights.call`, raised by 1 and by 3 at the
names in `K`. -/
noncomputable def costs (K : ElabScope → String → Prop) : Part → ElabScope → String → Nat
  | .leading, sc => charge (K sc) 1 (DecodeDeclaredSlice.leadV2 sc)
  | .payment, sc => charge (K sc) 3 (sliced hoistWeights.call)
/-- The scheme of the final rank, with the same charges for calls and heads. -/
noncomputable def final (K : ElabScope → String → Prop) (p : Part) (sc : ElabScope) : Scheme :=
  scheme (costs K p sc) (costs K p sc) p

variable [FreshNames] {A B : Call → ElabScope → Nat}

/-- **`TryBoundsV2` at the final rank**, for any `A` and `B` that no request raises (`request_le`). -/
theorem tryBounds (sub : ∀ e e', R e e' → Within C e e')
    (low : ∀ i sc', TryRequest C R e g args rets ok err code pnc other sc i sc' →
      A i sc' ≤ A (.stmt tryStmt) sc ∧ B i sc' ≤ B (.stmt tryStmt) sc) :
    TryBoundsV2 C R (rank C A B) e g args rets ok err code pnc other sc (rank C A B (.stmt tryStmt) sc) := by
  have all (i sc') (h : TryRequest C R e g args rets ok err code pnc other sc i sc') :
      WellFoundedRelation.rel (rank C A B i sc') (rank C A B (.stmt tryStmt) sc) := by
    refine rel_iff.mpr ?_
    rcases Nat.lt_or_eq_of_le (low i sc' h).1 with drop | tie
    · exact .first (rel_iff.mpr (.first drop))
    rcases Nat.lt_or_eq_of_le (low i sc' h).2 with drop | same
    · exact .first (rel_iff.mpr (.inr ⟨tie, drop⟩))
    · exact .inr ⟨Prod.ext tie same, last_lt sub h⟩
  exact ⟨fun s' Γ prep a ha i hi => all i sc (.operand prep ha hi), fun declared entry raw targets
    len simple => all _ sc (.attempt targets declared entry len simple), fun t ht => all _ sc (.check ht),
    fun t ht => all _ sc (.own ht), fun t ht => all _ _ (.clause ht), fun T x k hk => all _ _ (.binder hk)⟩

/-- **The field `tryCall` of `StatementCasesV2.StatementFamilies`** at the schemes of the final rank, for
components `A` and `B` such as `paid`; `K sc` is any set of names with the two conditions, which
`RaisedEntry.Raised` meets. `OutputRelation.outputsWithin_scoped` supplies the facts on hoisted values. -/
theorem final_tryCall [DecidableRel (WellFoundedRelation.rel (α := (Nat × Nat) × Nat))]
    {K : ElabScope → String → Prop} (unwritten : ∀ sc f, Written f → ¬ K sc f)
    (below : ∀ sc : ElabScope, K {sc with top := false} = K sc)
    (PA : ∀ R, Follows R (final K .leading) A) (PB : ∀ R, Follows R (final K .payment) B)
    (paidA : ∀ sc, SelfPaid C (final K .leading) A g tryStmt sc)
    (paidB : ∀ sc, SelfPaid C (final K .payment) B g tryStmt sc) :
    StatementCasesV2.Always C (rank C A B) tryStmt := by
  have lead (sc f) (h : Written f) : costs K .leading sc f = 0 := by
    have out := PassCodings.coding_unwritten h
    refine (if_neg (unwritten sc f h)).trans ?_
    rw [DecodeDeclaredSlice.leadV2_other fun m => out (by
      revert m; simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl) <;> decide)]
    exact LeadingCount.lead_other out
  have pay (sc f) (h : Written f) : costs K .payment sc f = 0 := by
    refine (if_neg (unwritten sc f h)).trans ?_
    by_cases lit : f = bytesLitName
    · rw [lit]; exact TryPushPaymentCharges.sliced_literal
    · exact PassPaymentCharges.sliced_free.free f h lit
  have written {f} (h : OutputCodings.Silent f) : Written f := by
    rcases h with h | rfl | h; exact .primitive (.inr (.inl h)); exact .fixed (by decide)
    exact .primitive (.inl h)
  have reader (p sc) : final K p {sc with top := false} = final K p sc := by
    cases p <;> simp only [final, costs, below] <;> rfl
  have landed (sc f) : hoistWeights.call f ≤ costs K .payment sc f :=
    Nat.le_trans (OutputsPaymentCharges.sliced_landed f) (DispatchReserve.charge_le _ f).1
  intro sc st memo
  refine tryCallV2 (tryBounds (fun _ _ h => h.1) fun _ _ h => ?_)
    (OutputRelation.outputsWithin_scoped _ C (costs K .leading) (costs K .payment)
      (fun sc f h => lead sc f (written h)) (fun sc f h => by
        have := landed sc f; have := pay sc f (written h); omega) landed) st memo
  have PA := request_le (PA _) (RaisedStatementEffects.leading_meets rfl (lead sc) (fun _ _ h => (h.2 sc).1) _)
    (reader _ sc) (paidA sc) h
  exact ⟨PA, request_le (PB _) (RaisedStatementEffects.payment_meets rfl (pay sc) (fun _ _ h => (h.2 sc).2) _)
    (reader _ sc) (paidB sc) h⟩

/-- `final_tryCall` at `paid`, without a premise on the components. -/
theorem paid_tryCall [DecidableRel (WellFoundedRelation.rel (α := (Nat × Nat) × Nat))]
    {K : ElabScope → String → Prop} (unwritten : ∀ sc f, Written f → ¬ K sc f)
    (below : ∀ sc : ElabScope, K {sc with top := false} = K sc) : StatementCasesV2.Always C
      (rank C (paid C (final K .leading)) (paid C (final K .payment))) tryStmt :=
  final_tryCall unwritten below (fun R => paid_follows R _) (fun R => paid_follows R _)
    (fun _ => paid_self) fun _ => paid_self

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTry.refined_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms refined_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTry.paid_tryCall' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms paid_tryCall

end Solidity.ElabKnotLaws.RankClosed.EntryStatementTry
