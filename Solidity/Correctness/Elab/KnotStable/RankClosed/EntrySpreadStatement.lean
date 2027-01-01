import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryEnumNames
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryPushLast
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementCalls
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementPush
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementSend
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementTuples
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementCore
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementInit
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementOwn
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementWrites
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAbiDecodeTuples
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementComputedCallGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementEmptyPushPopGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopLowerReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopPrepareReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementNamedCallGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRequireErrorGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRevertErrorGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementSliceTuplesGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushPaymentCharges
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.ValueCall

/-!
# The wide-call count at a statement

`EntryEnumNames.repaired` puts `spread`, the largest count `wide` of calls with two arguments or more along a
path, between the leading count and the payment. By `EntryEnumNames.insert` an old comparison passes where
`spread` does not rise or the leading count drops. This file compares `spread` at requests whose parent is a
statement, at every charge `D` of names that meets the premise written at each theorem. `reservedV2`, the charge
of the repair, meets `Fit` where outputs count nothing (`reserved_fit`) and `Plain` where no function in scope is
named `#callValue` or `#sliceDecode` (`reserved_plain`). It is the same at the readers of `reserved_reader`, `top`
among them, and meets the premises on decoding names as in `reserved_slice`. It does not meet that of
`require_lift` in general.

* **The passes do not raise `wide` in the expressions** of a statement and of those nested in it, where the names
  that they write (`TryPushCodings.Written`) are free: the four preprocessing passes (`prepared_peak`) and the
  preparation of a loop (`passes_keep`). This is no bound on `spread`, which also counts the calls that call
  statements make (`DispatchReserve.roots`).
* **Level** (`spread` does not rise): a statement of a branch, a body, a block, a `checked` block or a clause of a
  `try` (`nested`), and, where the names that the passes write are free, the statements that a source loop is
  lowered to (`loop`). Where no name costs more than `#callValue`, also the statements of `unchecked { … }`
  (`unchecked`).
* **Level at `Fit`** (written names free, no name above `#callValue`, outputs of the hoister no more than their
  source): initializations, assignments, updates without a native compound form and pushes under `unchecked`
  (`site_le`), the operands of the other updates (`prepared_request`), memory and the slice base (`memory_le`),
  storage (`storage_le`), the operands of a transfer (`prepared_request`), what a lowered loop hoists
  (`lowered_loop`), and a late copy, which counts nothing (`lateCopy_free`). An assignment and the memory
  initializers also ask for `Plain`: no function in scope is charged.
* **Pushes and pops at `Fit`**: level at every request in `EntryPushLast.Site` (`member_site`). The comparisons
  that `StatementEmptyPushPopGeneralOrder.pushEmpty` and `pop` ask for pass to an order that keeps those where
  `spread` does not rise (`pop_lift`, at `Fit` in every scope).
* **Call statements at `Fit`**: `f(args);` is level at every request in `EntryStatementCalls.NamedSite`
  (`named_site`). At another callee, the requests of a discarded built-in member and of an argument, and the
  `.callRet` on aligned arguments, are level (`computed_site`). A receiver put first is no new argument there: the
  statement counts `#callValue(e, args)` already.
* **Also level at `Fit`**: `revert m;` and `require(c, m);` (`own_sites`, where `Fit` holds at every reader and
  the charge ignores `top`), the arguments of `revert f(as);` (`revert_argument`), and sends that forward all gas
  (the writes of the flag and the body of `receive` at `send_le`, at readers with the same charges, where a
  declared flag is a name; the operands at `prepared_request`). A `try` whose function is free is level where the
  charge ignores `top` (`try_le`), and at `Plain` a tuple at every request in `EntryStatementTuples.Reached`,
  which are all where it does not decode (`tuple_le`). If `#abiDecode` costs no more than `abi.decode`, what a
  tuple with `abi.decode` is written to is level (`decode_tuple`). If `abi.decode` costs no more than
  `#sliceDecode` and `#sliceV` is free, the statement resumed on an opened slice is level (`slice_resume`); what
  it decodes to follows by `decode_tuple` or `tuple_le`, under their premises.
* **`require(c, f(as));`**: its old bounds pass to an order that keeps every comparison where `spread` does not
  rise, if `f` is a custom error, has at most one argument or is free, at `Fit` and where the charge ignores `top`
  (`require_lift`).
* **It can rise at a tie**: at `reservedV2`, where the count of `leadingV2` ties, at
  `require(abi.encode(x).length == 0, string.concat(a, b));` where no function has the name of either built-in
  (`require_rises`). Production asks for that hoist (a `#guard`, evidence and no proof).
* **The repair** (`entered`): `EntryStatementValue.entryValue` in place of the leading count, for base calls that
  meet `Base`, with heads that cost at least their call, the same at `top := false`. For outputs that count
  nothing at `reservedV2`, the bounds of the two error statements then hold with any later components
  (`entered_errors`), and with those of the repaired rank the decoder bounds hold as well (`repair`). With
  `tryRoots` the self call of a `try` drops too, whatever its name costs, where the arguments of the call are
  simple (`entered_self`; the other requests of a `try` are not compared at that first part). `leadingV2` has
  cheaper heads. `insert` applies at this first part as well, but that the other old comparisons hold at it is not
  shown here.
* **Open**, besides the cases outside the premises above: the statements that open a slice
  (`StatementSliceTuplesGeneralOrder.PreludeDecrease`), and, without the repair, the statements that encode
  `revert f(as);` (`encode`, `memory` of `RevertErrorBounds`).

The routes of a hoist are not treated. Nothing here assembles `StatementClosed.selected` at a new rank or proves
`Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.StmtDecreases LoopPreparationPeak
open EntryEnumNames (wide wides spread call_le)
open TryPushCodings (Written)
open LoopCodings (most peak most_le peak_le peaks_le PassesKeep)
open DispatchReserve (roots charge)
open HoistCallTailDecreases (Requests powerBlock)
open TailCodings (Aligned)
open StatementRequireErrorGeneralOrder (Lowered)
open DecodeDeclaredSlice (reservedV2)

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
/-! ## Requests and leaf statements -/
section Leaves
omit [FreshNames]
variable {D : ElabScope → String → Nat} {sc : ElabScope} {s : RawStmt} {e : RawExpr}
theorem args_le : wides c as ≤ wide c (.call f as) := by simp only [wide]; omega
theorem own_le (h : e ∈ s.exprs) : wide (D sc) e ≤ spread D (.stmt s) sc := (stmt_le.mp (Nat.le_refl _)).1 e h
theorem root_le (h : e ∈ roots s) : wide (D sc) e ≤ spread D (.stmt s) sc :=
  (stmt_le.mp (Nat.le_refl _)).2.1 e h
theorem hoist_eq : spread D (.hoist e) sc = wide (D sc) e := by simp [spread, DispatchReserve.charged, most]
theorem callRet_eq {res w t k rn sf} : spread D (.callRet f as res w t k rn sf) sc = wide (D sc) (.call f as) := by
  simp [spread, DispatchReserve.charged, most]
theorem leaf_le (none : roots s = []) (blocks : s.blocks = []) (all : ∀ e ∈ s.exprs, wide (D sc) e ≤ n) :
    spread D (.stmt s) sc ≤ n := stmt_le.mpr ⟨all, by rw [none]; exact nofun, by rw [blocks]; exact nofun⟩

/-- **A late copy** of an argument counts nothing, so no more than any statement. -/
theorem lateCopy_free {T : RawTy} {x y : String} : spread D (.stmt (.declMemory T y (some (.name x)))) sc = 0 :=
  Nat.le_zero.mp (leaf_le rfl rfl (by simp [RawStmt.exprs, wide]))

theorem literal_free (h : ∀ f, Written f → c f = 0) (bs : List Nat) : wide c (.bytesLit bs) = 0 := by
  have : c bytesLitName = 0 := h _ (.fixed (by decide))
  have nums (bs : List Nat) : wides c (bs.map .num) = 0 := by induction bs <;> simp_all [wides, wide]
  simp [RawExpr.bytesLit, wide, this, nums]

theorem names_free (ys : List String) : wides c (ys.map .name) = 0 := by
  induction ys <;> simp_all [wides, wide]
end Leaves

/-! ## The sites -/
/-- **The conditions on the charge**: the names that the passes write are free, no name costs more than `#callValue`,
and the outputs of the hoister cost no more than their source. -/
structure Fit (R : RawExpr → RawExpr → Prop) (D : ElabScope → String → Nat) (sc : ElabScope) : Prop where
  free : ∀ f, Written f → D sc f = 0
  top : ∀ f, D sc f ≤ D sc callValueName
  keep : ∀ e a, R e a → wide (D sc) a ≤ wide (D sc) e
/-- No function in scope is charged. It is used where a function value is dispatched. -/
def Plain (D : ElabScope → String → Nat) (sc : ElabScope) : Prop :=
  ∀ g, sc.funs.any (·.1 == g) = true → D sc g = 0

section Sites
variable {D : ElabScope → String → Nat} {sc : ElabScope} {s s' : RawStmt} {i : Call} {e r b : RawExpr}
  {R : RawExpr → RawExpr → Prop} {args : List RawExpr}
local notation "W" => wide (D sc)
local notation "cost" => fun i => spread D i sc

omit [FreshNames] in
/-- **What hoisting an expression requests costs no more than it.** -/
theorem request_le (F : Fit R D sc) (q : Requests C R e i) : cost i ≤ W e := by
  induction q with
  | call => exact Nat.le_of_eq hoist_eq
  | named f ns args =>
    have := selected_le (c := D sc) ((C.structFields f).map (·.1)) ns args
    simp only [hoist_eq, wide]; split <;> omega
  | @operand e a i ha _ ih =>
    refine Nat.le_trans ih ?_
    cases e <;> simp only [HoistCallTailDecreases.operands, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
      simp only [wide] <;> grind
  | generated g =>
    refine split_le.mpr ⟨?_, by rw [RaisedStatementOwn.emitted_roots (.hoisted g)]; exact Nat.zero_le _⟩
    have name {a a'} (h : HoistCallTailDecreases.Output R a a') : W a' ≤ W a := by
      rcases h with ⟨x, rfl⟩ | h <;> first | exact Nat.zero_le _ | exact F.keep _ _ h
    cases g with
    | power T r i ha hb hs =>
      have := name ha; have := name hb
      simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;>
        simp [peak, LoopCodings.peaks, RawStmt.exprs, RawLoopSpec.exprs, most, wide, literal_free F.free] <;> omega
    | shortCircuit x _ ha hs =>
      have := F.keep _ _ ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> (try split) <;>
        simp [peak, LoopCodings.peaks, RawStmt.exprs, most, wide] <;> omega
    | ternary T x hc hs =>
      have := F.keep _ _ hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;>
        simp [peak, LoopCodings.peaks, RawStmt.exprs, most, wide] <;> omega
    | assign h => have := name h; simp [peak, RawStmt.exprs, most, wide]; omega
    | opAssign => simp [peak, RawStmt.exprs, most, wide]

/-- **An expression that the passes leave** costs no more than the source statement. -/
theorem prepared_own (F : Fit R D sc) (prep : Prepared C sc Γ s s') (he : e ∈ s'.exprs) :
    W e ≤ spread D (.stmt s) sc :=
  Nat.le_trans ((peak_le.mp (prepared_peak F.free prep)).1 e he) (split_le.mp (Nat.le_refl _)).1

/-- **Every request of a prepared expression** of a statement: what `HoistBoundsV2.own` compares, the operands of
`transfer`, of a compound assignment, of a send and of a `try`. The statements that a route writes are not covered. -/
theorem prepared_request (F : Fit R D sc) (prep : Prepared C sc Γ s s') (he : e ∈ s'.exprs)
    (q : Requests C R e i) : cost i ≤ spread D (.stmt s) sc :=
  Nat.le_trans (request_le F q) (prepared_own F prep he)

omit [FreshNames] in
theorem prepared_args (F : Fit R D sc) (h : HoistCallTailDecreases.Prepared R args as) :
    wides (D sc) as ≤ wides (D sc) args := wides_le.mpr fun b hb => by
  rcases h b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | h⟩
  · exact wide_mem hb
  · exact Nat.zero_le _
  · exact Nat.le_trans (F.keep _ _ h) (wide_mem ha)

omit [FreshNames] in
/-- A call on prepared arguments, no more than the source ones. -/
theorem call_prepared (F : Fit R D sc) (len : as.length ≤ args.length)
    (h : HoistCallTailDecreases.Prepared R args as) : W (.call f as) ≤ W (.call f args) :=
  call_le (Nat.le_refl _) len (prepared_args F h)

omit [FreshNames] in
theorem left_le (F : Fit R D sc) (h : Left R r (.call f as)) : W (.call f as) ≤ W r := by
  rcases h with ⟨_, h⟩ | ⟨⟨⟩⟩ | ⟨g, args, _, rfl, ⟨⟩, prep, len⟩
  · exact F.keep _ _ h
  · exact call_prepared F len prep

omit [FreshNames] in
theorem reaches_le (F : Fit R D sc) (h : Reaches C R r i) : cost i ≤ W r := by
  rcases h with h | ⟨f, args, rfl, ⟨a, ha, h⟩ | ⟨T, y, x, rfl⟩⟩
  · exact request_le F h
  · exact Nat.le_trans (request_le F h) (Nat.le_trans (wide_mem ha) args_le)
  · exact leaf_le rfl rfl (by simp [RawStmt.exprs, wide])

omit [FreshNames] in
/-- A chain of tests, each before a statement `w g`. -/
theorem chain_le {tag : RawExpr} {w : String → RawStmt} {fail : RawStmt} (ht : W tag ≤ n)
    (hf : spread D (.stmt fail) sc ≤ n) (cands : List (String × Nat)) (hw : ∀ c ∈ cands, spread D (.stmt (w c.1)) sc ≤ n) :
    spread D (.stmt (cands.foldr (fun (g, t) rest => .ite (.binop .eqB tag (.num t)) [w g] [rest]) fail)) sc ≤ n := by
  induction cands with
  | nil => exact hf
  | cons c cs ih =>
    have := ih fun c h => hw c (.tail _ h); have := hw c (.head _)
    exact stmt_le.mpr ⟨by simpa [RawStmt.exprs, wide] using ht, nofun, by simp_all [RawStmt.blocks]⟩

omit [FreshNames] in
theorem fail_free (F : Fit R D sc) {fail : RawStmt}
    (h : fail ∈ [.revert, .revertRaw (.bytesLit ((encodePanic 0x51).map UInt8.toNat))]) :
    spread D (.stmt fail) sc ≤ n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact leaf_le rfl rfl (by simp [RawStmt.exprs, literal_free F.free])

omit [FreshNames] in
/-- **Every request of binding the result of `f(as)`**: its `.callRet`, the captures and the dispatch. -/
theorem called_le (F : Fit R D sc) (plain : Plain D sc) (low : W (.call f as) ≤ n) :
    CallBelow C sc f as fun i => spread D i sc ≤ n := by
  have operand {h rest e} (k : HoistCallTailDecreases.Callee sc f as h rest)
      (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) : W e ≤ n := by
    have part {a} (h : a ∈ as) := Nat.le_trans (wide_mem h) (Nat.le_trans args_le low)
    rcases k with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | ⟨z, rfl⟩ <;>
      first | exact Nat.zero_le _ | exact part (by simp_all)
  refine ⟨fun _ _ => Nat.le_trans (Nat.le_of_eq callRet_eq) low, fun h rest k T y e s he hs => ?_,
    fun h rest k tag dst fail ys cands ht _ _ known hf =>
      chain_le (w := fun g => .assign (.name dst) (.call g (ys.map .name))) (operand k ht) (fail_free F hf) cands fun g hg => ?_⟩
  · have := operand k he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> exact leaf_le rfl rfl (by simp [RawStmt.exprs, this])
  · exact leaf_le rfl rfl (by simp [RawStmt.exprs, wide, plain _ (known g hg), names_free])

omit [FreshNames] in
/-- **A wrapped push**: the capture of its operand, or a push of one value. -/
theorem pushes_le {op : BinOp} {t : RawStmt} (h : Pushes op b r t) (hb : W b ≤ n) (hr : W r ≤ n) :
    spread D (.stmt t) sc ≤ n := by
  cases h with
  | capture => exact leaf_le rfl rfl (by simpa [RawStmt.exprs] using hr)
  | push v =>
    have arg {v} (h : StmtDecreases.Operand r v) : W v ≤ n := by
      rcases h with ⟨q, m, rfl⟩ | ⟨y, rfl⟩ <;> simp [wide, wides, hr]
    refine leaf_le (by cases b <;> simp [roots, builtinMember]) rfl (List.forall_mem_cons.mpr
      ⟨by simpa [wide] using hb, List.forall_mem_singleton.mpr ?_⟩)
    cases v with
    | same h => exact arg h
    | num | neg => exact Nat.zero_le _
    | other => simpa [wide] using hr
    | zero h | signed _ h | unsigned _ h => simpa [wide] using arg h

/-- **Initializations, assignments, updates without a native compound form, and pushes under `unchecked`**
(`RaisedStatementWrites.Site`). An assignment asks
for `Plain`, which its dispatch uses. -/
theorem site_le (F : Fit R D sc) (plain : (∃ l r, s = .assign l r) → Plain D sc)
    (h : RaisedStatementWrites.Site C R sc s i) : cost i ≤ spread D (.stmt s) sc := by
  cases h with
  | declLow prep h => exact Nat.le_trans (reaches_le F h) (prepared_own F prep (.head _))
  | declCalled res w prep left =>
    exact Nat.le_trans (Nat.le_of_eq callRet_eq) (Nat.le_trans (left_le F left) (prepared_own F prep (.head _)))
  | assignLow prep h =>
    exact h.elim (prepared_request F prep (.head _)) fun h =>
      Nat.le_trans (reaches_le F h) (prepared_own F prep (.tail _ (.head _)))
  | assignCalled prep left h =>
    exact h _ (called_le F (plain ⟨_, _, rfl⟩) (Nat.le_trans (left_le F left) (prepared_own F prep (.tail _ (.head _)))))
  | operand _ prep h =>
    exact h.elim (prepared_request F prep (.head _)) (prepared_request F prep (.tail _ (.head _)))
  | @rewritten Γ Γ' op l r l' r' l₂ r₂ e _ _ prep hl hr run _ =>
    have left := Nat.le_trans (F.keep _ _ hl) (prepared_own F prep (.head _))
    have right : W r₂ ≤ spread D (.stmt (.opAssign op l r)) sc := by
      rcases hr with ⟨x, rfl⟩ | hr
      · exact Nat.zero_le _
      · exact Nat.le_trans (F.keep _ _ hr) (prepared_own F prep (.tail _ (.head _)))
    have node := narrowNode_keep F.free _ _ _ run
    exact leaf_le rfl rfl (by simp only [RawStmt.exprs, wide] at *; simp [left]; try omega)
  | push _ prep h | step _ prep h =>
    have own {e} (he) := Nat.le_trans ((peak_le.mp (passes_keep F.free sc _ _ prep)).1 e he) (split_le.mp (Nat.le_refl _)).1
    exact pushes_le h (own (.head _)) (by first | exact own (.tail _ (.head _)) | exact Nat.zero_le _)

/-- **A prepared initializer in memory.** -/
theorem initializer_le (F : Fit R D sc) (plain : Plain D sc)
    (h : RaisedStatementInit.InitializerRequest C R sc r i) : cost i ≤ W r := by
  cases h with
  | @hoist a _ reach q =>
    refine Nat.le_trans (request_le F q) ?_
    unfold StatementSliceBaseGeneralOrder.initializerHoist at reach
    repeat' split at reach
    all_goals first | exact Nat.le_refl _ | (cases reach; first | done | exact Nat.le_refl _)
  | argument eq _ ha q => subst eq; exact Nat.le_trans (request_le F q) (Nat.le_trans (wide_mem ha) args_le)
  | lateCopy => exact leaf_le rfl rfl (by simp [RawStmt.exprs, wide])
  | called left asked =>
    have B := called_le (C := C) F plain (left_le F left)
    exact asked (cost · ≤ W r) ⟨fun res w _ _ => B.result res w, B.capture, B.tree⟩

/-- **`T memory x = e;`** and the slice base. -/
theorem memory_le (F : Fit R D sc) (plain : Plain D sc) {T : RawTy} {x : String} :
    (RaisedStatementInit.MemoryRequest C R T x e sc i → cost i ≤ spread D (.stmt (.declMemory T x (some e))) sc) ∧
    (RaisedStatementInit.SliceBaseRequest C R x e sc i →
      cost i ≤ spread D (.stmt (.declMemory (.named "#sliceBase") x (some e))) sc) := by
  refine ⟨fun ⟨Γ, r, prep, q⟩ => Nat.le_trans (initializer_le F plain q) (prepared_own F prep (.head _)), fun h => ?_⟩
  cases h with
  | base q => exact Nat.le_trans (request_le F q) (own_le (.head _))
  | declared path out typed prep q =>
    refine Nat.le_trans (initializer_le F plain q) (Nat.le_trans (prepared_own F prep (.head _)) ?_)
    exact leaf_le rfl rfl (by simpa [RawStmt.exprs] using Nat.le_trans (F.keep _ _ out) (own_le (.head _)))

/-- **`T storage x = e;`**. -/
theorem storage_le (F : Fit R D sc) {T : RawTy} {x : String} (h : RaisedStatementInit.StorageRequest C R T x e sc i) :
    cost i ≤ spread D (.stmt (.declStorage T x (some e))) sc := by
  cases h with
  | whole prep _ q => exact prepared_request F prep (.head _) q
  | argument prep _ ha q =>
    exact Nat.le_trans (request_le F q) (Nat.le_trans (Nat.le_trans (wide_mem ha) args_le) (prepared_own F prep (.head _)))
  | lateCopy => exact leaf_le rfl rfl (by simp [RawStmt.exprs, wide])
  | result prep call typed shape =>
    refine Nat.le_trans (Nat.le_of_eq callRet_eq) (Nat.le_trans ?_ (prepared_own F prep (.head _)))
    cases call with
    | ordinary _ out => exact F.keep _ _ out
    | retained _ _ prepared len => exact call_prepared F len prepared

/-- **`b.push(…);` and `b.pop(…);`**: every request that `EntryPushLast.Site` lists. -/
theorem member_site (F : Fit R D sc) {m : String} {k : Nat} (h : EntryPushLast.Site C R Γ m b args sc i k) :
    cost i ≤ spread D (.stmt (.call (.field b m) args)) sc := by
  have callee {r args'} (prep : Prepared C sc Γ (.call (.field b m) args) (.call (.field r m) args')) :
      W r ≤ spread D (.stmt (.call (.field b m) args)) sc := prepared_own F prep (e := .field r m) (.head _)
  cases h with
  | late => exact Nat.le_trans (Nat.le_of_eq lateCopy_free) (Nat.zero_le _)
  | getterArgument prep he q => exact Nat.le_trans (request_le F q) (Nat.le_trans (Nat.le_trans (wide_mem he) args_le) (callee prep))
  | receiver prep _ q => exact Nat.le_trans (request_le F q) (callee prep)
  | argument prep _ he q => exact prepared_request F prep (.tail _ he) q
  | getter prep _ len out =>
    exact Nat.le_trans (Nat.le_of_eq callRet_eq) (Nat.le_trans (call_prepared F (Nat.le_of_eq len) out) (callee prep))
  | hoistedGetter prep _ _ to => exact Nat.le_trans (Nat.le_of_eq callRet_eq) (Nat.le_trans (F.keep _ _ to) (callee prep))
  | hoistedArgument prep _ _ _ to q =>
    exact Nat.le_trans (request_le F q) (Nat.le_trans (F.keep _ _ to) (prepared_own F prep (.tail _ (.head _))))

omit [FreshNames] in
theorem aligned_le (F : Fit R D sc) (h : Aligned R args as) : W (.call f as) ≤ W (.call f args) :=
  have a := EntryStatementPush.aligned_prepared h
  call_prepared F (Nat.le_of_eq a.1) a.2

/-- **The comparisons that `b.push();` and `b.pop(…);` ask for** (`StatementEmptyPushPopGeneralOrder.pushEmpty`, `pop`)
pass from an order `p` to an order `p'` that keeps the comparisons of `p` where the component does not rise. -/
theorem pop_lift {α β : Type} [WellFoundedRelation α] [WellFoundedRelation β] {p : Call → ElabScope → α}
    {p' : Call → ElabScope → β} (F : ∀ sc, Fit R D sc) {m : String}
    (up : ∀ i sc, spread D i sc ≤ spread D (.stmt (.call (.field b m) args)) sc →
      WellFoundedRelation.rel (p i sc) (p (.stmt (.call (.field b m) args)) sc) →
      WellFoundedRelation.rel (p' i sc) (p' (.stmt (.call (.field b m) args)) sc))
    (B : StatementEmptyPushPopGeneralOrder.Bounds C R p (.call (.field b m) args) m) :
    StatementEmptyPushPopGeneralOrder.Bounds C R p' (.call (.field b m) args) m where
  callArgument sc _ _ _ _ prep _ ha _ q :=
    up _ _ (member_site (F sc) (.getterArgument prep ha q)) (B.callArgument _ _ _ _ _ prep _ ha _ q)
  lateCopy sc _ _ _ _ prep l k T y x := up _ _ (member_site (F sc) (.late T y x prep)) (B.lateCopy _ _ _ _ _ prep l k T y x)
  callGetter sc _ f as _ prep h := up _ _ (Nat.le_trans (Nat.le_of_eq callRet_eq) (Nat.le_trans (aligned_le (F sc) h)
    (prepared_own (F sc) prep (e := .field (.call f as) m) (.head _)))) (B.callGetter _ _ _ _ _ prep h)
  ordinary sc _ _ _ prep plain _ q := up _ _ (q.elim (fun q => member_site (F sc) (.receiver prep plain q))
    fun ⟨_, ha, q⟩ => member_site (F sc) (.argument prep (.inl plain) ha q)) (B.ordinary _ _ _ _ prep plain _ q)
  ordinaryGetter sc _ _ _ _ prep plain to := up _ _ (Nat.le_trans (Nat.le_of_eq callRet_eq)
    (Nat.le_trans ((F sc).keep _ _ to) (prepared_own (F sc) prep (e := .field _ m) (.head _)))) (B.ordinaryGetter _ _ _ _ _ prep plain to)

omit [FreshNames] in
/-- What a lowered loop hoists costs no more than its condition and its clauses. -/
theorem loopHoists_whole {a : RawLoopSpec} {b : RawExpr} (low : ∀ e ∈ a.exprs ++ [b], wide c e ≤ n) :
    ∀ e ∈ loopHoists a b, wide c e ≤ n := by
  have and (es : List RawExpr) (z) (hz : wide c z ≤ n) (h : ∀ e ∈ es, wide c e ≤ n) : wide c (RawExpr.andAll es z) ≤ n := by
    induction es with
    | nil => exact hz
    | cons e es ih =>
      have := h e (.head _); have := ih fun e he => h e (.tail _ he)
      simp only [RawExpr.andAll, List.foldr_cons, wide] at *; omega
  have clauses (inv : List RawExpr) (hi : ∀ i ∈ inv, i ∈ a.inv ∨ i = .bool true) :
      ∀ e ∈ clauseHoists { a with inv }, wide c e ≤ n := by
    have inn (i) (h : i ∈ inv) : wide c i ≤ n := by
      rcases hi i h with h | rfl
      · exact low _ (by simp [RawLoopSpec.exprs, h])
      · exact Nat.zero_le _
    intro e he
    simp only [clauseHoists, List.mem_append] at he
    rcases he with he | he | he
    · cases inv with
      | nil => cases he
      | cons i is =>
        cases List.mem_singleton.mp he
        refine and _ _ (inn _ ?_) fun e he => inn e (List.dropLast_subset _ he)
        rw [List.getLast?_eq_getLast (List.cons_ne_nil i is)]; exact List.getLast_mem _
    · split at he
      · rename_i ds dec
        exact Nat.le_trans (Nat.le_trans (wide_mem he) (by simp [wide])) (low (.tuple ds) (by simp [RawLoopSpec.exprs, dec]))
      · exact low _ (by simp only [RawLoopSpec.exprs, List.mem_append]; exact .inl (.inr he))
    · exact low _ (by simp only [RawLoopSpec.exprs, List.mem_append]; exact .inl (.inl (.inr he)))
  intro e he; simp only [loopHoists, List.mem_cons] at he
  rcases he with rfl | he
  · exact low _ (by simp)
  · unfold loopNormal at he; split at he
    · exact clauses [.bool true] (by simp) e he
    · exact clauses a.inv (fun _ => .inl) e he

/-- **Every request of what a lowered loop hoists**: its condition and its clauses. The statements of its body are at
`nested`. -/
theorem lowered_loop (F : Fit R D sc) {a a' : RawLoopSpec} {b b' : RawExpr} {ss : List RawStmt}
    (prep : Prepared C sc Γ (.loop a b ss) (.loop a' b' ss)) (he : e ∈ loopHoists a' b') (q : Requests C R e i) :
    cost i ≤ spread D (.stmt (.loop a b ss)) sc :=
  Nat.le_trans (request_le F q) (loopHoists_whole (fun _ h => prepared_own F prep h) e he)
end Sites
/-! ## Call statements -/
section Calls
open StatementNamedCallGeneralOrder StatementComputedCallGeneralOrder
variable {D : ElabScope → String → Nat} {sc : ElabScope} {e e' : RawExpr} {i : Call}
  {R : RawExpr → RawExpr → Prop} {args : List RawExpr}
local notation "W" => wide (D sc)
local notation "cost" => fun i => spread D i sc

omit [FreshNames] in
/-- **The entry of a call statement**: a discarded built-in, or a call of a name, is a call that the statement makes. -/
theorem entry_roots (e : RawExpr) (as : List RawExpr) :
    (∀ es, entryValue (entryBuiltin C (.call e as)) = .eval es → ∀ a ∈ es, a ∈ roots (.call e as)) ∧
    ∀ f xs, entryValue (entryBuiltin C (.call e as)) = .call (.name f) xs → .call f xs ∈ roots (.call e as) := by
  cases e with
  | name f => simp only [entryBuiltin]; split <;> simp only [entryValue] <;> refine ⟨?_, ?_⟩ <;> rintro _ <;> simp_all [roots]
  | field b m =>
    cases b with
    | name x =>
      by_cases h : builtinMember x m = true
      · simp [entryBuiltin, entryValue, roots, h]
      · simp only [entryBuiltin, entryValue, roots, h]; constructor <;> simp <;> split <;> simp_all
    | _ => simp only [entryBuiltin, entryValue, roots]; constructor <;> split <;> simp_all
  | _ => simp [entryBuiltin, entryValue, roots]

omit [FreshNames] in
private theorem order_callee (fs) : (∀ x, (RawExpr.name x).orderNamed fs = .ok (.name x)) ∧
    (∀ x m, (RawExpr.field (.name x) m).orderNamed fs = .ok (.field (.name x) m)) ∧
    ∀ a m e, (RawExpr.field a m).orderNamed fs = .ok e → ∃ a', e = .field a' m :=
  ⟨(orderNamed_leaves fs).2.1, fun _ _ => EntryStatementCalls.order_member, fun _ _ _ => orderNamed_field⟩

omit [FreshNames] in
/-- Putting named arguments in order leaves the call that a call statement makes level. -/
theorem order_roots (F : Fit R D sc) {bs : List RawExpr} (he : e.orderNamed sc.funs = .ok e')
    (ha : args.mapM (RawExpr.orderNamed sc.funs) = .ok bs) :
    ∀ r ∈ roots (.call e' bs), W r ≤ spread D (.stmt (.call e args)) sc := by
  have keep := orderNamed_keep (constructors (c := D sc)) orderTerms sc.funs
  exact most_le.mp (Nat.le_trans (map_roots F.top (order_callee _) keep he ha) (most_wide fun _ => root_le))

/-- The passes after the entry, on a list of arguments. -/
private theorem pass_args (F : Fit R D sc) {xs ys zs : List RawExpr} (hy : xs.mapM (bytesPure C Γ) = .ok ys)
    (hz : ys.mapM (narrowPure C sc.unchecked Γ) = .ok zs) : zs.length = xs.length ∧ wides (D sc) zs ≤ wides (D sc) xs := by
  have := maps_le (bytesPure_keep constructors byteCasts (byteTerms F.free)) hy
  have := maps_le (narrowPure_keep F.free _) hz; omega

/-- What the passes leave of `f(args);`: the call, and a discarded built-in. -/
theorem named_low (F : Fit R D sc) :
    (∀ as, NamedPrepared C sc Γ f args as → W (.call f as) ≤ spread D (.stmt (.call (.name f) args)) sc) ∧
    ∀ e, DiscardPrepared C sc Γ f args e → W e ≤ spread D (.stmt (.call (.name f) args)) sc := by
  have fn := fnPure_keep (C := C) (Γ := Γ) constructors byteCasts (functionTerms F.free)
  have start {bs} (h : args.mapM (RawExpr.orderNamed sc.funs) = .ok bs) := order_roots F ((order_callee _).1 f) h _ (.head _)
  constructor
  · rintro as ⟨ordered, typed, widened, _, h₁, h₂, h₃, h₄⟩
    refine Nat.le_trans ?_ (start h₁); have := pass_args F h₃ h₄
    refine Nat.le_trans (call_le (Nat.le_refl _) (Nat.le_of_eq this.1) this.2) ?_
    unfold fnArgs at h₂; split at h₂
    · obtain rfl := eq_of_beq ‹_›; obtain ⟨v, hv, h₂⟩ := bind_ok h₂; obtain ⟨xs, rfl⟩ := EntryStatementCalls.fnPure_value hv
      cases h₂; exact fn _ _ hv
    · have := maps_le fn h₂; exact call_le (Nat.le_refl _) (Nat.le_of_eq this.1) this.2
  · rintro e ⟨_, _, _, _, h₁, h₂, h₃, h₄⟩
    exact Nat.le_trans (narrowPure_keep F.free _ _ _ h₄) (Nat.le_trans
      (bytesPure_keep constructors byteCasts (byteTerms F.free) _ _ h₃) (Nat.le_trans (fn _ _ h₂) (start h₁)))

/-- What they leave of `e(args);` at a callee that is no name: a receiver put first is no new argument, since the call
`#callValue(e, args)` is counted at the statement. -/
theorem computed_low (F : Fit R D sc) :
    (∀ es es', PreparedCall C sc Γ (.call e args) (.eval es) (.eval es') → ∀ a ∈ es', W a ≤ spread D (.stmt (.call e args)) sc) ∧
    ∀ as as', PreparedCall C sc Γ (.call e args) (.call (.name callValueName) as) (.call (.name callValueName) as') →
      W (.call callValueName as') ≤ spread D (.stmt (.call e args)) sc := by
  have fn := fnPure_keep (C := C) (Γ := Γ) constructors byteCasts (functionTerms F.free)
  constructor <;> rintro as as' ⟨_, _, _, _, _, _, h₁, path, h₂, h₃, h₄⟩ <;>
    obtain ⟨e', he, h₁⟩ := bind_ok h₁ <;> obtain ⟨args', ha, h₁⟩ := bind_ok h₁ <;> cases h₁ <;>
    have low := order_roots F he ha
  · obtain ⟨h₂, _⟩ := lift_ok (sc := sc) h₂
    obtain ⟨_, k₂, eq⟩ := bind_ok h₂; cases eq; obtain ⟨_, h₃, eq⟩ := bind_ok h₃; cases eq
    obtain ⟨_, k₃, eq⟩ := bind_ok h₃; cases eq; obtain ⟨_, k₄, eq⟩ := bind_ok h₄; cases eq
    exact wides_le.mp (Nat.le_trans (pass_args F k₃ k₄).2 (Nat.le_trans (maps_le fn k₂).2
      (wides_le.mpr fun a ha => low a ((entry_roots _ _).1 _ path a ha))))
  · refine Nat.le_trans ?_ (low _ ((entry_roots _ _).2 _ _ path))
    unfold entryFn at h₂; simp only [beq_self_eq_true, if_true] at h₂
    change ((ElabM.lift (fnPure C Γ (.call callValueName as)) >>= fun v =>
      match v with
      | .call _ xs => pure (.call (.name callValueName) xs)
      | _ => pure (.call (.name callValueName) as)) : ElabM RawStmt) sc _ _ = _ at h₂
    cases hv : fnPure C Γ (.call callValueName as) with
    | error _ => rw [hv] at h₂; cases h₂
    | ok v =>
      obtain ⟨xs, rfl⟩ := EntryStatementCalls.fnPure_value hv
      rw [hv] at h₂; cases h₂; obtain ⟨_, h₃, eq⟩ := bind_ok h₃; cases eq
      simp only [RawStmt.mapExprsM, (bytesPure_other C Γ).2.1, pure_bind] at h₃
      obtain ⟨_, k₃, eq⟩ := bind_ok h₃; cases eq
      simp only [RawStmt.mapExprsM, (narrowPure_other C _ Γ).2.1, pure_bind] at h₄
      obtain ⟨_, k₄, eq⟩ := bind_ok h₄; cases eq
      have := pass_args F k₃ k₄
      exact Nat.le_trans (call_le (Nat.le_refl _) (Nat.le_of_eq this.1) this.2) (fn _ _ hv)

/-- **`f(args);`**: every request that `EntryStatementCalls.NamedSite` lists, the late copy among them. These are what
`StatementNamedCallGeneralOrder.Comparisons` compares. -/
theorem named_site (F : Fit R D sc) (h : EntryStatementCalls.NamedSite C R f args sc Γ i) :
    cost i ≤ spread D (.stmt (.call (.name f) args)) sc := by
  have ⟨low, eval⟩ := named_low (C := C) (Γ := Γ) (f := f) (args := args) F
  cases h with
  | discard prep q => exact Nat.le_trans (request_le F q) (eval _ prep)
  | builtin prep _ _ q => exact Nat.le_trans (request_le F q) (low _ prep)
  | modular prep _ _ _ q => exact Nat.le_trans (request_le F q) (Nat.le_trans (by simp only [wide, wides]; omega) (low _ prep))
  | argument prep _ ha q => exact Nat.le_trans (request_le F q) (Nat.le_trans (Nat.le_trans (wide_mem ha) args_le) (low _ prep))
  | lateCopy => exact Nat.le_trans (Nat.le_of_eq lateCopy_free) (Nat.zero_le _)
  | callRet prep _ _ h len => exact Nat.le_trans (Nat.le_of_eq callRet_eq) (Nat.le_trans (call_prepared F len h) (low _ prep))

/-- **`e(args);` at a callee that is no name**: the requests of a discarded built-in member, of an argument, and the
`.callRet` on aligned arguments, as production returns them where `R` holds
of what hoisting returns (`TailCodings.aligned_of_outputs`). With `lateCopy_free` these
are what `StatementComputedCallGeneralOrder.Comparisons` compares. -/
theorem computed_site (F : Fit R D sc) :
    (∀ es es', PreparedCall C sc Γ (.call e args) (.eval es) (.eval es') → ∀ a ∈ es', ∀ i, Requests C R a i →
      cost i ≤ spread D (.stmt (.call e args)) sc) ∧
    ∀ as as', PreparedCall C sc Γ (.call e args) (.call (.name callValueName) as) (.call (.name callValueName) as') →
      (∀ a ∈ as', ∀ i, Requests C R a i → cost i ≤ spread D (.stmt (.call e args)) sc) ∧
      ∀ bs, Aligned R as' bs →
        cost (.callRet callValueName bs none 256 false false false false) ≤ spread D (.stmt (.call e args)) sc :=
  ⟨fun _ _ prep a ha _ q => Nat.le_trans (request_le F q) ((computed_low F).1 _ _ prep a ha), fun _ _ prep =>
    have low := (computed_low F).2 _ _ prep
    ⟨fun _ ha _ q => Nat.le_trans (request_le F q) (Nat.le_trans (Nat.le_trans (wide_mem ha) args_le) low),
      fun _ h => Nat.le_trans (Nat.le_of_eq callRet_eq) (Nat.le_trans (aligned_le F h) low)⟩⟩
end Calls
/-! ## `require`, `revert`, `try`, sends and tuples -/
section Rest
open TryDecreases (SimpleRaw)
variable {D : ElabScope → String → Nat} {sc : ElabScope} {s : RawStmt} {i : Call} {e : RawExpr}
  {R : RawExpr → RawExpr → Prop} {args : List RawExpr}
local notation "W" => wide (D sc)
local notation "cost" => fun i => spread D i sc

/-- **`revert m;` and `require(c, m);`**: the requests of the own expressions, the holders and the generated reverts, where
the charge ignores `top`. -/
theorem own_sites (F : ∀ sc, Fit R D sc) (same : ∀ sc, D {sc with top := false} = D sc) (S : RawStmt → Prop) :
    StatementOwnNested.Sites C R S fun i sc s parent => spread D i sc ≤ spread D (.stmt s) parent where
  own s s' Γ sc _ prep e he _ r hr := by
    rw [hoist_eq]; exact Nat.le_trans (StatementCodings.requests_le conditions e r hr) (prepared_own (F sc) prep he)
  hoistOwn s s' Γ sc _ _ prep e he i q := prepared_request (F sc) prep he q
  message c m sc := leaf_le rfl rfl nofun
  reason c c' m m' Γ sc prep _ := leaf_le rfl rfl (List.forall_mem_singleton.mpr
    (same sc ▸ prepared_own (F sc) prep (.tail _ (.head _))))
  data w hw m m' v x Γ sc _ prep out := leaf_le rfl rfl (List.forall_mem_singleton.mpr
    (Nat.le_trans ((F sc).keep _ _ out) (prepared_own (F sc) prep (by rcases hw with rfl | rfl <;> exact .head _))))
  held c c' m m' v x Γ sc _ prep out := leaf_le rfl rfl (List.forall_mem_singleton.mpr
    (Nat.le_trans ((F sc).keep _ _ out) (prepared_own (F sc) prep (.tail _ (.head _)))))
  read c m x sc _ := leaf_le rfl rfl (List.forall_mem_singleton.mpr (Nat.zero_le _))

omit [FreshNames] in
theorem widened_le [FreshNames] {Δ : ECtx} (run : Widened C Δ f as bs) : wides c bs ≤ wides c as ∧ (as.length = 1 → bs.length ≤ 1) := by
  unfold Widened at run; split at run
  · exact run ▸ ⟨Nat.le_refl _, fun h => Nat.le_of_eq h⟩
  rename_i d _
  have zip : ∀ z ∈ d.params.zip as, wide c z.2 ≤ wides c as := fun _ hz => wide_mem (List.of_mem_zip hz).2
  have len : (d.params.zip as).length ≤ as.length := by rw [List.length_zip]; exact Nat.min_le_right _ _
  generalize d.params.zip as = zs at run zip len
  suffices bs.length = zs.length ∧ ∀ b ∈ bs, wide c b ≤ wides c as from ⟨wides_le.mpr this.2, fun h => by omega⟩
  clear len
  induction zs generalizing bs with
  | nil => cases run; exact ⟨rfl, nofun⟩
  | cons z zs ih =>
    rw [List.mapM_cons] at run; obtain ⟨b, head, run⟩ := bind_ok run; obtain ⟨bs, tail, ⟨⟩⟩ := bind_ok run
    have ⟨l, t⟩ := ih tail fun y hy => zip y (.tail _ hy)
    exact ⟨by simp [l], List.forall_mem_cons.mpr ⟨Nat.le_trans (toBytesAt_keep byteCasts _ _ _ _ head) (zip z (.head _)), t⟩⟩

/-- **`revert f(as);`**: the requests of its arguments. -/
theorem revert_argument (F : Fit R D sc) (h : ErrorArgs C sc Γ f as bs) {b : RawExpr} (hb : b ∈ bs) (q : Requests C R b i) :
    cost i ≤ spread D (.stmt (.revertErr f as)) sc := by
  obtain ⟨as₁, as₂, s₂, s₃, order, widen, fn, bytes, narrow⟩ := h
  have first := (PassCodings.mapExprsM_kept (orderNamed_keep (constructors (c := D sc)) orderTerms sc.funs) order).2
  have rest := (rest_kept F.free fn bytes narrow).2
  have := (widened_le (c := D sc) widen).1
  have own : wides (D sc) as ≤ spread D (.stmt (.revertErr f as)) sc := wides_le.mpr fun a ha => own_le (s := .revertErr f as) ha
  simp only [RawStmt.exprs, ← wides_most] at first rest
  have := wide_mem (c := D sc) hb; have := request_le F q; omega

/-- What `require(c, f(as));` is lowered to, and each statement of its branches. -/
private theorem lowered_le {b : RawExpr} {st : ECtx × Nat}
    (free : lookupBy f C.errors = none → 2 ≤ as.length → D sc f = 0) (h : Lowered C sc st b f as s) :
    (∀ e ∈ s.exprs, W e ≤ spread D (.stmt (.requireErr b f as)) sc) ∧
      ∀ t ∈ s.blocks, ∀ r ∈ t, spread D (.stmt r) sc ≤ spread D (.stmt (.requireErr b f as)) sc := by
  obtain ⟨b', as', bs, _, _, order, run, last⟩ := h
  have own : max (W b) (wides (D sc) as) ≤ spread D (.stmt (.requireErr b f as)) sc :=
    (wides_le (as := b :: as)).mpr fun a ha => own_le (s := .requireErr b f as) ha
  have widen := (widen_ok run).1
  have keep := orderNamed_keep (constructors (c := D sc)) orderTerms sc.funs
  obtain ⟨b₁, hb, order⟩ := bind_ok order; obtain ⟨as₁, ha, order⟩ := bind_ok order; cases order
  have := keep _ _ hb; have ⟨len, _⟩ := maps_le keep ha; have := (widened_le (c := D sc) widen).1
  generalize spread D (.stmt (.requireErr b f as)) sc = N at *
  have low : ∀ x ∈ bs, W x ≤ N := wides_le.mp (by omega)
  rcases last with ⟨none, rfl⟩ | ⟨_, total, _, _, _, rfl⟩
  · refine ⟨List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_singleton.mpr ?_⟩, nofun⟩
    unfold Widened at widen; rw [none] at widen; subst widen
    have := free none; simp only [wide]; split <;> omega
  · have ev : spread D (.stmt (.eval bs)) sc ≤ N := leaf_le rfl rfl low
    have rv : spread D (.stmt (.revertErr f bs)) sc ≤ N := leaf_le rfl rfl low
    have re : spread D (.stmt .revert) sc ≤ N := leaf_le rfl rfl nofun
    unfold RawStmt.requireWith
    repeat' split
    all_goals
      simp only [RawStmt.exprs, RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, *]
      try omega

/-- **`require(c, f(as));`**, where `f` is a custom error, has at most one argument or is not charged, and the charge
ignores `top`: the bounds pass from an order `p` to an order `p'` that keeps the comparisons of `p` where the
component does not rise. -/
theorem require_lift {α β : Type} [WellFoundedRelation α] [WellFoundedRelation β] {p : Call → ElabScope → α}
    {p' : Call → ElabScope → β} (F : Fit R D sc) (same : D {sc with top := false} = D sc) {b : RawExpr} {st : ECtx × Nat}
    (free : lookupBy f C.errors = none → 2 ≤ as.length → D sc f = 0)
    (up : ∀ i sc', spread D i sc' ≤ spread D (.stmt (.requireErr b f as)) sc →
      WellFoundedRelation.rel (p i sc') (p (.stmt (.requireErr b f as)) sc) →
      WellFoundedRelation.rel (p' i sc') (p' (.stmt (.requireErr b f as)) sc))
    (B : StatementRequireErrorGeneralOrder.Bounds C R p b f as sc st) :
    StatementRequireErrorGeneralOrder.Bounds C R p' b f as sc st := by
  have own {s s'} (h : Lowered C sc st b f as s) (prep : StatementRequireErrorGeneralOrder.Prepared C sc st.1 s s') :
      (∀ e ∈ s'.exprs, W e ≤ spread D (.stmt (.requireErr b f as)) sc) ∧
        ∀ t ∈ s'.blocks, ∀ r ∈ t, spread D (.stmt r) sc ≤ spread D (.stmt (.requireErr b f as)) sc := by
    obtain ⟨_, _, fn, bytes, narrow⟩ := prep; have kept := rest_kept F.free fn bytes narrow
    have low := lowered_le free h
    exact ⟨most_le.mp (Nat.le_trans kept.2 (most_le.mpr low.1)), kept.1 ▸ low.2⟩
  have down {t} (h : spread D (.stmt t) sc ≤ spread D (.stmt (.requireErr b f as)) sc) :
      spread D (.stmt t) {sc with top := false} ≤ spread D (.stmt (.requireErr b f as)) sc := by simpa only [spread, same] using h
  exact ⟨fun h prep ha q => up _ _ (Nat.le_trans (request_le F q) ((own h prep).1 _ ha)) (B.hoist h prep ha q),
    fun h prep ht => up _ _ (down (ht.elim ((own h prep).2 _ (.head _) _) ((own h prep).2 _ (.tail _ (.head _)) _))) (B.branch h prep ht),
    fun h prep lit => up _ _ (down (leaf_le rfl rfl (List.forall_mem_singleton.mpr ((own h prep).1 _ (.tail _ (.head _)))))) (B.literal h prep lit),
    fun x h prep none out => up _ _ (leaf_le rfl rfl (List.forall_mem_singleton.mpr
      (Nat.le_trans (F.keep _ _ out) ((own h prep).1 _ (.tail _ (.head _)))))) (B.holder x h prep none out),
    fun x h prep none => up _ _ (down (leaf_le rfl rfl (List.forall_mem_singleton.mpr (Nat.zero_le _)))) (B.read x h prep none)⟩

/-- **`try`**, for a `g` that is not charged. Only the self call `this.g(args)` uses that premise. -/
theorem try_le (F : Fit R D sc) (same : D {sc with top := false} = D sc) {g : String} (self : D sc g = 0)
    {rets : List (RawTy × String)} {ok err pnc other : List RawStmt} {code : Option String} {sc' : ElabScope}
    (h : TryPushPaymentCharges.TryRequest C R e g args rets ok err code pnc other sc i sc') :
    spread D i sc' ≤ spread D (.stmt (.tryCall e g args rets ok err code pnc other)) sc := by
  have clause {b t} (hb : b ∈ [ok, err, pnc, other]) (ht : t ∈ b) {sc'} (eq : D sc' = D sc) :=
    nested (D := D) (s := .tryCall e g args rets ok err code pnc other) (sc := sc) hb ht eq
  cases h with
  | operand prep ha q => exact prepared_request F prep ha q
  | @attempt raw _ _ _ _ simple =>
    have : wides (D sc) raw ≤ 0 := wides_le.mpr fun a ha => by
      have := simple a ha; unfold SimpleRaw at this
      split at this <;> first | contradiction | simp [wide]
    rw [callRet_eq]; simp only [wide, self]; simp; omega
  | check h =>
    refine leaf_le (by cases h <;> rfl) (by cases h <;> rfl) ?_
    cases h <;> (try unfold inTyCond) <;> (try split) <;> simp [RawStmt.exprs, wide]
  | own h =>
    rcases h with h | ⟨_, h⟩
    · exact clause (.head _) h rfl
    · exact clause (.tail _ (.tail _ (.head _))) h rfl
  | clause h =>
    rcases h with h | h | h
    · exact clause (.tail _ (.head _)) h same
    · exact clause (.tail _ (.tail _ (.head _))) h same
    · exact clause (.tail _ (.tail _ (.tail _ (.head _)))) h same
  | binder => exact leaf_le rfl rfl nofun

/-- **A send that forwards all gas**: the writes of its flag, and the body of `receive`, at readers with the same charges; its
operands are at `prepared_request`. A declared
flag must be a name, since the statement does not count another one. -/
theorem send_le (F : Fit R D sc) {T : Option RawTy} {x r a x' r' a' : RawExpr}
    (prep : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true)) :
    ((∀ U, T = some U → ∃ y, x' = .name y) → ∀ sc', D sc' = D sc → ∀ b,
      spread D (.stmt (.assign x' (.bool b))) sc' ≤ spread D (.stmt (.send T x r a true)) sc) ∧
    ∀ v, R a' v → ∀ sc', D sc' = D sc →
      spread D (.callRet "receive" [v] none 256 true false false true) sc' ≤ spread D (.stmt (.send T x r a true)) sc := by
  refine ⟨fun flag sc' eq b => ?_, fun v out sc' eq => ?_⟩
  · cases T with
    | none => exact leaf_le rfl rfl (by simpa [RawStmt.exprs, eq, wide] using prepared_own F prep (.head _))
    | some U => obtain ⟨y, rfl⟩ := flag U rfl; exact leaf_le rfl rfl (by simp [RawStmt.exprs, wide])
  · rw [callRet_eq, eq]
    refine Nat.le_trans ?_ (prepared_own F prep (e := a') (by cases T <;> simp [RawStmt.exprs]))
    simpa [wide, wides] using F.keep _ _ out

/-- **Tuple assignments and declarations** at the requests in `EntryStatementTuples.Reached`, which are all where the right
side does not decode (`EntryStatementTuples.selected`). -/
theorem tuple_le (F : Fit R D sc) (plain : Plain D sc) (h : EntryStatementTuples.Reached C R sc Γ s i) :
    cost i ≤ spread D (.stmt s) sc := by
  cases h with
  | declare => exact leaf_le rfl rfl nofun
  | @request s' d ts r _ prep to q =>
    have right : W r ≤ spread D (.stmt s) sc := prepared_own F prep (by cases to <;> simp [RawStmt.exprs])
    have target t (ht : some t ∈ ts) : W t ≤ spread D (.stmt s) sc := by
      cases to with
      | assign => exact prepared_own F prep (by simp [RawStmt.exprs, ht])
      | decl vs =>
        obtain ⟨v, _, eq⟩ := List.mem_map.mp ht
        cases v <;> cases eq; exact Nat.zero_le _
    have arg {f as a} (eq : r = .call f as) (ha : a ∈ as) : W a ≤ spread D (.stmt s) sc :=
      Nat.le_trans (Nat.le_trans (wide_mem ha) args_le) (eq ▸ right)
    have rests {f as h ty rest} (eq : r = .call f as) (k : EntryStatementTuples.Runs C sc f as h ty rest) :
        ∀ a ∈ rest, W a ≤ spread D (.stmt s) sc := fun a m => arg eq (by cases k <;> first | exact m | exact .tail _ m)
    have captured {h ty ps rest pre tag as} (low : ∀ a ∈ rest, W a ≤ spread D (.stmt s) sc)
        (run : ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps rest) (pre, tag, as)) :=
      CallArm.shape_captures (dispatchCaptures_shape C sc _ ty ps rest _ run) (W · ≤ spread D (.stmt s) sc)
        (Nat.zero_le _) low fun _ => Nat.zero_le _
    cases q with
    | ternary c a b =>
      simp only [wide] at right
      refine stmt_le.mpr ⟨by simp [RawStmt.exprs]; omega, nofun, ?_⟩
      simp only [RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      constructor <;> refine leaf_le rfl rfl ?_ <;>
        simp only [RawStmt.exprs, List.mem_append, List.mem_filterMap, id, exists_eq_right, List.mem_singleton] <;>
        rintro e (he | rfl) <;> first | exact target e he | omega
    | component h =>
      have part {t e} (m : (t, e) ∈ ts.zip _) : W e ≤ _ := Nat.le_trans (wide_mem (List.of_mem_zip m).2) right
      cases h <;> first
        | exact leaf_le rfl rfl (List.forall_mem_singleton.mpr (part ‹_›))
        | exact leaf_le rfl rfl (List.forall_mem_cons.mpr ⟨target _ (List.of_mem_zip ‹_›).1,
            List.forall_mem_singleton.mpr (by first | exact part ‹_› | exact Nat.zero_le _)⟩)
    | callee => exact leaf_le rfl rfl (List.forall_mem_singleton.mpr (arg rfl (.head _)))
    | capture k _ run m =>
      obtain ⟨e, T, y, he, rfl | rfl | rfl⟩ := (captured (rests rfl k) run).1 _ m <;>
        exact leaf_le rfl rfl (List.forall_mem_singleton.mpr he)
    | @chain _ _ _ _ _ _ _ _ _ _ as k _ scan run =>
      refine chain_le (w := fun g => .tupleAssign ts (.call g as)) (captured (rests rfl k) run).2
        (fail_free F (by unfold StatementTupleDispatch.failure; split <;> simp [CallArm.panicRevert])) _ fun g hg => ?_
      have zero : wides (D sc) as ≤ 0 := wides_le.mpr fun a ha => by
        obtain ⟨x, rfl⟩ := (dispatchCaptures_shape C sc _ _ _ _ _ run).bounds.1 a ha; exact Nat.zero_le _
      refine leaf_le rfl rfl ?_
      simp only [RawStmt.exprs, List.mem_append, List.mem_filterMap, id, exists_eq_right, List.mem_singleton]
      rintro e (he | rfl)
      · exact target e he
      · simp only [wide, plain _ ((CallArm.internalCandidates_out C scan).2 g hg)]; simp; omega
    | operand _ ha q => exact Nat.le_trans (request_le F q) (arg rfl ha)
    | lateCopy => exact Nat.le_trans (Nat.le_of_eq lateCopy_free) (Nat.zero_le _)
    | result _ h len =>
      exact Nat.le_trans (Nat.le_of_eq callRet_eq) (Nat.le_trans (call_prepared F (Nat.le_of_eq len) h) right)
    | write x _ ht => exact leaf_le rfl rfl (by simpa [RawStmt.exprs, wide] using target _ ht)

omit [FreshNames] in
private theorem decode_le (decode : D sc abiDecodeName ≤ D sc "abi.decode") {d : RawExpr} {ts : List RawExpr} (x : String) :
    (∀ vs, ∀ s ∈ StatementAbiDecodeTuples.decodeDecls C x vs d ts, spread D (.stmt s) sc ≤ W (.call "abi.decode" [d, .tuple ts])) ∧
    ∀ ls, (∀ l, some l ∈ ls → W l ≤ n) → W (.call "abi.decode" [d, .tuple ts]) ≤ n →
      ∀ s ∈ StatementAbiDecodeTuples.decodeAssigns C x ls d ts, spread D (.stmt s) sc ≤ n := by
  have data : ∀ s ∈ (if d.isSliceView then [] else [RawStmt.declMemory (.named "bytes") x (some d)]),
      spread D (.stmt s) sc ≤ W (.call "abi.decode" [d, .tuple ts]) := by
    split
    · exact nofun
    · exact List.forall_mem_singleton.mpr (leaf_le rfl rfl (List.forall_mem_singleton.mpr (by simp only [wide, wides]; omega)))
  have one i : W ((abiDecodeHeads C x ts (if d.isSliceView then d else .name x)).2 i) ≤ W (.call "abi.decode" [d, .tuple ts]) := by
    have type : W ts[i]! ≤ wides (D sc) ts := by
      by_cases h : i < ts.length
      · rw [getElem!_pos ts i h]; exact wide_mem (List.getElem_mem h)
      · rw [getElem!_neg ts i h]; exact Nat.zero_le _
    have view : W (if d.isSliceView then d else .name x) ≤ W d := by split <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
    simp only [abiDecodeHeads, wide, wides]; generalize ts[i]! = z at type ⊢; simp; omega
  refine ⟨fun vs s hs => ?_, fun ls left low s hs => ?_⟩ <;> rcases List.mem_append.mp hs with hs | hs
  · exact data s hs
  · obtain ⟨⟨v, i⟩, _, eq⟩ := List.mem_filterMap.mp hs
    obtain ⟨⟨T, y⟩, _, rfl⟩ := Option.map_eq_some_iff.mp eq
    have o := one i; dsimp only; generalize (abiDecodeHeads C x ts _).2 i = z at o ⊢; repeat' split
    all_goals exact leaf_le rfl rfl (List.forall_mem_singleton.mpr o)
  · exact Nat.le_trans (data s hs) low
  · obtain ⟨⟨l, i⟩, hl, eq⟩ := List.mem_filterMap.mp hs
    obtain ⟨l, rfl, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact leaf_le rfl rfl (List.forall_mem_cons.mpr ⟨left l (List.fst_mem_of_mem_zipIdx hl),
      List.forall_mem_singleton.mpr (Nat.le_trans (one i) low)⟩)

/-- **A tuple that decodes**: the capture of the data, and the declaration or assignment of each component, in the form of the premises
of `StatementAbiDecodeTuples.tupleDecl` and `tupleAssign`, where `#abiDecode` costs no more than `abi.decode`. -/
theorem decode_tuple (F : Fit R D sc) (decode : D sc abiDecodeName ≤ D sc "abi.decode") {r r₁ d : RawExpr} {ts : List RawExpr} (x : String) :
    (∀ vs, r.orderNamed sc.funs = .ok r₁ → fnPure C Γ r₁ = .ok (.call "abi.decode" [d, .tuple ts]) →
      ∀ s ∈ StatementAbiDecodeTuples.decodeDecls C x vs d ts, spread D (.stmt s) sc ≤ spread D (.stmt (.tupleDecl vs r)) sc) ∧
    ∀ ls ls₁ ls₂, (RawStmt.tupleAssign ls r).mapExprsM (·.orderNamed sc.funs) = .ok (.tupleAssign ls₁ r₁) →
      (RawStmt.tupleAssign ls₁ r₁).mapExprsM (fnPure C Γ) = .ok (.tupleAssign ls₂ (.call "abi.decode" [d, .tuple ts])) →
      ∀ s ∈ StatementAbiDecodeTuples.decodeAssigns C x ls₂ d ts, spread D (.stmt s) sc ≤ spread D (.stmt (.tupleAssign ls r)) sc := by
  have order := orderNamed_keep (constructors (c := D sc)) orderTerms sc.funs
  have fn := fnPure_keep (C := C) (Γ := Γ) constructors byteCasts (functionTerms F.free)
  refine ⟨fun vs h₁ h₂ s hs => Nat.le_trans ((decode_le (n := 0) decode x).1 vs s hs)
    (Nat.le_trans (fn _ _ h₂) (Nat.le_trans (order _ _ h₁) (own_le (.head _)))), fun ls ls₁ ls₂ h₁ h₂ s hs => ?_⟩
  have low := most_le.mp (Nat.le_trans (PassCodings.mapExprsM_kept fn h₂).2 (Nat.le_trans (PassCodings.mapExprsM_kept order h₁).2
    (most_wide fun _ he => own_le (D := D) (sc := sc) (s := .tupleAssign ls r) he)))
  exact (decode_le decode x).2 ls₂ (fun l hl => low l (by simp [RawStmt.exprs, hl])) (low _ (by simp [RawStmt.exprs])) s hs

omit [FreshNames] in
/-- **A tuple that decodes a slice**, resumed on the opened view: `abi.decode` on the view costs no more than `#sliceDecode`.
What the resumed statement asks for is at `decode_tuple`, or `tuple_le` where `abi.decode` is declared or the
arguments have another shape, under their premises. The statements that open the view are not compared. -/
theorem slice_resume (decode : D sc "abi.decode" ≤ D sc "#sliceDecode") (view₀ : D sc sliceViewName = 0) {tuple : RawExpr → RawStmt}
    (form : (∃ vs, tuple = .tupleDecl vs) ∨ ∃ ls, tuple = .tupleAssign ls) {x : String} {view : RawExpr} {v : SliceView}
    {pre : List RawStmt} (opened : inlineSliceOpen x view = .ok (v, pre)) (rest : List RawExpr) :
    spread D (.stmt (StatementSliceTuplesGeneralOrder.resumed tuple rest v)) sc ≤
      spread D (.stmt (tuple (.call "#sliceDecode" (view :: rest)))) sc := by
  have ends : W v.off ≤ W view ∧ W v.fin ≤ W view := by
    rcases ElabCallHeight.inlineSliceOpen_cases x view v pre opened with ⟨rfl, _⟩ | ⟨b, i, j, rfl⟩
    · simp only [wide, wides]; omega
    · have ⟨a, b⟩ := ElabSliceOpen.inlineSliceOpen_raw_atoms x b i j v pre opened
      have free {e} (h : ElabSliceOpen.BoundAtom e) : W e = 0 := by
        unfold ElabSliceOpen.BoundAtom at h; split at h <;> first | rfl | cases h
      rw [free a, free b]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have len : W v.len ≤ W view := by
    unfold SliceView.len sliceSub; split <;> first | exact ends.2 | exact Nat.zero_le _ | (simp only [wide]; omega)
  have low : W (.call "abi.decode" (.call sliceViewName [.name v.base, v.off, v.len] :: rest)) ≤
      W (.call "#sliceDecode" (view :: rest)) := call_le decode (by simp) (by simp only [wide, wides, view₀]; simp; omega)
  rcases form with ⟨vs, rfl⟩ | ⟨ls, rfl⟩ <;> refine leaf_le rfl rfl fun e he => ?_
  · cases List.mem_singleton.mp he; exact Nat.le_trans low (own_le (.head _))
  · rcases List.mem_append.mp he with he | he
    · exact own_le (List.mem_append_left _ he)
    · cases List.mem_singleton.mp he; exact Nat.le_trans low (own_le (List.mem_append_right _ (.head _)))
end Rest
/-! ## The reserved charge -/
section Reserved
open OutputCodings (count) open EntryEnumNames (repaired reservedV2_le_one wide_le insert)
open DecodeDeclaredSlice (leadV2 leadingV2 leadV2_other) open EntryStatementValue (entryValue valueAt withErrors errorRoots Base Quiet)
open StatementLexLift renaming pair → lex
variable {sc : ElabScope} {R : RawExpr → RawExpr → Prop}

omit [FreshNames] in
theorem reserved_meets : EntryStatementSend.Meets reservedV2 :=
  EntryStatementSend.meets_charge (K := fun _ => (· = callValueName)) 1 EntryStatementSend.meets_lead
    (fun _ _ w => by rintro rfl; exact DispatchReserve.callable_written _ w (.inl rfl)) (fun _ _ => rfl) fun _ => rfl

omit [FreshNames] in
/-- **The conditions hold at `reservedV2`**, for outputs that count nothing, as those of every measured knot
(`EntryEnumNames.outputs`). -/
theorem reserved_fit (zero : ∀ e a, R e a → count (reservedV2 sc) a = 0) : Fit R reservedV2 sc where
  free := reserved_meets.free sc
  top f := by
    have := reservedV2_le_one sc f
    rw [show reservedV2 sc callValueName = _ from if_pos rfl]; omega
  keep e a r := by have := wide_le (c := reservedV2 sc) a; have := zero e a r; omega

omit [FreshNames] in
/-- **No function in scope is charged**, unless one is named `#callValue` or `#sliceDecode`. -/
theorem reserved_plain (names : ∀ g ∈ [callValueName, "#sliceDecode"], sc.funs.any (·.1 == g) = false) : Plain reservedV2 sc := by
  intro g declared
  have out g' (h : g' ∈ [callValueName, "#sliceDecode"]) : g ≠ g' := by rintro rfl; rw [names _ h] at declared; cases declared
  have off : sc.funs.all (·.1 != g) = false := by simpa using declared
  rw [reservedV2, charge, if_neg (out _ (.head _)), leadV2, SliceCodings.settled, if_neg (out _ (.tail _ (.head _))),
    PassCodings.codingIn, CallCodings.coding, off, Bool.and_false]; rfl

omit [FreshNames] in
/-- The charge is the same in a branch, under `unchecked` or `checked`, and in the body of `receive`. -/
theorem reserved_reader (d : FunDecl) : reservedV2 {sc with top := false} = reservedV2 sc ∧
    (∀ u m, reservedV2 {sc with unchecked := u, overflow := m} = reservedV2 sc) ∧
    reservedV2 (receiveReader d sc) = reservedV2 sc :=
  ⟨reserved_meets.branch sc, fun _ _ => rfl, reserved_meets.receive sc d⟩

omit [FreshNames] in
/-- The premises of `slice_resume`, and that of `decode_tuple` where no function is named `abi.decode`. -/
theorem reserved_slice : reservedV2 sc "abi.decode" ≤ reservedV2 sc "#sliceDecode" ∧ reservedV2 sc sliceViewName = 0 ∧
    (DecodeLexLift.Undeclared sc "abi.decode" → reservedV2 sc abiDecodeName ≤ reservedV2 sc "abi.decode") := by
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) (DecodeDeclaredSlice.slice_charges sc).decode, ?_, fun free => by rw [EntryEnumNames.charged_one (f := "abi.decode") (by decide) free]; exact reservedV2_le_one ..⟩
  rw [reservedV2, charge, if_neg (by decide), leadV2_other (by decide), LeadingCount.lead_other (by decide)]

omit [FreshNames] in
private theorem nat_rel (a b : Nat) : InvImage WellFoundedRelation.rel sizeOf a b ↔ a < b := Iff.rfl

/-! ## Where the component rises -/
/-- `abi.encode(x).length == 0`. -/
abbrev empty : RawExpr := .binop .eqB (.field (.call "abi.encode" [.name "x"]) "length") (.num 0)
/-- The arguments of `string.concat(a, b)`. -/
abbrev pair : List RawExpr := [.name "a", .name "b"]

omit [FreshNames] in
/-- **The component rises at `require(abi.encode(x).length == 0, string.concat(a, b));`** from the statement to the hoist of its reason,
while the leading count ties, so the hoist is not below the statement at the repaired rank, whatever stands after the component. No function may be
named `abi.encode` or `string.concat`. -/
theorem require_rises {B : ElabScope → DispatchReserve.Scheme} {q : Call → ElabScope → Nat}
    (free : ∀ f ∈ ["abi.encode", "string.concat"], DecodeLexLift.Undeclared sc f) :
    DispatchReserve.value leadingV2 (.hoist (.call "string.concat" pair)) sc =
      DispatchReserve.value leadingV2 (.stmt (.requireErr empty "string.concat" pair)) sc ∧
    spread reservedV2 (.stmt (.requireErr empty "string.concat" pair)) sc < spread reservedV2 (.hoist (.call "string.concat" pair)) sc ∧
    ¬ WellFoundedRelation.rel (repaired leadingV2 (spread reservedV2) B q (.hoist (.call "string.concat" pair)) sc)
      (repaired leadingV2 (spread reservedV2) B q (.stmt (.requireErr empty "string.concat" pair)) sc) := by
  have one f (h : f ∈ ["abi.encode", "string.concat"]) : reservedV2 sc f = 1 := EntryEnumNames.charged_one
    ((by decide : ∀ f ∈ ["abi.encode", "string.concat"], f ∈ callValueName :: CallCodings.coders) f h)
    (by rw [if_neg ((by decide : ∀ f ∈ ["abi.encode", "string.concat"], f ≠ "#sliceDecode") f h)]; exact free f h)
  have lead : DispatchReserve.value leadingV2 (.hoist (.call "string.concat" pair)) sc =
      DispatchReserve.value leadingV2 (.stmt (.requireErr empty "string.concat" pair)) sc := by
    have w : (leadingV2 sc).w = OutputCodings.callWeights (reservedV2 sc) := rfl
    have u : (leadingV2 sc).unit = 0 := rfl
    simp [DispatchReserve.value, DispatchReserve.Scheme.weight, RawStmt.flatMapDeep_eq, RawStmt.exprs, RawStmt.blocks, roots, most,
      peak, exprPotential, exprPotentials, w, u, OutputCodings.callWeights, one]
  have up : spread reservedV2 (.stmt (.requireErr empty "string.concat" pair)) sc < spread reservedV2 (.hoist (.call "string.concat" pair)) sc := by
    simp [spread, DispatchReserve.charged, RawStmt.flatMapDeep_eq, RawStmt.exprs, RawStmt.blocks, roots, most, wide, wides, one]
  refine ⟨lead, up, fun low => ?_⟩
  simp only [WellFoundedRelation.rel, Prod.lex_def, Prod.mk.injEq, nat_rel] at low; omega

/-- After `uint x; string memory a = "a"; string memory b = "a";` production asks for the hoist of `string.concat(a, b)` at that statement: every other request
is answered by production's own arms. -/
private def reached (C : Contract) : Option String :=
  match (do
    let _ ← elabStmtsP C (.decl (.named "uint") "x" none ::
      ["a", "b"].map fun x => .declMemory (.named "string") x (some (.call "string" [.bytesLit [97]])))
    knotF C (fun
      | .hoist (.call "string.concat" [.name "a", .name "b"]) => throw "reached"
      | .hoist e => Solidity.hoist C e
      | .stmt s => elabStmtP C s
      | .callRet f as res w t c rn sf => elabCallRet C f as res w t c rn sf)
      (.stmt (.requireErr empty "string.concat" pair))) { funs := [] } ([], 0) {} with
  | .ok _ => none | .error e => some e
#guard reached { vars := [] } == some "reached"

/-! ## The repair -/
/-- **`roots` and the self call of a `try`**, around one call of `#callValue`. -/
def tryRoots (s : RawStmt) : List RawExpr := roots s ++
  match s with | .tryCall _ g .. => [.call g [.call callValueName []]] | _ => []

/-- **The repaired rank with the calls that a statement makes**: `entryValue r` is the leading count. -/
abbrev entered (r : RawStmt → List RawExpr) (S : ElabScope → DispatchReserve.Scheme) (D : Call → ElabScope → Nat)
    (B : ElabScope → DispatchReserve.Scheme) (q : Call → ElabScope → Nat) : Call → ElabScope → ((Nat × Nat) × Nat) × Nat :=
  lex (lex (lex (entryValue r S) D) (DispatchReserve.value B)) q

omit [FreshNames] in
theorem tryRoots_base : Base tryRoots := fun s h => by cases s <;> first | rfl | cases h

/-- Statements of the decoder are quiet: at no depth is one a call statement, a `try`, a send, `revert f(as);` or
`require(c, f(as));`. -/
theorem generated_quiet {e : RawExpr} {s : RawStmt} (g : HoistBuiltinDecreases.Decode.DecodeGenerated C R e s) : Quiet s := by
  obtain ⟨args, rfl⟩ : ∃ args, e = .call abiDecodeName args := by cases g <;> exact ⟨_, rfl⟩
  obtain ⟨_, _, _, _, _, ⟨_, _, _, rfl⟩ | h⟩ := DecodeCodings.generated_named g
  · intro q none; simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, none]
  · clear g; induction h with
    | loop _ _ ih => intro q none; rw [RawStmt.flatMapDeep_eq, none _ rfl]; simpa [RawStmt.blocks] using fun t ht => ih t ht q none
    | _ => intro q none; simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, none]

variable {r : RawStmt → List RawExpr} {S B : ElabScope → DispatchReserve.Scheme} {D : Call → ElabScope → Nat} {q : Call → ElabScope → Nat}
  {h : ElabScope → String → Nat}

/-- **The decoder bounds pass to the entered rank**, for every `Base r`. -/
theorem entered_decodes (base : Base r) (bounds : DecodeLexLift.DecodeBounds C R (repaired S D B q)) :
    DecodeLexLift.DecodeBounds C R (entered r S D B q) := by
  refine ⟨bounds.request, fun sc e s free g => ?_⟩
  have none := generated_quiet g (withErrors r) fun t h => by
    rw [withErrors, base t (by cases t <;> first | rfl | cases h)]; cases t <;> first | rfl | cases h
  have plain := DecoderReservedComparisons.generated_roots g
  obtain ⟨a, rfl⟩ : ∃ a, e = .call abiDecodeName a := by cases g <;> exact ⟨_, rfl⟩
  have same : entryValue r S (.stmt s) sc = DispatchReserve.value S (.stmt s) sc := by
    simp only [EntryStatementValue.entryValue, valueAt, none, DispatchReserve.value, DispatchReserve.Scheme.weight, plain]
  have low := bounds.statement sc _ s free g
  simp only [WellFoundedRelation.rel, Prod.lex_def, Prod.mk.injEq, nat_rel, same] at low ⊢
  exact low

omit [FreshNames] in
/-- A drop of the entry value is a drop of the entered rank. -/
theorem entered_first {i j : Call} {sc sc' : ElabScope} (low : entryValue r S i sc' < entryValue r S j sc) :
    WellFoundedRelation.rel (entered r S D B q i sc') (entered r S D B q j sc) := by
  simp only [WellFoundedRelation.rel, Prod.lex_def, Prod.mk.injEq, nat_rel]; omega

/-- **The error statements at the entered rank**, custom error or not, for heads that cost at least their call and
ignore `top`, and outputs that count nothing at `reservedV2`. -/
theorem entered_errors [DecidableRel (WellFoundedRelation.rel (α := ((Nat × Nat) × Nat) × Nat))] (base : Base r)
    (shape : ∀ sc, S sc = DispatchReserve.scheme (reservedV2 sc) (h sc) .leading) (heads : ∀ sc f, reservedV2 sc f ≤ h sc f)
    (top : ∀ sc, h {sc with top := false} = h sc) :
    (∀ b f as sc st, StatementRequireErrorGeneralOrder.Bounds C (fun _ a => ∀ sc, count (reservedV2 sc) a = 0)
      (entered r S D B q) b f as sc st) ∧
    StatementRevertErrorGeneralOrder.RevertErrorBounds C (fun _ a => ∀ sc, count (reservedV2 sc) a = 0) (entered r S D B q) := by
  have m sc : EntryStatementValue.Meets (fun _ a => ∀ sc, count (reservedV2 sc) a = 0) r S sc (reservedV2 sc) (h sc) :=
    { free := (reserved_fit (R := fun _ _ => False) nofun).free, enter := heads sc
      callValue := by rw [show reservedV2 sc callValueName = _ from if_pos rfl]; omega
      base, shape := shape sc, top := by rw [shape, shape, top]; rfl, output := fun a b o => o sc ▸ Nat.zero_le _ }
  exact ⟨fun b f as sc st => EntryStatementValue.requireErr_bounds (m sc) fun _ _ => entered_first,
    EntryStatementValue.revertErr_bounds (EntryEnumNames.outputs _ C) (fun sc => ⟨_, _, m sc⟩) fun _ _ _ _ => entered_first⟩

/-- **The repair**, for every `Base r`: with heads that cost at least their call and ignore `top`, the rank with the entry value first, then the
component, meets the decoder bounds and the bounds of the two error statements, in every contract, for outputs
that count nothing at `reservedV2` (as in every measured knot, `EntryEnumNames.outputs`). -/
theorem repair (base : Base r) (heads : ∀ sc f, reservedV2 sc f ≤ h sc f) (top : ∀ sc, h {sc with top := false} = h sc) :
    let R := fun (_ a : RawExpr) => ∀ sc, count (reservedV2 sc) a = 0
    let p := entered r (fun sc => DispatchReserve.scheme (reservedV2 sc) (h sc) .leading) (spread reservedV2) DispatchReserve.payment
      (FreshCallValue.refined C)
    DecodeLexLift.DecodeBounds C R p ∧ (∀ b f as sc st, StatementRequireErrorGeneralOrder.Bounds C R p b f as sc st) ∧
      StatementRevertErrorGeneralOrder.RevertErrorBounds C R p :=
  ⟨entered_decodes base (EntryEnumNames.reserved_bounds DecodeDeclaredSlice.leadV2_le_one (fun sc f two free => EntryEnumNames.charged_one
      ((by decide : ∀ f ∈ ["abi.decode", abiDecodeName], f ∈ callValueName :: CallCodings.coders) f two)
      (by rwa [if_neg ((by decide : ∀ f ∈ ["abi.decode", abiDecodeName], f ≠ "#sliceDecode") f two)]))
    (fun _ _ => (absurd · (by decide))) fun _ _ zero sc => ⟨zero sc ▸ Nat.zero_le _, zero sc⟩),
    entered_errors base (fun _ => rfl) heads top⟩

omit [FreshNames] in
/-- **The self call of a `try` at `tryRoots`** is below the statement, whatever the name `g` costs, where
the arguments of the call are simple (`SimpleRaw`). -/
theorem entered_self (shape : ∀ sc, S sc = DispatchReserve.scheme (reservedV2 sc) (h sc) .leading) {e : RawExpr} {g : String}
    {args raw : List RawExpr} {rets : List (RawTy × String)} {ok err pnc other : List RawStmt} {code : Option String} {targets : Bool}
    (simple : ∀ a ∈ raw, TryDecreases.SimpleRaw a) :
    WellFoundedRelation.rel (entered tryRoots S D B q (.callRet g raw none 256 targets false false true) sc)
      (entered tryRoots S D B q (.stmt (.tryCall e g args rets ok err code pnc other)) sc) := by
  refine entered_first ?_
  have free : exprPotentials (OutputCodings.callWeights (reservedV2 sc)) raw ≤ 0 := potentials_le _ _ _ fun a ha => by
    have := simple a ha; unfold TryDecreases.SimpleRaw at this
    split at this <;> first | contradiction | simp [exprPotential, OutputCodings.callWeights]
  have one : 0 < reservedV2 sc callValueName := by rw [show reservedV2 sc callValueName = _ from if_pos rfl]; omega
  simp only [EntryStatementValue.entryValue, valueAt, DispatchReserve.value, RawStmt.flatMapDeep_eq _ (.tryCall ..), withErrors, tryRoots, roots, errorRoots, List.nil_append, List.append_nil,
    List.cons_append, most, shape, DispatchReserve.scheme, DispatchReserve.Scheme.root, exprPotentials, exprPotential]
  simp only [OutputCodings.callWeights] at *; omega
end Reserved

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
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.site_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms site_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.memory_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memory_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.storage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms storage_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.member_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member_site
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.pop_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pop_lift
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.lowered_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lowered_loop
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.named_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms named_site
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.computed_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms computed_site
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.own_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms own_sites
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.revert_argument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms revert_argument
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.require_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms require_lift
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.try_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms try_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.send_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms send_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.tuple_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tuple_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.decode_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode_tuple
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.slice_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slice_resume
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.reserved_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reserved_fit
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.reserved_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reserved_plain
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.reserved_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reserved_reader
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.reserved_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reserved_slice
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.require_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms require_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.tryRoots_base' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms tryRoots_base
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.repair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms repair
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement.entered_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entered_self
end Solidity.ElabKnotLaws.RankClosed.EntrySpreadStatement
