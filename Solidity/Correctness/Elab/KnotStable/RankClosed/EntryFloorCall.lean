import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryResidual
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementCalls
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTailDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementStructural
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementComputedCallGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopLowerReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopPrepareReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementNamedCallGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementStructuralReserve

/-!
# The repaired components at the passes, the loops and a `.callRet`

`EntryTailDispatch` repairs three components of the rank, `leading`, `calls` and `loops`, and shows that none rises at
a request of the call tail. This module compares them at the passes, at loops and at the requests of a `.callRet`. The
comparisons are first for a measure `g` of expressions, under `TryPushCodings.Conditions`, or under `Passes`, which
`loops` meets too. All are bounds `≤`, but for `loops` at a lowered loop.

| Family | `leading` | `calls` | `loops` | Theorem |
|---|---|---|---|---|
| the four passes, at a statement whose result makes no call | level | level | level | `prepared_stays` |
| the passes at a call statement, for what the entry evaluates or calls by name | level | level | level | `call_stays` |
| from a call to its `.callRet`, on prepared arguments | level | level | level | `result_stays` |
| the rewrite of `unchecked` | level | level | level | `unchecked_stays` |
| preparing a source loop | level | level | level | `loop_stays` |
| from a source loop to a statement that it is lowered to | level | level | **drops** | `loop_stays` |
| the clauses of `LeadingBounds`, through any name, `ctor` false | level | level | level | `dispatch_stays` |
| the clauses of `CallValueBounds`, `#callValue` declared or not, `ctor` and `targets` false | see below | level | level | `callValue_stays` |
| a hoisted value against its source | zero | zero | level | `outputs_stay` |

"Level" says that the component does not rise. `LeadingBounds` has the captures and the chain of tests in memory, and,
below the top level only, the scalar candidates and the selectors of an external value. Scalar tag tests and chain
assembly are local to the arm. `CallValueBounds` has the named, the captured and the external call, and, for a call
without a scalar result, the captures and the chain of tests in memory.

* **The pass that raises a statement.** `fnPure` at a callee `r.push`, `r.pop` or `r.transfer` that names an external
  function of the contract writes the number of a function value, so the result calls `#callValue` and the source makes
  no call. In the run at the end, `this.push(1);` costs nothing at `leading` and `calls`, and the result more where
  `#callValue` is undeclared (`added_call`). `prepared_stays` leaves this out by its premise, which holds at every
  statement but a call (`prepared_roots`); the calls with such a callee are `Prepared` too (`receiver_prepared`).
  Production refuses the statement in that run before issuing a request.
* **Where `leading` is open.** At `#callValue(h, …)` the captured call decides (`callValue_iff`). `leading` has every
  clause except possibly the captured call (`leading_or_captured`). It has every clause for all `h` and arguments exactly if `#callValue` is undeclared or no fresh name spells a coder that the scope
  counts (`leading_iff`). The default names spell none (`EntryResidual.default_quiet`). The executable witness in
  `EntryResidual` reaches the assignment to a scalar result from `abi.encode()` when `seName 0` spells `abi.encode`
  and the declared `#callValue` is called on `true ? h : h`. `EntryResidual.captured_conflict` rules out retaining the
  two entry bounds, the dispatch bound and the captured-call bound together under its floored-hoist and assignment
  hypotheses, for free callee and arguments and a result below the top level.

**Not treated**: what the entry does besides the four passes, as the conversions of the arguments of custom errors, the
rewrite of `require` with an error and tuple decoding; the requests of the hoister and of the other statements;
agreement outside the measured region. No rank is defined, and
**`Solidity.Goals.elabKernelTotal` is not proved here**. -/
namespace Solidity.ElabKnotLaws.RankClosed.EntryFloorCall
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional ElabAgree.StmtDecreases CallArm
open DispatchReserve (roots)
open EntryTailDispatch (weigh weigh_le comp due dues coders Spared leading calls loops Covers silent)
open HoistBuiltinDecreases (OutputsWithin)
open RankPotential.LexLift (CallValueNoRise)
open OutsideOrdinary (LeadingBounds)
open LoopCodings (most peak peaks most_le peaks_le peak_le)
open LoopPreparationPeak (Keeps)
open SlicePayment (cost withCalls)
open StatementComputedCallGeneralOrder (PreparedCall)
open StatementNamedCallGeneralOrder (NamedPrepared DiscardPrepared fnArgs)
open TryPushCodings (Conditions Written le_most)

variable {g : RawExpr → Nat} {G : ElabScope → RawExpr → Nat} {k n : Nat} {sc sc' : ElabScope} {Γ : ECtx}
  {C : Contract} {s s' : RawStmt} {ss ss' : List RawStmt} {f : String} {e e' : RawExpr} {as as' args : List RawExpr}

/-! ## Statements -/
/-- A statement with the same blocks costs no more if none of its expressions and no call that it makes does. -/
theorem weigh_step (blocks : s'.blocks = s.blocks) (own : most g s'.exprs ≤ most g s.exprs)
    (root : ∀ r ∈ roots s', g r ≤ weigh g s) : weigh g s' ≤ weigh g s := by
  obtain ⟨low, _, deep⟩ := weigh_le.mp (Nat.le_refl (weigh g s))
  exact weigh_le.mpr ⟨most_le.mp (Nat.le_trans own (most_le.mpr low)), root, blocks ▸ deep⟩

private theorem maps_le {F : RawExpr → Except String RawExpr} (keep : Keeps g F) (run : as.mapM F = .ok as') :
    most g as' ≤ most g as :=
  (PassCodings.mapExprsM_kept (s := .eval as) (s' := .eval as') keep (by simp only [RawStmt.mapExprsM, run]; rfl)).2

/-- What a call statement calls: the name, or the member and whether its base is a name. -/
private def skel : RawExpr → RawExpr
  | .name x => .name x
  | .field a m => .field (skel a) m
  | _ => .num 0

/-- A rewrite of single nodes that keeps `skel` keeps it through a traversal. -/
private theorem skel_map {F : RawExpr → Except String RawExpr} (node : ∀ a b, F a = .ok b → skel b = skel a)
    (fuel : Nat) (e out : RawExpr) (run : e.mapMFuel F fuel = .ok out) : skel out = skel e := by
  induction fuel generalizing e out with
  | zero => cases run
  | succ fuel ih =>
    rw [RawExpr.mapMFuel_succ] at run
    obtain ⟨mid, hm, run⟩ := bind_ok run
    rw [← node e mid hm]
    cases mid <;> simp only [] at run
    case field a m => obtain ⟨b, hb, run⟩ := bind_ok run; cases run; exact congrArg (RawExpr.field · m) (ih a b hb)
    all_goals
      (repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)) <;> cases run <;> rfl

private theorem skel_order {funs : List (Name × FunDecl)} (run : e.orderNamed funs = .ok e') : skel e' = skel e := by
  refine skel_map (fun a b h => ?_) _ e e' run
  cases a <;> dsimp only at h
  case call | named =>
    repeat' first | (cases h; done) | (cases h; rfl) | split at h | (obtain ⟨_, _, h⟩ := bind_ok h)
  all_goals cases h; rfl

private theorem skel_name {a : RawExpr} {x : String} (h : skel a = .name x) : a = .name x := by
  cases a <;> simp_all [skel]

/-- **A call statement calls the same after a rewrite that keeps `skel`**, on arguments that cost no more. -/
private theorem roots_step (call : ∀ f as bs, most g bs ≤ most g as → g (.call f bs) ≤ g (.call f as))
    (same : skel e' = skel e) (he : g e' ≤ g e) (ha : most g as' ≤ most g as) :
    ∀ r' ∈ roots (.call e' as'), ∃ r ∈ roots (.call e as), g r' ≤ g r := by
  have both : most g (e' :: as') ≤ most g (e :: as) := by simp only [most]; omega
  have other {x xs} (nm : ∀ z, x ≠ .name z) (nf : ∀ b m, x ≠ .field b m) :
      roots (.call x xs) = [.call callValueName (x :: xs)] := by
    cases x <;> first | rfl | exact absurd rfl (nm _) | exact absurd rfl (nf _ _)
  have member {b m xs} (nm : ∀ z, b ≠ .name z) : roots (.call (.field b m) xs) =
      if ["push", "pop", "transfer"].contains m then [] else [.call callValueName (.field b m :: xs)] := by
    cases b <;> first | rfl | exact absurd rfl (nm _)
  by_cases nm : ∃ z, e = .name z
  · obtain ⟨z, rfl⟩ := nm; cases skel_name same
    simpa [roots] using call _ _ _ ha
  by_cases nf : ∃ b m, e = .field b m
  · obtain ⟨b, m, rfl⟩ := nf
    obtain ⟨b', rfl, sub⟩ : ∃ b', e' = .field b' m ∧ skel b' = skel b := by cases e' <;> simp_all [skel]
    by_cases base : ∃ z, b = .name z
    · obtain ⟨z, rfl⟩ := base; cases skel_name sub
      simp only [roots]; repeat' split
      all_goals simp only [List.mem_singleton, List.not_mem_nil, forall_eq, exists_eq_left, false_imp_iff, implies_true]
      · exact call _ _ _ ha
      · exact call _ _ _ both
    · have base' : ∀ z, b' ≠ .name z := fun z h => base ⟨z, skel_name (by rw [← sub, h]; rfl)⟩
      rw [member base', member fun z h => base ⟨z, h⟩]
      split <;> simp only [List.mem_singleton, List.not_mem_nil, forall_eq, exists_eq_left, false_imp_iff, implies_true]
      exact call _ _ _ both
  · have plain : skel e = .num 0 := by cases e <;> first | rfl | exact absurd ⟨_, rfl⟩ nm | exact absurd ⟨_, _, rfl⟩ nf
    rw [other (fun z h => nm ⟨z, h⟩) fun b m h => nf ⟨b, m, h⟩, other (x := e')
      (fun z h => by rw [plain, h] at same; cases same) fun b m h => by rw [plain, h] at same; cases same]
    simpa using call _ _ _ both

/-- A rewrite of a statement's expressions that keeps `skel` and raises no expression raises no call that it makes. -/
private theorem own_roots (call : ∀ f as bs, most g bs ≤ most g as → g (.call f bs) ≤ g (.call f as))
    {F : RawExpr → Except String RawExpr} (keep : Keeps g F) (same : ∀ a b, F a = .ok b → skel b = skel a)
    (run : s.mapExprsM F = .ok s') : ∀ r' ∈ roots s', ∃ r ∈ roots s, g r' ≤ g r := by
  cases s
  case call e as =>
    obtain ⟨e', he, run⟩ := bind_ok run
    obtain ⟨as', ha, run⟩ := bind_ok run
    cases run
    exact roots_step call (same _ _ he) (keep _ _ he) (maps_le keep ha)
  all_goals
    simp only [RawStmt.mapExprsM] at run
    (repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)) <;>
    cases run <;> exact nofun

/-! ## The passes -/
/-- **What the comparisons at a call statement use of a measure**: no pass raises an expression, and a call costs no
more on arguments that cost no more. -/
structure Passes (C : Contract) [FreshNames] (g : RawExpr → Nat) : Prop where
  order : ∀ funs, Keeps g (RawExpr.orderNamed funs)
  fn : ∀ Γ, Keeps g (fnPure C Γ)
  bytes : ∀ Γ, Keeps g (bytesPure C Γ)
  narrow : ∀ unc Γ, Keeps g (narrowPure C unc Γ)
  call : ∀ f as bs, most g bs ≤ most g as → g (.call f bs) ≤ g (.call f as)

private theorem cost_call (f : String) (as : List RawExpr) : cost (fun _ => 0) (.call f as) = most (cost fun _ => 0) as := by
  have args : exprPotentials (withCalls fun _ => 0) as = most (cost fun _ => 0) as := by
    induction as <;> simp_all [exprPotentials, most]
  rw [← args]; exact Nat.zero_add _

section Passes
variable [FreshNames]
theorem Passes.of_conditions (K : Conditions g) : Passes C g :=
  ⟨fun _ a b h => TryPushCodings.orderNamed_le K _ a b h, fun _ a b h => TryPushCodings.fnPure_le K a b h,
    fun _ a b h => TryPushCodings.bytesPure_le K a b h, fun _ _ a b h => TryPushCodings.narrowPure_le K a b h, K.call⟩
/-- The payment for `**` and loops, with every call free, is such a measure too. -/
theorem Passes.of_cost : Passes C (cost fun _ => 0) :=
  have w : PassPaymentCharges.FreeWrites fun _ => 0 := ⟨fun _ _ _ => rfl⟩
  { order := fun _ => LoopPreparationPeak.orderNamed_keep PassPaymentCharges.constructors PassPaymentCharges.orderTerms _
    fn := fun _ => LoopPreparationPeak.fnPure_keep PassPaymentCharges.constructors (PassPaymentCharges.byteCasts w)
      (PassPaymentCharges.functionTerms w)
    bytes := fun _ => LoopPreparationPeak.bytesPure_keep PassPaymentCharges.constructors (PassPaymentCharges.byteCasts w)
      (PassPaymentCharges.byteTerms w)
    narrow := fun _ _ => PassPaymentCharges.narrowPure_keep w _
    call := fun f as bs h => by rw [cost_call, cost_call]; exact h }

variable (P : Passes C g)
include P
/-- The arguments of a call by name through the last three passes. -/
private theorem Passes.tail {b₁ b₂ b₃ : List RawExpr} (h₁ : fnArgs C Γ f as = .ok b₁)
    (h₂ : b₁.mapM (bytesPure C Γ) = .ok b₂) (h₃ : b₂.mapM (narrowPure C sc.unchecked Γ) = .ok b₃) :
    g (.call f b₃) ≤ g (.call f as) := by
  refine Nat.le_trans (P.call _ _ _ (Nat.le_trans (maps_le (P.narrow _ _) h₃) (maps_le (P.bytes _) h₂))) ?_
  unfold fnArgs at h₁; split at h₁
  · obtain rfl := eq_of_beq ‹_›
    obtain ⟨v, hv, h₁⟩ := bind_ok h₁
    obtain ⟨xs, rfl⟩ := EntryStatementCalls.fnPure_value hv
    cases h₁; exact P.fn _ _ _ hv
  · exact P.call _ _ _ (maps_le (P.fn _) h₁)
/-- **A named call on its prepared arguments** costs no more than on its source arguments. -/
theorem Passes.named (prep : NamedPrepared C sc Γ f args as) : g (.call f as) ≤ g (.call f args) := by
  obtain ⟨_, _, _, _, h₁, h₂, h₃, h₄⟩ := prep
  exact Nat.le_trans (P.tail (sc := sc) h₂ h₃ h₄) (P.call _ _ _ (maps_le (P.order _) h₁))
/-- **Nor does the operand that a discarded built-in call becomes.** -/
theorem Passes.discard (prep : DiscardPrepared C sc Γ f args e) : g e ≤ g (.call f args) := by
  obtain ⟨_, _, _, _, h₁, h₂, h₃, h₄⟩ := prep
  exact Nat.le_trans (P.narrow _ _ _ _ h₄) (Nat.le_trans (P.bytes _ _ _ h₃) (Nat.le_trans (P.fn _ _ _ h₂)
    (P.call _ _ _ (maps_le (P.order _) h₁))))
omit [FreshNames] P in
/-- The call that a call statement makes is what the entry evaluates or calls by name. -/
private theorem entry_routes (h : ∀ r ∈ roots s, g r ≤ n) :
    (∀ es, entryValue (entryBuiltin C s) = .eval es → s = .eval es ∨ most g es ≤ n) ∧
    ∀ f as, entryValue (entryBuiltin C s) = .call (.name f) as → g (.call f as) ≤ n := by
  cases s
  case call e as =>
    cases e
    case name f =>
      have := h (.call f as) (.head _)
      simp only [entryBuiltin]; split <;> refine ⟨fun _ eq => ?_, fun _ _ eq => ?_⟩ <;> cases eq <;>
        first | exact .inr (by simpa [most] using this) | exact this
    case field b m =>
      by_cases c : ∃ x, b = .name x ∧ builtinMember x m = true
      · obtain ⟨x, rfl, c⟩ := c
        have := h (.call (x ++ "." ++ m) as) (by simp [roots, c])
        simp only [entryBuiltin, c, if_true, entryValue]
        exact ⟨fun _ eq => by cases eq; exact .inr (by simpa [most] using this), nofun⟩
      · have plain : entryBuiltin C (.call (.field b m) as) = .call (.field b m) as := by
          cases b <;> first | rfl | exact if_neg fun k => c ⟨_, rfl, k⟩
        rw [plain]; simp only [entryValue]
        split
        · exact ⟨nofun, nofun⟩
        · have := h (.call callValueName (.field b m :: as)) (by
            cases b <;> simp_all [roots])
          exact ⟨nofun, fun _ _ eq => by cases eq; exact this⟩
    all_goals exact ⟨nofun, fun _ _ eq => by cases eq; exact h _ (.head _)⟩
  all_goals exact ⟨fun _ eq => .inl eq, nofun⟩
/-- **The passes at a call statement, with the entry's choice of route** (`PreparedCall`): what is evaluated, or
called by name, costs no more than the statement. For any other route see `receiver_prepared`. -/
theorem Passes.routed {e : RawExpr} {t r : RawStmt} (prep : PreparedCall C sc Γ (.call e args) r t) :
    (∀ es, r = .eval es → ∃ es', t = .eval es' ∧ most g es' ≤ weigh g (.call e args)) ∧
    ∀ f as, r = .call (.name f) as → ∃ as', t = .call (.name f) as' ∧ g (.call f as') ≤ weigh g (.call e args) := by
  obtain ⟨o, mid, _, _, _, _, h₁, path, h₂, h₃, h₄⟩ := prep
  have low : ∀ x ∈ roots o, g x ≤ weigh g (.call e args) := fun x hx => by
    obtain ⟨y, hy, le⟩ := own_roots P.call (P.order _) (fun _ _ => skel_order) h₁ x hx
    exact Nat.le_trans le ((weigh_le.mp (Nat.le_refl _)).2.1 y hy)
  have enters := entry_routes (C := C) low
  rw [path] at enters
  constructor
  · rintro es rfl
    have low := (enters.1 es rfl).resolve_left fun eq => by
      obtain ⟨_, _, h₁⟩ := bind_ok h₁; obtain ⟨_, _, h₁⟩ := bind_ok h₁; cases h₁; cases eq
    obtain ⟨h₂, _⟩ := lift_ok (sc := sc) h₂
    obtain ⟨_, k₂, eq⟩ := bind_ok h₂; cases eq
    obtain ⟨_, h₃, eq⟩ := bind_ok h₃; cases eq
    obtain ⟨_, k₃, eq⟩ := bind_ok h₃; cases eq
    obtain ⟨_, k₄, eq⟩ := bind_ok h₄; cases eq
    exact ⟨_, rfl, Nat.le_trans (maps_le (P.narrow _ _) k₄) (Nat.le_trans (maps_le (P.bytes _) k₃)
      (Nat.le_trans (maps_le (P.fn _) k₂) low))⟩
  · rintro f as rfl
    obtain ⟨b, hb, eq⟩ : ∃ b, fnArgs C Γ f as = .ok b ∧ mid = RawStmt.call (.name f) b := by
      unfold entryFn at h₂; unfold fnArgs
      dsimp only at h₂
      split at h₂ <;> rename_i eq
      · rw [if_pos eq]; obtain rfl := eq_of_beq eq
        obtain ⟨⟨⟨v, _⟩, _⟩, typed, h₂⟩ :=
          bind_ok (x := ElabM.lift (fnPure C Γ (.call callValueName as)) sc _ _) h₂
        obtain ⟨hv, _⟩ := lift_ok typed
        obtain ⟨xs, rfl⟩ := EntryStatementCalls.fnPure_value hv
        cases h₂
        exact ⟨xs, by rw [hv]; rfl, rfl⟩
      · rw [if_neg eq]
        obtain ⟨h₂, _⟩ := lift_ok (sc := sc) h₂
        simp only [RawStmt.mapExprsM, (fnPure_other C Γ).2.1, pure_bind] at h₂
        obtain ⟨b, hb, eq⟩ := bind_ok h₂; cases eq; exact ⟨b, hb, rfl⟩
    subst eq
    obtain ⟨_, h₃, eq⟩ := bind_ok h₃; cases eq
    simp only [RawStmt.mapExprsM, (bytesPure_other C Γ).2.1, pure_bind] at h₃
    obtain ⟨_, k₃, eq⟩ := bind_ok h₃; cases eq
    simp only [RawStmt.mapExprsM, (narrowPure_other C _ Γ).2.1, pure_bind] at h₄
    obtain ⟨_, k₄, eq⟩ := bind_ok h₄; cases eq
    exact ⟨_, rfl, Nat.le_trans (P.tail (sc := sc) hb k₃ k₄) (enters.2 f as rfl)⟩
omit P

/-- **The third route of a call statement**, that of `push`, `pop` and `transfer`, is a `Prepared` one. -/
theorem receiver_prepared {e : RawExpr} {t r : RawStmt} (prep : PreparedCall C sc Γ (.call e args) r t) :
    (∃ es, r = .eval es) ∨ (∃ f as, r = .call (.name f) as) ∨ Prepared C sc Γ (.call e args) t := by
  obtain ⟨_, _, _, _, _, _, h₁, path, h₂, h₃, h₄⟩ := prep
  obtain ⟨e', he, k⟩ := bind_ok h₁
  obtain ⟨as', ha, k⟩ := bind_ok k
  cases k
  have routes : (∃ es, r = .eval es) ∨ (∃ f as, r = .call (.name f) as) ∨ ∃ b m, e' = .field b m ∧ r = .call e' as' := by
    rw [← path]
    cases e' <;> simp only [entryBuiltin] <;> repeat' split
    all_goals simp only [entryValue]
    all_goals repeat' split
    all_goals simp_all
  rcases routes with h | h | ⟨b, m, rfl, rfl⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨_, _, _, h₁, (lift_ok (sc := sc) h₂).1, h₃, h₄⟩)
/-- **The four passes do not raise a statement's measure** when its result has no dispatch roots. -/
theorem prepared_weigh (K : Conditions g) (prep : Prepared C sc Γ s s') (root : roots s' = []) : weigh g s' ≤ weigh g s :=
  have kept := PassCodings.prepared_kept K prep
  weigh_step kept.1 kept.2 (by simp [root])
/-- The premise holds at every statement that is not a call. -/
theorem prepared_roots (plain : ∀ e as, s ≠ .call e as) (prep : Prepared C sc Γ s s') : roots s' = [] := by
  have keep {F : RawExpr → Except String RawExpr} {s t : RawStmt} (run : s.mapExprsM F = .ok t)
      (plain : ∀ e as, s ≠ .call e as) : ∀ e as, t ≠ .call e as := by
    cases s
    case call e as => exact (plain e as rfl).elim
    all_goals
      simp only [RawStmt.mapExprsM] at run
      (repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)) <;>
      cases run <;> exact nofun
  obtain ⟨_, _, _, h₁, h₂, h₃, h₄⟩ := prep
  have plain := keep h₂ (keep h₁ plain)
  have plain : ∀ e as, s' ≠ .call e as := keep h₄ (by
    unfold bytesStmt at h₃
    obtain ⟨mid, step, finish⟩ := bind_ok h₃
    split at finish
    case h_4 => exact (plain _ _ rfl).elim
    case h_5 => cases finish; exact keep step plain
    all_goals obtain ⟨_, _, ⟨⟩⟩ := bind_ok finish; exact nofun)
  cases s' <;> first | rfl | exact (plain _ _ rfl).elim
end Passes

/-! ## The rewrite of `unchecked` -/
/-- The landed conditions give those of the rewrite of `unchecked`. -/
theorem statement_conditions (K : Conditions g) : StatementCodings.Conditions g where
  literal n e := ⟨K.node_le rfl nofun, K.node_le rfl (List.forall_mem_singleton.mpr (K.node_le rfl nofun))⟩
  part e a ha := K.mem ha
  rebuilt e e' same low := by
    have parts (len : e'.parts.length = e.parts.length) : most g e'.parts ≤ most g e.parts := most_le.mpr fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact Nat.le_trans (low _ (List.mem_iff_getElem.mpr ⟨i, by simpa [← len] using hi, List.getElem_zip⟩))
        (le_most (List.getElem_mem (len ▸ hi)))
    cases e' <;> cases e <;> simp only [StatementCodings.frame, reduceCtorEq] at same
    case call.call | named.named =>
      have len := congrArg (fun | RawExpr.call _ as | .named _ _ as => as.length | _ => 0) same
      simp only [List.length_replicate] at len
      first
        | (obtain ⟨rfl, -⟩ := RawExpr.call.inj same; exact K.call _ _ _ (parts len))
        | (obtain ⟨rfl, rfl, -⟩ := RawExpr.named.inj same; exact (K.named _ _ _ _ (parts len)).2)
    case tuple.tuple =>
      have len := congrArg (fun | RawExpr.tuple as => as.length | _ => 0) same
      simp only [List.length_replicate] at len
      exact Nat.le_trans (K.plain _ rfl) (Nat.le_trans (parts len) (K.part _))
    all_goals first
      | exact Nat.le_trans (K.plain _ rfl) (Nat.le_trans (parts rfl) (K.part _))
  named fs f ns args _ := (K.named f ns args _ (most_le.mpr fun a ha => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    cases hl : lookupBy p (ns.zip args) with
    | none => exact K.node_le rfl nofun
    | some e => exact le_most (List.of_mem_zip (lookupBy_eq_some_mem hl)).2)).1

private theorem uncheck_keeps (K : Conditions g) : RaisedStatementStructural.KeepsRoots g roots :=
    fun s s' run => most_le.mpr fun r hr => by
  obtain ⟨f, as, as', mem, rfl, args⟩ := RaisedStatementStructural.roots_rewritten s s' run r hr
  exact Nat.le_trans (K.call f as as' (maps_le (StatementCodings.uncheck_le (statement_conditions K)) args))
    (le_most mem)
/-- **From `unchecked { … }` to a statement of its rewritten body**, at any measure with the landed conditions. -/
theorem unchecked_weigh (K : Conditions g) (run : uncheckStmts ss = .ok ss') :
    ∀ t ∈ ss', weigh g t ≤ weigh g (.unchecked ss) := fun t ht => by
  have low := weigh_le.mp (Nat.le_refl (weigh g (.unchecked ss)))
  refine Nat.max_le.mpr ⟨Nat.le_trans (peaks_le.mp (StatementCodings.uncheckStmts_peaks (statement_conditions K) _ _ run) t ht)
    (peaks_le.mpr fun s hs => Nat.le_trans (Nat.le_max_left ..) (low.2.2 ss (.head _) s hs)), most_le.mpr ?_⟩
  exact most_le.mp (RaisedStatementStructural.uncheck_roots (uncheck_keeps K) run
    (fun s hs => Nat.le_trans (Nat.le_max_right ..) (low.2.2 ss (.head _) s hs)) t ht)

/-! ## The loops -/
section Loops
variable [FreshNames]
/-- **Preparing a source loop**, at any measure with the landed conditions. -/
theorem loop_weigh (K : Conditions g) (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') :
    weigh g s' ≤ weigh g s := by
  have := (PassCodings.loopPrepared_kept K prep).peak
  rw [weigh, weigh, StatementLoopPrepareReserve.roots_prepared source prep]; omega
/-- **Each statement that a loop is lowered to.** -/
theorem lowers_weigh (K : Conditions g) (low : Lowers sc s ss) : ∀ t ∈ ss, weigh g t ≤ weigh g s := fun t ht => by
  have zero {e : RawExpr} (h : ∀ m, g e ≤ m) : g e = 0 := Nat.le_zero.mp (h 0)
  have not {e n} (h : g e ≤ n) : g (.unop .not e) ≤ n := K.node_le rfl (List.forall_mem_singleton.mpr h)
  have name (x : String) (n) : g (.name x) ≤ n := K.node_le rfl nofun
  have L : LoopCodings.LoweringTerms g :=
    { name := fun x => zero (name x)
      bool := fun _ => zero fun _ => K.node_le rfl nofun
      neg := fun _ => not (Nat.le_refl _)
      guard := fun f c => K.node_le rfl (by simpa [RawExpr.parts] using not (name f _))
      first := fun f c => K.node_le rfl (by simpa [RawExpr.parts] using name f _) }
  exact Nat.max_le.mpr ⟨Nat.le_trans (LoopCodings.lowers_peak L low t ht) (Nat.le_max_left ..), most_le.mpr fun r hr =>
    Nat.le_trans (le_most (StatementLoopLowerReserve.lowers_roots low t ht r hr)) (Nat.le_max_right ..)⟩
end Loops

/-! ## A `.callRet` -/
section Results
variable [FreshNames] {h : RawExpr} {rest : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat} {t rn sf : Bool}
/-- **The captured call decides**: no clause of `CallValueBounds` rises exactly where `#callValue(h, …)`, or the
floor, covers the call of each fresh name on the remaining arguments. -/
theorem callValue_iff (L : EntryResidual.Calm (G sc) k sc) :
    CallValueNoRise C (EntryResidual.comp G k) sc h rest res w rn
      (EntryResidual.comp G k (.callRet callValueName (h :: rest) res w false false rn sf) sc) ↔
    ∀ i, G sc (.call (seName i) rest) ≤ max k (G sc (.call callValueName (h :: rest))) := by
  refine ⟨fun low i => ?_, EntryResidual.callValue_stays L⟩
  have low : EntryResidual.comp G k (.stmt (candidateCall res rest (seName i))) sc ≤ _ := Nat.le_of_lt_succ (low.captured i)
  have own : G sc (.call (seName i) rest) ≤ EntryResidual.weigh (G sc) (candidateCall res rest (seName i)) := by
    have all := EntryResidual.weigh_le.mp (Nat.le_refl (EntryResidual.weigh (G sc) (candidateCall res rest (seName i))))
    rcases res with _ | ⟨x, p⟩
    · exact all.2.1 _ (.head _)
    · exact all.1 _ (.tail _ (.head _))
  simp only [EntryResidual.comp, EntryResidual.entry, if_true] at low
  omega
end Results

/-! ## The three components -/
section Components
/-- The three measures. -/
private noncomputable abbrev lead (sc : ElabScope) : RawExpr → Nat := EntryTailDispatch.due (fun _ => False) (coders sc)
private noncomputable abbrev paid (sc : ElabScope) : RawExpr → Nat := EntryTailDispatch.due (Spared sc)
  (DispatchReserve.charge (· = callValueName) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call))
/-- **The components read only the functions of the scope.** -/
theorem reads (same : sc'.funs = sc.funs) (i : Call) :
    leading i sc' = leading i sc ∧ calls i sc' = calls i sc ∧ loops i sc' = loops i sc := by
  have first : lead sc' = lead sc := by
    unfold lead coders TailCodings.Declared; rw [StatementStructuralReserve.lead_funs sc sc' same, same]
  have second : paid sc' = paid sc := by
    unfold paid; congr 1; funext f; unfold Spared TailCodings.Declared; rw [same]
  unfold lead at first; unfold paid at second
  cases i <;> simp only [leading, calls, comp, first, second, true_and] <;> rfl
private theorem both (low : ∀ {g : RawExpr → Nat}, Conditions g → weigh g s' ≤ weigh g s) :
    leading (.stmt s') sc ≤ leading (.stmt s) sc ∧ calls (.stmt s') sc ≤ calls (.stmt s) sc :=
  ⟨Nat.sub_le_sub_right (low EntryTailDispatch.conditions) 1, Nat.sub_le_sub_right (low EntryTailDispatch.conditions) 1⟩

section
variable [FreshNames]
/-- **The four passes**: no component rises, at any statement whose result makes no call (`prepared_roots`). -/
theorem prepared_stays (prep : Prepared C sc Γ s s') (root : roots s' = []) :
    leading (.stmt s') sc ≤ leading (.stmt s) sc ∧ calls (.stmt s') sc ≤ calls (.stmt s) sc ∧
      loops (.stmt s') sc ≤ loops (.stmt s) sc := by
  have low := both (sc := sc) fun K => prepared_weigh K prep root
  refine ⟨low.1, low.2, Nat.add_le_add (PassPaymentCharges.prepared_peak ⟨fun _ _ _ => rfl⟩ prep) (Nat.le_of_eq ?_)⟩
  obtain ⟨_, _, _, h₁, h₂, h₃, h₄⟩ := prep
  rw [← ElabLoopMeasure.controlCount_eq, mapExprs_control h₄, bytes_control h₃, mapExprs_control h₂, mapExprs_control h₁,
    ElabLoopMeasure.controlCount_eq]
omit [FreshNames] in
/-- **A call of `#callValue` that a pass adds** costs at least one at `leading` and three at `calls`, where `#callValue`
is undeclared. -/
theorem added_call (added : .call callValueName as ∈ roots s) (undeclared : ¬ TailCodings.Declared sc callValueName) :
    1 ≤ leading (.stmt s) sc ∧ 3 ≤ calls (.stmt s) sc := by
  have low {g : RawExpr → Nat} : g (.call callValueName as) ≤ weigh g s := (weigh_le.mp (Nat.le_refl _)).2.1 _ added
  have reserve : ¬ Written callValueName := (DispatchReserve.callable_written callValueName · (.inl rfl))
  have first : 2 ≤ lead sc (.call callValueName as) := by
    simp only [lead, EntryTailDispatch.due, EntryTailDispatch.owed, if_neg reserve, and_false, if_false, coders,
      DispatchReserve.charge, undeclared, not_false_eq_true, and_true, if_true]; omega
  have second : 4 ≤ paid sc (.call callValueName as) := by
    simp only [paid, EntryTailDispatch.due, EntryTailDispatch.owed, if_neg reserve, and_false, if_false,
      DispatchReserve.charge, undeclared, if_true, Spared, ne_eq, not_true_eq_false, false_and, or_false]; omega
  exact ⟨Nat.le_sub_of_add_le (Nat.le_trans first low), Nat.le_sub_of_add_le (Nat.le_trans second low)⟩
/-- **The passes at a call statement**: the call by name on its prepared arguments, the operand that a discarded
built-in call becomes, and, for any callee, what the entry evaluates or calls by name, raise no component. -/
theorem call_stays {x : RawExpr}
    (h : (∃ f as, e = .name f ∧ NamedPrepared C sc Γ f args as ∧ x = .call f as) ∨
      (∃ f, e = .name f ∧ DiscardPrepared C sc Γ f args x) ∨
      (∃ es es', PreparedCall C sc Γ (.call e args) (.eval es) (.eval es') ∧ x ∈ es') ∨
      ∃ f as as', PreparedCall C sc Γ (.call e args) (.call (.name f) as) (.call (.name f) as') ∧ x = .call f as') :
    leading (.hoist x) sc ≤ leading (.stmt (.call e args)) sc ∧ calls (.hoist x) sc ≤ calls (.stmt (.call e args)) sc ∧
      loops (.hoist x) sc ≤ loops (.stmt (.call e args)) sc := by
  have low {g : RawExpr → Nat} (P : Passes C g) : g x ≤ weigh g (.call e args) := by
    have root {f} : g (.call f args) ≤ weigh g (.call (.name f) args) := (weigh_le.mp (Nat.le_refl _)).2.1 _ (.head _)
    rcases h with ⟨f, as, rfl, h, rfl⟩ | ⟨f, rfl, h⟩ | ⟨es, es', h, hx⟩ | ⟨f, as, as', h, rfl⟩
    · exact Nat.le_trans (P.named h) root
    · exact Nat.le_trans (P.discard h) root
    · obtain ⟨_, eq, low⟩ := (P.routed h).1 es rfl; cases eq; exact Nat.le_trans (le_most hx) low
    · obtain ⟨_, eq, low⟩ := (P.routed h).2 f as rfl; cases eq; exact low
  refine ⟨Nat.sub_le_sub_right (low (.of_conditions EntryTailDispatch.conditions)) 1,
    Nat.sub_le_sub_right (low (.of_conditions EntryTailDispatch.conditions)) 1,
    Nat.le_trans (Nat.le_trans (low .of_cost) ?_) (Nat.le_add_right _ _)⟩
  have own := (peak_le.mp (Nat.le_refl (peak (cost fun _ => 0) (.call e args)))).1
  refine weigh_le.mpr ⟨own, fun r hr => ?_, nofun⟩
  obtain ⟨f, as, rfl, sub⟩ : ∃ f as, r = .call f as ∧ ∀ a ∈ as, a ∈ e :: args := by
    generalize eq : RawStmt.call e args = s at hr
    unfold roots at hr
    repeat' split at hr
    all_goals first
      | (cases hr; done)
      | (cases eq; cases List.mem_singleton.mp hr; refine ⟨_, _, rfl, fun a ha => ?_⟩
         first | exact ha | exact .tail _ ha)
  exact Nat.le_trans (Nat.le_of_eq (cost_call f as)) (most_le.mpr fun a ha => own a (sub a ha))
omit [FreshNames] in
/-- **From a call to its `.callRet`**, at any name, on arguments that hoisting prepares. -/
theorem result_stays {res : Option (Var × PrimTy)} {w : Nat} {t c rn sf : Bool}
    (prep : HoistCallTailDecreases.Prepared (EntryTailDispatch.Kept C) as as') :
    leading (.callRet f as' res w t c rn sf) sc ≤ leading (.hoist (.call f as)) sc ∧
    calls (.callRet f as' res w t c rn sf) sc ≤ calls (.hoist (.call f as)) sc ∧
    loops (.callRet f as' res w t c rn sf) sc ≤ loops (.hoist (.call f as)) sc := by
  have low {g : RawExpr → Nat} (K : Conditions g) : most g as' ≤ most g as := most_le.mpr fun b hb => by
    rcases prep b hb with hb | ⟨a, _, ⟨x, rfl⟩ | kept⟩
    · exact le_most hb
    · exact K.node_le rfl nofun
    · exact Nat.le_trans (silent K b kept.1) (Nat.zero_le _)
  have enter {g : RawExpr → Nat} (K : Conditions g) : EntryTailDispatch.entry g f as' ≤ g (.call f as) := by
    unfold EntryTailDispatch.entry; split
    · exact K.call _ _ _ (low K)
    · exact Nat.le_trans (low K) (K.part (.call f as))
  exact ⟨Nat.sub_le_sub_right (enter EntryTailDispatch.conditions) 1, Nat.sub_le_sub_right (enter EntryTailDispatch.conditions) 1,
    Nat.le_trans (TailDeclaredReachedPaymentCharges.prepared_cost (u := fun _ => 0) (fun _ _ kept => kept.2.1) prep)
      (Nat.le_add_left _ _)⟩
/-- **Loops**: no component rises when a source loop is prepared, nor from the source loop to a statement that the
prepared one is lowered to; there `loops` drops. -/
theorem loop_stays (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') :
    (leading (.stmt s') sc ≤ leading (.stmt s) sc ∧ calls (.stmt s') sc ≤ calls (.stmt s) sc ∧
      loops (.stmt s') sc ≤ loops (.stmt s) sc) ∧
    (Lowers sc s' ss → ∀ t ∈ ss, leading (.stmt t) sc ≤ leading (.stmt s) sc ∧ calls (.stmt t) sc ≤ calls (.stmt s) sc ∧
      loops (.stmt t) sc < loops (.stmt s) sc) := by
  have w : PassPaymentCharges.FreeWrites fun _ => 0 := ⟨fun _ _ _ => rfl⟩
  have first := both (sc := sc) fun K => loop_weigh K source prep
  refine ⟨⟨first.1, first.2, Nat.add_le_add (PassPaymentCharges.passes_keep w sc s s' prep)
    (Nat.le_of_eq (StatementLoopPrepareReserve.count_prepared prep))⟩, fun low t ht => ?_⟩
  have next := both (sc := sc) fun K => lowers_weigh K low t ht
  exact ⟨Nat.le_trans next.1 first.1, Nat.le_trans next.2 first.2, PassPaymentCharges.loop_drops w source prep low t ht⟩
end
/-- **The rewrite of `unchecked`**, at the reader of its field. -/
theorem unchecked_stays (run : uncheckStmts ss = .ok ss') : ∀ t ∈ ss',
    leading (.stmt t) {sc with unchecked := true, top := false} ≤ leading (.stmt (.unchecked ss)) sc ∧
    calls (.stmt t) {sc with unchecked := true, top := false} ≤ calls (.stmt (.unchecked ss)) sc ∧
    loops (.stmt t) {sc with unchecked := true, top := false} ≤ loops (.stmt (.unchecked ss)) sc := fun t ht => by
  have same := reads (sc := sc) (sc' := {sc with unchecked := true, top := false}) rfl (.stmt t)
  have low := both (sc := sc) fun K => unchecked_weigh K run t ht
  exact ⟨same.1 ▸ low.1, same.2.1 ▸ low.2,
    StatementLexLift.stays_nat_iff.mp (LoopPaymentCharges.unchecked_stays ss ss' sc run t ht)⟩

mutual
private theorem due_agree {D : String → Prop} {u : String → Nat} :
    ∀ e, EntryTailDispatch.due D u e = EntryResidual.due D u e
  | .num _ | .name _ | .bool _ | .env _ => rfl
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => due_agree a
  | .index a b | .assign a b | .opAssign _ a b | .binop _ a b => by
    simp only [EntryTailDispatch.due, EntryResidual.due, due_agree a, due_agree b]
  | .ternary a b c | .modular _ a b c => by
    simp only [EntryTailDispatch.due, EntryResidual.due, due_agree a, due_agree b, due_agree c]
  | .call _ as | .named _ _ as => by simp only [EntryTailDispatch.due, EntryResidual.due, dues_agree as]; rfl
  | .tuple as => dues_agree as
private theorem dues_agree {D : String → Prop} {u : String → Nat} :
    ∀ as, EntryTailDispatch.dues D u as = EntryResidual.dues D u as
  | [] => rfl
  | a :: as => by simp only [EntryTailDispatch.dues, EntryResidual.dues, due_agree a, dues_agree as]
end
/-- The definitions of the two steps agree. -/
private theorem agree : leading = EntryResidual.leading ∧ calls = EntryResidual.calls := by
  have comps (G k) : comp G k = EntryResidual.comp G k := by funext i sc; cases i <;> rfl
  have dues {D u} : EntryTailDispatch.due D u = EntryResidual.due D u := funext due_agree
  simp only [leading, calls, comps, dues]; exact ⟨rfl, rfl⟩
section
variable [fresh : FreshNames] {res : Option (Var × PrimTy)} {w : Nat} {t rn sf : Bool}
/-- **The dispatch of a `.callRet`, through any name `f`**: the captures, the chain of tests in memory, the scalar
candidates, and the selectors and tests of an external value raise no component. The last two are below the top level. -/
theorem dispatch_stays :
    LeadingBounds C leading sc f args res (leading (.callRet f args res w t false rn sf) sc) ∧
    LeadingBounds C calls sc f args res (calls (.callRet f args res w t false rn sf) sc) ∧
    LeadingBounds C loops sc f args res (loops (.callRet f args res w t false rn sf) sc) := by
  rw [agree.1, agree.2]
  have last := DispatchReserve.dispatch_noRise (C := C) (args := args) (res := res) (w := w) (t := t) (rn := rn) (sf := sf)
    (S := fun _ => DispatchReserve.scheme (fun _ => 0) (fun _ => 0) .payment) (EntryResidual.loops_pay (sc := sc) (f := f))
  rw [DispatchReserve.value_payment] at last
  exact ⟨EntryResidual.final_dispatch.1, EntryResidual.final_dispatch.2, last⟩
/-- **`#callValue(h, rest…)`, declared or not**: its named call, captures, chain of tests, captured call and external
calls raise neither `calls` nor `loops`. -/
theorem callValue_stays {h : RawExpr} {rest : List RawExpr} :
    CallValueNoRise C calls sc h rest res w rn (calls (.callRet callValueName (h :: rest) res w false false rn sf) sc) ∧
    CallValueNoRise C loops sc h rest res w rn (loops (.callRet callValueName (h :: rest) res w false false rn sf) sc) := by
  rw [agree.2]
  have last := DispatchReserve.callValue_stays (C := C) (h := h) (rest := rest) (res := res) (w := w) (rn := rn) (sf := sf)
    (S := fun _ => DispatchReserve.scheme (fun _ => 0) (fun _ => 0) .payment)
    (EntryResidual.loops_pay (sc := sc) (f := callValueName))
  rw [DispatchReserve.value_payment] at last
  exact ⟨EntryResidual.final_callValue.2, last⟩
/-- Every `#callValue` request except possibly the call of the captured function value is level at `leading`. -/
theorem leading_or_captured {h : RawExpr} {rest : List RawExpr} :
    NestedCallLift.CallValueClauses C sc h rest res w rn (fun i =>
      leading i sc ≤ leading (.callRet callValueName (h :: rest) res w false false rn sf) sc ∨
        ∃ k, i = .stmt (candidateCall res rest (seName k))) := by
  rw [agree.1]
  let defaults := FreshNames.ofPrefixes "se" "sp" "ie" "mv"
  have b : @CallValueNoRise defaults C EntryResidual.leading sc h rest res w rn
      (EntryResidual.leading (.callRet callValueName (h :: rest) res w false false rn sf) sc) := by
    letI : FreshNames := defaults
    exact (EntryResidual.final_callValue (sf := sf)).1 (fun _ k => EntryResidual.default_quiet k)
  obtain ⟨named, callee, _, member, capture, destination, memoryChain⟩ := b
  refine @NestedCallLift.CallValueClauses.mk fresh C sc h rest res w rn _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro g eq
    exact .inl (Nat.le_of_lt_succ (named g eq))
  · intro ty dst
    exact .inl (Nat.le_of_lt_succ (callee ty dst))
  · intro i
    exact .inr ⟨i, rfl⟩
  · intro r r' g s eq same gen
    exact .inl (Nat.le_of_lt_succ (member r r' g s eq same gen))
  · intro eq s hs
    exact .inl (Nat.le_of_lt_succ (capture eq s hs))
  · intro eq T dst
    exact .inl (Nat.le_of_lt_succ (destination eq T dst))
  · intro eq tag dst as cs fail ht hn hl hc hs hf
    exact .inl (Nat.le_of_lt_succ (memoryChain eq tag dst as cs fail ht hn hl hc hs hf))
/-- **`leading` has every clause there, for all `h` and `rest`, exactly if** `#callValue` is undeclared or no fresh name
spells a coder that the scope counts. The clause that fails is the captured call (`callValue_iff`); in the proof `h` is a name and there are no other arguments. -/
theorem leading_iff : (∀ h rest, CallValueNoRise C leading sc h rest res w rn
      (leading (.callRet callValueName (h :: rest) res w false false rn sf) sc)) ↔
    (TailCodings.Declared sc callValueName → ∀ i, LeadingCount.lead sc (seName i) = 0) := by
  rw [agree.1]
  refine ⟨fun all declared i => ?_, fun quiet h rest => EntryResidual.final_callValue.1 quiet⟩
  have low := (callValue_iff EntryResidual.leading_calm).mp (all (.name "x") []) i
  have written {g} (h : ¬ Written g) (u) : EntryResidual.owed (fun _ => False) u g 0 = u g + 1 := by simp [EntryResidual.owed, h]
  have reserve : ¬ Written callValueName := (DispatchReserve.callable_written callValueName · (.inl rfl))
  have charge (g : String) : DispatchReserve.charge (fun f => f = callValueName ∧ ¬ EntryResidual.Declared sc callValueName)
      1 (LeadingCount.lead sc) g = LeadingCount.lead sc g := if_neg fun k => k.2 declared
  by_cases h : Written (seName i)
  · exact LeadingCount.lead_other (PassCodings.coding_unwritten h)
  simp only [EntryResidual.due, EntryResidual.dues, Nat.max_self, written h, written reserve, EntryResidual.coders,
    charge] at low
  have : LeadingCount.lead sc callValueName = 0 := LeadingCount.lead_declared declared
  omega
/-- **A hoisted value costs nothing** at `leading` and `calls`, and no more than its source at `loops`, for the knot
of any rank. -/
theorem outputs_stay {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : Call → ElabScope → α) (C : Contract) : OutputsWithin (fun e a => ∀ sc, leading (.hoist a) sc = 0 ∧
      calls (.hoist a) sc = 0 ∧ loops (.hoist a) sc ≤ loops (.hoist e) sc) (knotWith μ C) := fun e sc v run sc' => by
  have calm := OutputCodings.hoisted_calm μ C e sc v run
  have free {D u} : EntryTailDispatch.due D u v.2 - 1 = 0 := by have := silent (EntryTailDispatch.conditions (D := D) (u := u)) _ calm; omega
  exact ⟨free, free, OutputsPayment.outputsWithin_powers μ C e sc v run⟩
end
end Components

/-! ## Runs -/
section Runs
local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
/-- One function `push`, that `this.push(1);` can name. -/
private def world : Contract := { vars := [], funs := [("push", { params := [("x", .prim .uint)], body := [] })] }
private def member : RawStmt := .call (.field (.name "this") "push") [.num 1]
/-- The source costs nothing, so by `added_call` the result of the passes costs more where `#callValue` is undeclared. -/
example (sc : ElabScope) : leading (.stmt member) sc = 0 ∧ calls (.stmt member) sc = 0 := by
  have free {g : RawExpr → Nat} (K : Conditions g) : weigh g member - 1 = 0 := by
    have : weigh g member ≤ 0 := weigh_le.mpr ⟨by
      simp only [member, RawStmt.exprs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨K.node_le rfl (List.forall_mem_singleton.mpr (K.node_le rfl nofun)), K.node_le rfl nofun⟩, nofun, nofun⟩
    omega
  exact ⟨free EntryTailDispatch.conditions, free EntryTailDispatch.conditions⟩
/-- Callbacks that stop at any request. -/
private def spy : DecodeKnot world
  | .hoist _ => throw "hoist"
  | .stmt _ => throw "stmt"
  | .callRet .. => throw "callRet"
-- `orderNamed` leaves this receiver call rootless. `fnPure` replaces its callee with the number of an external
-- function value, adding a synthetic `#callValue` root which persists through the two remaining passes.
#guard (roots member).isEmpty && match (do
    let ordered ← member.mapExprsM (RawExpr.orderNamed world.funs)
    let rewritten ← ordered.mapExprsM (fnPure world [])
    let prepared ← (← bytesStmt world [] rewritten).mapExprsM (narrowPure world false [])
    return (roots ordered).isEmpty && [rewritten, prepared].all fun s =>
      (roots s).any (· matches .call "#callValue" _)) with
  | .ok checked => checked
  | .error _ => false
-- Production refuses that statement and asks for nothing.
#guard match knotF world spy (.stmt member) { funs := world.funs } ([], 0) {} with
  | .error e => e == "only push, pop and transfer are calls on a receiver"
  | .ok _ => false
end Runs
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorCall.prepared_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prepared_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorCall.call_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms call_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorCall.added_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms added_call
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorCall.result_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms result_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorCall.loop_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorCall.unchecked_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unchecked_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorCall.dispatch_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatch_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorCall.callValue_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorCall.leading_or_captured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leading_or_captured
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorCall.leading_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leading_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorCall.outputs_stay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputs_stay
end Solidity.ElabKnotLaws.RankClosed.EntryFloorCall
