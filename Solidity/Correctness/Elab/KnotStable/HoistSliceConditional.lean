import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional
import Solidity.Correctness.Elab.HoistViewCongruence
import Solidity.Correctness.Elab.HoistSliceCopyCongruence
import Solidity.Correctness.Elab.HoistSliceIndexCongruence

/-! Conditional cut agreement for the Hoist slice family and byte indexing,
at one complete initial state. No stability or concrete rank is asserted. -/
namespace Solidity.ElabAgree.HoistSlice
open Solidity Semantics ElabCallHeight
variable (C : Contract) [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The producer has a trace from this exact state whose every reached
callback site meets `P`. Unreached callbacks carry no obligation. -/
def Covered (k : DecodeKnot C) {β : Type} (F : DecodeKnot C → ElabM β)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (P : DecodeSite → Prop) : Prop :=
  ∃ sites, DecodeTrace C k F sc st memo sites ∧ ∀ site ∈ sites, P site

variable {C}

omit [FreshNames] in
/-- Strict decreases at the reached sites give the complete run under the cut. -/
theorem Covered.cut_run {k : DecodeKnot C} {β : Type} {F : DecodeKnot C → ElabM β}
    {sc : ElabScope} {st : ECtx × Nat} {memo : CallMemo}
    (μ : ElabV2.Call → ElabScope → α) (a : α)
    (h : Covered C k F sc st memo fun site =>
      WellFoundedRelation.rel (μ site.entry site.scope) a) :
    F k sc st memo = F (ElabV2.cut μ a k) sc st memo :=
  let ⟨_, trace, below⟩ := h
  trace.cut_run μ a below

omit [FreshNames] in
theorem Covered.const {k : DecodeKnot C} {β : Type} (op : ElabM β)
    {sc : ElabScope} {st : ECtx × Nat} {memo : CallMemo} {P : DecodeSite → Prop} :
    Covered C k (fun _ => op) sc st memo P :=
  ⟨[], .constant op sc st memo, fun _ h => nomatch h⟩

omit [FreshNames] in
/-- The continuation is covered only at the actual successful output and state. -/
theorem Covered.bind {k : DecodeKnot C} {β γ : Type} {F : DecodeKnot C → ElabM β}
    {G : DecodeKnot C → β → ElabM γ} {sc : ElabScope} {st : ECtx × Nat} {memo : CallMemo}
    {P : DecodeSite → Prop} (prior : Covered C k F sc st memo P)
    (suffix : ∀ v next nextMemo, F k sc st memo = .ok ((v, next), nextMemo) →
      Covered C k (fun K => G K v) sc next nextMemo P) :
    Covered C k (fun K => F K >>= G K) sc st memo P := by
  obtain ⟨es, tp, hp⟩ := prior
  cases h : F k sc st memo with
  | error err => exact ⟨es, .bindError tp h, hp⟩
  | ok result =>
    rcases result with ⟨⟨v, next⟩, nextMemo⟩
    obtain ⟨fs, tq, hq⟩ := suffix v next nextMemo h
    exact ⟨es ++ fs, .bindOk tp h tq, fun site hs => (List.mem_append.mp hs).elim (hp site) (hq site)⟩

omit [FreshNames] in
/-- A block is covered by its reached statements, each at its incoming state. -/
theorem Covered.stmts {k : DecodeKnot C} {sc : ElabScope} (ss : List RawStmt)
    {st : ECtx × Nat} {memo : CallMemo} {P : DecodeSite → Prop}
    (h : ∀ s st' memo', DecodeStmtReached C k sc ss st memo s st' memo' →
      P ⟨.stmt s, sc, st', memo'⟩) :
    Covered C k (fun K => elabStmtsPWith C (fun s => K (.stmt s)) ss) sc st memo P := by
  induction ss generalizing st memo with
  | nil => exact .const (pure [])
  | cons s ss ih =>
    refine .bind ⟨_, .call (.stmt s) sc st memo, fun site hs => ?_⟩ fun Q next nextMemo run =>
      .bind (ih fun t st' memo' reached => h t st' memo' (.inr ⟨Q, next, nextMemo, run, reached⟩))
        fun _ _ _ _ => .const _
    cases List.mem_singleton.mp hs
    exact h s st memo (.inl ⟨rfl, rfl, rfl⟩)

/-- The structural child is covered by the sites of its landed trace. -/
theorem Covered.hoist {k : DecodeKnot C} (e : RawExpr) {sc : ElabScope}
    {st : ECtx × Nat} {memo : CallMemo} {P : DecodeSite → Prop}
    (h : ∀ site, DecodeReached k (fun K => (callBodyRec C K).hoist e) sc st memo site → P site) :
    Covered C k (fun K => (callBodyRec C K).hoist e) sc st memo P :=
  let ⟨sites, trace⟩ := decodeActualHoist_trace C k e sc st memo
  ⟨sites, trace, fun site hs => h site ⟨sites, trace, hs⟩⟩

omit [FreshNames] in
private theorem run_bind {β γ : Type} {x : ElabM β} {f : β → ElabM γ} {sc : ElabScope}
    {st next : ECtx × Nat} {memo nextMemo : CallMemo} {v : β}
    (h : x sc st memo = .ok ((v, next), nextMemo)) :
    (x >>= f) sc st memo = f v sc next nextMemo := by
  change (do let ((a, s), n) ← x sc st memo; f a sc s n) = _
  rw [h]
  rfl

/-- Enter the arm of a call that constant folding leaves unchanged. -/
local macro "open_arm " e:term : tactic => `(tactic|
  (unfold hoistWith
   rw [show (liftM (RawExpr.foldConst $e) : ElabM RawExpr) = pure $e from rfl]
   simp -zeta only [pure_bind]))

/-- Equality that closing tactics do not solve by unifying an unknown side. -/
private def Opened {β : Type} (x y : β) : Prop := x = y

variable (C)

/-- The shared opening: the prelude block is covered at the state after the
actual opening, the resumed request at the state after the actual prelude. -/
private theorem afterSlice_covered (k : DecodeKnot C) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (view : RawExpr) (next : SliceView → RawExpr) (P : DecodeSite → Prop)
    (prelude : ∀ opened st1 memo1, sliceDecodeOpen view sc st memo = .ok ((opened, st1), memo1) →
      ∀ s st2 memo2, DecodeStmtReached C k sc opened.2 st1 memo1 s st2 memo2 →
        P ⟨.stmt s, sc, st2, memo2⟩)
    (resume : ∀ out st1 memo1,
      sliceDecodePrefix C (callBodyRec C k) view sc st memo = .ok ((out, st1), memo1) →
      Covered C k (fun K => (callBodyRec C K).hoist (next out.1)) sc st1 memo1 P) :
    Covered C k (fun K => do
      let fresh ← freshCapture "mv"
      let opened ← ElabM.lift (inlineSliceOpen (toString fresh) view)
      let Q ← (callBodyRec C K).elabStmtsP opened.2
      let out ← (callBodyRec C K).hoist (next opened.1)
      pure (Q ++ out.1, out.2)) sc st memo P := by
  refine .bind (.const _) fun fresh st1 memo1 h1 => .bind (.const _) fun opened st2 memo2 h2 => ?_
  have hopen : sliceDecodeOpen view sc st memo = .ok ((opened, st2), memo2) :=
    (run_bind h1).trans h2
  refine .bind (.stmts opened.2 (prelude opened st2 memo2 hopen)) fun Q st3 memo3 h3 =>
    .bind (resume (opened.1, Q) st3 memo3 ?_) fun _ _ _ _ => .const _
  exact (run_bind hopen).trans ((run_bind h3).trans rfl)

/-- `#sliceLength`: the reached prelude statements, then the opened length,
whose height is below the entry's. -/
theorem sliceLength_covered (k : DecodeKnot C) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (view : RawExpr) (P : DecodeSite → Prop)
    (prelude : ∀ opened st1 memo1, sliceDecodeOpen view sc st memo = .ok ((opened, st1), memo1) →
      ∀ s st2 memo2, DecodeStmtReached C k sc opened.2 st1 memo1 s st2 memo2 →
        P ⟨.stmt s, sc, st2, memo2⟩)
    (length : ∀ out st1 memo1,
      sliceDecodePrefix C (callBodyRec C k) view sc st memo = .ok ((out, st1), memo1) →
      height out.1.len < height (.call "#sliceLength" [view]) →
      Covered C k (fun K => (callBodyRec C K).hoist out.1.len) sc st1 memo1 P) :
    Covered C k (fun K => hoistWith C (callBodyRec C K) (.call "#sliceLength" [view]))
      sc st memo P := by
  open_arm (.call "#sliceLength" [view])
  exact afterSlice_covered C k sc st memo view SliceView.len P prelude fun out st1 memo1 run =>
    length out st1 memo1 run (sliceLength_run_request_lt C _ sc view out ⟨_, _, _, _, run⟩)

theorem sliceCopy_covered (k : DecodeKnot C) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (view : RawExpr) (P : DecodeSite → Prop) :
    Covered C k (fun K => hoistWith C (callBodyRec C K) (.call "#sliceCopy" [view]))
      sc st memo P := by
  rw [show (fun K => hoistWith C (callBodyRec C K) (.call "#sliceCopy" [view])) = _ from
    funext fun K => show Opened _ _ from by
      open_arm (.call "#sliceCopy" [view])
      split
      all_goals first
        | contradiction
        | (exfalso; simp_all; done)
        | (injections; subst_vars
           exact (‹∀ v : RawExpr, "#sliceCopy" = "#sliceCopy" → [view] = [v] → False› view rfl rfl).elim)
        | (injections; subst_vars; dsimp only; exact Eq.refl _)
        | (injections; subst_vars; trace_state; sorry)]
  trace_state
  sorry

theorem sliceIndex_covered (k : DecodeKnot C) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (off len ix past : RawExpr) (P : DecodeSite → Prop) :
    Covered C k (fun K => hoistWith C (callBodyRec C K) (.call "#sliceIndex" [off, len, ix, past]))
      sc st memo P := by
  open_arm (.call "#sliceIndex" [off, len, ix, past])
  dsimp only
  trace_state
  sorry

theorem bytesIndex_covered (k : DecodeKnot C) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (b i : RawExpr) (n : Nat) (P : DecodeSite → Prop) :
    Covered C k (fun K => hoistWith C (callBodyRec C K) (.call "#bytesIndex" [b, i, .num n]))
      sc st memo P := by
  open_arm (.call "#bytesIndex" [b, i, .num n])
  dsimp only
  trace_state
  sorry

end Solidity.ElabAgree.HoistSlice
