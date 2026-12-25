import Solidity.Correctness.Elab.KnotStable.CallDecreasesV2.Bounds
import Solidity.Correctness.Elab.KnotStable.RankCompose

/-! **The Call arm's decreases for a potential in any well-founded order.**

`reachedDecreases_of_boundsV2` proves `ReachedDecreases` at any knot from the
reserve `CallBoundsV2` of the parent call; the order need not be transitive.
`reached_of_reservesV2` states it for the parents that are `Outside`, which is
the hypothesis `dispatch` of `elabKernelTotal_of_open_guarded`.

The reserves stay hypotheses: no potential is given here, and
`Solidity.Goals.elabKernelTotal` is not proved. A parent that enters a body
needs no decrease (`call_cut_agreeV2`), and a declared `#callValue` is no
`Outside` parent, so `reached_of_reservesV2` leaves it out. -/
namespace Solidity.ElabKnotLaws.CallArm
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional
variable (C : Contract) [FreshNames] {α : Type} [WellFoundedRelation α]

variable {C} in
/-- A capture of an operand is within the reserve. -/
theorem CallBoundsV2.of_capture {p : Call → ElabScope → α} {sc : ElabScope}
    {f : String} {args : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat} {resNew : Bool}
    {bound : α} (b : CallBoundsV2 C p sc f args res w resNew bound) {s : RawStmt}
    (h : Capture (Operand args) s) : WellFoundedRelation.rel (p (.stmt s) sc) bound := by
  obtain ⟨e, T, y, he, rfl | rfl | rfl⟩ := h
  · exact (b.capture e he T y).1
  · exact (b.capture e he T y).2.1
  · exact (b.capture e he T y).2.2

/-- What a successful memory prefix generates, over the arguments of the parent
`f(args)` that invoked it on its first argument or on its own name. -/
theorem memoryPrefix_operands {sc : ElabScope} {f ty : String} {args as : List RawExpr}
    {h : RawExpr} (he : args = h :: as ∨ (h = .name f ∧ as = args)) {d : MemoryDispatchInput}
    (ho : ElabAgree.Out sc (memoryDispatchPrefix C h ty as) d) :
    (∀ s ∈ d.pre, Capture (Operand args) s) ∧ Operand args d.tag ∧
      DispatchNames d.actuals ∧ d.actuals.length ≤ args.length ∧ Candidates C sc d.cands := by
  have name (z : String) : Operand args (.name z) := .inr ⟨z, rfl⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := memoryPrefix_out C ho (Operand args)
    (by rcases he with rfl | ⟨rfl, _⟩
        · exact .inl (by simp)
        · exact name f)
    (by rcases he with rfl | ⟨_, rfl⟩
        · exact fun a ha => .inl (by simp [ha])
        · exact fun a ha => .inl ha) name
  refine ⟨h₁, h₂, h₃, ?_, h₅⟩
  rcases he with rfl | ⟨_, rfl⟩
  · simp [h₄]
  · exact Nat.le_of_eq h₄

/-- **`ReachedDecreases` from the reserve of the parent call**, in any
well-founded order and at any knot. -/
theorem reachedDecreases_of_boundsV2 {p : Call → ElabScope → α} {k : Knot Call (Call.Res C)}
    {sc : ElabScope} {f : String} {args : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat}
    {targets ctor resNew selfFrame : Bool}
    (b : CallBoundsV2 C p sc f args res w resNew
      (p (.callRet f args res w targets ctor resNew selfFrame) sc)) :
    ReachedDecreases C p k sc f args res w targets ctor resNew selfFrame := by
  constructor
  case memoryAlloc =>
    intro h ty as he st memo d st₁ m₁ ho
    refine statementsDecrease_of_mem (fun s hs => weighted_stmt_ltV2 (.inl rfl) fun _ => ?_) _ _
    rcases List.mem_append.mp hs with hs | hs
    · exact b.of_capture ((memoryPrefix_operands C he ⟨_, _, _, _, ho⟩).1 s hs)
    · cases List.mem_singleton.mp hs
      exact b.destination _ _
  case memoryDispatch =>
    intro h ty as he st memo d st₁ m₁ ho P st₂ m₂ _
    obtain ⟨_, ht, hn, hl, hc⟩ := memoryPrefix_operands C he ⟨_, _, _, _, ho⟩
    exact weighted_stmt_ltV2 (.inl rfl) fun _ =>
      b.memoryChain d.tag d.dst d.actuals d.cands ht hn hl hc.1 hc.2
  case valueNamed =>
    intro h as he st memo g st₁ m₁ ho
    cases callValueSelect_out C ⟨_, _, _, _, ho⟩
    exact weighted_ltV2 (.inl rfl) (fun _ _ _ _ _ _ _ _ e => by cases e; rfl)
      fun _ => b.named g as he
  case valueBranch =>
    intro h as he st memo ss Γ st₁ m₁ ho
    refine statementsDecrease_of_mem
      (fun s hs => weighted_stmt_ltV2 (.inr rfl) fun top => ?_) _ _
    rcases callValueSelect_out C ⟨_, _, _, _, ho⟩ with
      ⟨ty, j, rfl⟩ | ⟨r, r', g, t, rfl, hr, ht, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact (b.capture h (.inl (by simp [he])) _ _).1
      · exact b.captured top.symm h as j he
    · cases List.mem_singleton.mp hs
      exact b.member top.symm r r' g as _ he hr ht
  case internalCaptures =>
    intro ty ps rs _ st memo cands pre tag as Γ₀ st₁ m₁ ho
    have hs := internalDispatchPrefix_bounds C sc f ty ps rs args res w resNew _
      ⟨_, _, _, _, ho⟩
    have hs := shape_captures hs.1 (Operand args) (.inr ⟨f, rfl⟩) (fun _ => .inl)
      fun z => .inr ⟨z, rfl⟩
    exact statementsDecrease_of_mem (fun s h =>
      weighted_stmt_ltV2 (.inr rfl) fun _ => b.of_capture (hs.1 s h)) _ _
  case internalCandidates =>
    intro ty ps rs _ st memo cands pre tag as Γ₀ st₁ m₁ ho P st₂ m₂ _ Γ st₃ m₃ _
    have hs := internalDispatchPrefix_bounds C sc f ty ps rs args res w resNew _
      ⟨_, _, _, _, ho⟩
    have hc := internalPrefix_candidates C ⟨_, _, _, _, ho⟩
    exact loopGuard_of_mem (fun cand h _ _ _ _ _ _ _ => weighted_stmt_ltV2 (.inr rfl)
      fun top => b.candidate top.symm cand.1 as (hc.2 cand h) hs.2.1 hs.2.2.1) _ _ _
  case external =>
    intro ty ps rs _ st memo pre disp Γ st₁ m₁ ho
    obtain ⟨hp, r, sl, as, n, t, rfl, ha, hl, hn, ht⟩ := extPrefix_out C ⟨_, _, _, _, ho⟩
    refine statementsDecrease_of_mem
      (fun s hs => weighted_stmt_ltV2 (.inr rfl) fun top => ?_) _ _
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨T, y, e, rfl, rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | he⟩ := hp s hs
      · exact b.address top.symm T y
      · exact b.selector top.symm T y a
      · exact b.receiver top.symm T y a
      · exact (b.capture e (.inl he) T y).1
    · cases List.mem_singleton.mp hs
      exact b.selectorChain top.symm r sl as n t ha hl hn ht

end Solidity.ElabKnotLaws.CallArm

namespace Solidity.ElabKnotLaws.RankCompose
open Semantics ElabV2 ElabAgree ElabAgree.HoistConditional

/-- `reached_of_reserves` in any well-founded order: the Call decreases of the
parents that are `Outside` follow from their reserves, at any knot. At the
measured knot this is the hypothesis `dispatch` of `elabKernelTotal_of_open_guarded`. -/
theorem reached_of_reservesV2 [FreshNames] {C : Contract} {α : Type} [WellFoundedRelation α]
    {p : Call → ElabScope → α} {k : DecodeKnot C}
    (reserve : ∀ f args res w t c rn sf sc, Outside sc f c →
      CallArm.CallBoundsV2 C p sc f args res w rn (p (.callRet f args res w t c rn sf) sc)) :
    ∀ f args res w t c rn sf sc, Outside sc f c →
      CallArm.ReachedDecreases C p k sc f args res w t c rn sf :=
  fun f args res w t c rn sf sc h =>
    CallArm.reachedDecreases_of_boundsV2 C (reserve f args res w t c rn sf sc h)

/-- info: 'Solidity.ElabKnotLaws.RankCompose.reached_of_reservesV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reached_of_reservesV2

end Solidity.ElabKnotLaws.RankCompose
