import Solidity.Correctness.Elab.KnotStable.CallDecreases.External

/-! **The Call arm's decreases, reduced to inequalities on the potential.**
`ReachedDecreases` holds for every potential in `Nat` that grants the parent
call the reserve `CallBounds`, at any knot.

Where the potential must decrease: the memory dispatch and the named function
value run their callbacks at the parent's own scope, so their scope component
never moves (except below a constructor parent). The branch of a kept function
value, and both scalar dispatches, clear `top`; from a scope that is already
below the top the component is unchanged there too. `CallBounds` asks for the
inequality at every site, also where the scope component alone would do.

The reserve cannot be granted at every parent by a potential that also
decreases from a statement to the call it makes: `ReachedDecreases` admits a
dispatch through a declared function name, which then generates the parent
again (`bounds_conflict` in the examples of `ElabTotal`). -/
namespace Solidity.ElabKnotLaws.CallArm
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional
variable (C : Contract) [FreshNames]

omit [FreshNames] in
private theorem Returned.out {β : Type} {x : ElabM β} {sc st memo v st' memo'}
    (h : Returned x sc st memo v st' memo') : Out sc x v := ⟨st, memo, st', memo', h⟩

/-- A capture of an operand is within the reserve. -/
theorem CallBounds.of_capture {C : Contract} {p : Call → ElabScope → Nat} {sc : ElabScope}
    {f : String} {args : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat} {resNew : Bool}
    {bound : Nat} (b : CallBounds C p sc f args res w resNew bound) {s : RawStmt}
    (h : Capture (Operand args) s) : p (.stmt s) sc < bound := by
  obtain ⟨e, T, y, he, rfl | rfl | rfl⟩ := h
  · exact (b.capture e he T y).1
  · exact (b.capture e he T y).2.1
  · exact (b.capture e he T y).2.2

/-- **`ReachedDecreases` from the reserve of the parent call**, at any knot. -/
theorem reachedDecreases {p : Call → ElabScope → Nat} {k : Knot Call (Call.Res C)}
    {sc : ElabScope} {f : String} {args : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat}
    {targets ctor resNew selfFrame : Bool}
    (b : CallBounds C p sc f args res w resNew
      (p (.callRet f args res w targets ctor resNew selfFrame) sc)) :
    ReachedDecreases C p k sc f args res w targets ctor resNew selfFrame := by
  have name (z : String) : Operand args (.name z) := .inr ⟨z, rfl⟩
  have memory {h ty as} (he : args = h :: as ∨ (h = .name f ∧ as = args)) {d}
      (ho : Out sc (memoryDispatchPrefix C h ty as) d) :
      (∀ s ∈ d.pre, Capture (Operand args) s) ∧ Operand args d.tag ∧
        DispatchNames d.actuals ∧ d.actuals.length ≤ args.length ∧
        Candidates C sc d.cands := by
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
  constructor
  case memoryAlloc =>
    intro h ty as he st memo d st₁ m₁ ho
    refine statementsDecrease_of_mem (fun s hs => weighted_stmt_lt (.inl rfl) ?_) _ _
    rcases List.mem_append.mp hs with hs | hs
    · exact b.of_capture ((memory he (Returned.out ho)).1 s hs)
    · cases List.mem_singleton.mp hs
      exact b.destination _ _
  case memoryDispatch =>
    intro h ty as he st memo d st₁ m₁ ho P st₂ m₂ _
    obtain ⟨_, ht, hn, hl, hc⟩ := memory he (Returned.out ho)
    refine weighted_stmt_lt (.inl rfl) (b.memoryChain d.tag d.dst d.actuals d.cands _
      ht hn hl hc.1 hc.2 ?_)
    split
    · exact .inr rfl
    · exact .inl rfl
  case valueNamed =>
    intro h as he st memo g st₁ m₁ ho
    cases callValueSelect_out C (Returned.out ho)
    exact weighted_lt (.inl rfl) (fun _ _ _ _ _ _ _ _ e => by cases e; rfl) (b.named g as he)
  case valueBranch =>
    intro h as he st memo ss Γ st₁ m₁ ho
    refine statementsDecrease_of_mem (fun s hs => weighted_stmt_lt (.inr rfl) ?_) _ _
    rcases callValueSelect_out C (Returned.out ho) with
      ⟨ty, j, rfl⟩ | ⟨r, r', g, t, rfl, hr, ht, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact (b.capture h (.inl (by simp [he])) _ _).1
      · exact b.captured h as j he
    · cases List.mem_singleton.mp hs
      exact b.member r r' g as _ he hr ht
  case internalCaptures =>
    intro ty ps rs _ st memo cands pre tag as Γ₀ st₁ m₁ ho
    have hs := internalDispatchPrefix_bounds C sc f ty ps rs args res w resNew _ (Returned.out ho)
    have hs := shape_captures hs.1 (Operand args) (name f) (fun _ => .inl) name
    exact statementsDecrease_of_mem (fun s h =>
      weighted_stmt_lt (.inr rfl) (b.of_capture (hs.1 s h))) _ _
  case internalCandidates =>
    intro ty ps rs _ st memo cands pre tag as Γ₀ st₁ m₁ ho P st₂ m₂ _ Γ st₃ m₃ _
    have hs := internalDispatchPrefix_bounds C sc f ty ps rs args res w resNew _ (Returned.out ho)
    have hc := internalPrefix_candidates C (Returned.out ho)
    exact loopGuard_of_mem (fun cand h _ _ _ _ _ _ _ => weighted_stmt_lt (.inr rfl)
      (b.candidate cand.1 as (hc.2 cand h) hs.2.1 hs.2.2.1)) _ _ _
  case external =>
    intro ty ps rs _ st memo pre disp Γ st₁ m₁ ho
    obtain ⟨hp, r, sl, as, n, t, rfl, ha, hl, hn, ht⟩ := extPrefix_out C (Returned.out ho)
    refine statementsDecrease_of_mem (fun s hs => weighted_stmt_lt (.inr rfl) ?_) _ _
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨T, y, e, rfl, rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | he⟩ := hp s hs
      · exact b.address T y
      · exact b.selector T y a
      · exact b.receiver T y a
      · exact (b.capture e (.inl he) T y).1
    · cases List.mem_singleton.mp hs
      exact b.selectorChain r sl as n t ha hl hn ht

/-- The `callArm` premise of `stableOfArms` from the reserves of all parents.
A potential that also decreases from a call statement to its call cannot meet
this premise (`bounds_conflict`, in the examples): it becomes usable for a full
rank only once the clauses of `ReachedDecreases` are guarded by the branch of
`elabCallRetCore` that dispatches. `reachedDecreases` is per parent and unaffected. -/
theorem callArm_of_bounds (p : Call → ElabScope → Nat)
    (b : ∀ f args res w t c rn sf sc, CallBounds C p sc f args res w rn
      (p (.callRet f args res w t c rn sf) sc)) :
    ∀ f args res w t c rn sf sc,
      (knotF C (cut (ElabV3.weightedRank C p)
          (ElabV3.weightedRank C p (.callRet f args res w t c rn sf) sc)
          (knotWith (ElabV3.weightedRank C p) C)) (.callRet f args res w t c rn sf)).run sc =
        (knotF C (knotWith (ElabV3.weightedRank C p) C) (.callRet f args res w t c rn sf)).run sc :=
  callArm C p fun f args res w t c rn sf sc => reachedDecreases C (b f args res w t c rn sf sc)

/-- info: 'Solidity.ElabKnotLaws.CallArm.reachedDecreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reachedDecreases

/-- info: 'Solidity.ElabKnotLaws.CallArm.callArm_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms callArm_of_bounds

end Solidity.ElabKnotLaws.CallArm
