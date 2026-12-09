import Solidity.Correctness.Elab.KnotStable.CallDispatchConditional
import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.KernelAssembly

/-! Call-arm stability at `ElabV3.weightedRank C p` for an arbitrary potential.
The only assumption is `ReachedDecreases`: strict decreases at the callbacks
that the memory, function-value and scalar (internal or external) dispatches
invoke, each at the scope and after the successful prefix that reaches it. The
dispatch prefixes take no callback, and no dispatch invokes the hoist callback
directly, so there is no hoist clause: hoists are reached only inside a
statement callback, which the cut replaces whole. Body entry needs no clause
either (`callBody_cut_agree`).

Boundary: the clauses follow the premises of `knotF_call_cut_agree`, which
ask for each dispatch at every type string and initial state. They are guarded
by the dispatch's own prefix, not by the branch of `elabCallRetCore` that
selects the dispatch (the type found for the callee, `ctor`, `targets`). -/
namespace Solidity.ElabKnotLaws.CallArm
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional
variable (C : Contract) [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- Strict decreases of the weighted rank below the parent call
`.callRet f args res w targets ctor resNew selfFrame` at `sc`, one clause per
callback site reached by a memory, function-value or scalar dispatch invoked
with this call's callee and arguments. `Returned` premises are the dispatch's
own guards: a refused prefix, a failed candidate check or an earlier refused
statement leaves later sites free. -/
structure ReachedDecreases (p : Call → ElabScope → α) (k : Knot Call (Call.Res C))
    (sc : ElabScope) (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (w : Nat) (targets ctor resNew selfFrame : Bool) : Prop where
  /-- Memory dispatch: the capture statements and the destination declaration. -/
  memoryAlloc : ∀ h ty as, (args = h :: as ∨ (h = .name f ∧ as = args)) →
    ∀ st memo d st₁ m₁, Returned (memoryDispatchPrefix C h ty as) sc st memo d st₁ m₁ →
      StatementsDecrease C (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.callRet f args res w targets ctor resNew selfFrame) sc)
        k sc (d.pre ++ [.declMemory d.dstTy d.dst none]) st₁ m₁
  /-- Memory dispatch: the generated dispatch statement, after the allocation ran. -/
  memoryDispatch : ∀ h ty as, (args = h :: as ∨ (h = .name f ∧ as = args)) →
    ∀ st memo d st₁ m₁, Returned (memoryDispatchPrefix C h ty as) sc st memo d st₁ m₁ →
      ∀ P st₂ m₂, Returned (elabStmtsPWith C (fun s => k (.stmt s))
          (d.pre ++ [.declMemory d.dstTy d.dst none])) sc st₁ m₁ P st₂ m₂ →
        WellFoundedRelation.rel (ElabV3.weightedRank C p (.stmt (d.dispatch sc)) sc)
          (ElabV3.weightedRank C p (.callRet f args res w targets ctor resNew selfFrame) sc)
  /-- Function value resolved to a declared name: the nested call entry. -/
  valueNamed : ∀ h as, args = h :: as →
    ∀ st memo g st₁ m₁, Returned (callValueSelect C h as res w resNew) sc st memo (.inl g) st₁ m₁ →
      WellFoundedRelation.rel
        (ElabV3.weightedRank C p (.callRet g as res w false false resNew false) sc)
        (ElabV3.weightedRank C p (.callRet f args res w targets ctor resNew selfFrame) sc)
  /-- Function value kept indirect: the generated capture-and-call branch. -/
  valueBranch : ∀ h as, args = h :: as →
    ∀ st memo ss Γ st₁ m₁,
      Returned (callValueSelect C h as res w resNew) sc st memo (.inr (ss, Γ)) st₁ m₁ →
      StatementsDecrease C (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.callRet f args res w targets ctor resNew selfFrame) sc)
        k { sc with top := false } ss st₁ m₁
  /-- Internal scalar dispatch: the argument capture statements. -/
  internalCaptures : ∀ ty ps rs, fnParts? ty = some (ps, rs, false) →
    ∀ st memo cands pre tag as Γ₀ st₁ m₁,
      Returned (internalDispatchPrefix C f ty ps rs args res w resNew)
        sc st memo (cands, pre, tag, as, Γ₀) st₁ m₁ →
      StatementsDecrease C (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.callRet f args res w targets ctor resNew selfFrame) sc)
        k { sc with top := false } pre st₁ m₁
  /-- Internal scalar dispatch: each candidate call whose own condition check
  succeeds, in candidate order, after the captures ran. -/
  internalCandidates : ∀ ty ps rs, fnParts? ty = some (ps, rs, false) →
    ∀ st memo cands pre tag as Γ₀ st₁ m₁,
      Returned (internalDispatchPrefix C f ty ps rs args res w resNew)
        sc st memo (cands, pre, tag, as, Γ₀) st₁ m₁ →
      ∀ P st₂ m₂, Returned (elabStmtsPWith C (fun s => k (.stmt s)) pre)
        { sc with top := false } st₁ m₁ P st₂ m₂ →
      ∀ Γ st₃ m₃, Returned nctx { sc with top := false } st₂ m₂ Γ st₃ m₃ →
        LoopGuard (candidateStep C k Γ tag as res)
          (fun cand _ => CandidateDecrease C (ElabV3.weightedRank C p)
            (ElabV3.weightedRank C p (.callRet f args res w targets ctor resNew selfFrame) sc)
            { sc with top := false } Γ tag as res cand)
          { sc with top := false } cands [] st₃ m₃
  /-- External dispatch: the capture and selector statements of its branch. -/
  external : ∀ ty ps rs, fnParts? ty = some (ps, rs, true) →
    ∀ st memo pre disp Γ st₁ m₁,
      Returned (extDispatchPrefix C f ty ps rs args res w resNew)
        sc st memo (pre, disp, Γ) st₁ m₁ →
      StatementsDecrease C (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.callRet f args res w targets ctor resNew selfFrame) sc)
        k { sc with top := false } (pre ++ disp) st₁ m₁

variable {C}

omit [DecidableRel (WellFoundedRelation.rel (α := α))] in
/-- The site clauses assemble the guarded dispatch conditions, with no loss. -/
theorem ReachedDecreases.dispatch {p : Call → ElabScope → α}
    {k : Knot Call (Call.Res C)} {sc : ElabScope} {f : String} {args : List RawExpr}
    {res : Option (Var × PrimTy)} {w : Nat} {targets ctor resNew selfFrame : Bool}
    (d : ReachedDecreases C p k sc f args res w targets ctor resNew selfFrame) :
    DispatchDecreases C (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.callRet f args res w targets ctor resNew selfFrame) sc)
      k sc f args res w resNew where
  memory h ty as he st memo dd st₁ m₁ hp :=
    ⟨d.memoryAlloc h ty as he st memo dd st₁ m₁ hp, fun P st₂ m₂ hP =>
      ⟨d.memoryDispatch h ty as he st memo dd st₁ m₁ hp P st₂ m₂ hP, fun _ _ _ _ => trivial⟩⟩
  value h as he st memo out st₁ m₁ ho := by
    cases out with
    | inl g => exact d.valueNamed h as he st memo g st₁ m₁ ho
    | inr out => exact d.valueBranch h as he st memo out.1 out.2 st₁ m₁ ho
  internal ty ps rs parts st memo cands pre tag as Γ₀ st₁ m₁ ho :=
    ⟨d.internalCaptures ty ps rs parts st memo cands pre tag as Γ₀ st₁ m₁ ho,
      d.internalCandidates ty ps rs parts st memo cands pre tag as Γ₀ st₁ m₁ ho⟩
  external ty ps rs parts st memo pre disp Γ st₁ m₁ ho :=
    d.external ty ps rs parts st memo pre disp Γ st₁ m₁ ho

variable (C)

/-- Cut agreement of the Call arm of `knotF` at one parent call and an
arbitrary knot, on every initial context, counter and memo. Refusals, memo
hits and entered bodies are those of `knotF_call_cut_agree`. -/
theorem call_cut_agree (p : Call → ElabScope → α) (k : Knot Call (Call.Res C))
    (sc : ElabScope) (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (w : Nat) (targets ctor resNew selfFrame : Bool)
    (d : ReachedDecreases C p k sc f args res w targets ctor resNew selfFrame) :
    Agree sc (knotF C k (.callRet f args res w targets ctor resNew selfFrame))
      (knotF C (cut (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.callRet f args res w targets ctor resNew selfFrame) sc) k)
        (.callRet f args res w targets ctor resNew selfFrame)) :=
  have h := dispatch_premises_cut C (ElabV3.weightedRank C p) k sc f args res w
    targets ctor resNew selfFrame d.dispatch
  knotF_call_cut_agree C p k sc f args res w targets ctor resNew selfFrame h.1 h.2.1 h.2.2

/-- The `callArm` premise of `stableOfArms` at `μ := ElabV3.weightedRank C p`. -/
theorem callArm (p : Call → ElabScope → α)
    (d : ∀ f args res w t c rn sf sc, ReachedDecreases C p
      (knotWith (ElabV3.weightedRank C p) C) sc f args res w t c rn sf) :
    ∀ f args res w t c rn sf sc,
      (knotF C (cut (ElabV3.weightedRank C p)
          (ElabV3.weightedRank C p (.callRet f args res w t c rn sf) sc)
          (knotWith (ElabV3.weightedRank C p) C)) (.callRet f args res w t c rn sf)).run sc =
        (knotF C (knotWith (ElabV3.weightedRank C p) C) (.callRet f args res w t c rn sf)).run sc :=
  fun f args res w t c rn sf sc => funext fun st => funext fun memo =>
    (call_cut_agree C p _ sc f args res w t c rn sf (d f args res w t c rn sf sc) st memo).symm

/-- Stability from the two remaining arms and the reached-site decreases. -/
theorem stable (p : Call → ElabScope → α)
    (hoistArm : ∀ e sc,
      (knotF C (cut (ElabV3.weightedRank C p) (ElabV3.weightedRank C p (.hoist e) sc)
          (knotWith (ElabV3.weightedRank C p) C)) (.hoist e)).run sc =
        (knotF C (knotWith (ElabV3.weightedRank C p) C) (.hoist e)).run sc)
    (stmtArm : ∀ s sc,
      (knotF C (cut (ElabV3.weightedRank C p) (ElabV3.weightedRank C p (.stmt s) sc)
          (knotWith (ElabV3.weightedRank C p) C)) (.stmt s)).run sc =
        (knotF C (knotWith (ElabV3.weightedRank C p) C) (.stmt s)).run sc)
    (d : ∀ f args res w t c rn sf sc, ReachedDecreases C p
      (knotWith (ElabV3.weightedRank C p) C) sc f args res w t c rn sf) :
    Stable (ElabV3.weightedRank C p) (knotF C) (knotWith (ElabV3.weightedRank C p) C) :=
  stableOfArms C _ hoistArm stmtArm (callArm C p d)

end Solidity.ElabKnotLaws.CallArm
