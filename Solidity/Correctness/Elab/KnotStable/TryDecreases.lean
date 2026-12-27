import Solidity.Correctness.Elab.KnotStable.TryDecreases.Entry
import Solidity.Correctness.Elab.KnotStable.StmtDecreases
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Bounds

/-! **Decreases of the Stmt arm at `try`/`catch`**, from inequalities on the potential.
`tryCall` covers every `try` entry, reader, state and memo; its certificate
(`tryCall_below`) follows production.

This neither defines `rankV3` nor proves `Solidity.Goals.elabKernelTotal`. Two
hypotheses remain: `TryBounds`, inequalities for a concrete rank to discharge, and
`OutputsWithin R` at the measured knot, supplied by the step `et3r-hoist-outputs-within`.
The self call is `TryBounds.attempt`: nothing of `et3r-call-decrease-bounds-rest` is used. -/
namespace Solidity.ElabAgree.TryDecreases
open Semantics ElabV2 StmtDecreases StmtArmConditional HoistCallTailDecreases
open HoistBuiltinDecreases (OutputsWithin)

variable {C : Contract} [FreshNames] {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat}
  {e : RawExpr} {g : String} {args : List RawExpr} {rets : List (RawTy × String)}
  {ok err : List RawStmt} {code : Option String} {pnc other : List RawStmt} {sc : ElabScope}

/-- **What a potential owes one `try` entry** whose own potential is `bound`, at the
readers production uses. `R e e'` relates an expression to what hoisting may return
for it, as in `Requests`; `fun _ _ => True` suits controls only: no rank that grows
with a declaration's initializer pays every output. `attempt`, `check` and `binder`
range over more values, widths and positions than production issues. -/
structure TryBounds (C : Contract) (R : RawExpr → RawExpr → Prop) (p : Call → ElabScope → Nat)
    (e : RawExpr) (g : String) (args : List RawExpr) (rets : List (RawTy × String))
    (ok err : List RawStmt) (code : Option String) (pnc other : List RawStmt) (sc : ElabScope)
    (bound : Nat) : Prop where
  /-- What hoisting the receiver or an argument requests, after the pure preprocessing. -/
  operand : ∀ s' Γ, Prepared C sc Γ (.tryCall e g args rets ok err code pnc other) s' →
    ∀ a ∈ s'.exprs, ∀ i, Requests C R a i → p i sc < bound
  /-- The attempted self call: an external entry in scope, on as many simple values
  as there are arguments. It is asked whether the attempt succeeds or is recovered from. -/
  attempt : sc.funs.any (·.1 == g) = true → fnExternalEntry C g = true →
    ∀ raw targets, raw.length = args.length → (∀ a ∈ raw, SimpleRaw a) →
      p (.callRet g raw none 256 targets false false true) sc < bound
  /-- The generated decode checks, at the statement's own reader. -/
  check : ∀ t, DecodeCheck rets t → p (.stmt t) sc < bound
  /-- The success block and a `Panic` clause that binds no data keep the reader, `top` included. -/
  own : ∀ t, t ∈ ok ∨ (RawStmt.catchBinder? pnc).1 = none ∧ t ∈ pnc → p (.stmt t) sc < bound
  /-- The clauses elaborated in a scope of their own, below the top. -/
  clause : ∀ t, t ∈ err ∨ t ∈ pnc ∨ t ∈ other → p (.stmt t) {sc with top := false} < bound
  /-- A clause's data binder, elaborated as a bare declaration. -/
  binder : ∀ T x n, .declMemory T x (some (.name n)) ∈ err ++ pnc ++ other →
    p (.stmt (.declMemory T x none)) {sc with top := false} < bound

omit [FreshNames] in
/-- A request keeps the reader, and is no constructor call. -/
private theorem request_under {a : RawExpr} {i : Call} (h : Requests C R a i) {s : RawStmt}
    {st memo} (lower : p i sc < p (.stmt s) sc) : Under C p s sc ⟨i, sc, st, memo⟩ := by
  induction h with
  | operand _ _ ih => exact ih lower
  | _ => exact Prod.Lex.right _ lower

/-- **The Stmt arm's decreases at a `try` entry**, for every potential within its
`TryBounds`. `outputs` is the one fact that is not an inequality: every value the
measured knot's hoister returns is related by `R` to its source. The step
`et3r-hoist-outputs-within` supplies it; it is trivial when `R` relates everything. -/
theorem tryCall (b : TryBounds C R p e g args rets ok err code pnc other sc
      (p (.stmt (.tryCall e g args rets ok err code pnc other)) sc))
    (outputs : OutputsWithin R (knotWith (ElabV3.weightedRank C p) C)) (st memo) :
    StmtSelectedDecreasesAt C p (.tryCall e g args rets ok err code pnc other) sc st memo :=
  tryCall_below e g args rets ok err code pnc other sc st memo (R := R)
    (fun a sc st m v st' m' run => outputs a sc v ⟨st, m, st', m', run⟩)
    (fun s' prep a ha i hi _ _ => request_under hi (b.operand s' st.1 prep a ha i hi))
    { attempt := fun declared entry raw targets len simple _ _ =>
        Prod.Lex.right _ (b.attempt declared entry raw targets len simple)
      check := fun t ht _ _ => Prod.Lex.right _ (b.check t ht)
      success := fun t ht _ _ => Prod.Lex.right _ (b.own t (.inl ht))
      panic := fun unbound t ht _ _ => Prod.Lex.right _ (b.own t (.inr
        ⟨unbound, (catchBinder_mem ht).resolve_right fun bound => bound.1 unbound⟩))
      clause := fun ss hss t ht _ _ => under_branch rfl rfl rfl <| by
        rcases catchBinder_mem ht with ht | ⟨_, T, x, n, hm, rfl⟩
        · exact b.clause t (by rcases hss with rfl | rfl | rfl <;> simp [ht])
        · exact b.binder T x n (by rcases hss with rfl | rfl | rfl <;> simp [hm]) }

/-- info: 'Solidity.ElabAgree.TryDecreases.tryCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tryCall

end Solidity.ElabAgree.TryDecreases
