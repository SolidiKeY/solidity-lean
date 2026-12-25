import Solidity.Correctness.Elab.KnotStable.TryDecreases

/-! **Decreases of the Stmt arm at `try`/`catch`, in any well-founded order.**
`TryBounds` fixes potentials on natural numbers. `TryBoundsV2` asks the same six
inequalities of a potential in any type with a `WellFoundedRelation`; version 1 is
its instance on `Nat` (`tryBoundsV2_iff`). `tryCallV2` covers every `try` entry,
reader, state and memo, through the landed certificate `tryCall_below`.

No proof here assumes the order transitive. This neither defines `rankV3` nor
proves `Solidity.Goals.elabKernelTotal`: `TryBoundsV2` at a concrete potential and
`OutputsWithin R` at the measured knot remain hypotheses. -/
namespace Solidity.ElabAgree.TryDecreases
open Semantics ElabV2 StmtDecreases StmtArmConditional HoistCallTailDecreases
open HoistBuiltinDecreases (OutputsWithin)

variable {C : Contract} {R : RawExpr → RawExpr → Prop}
  {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}
  {e : RawExpr} {g : String} {args : List RawExpr} {rets : List (RawTy × String)}
  {ok err : List RawStmt} {code : Option String} {pnc other : List RawStmt} {sc : ElabScope}

/-- `TryBounds` for a potential in any well-founded order: the same six fields, each
`<` replaced by the order of `α`. The remarks there on `R` and on the values the
fields range over apply here too. -/
structure TryBoundsV2 [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : Call → ElabScope → α)
    (e : RawExpr) (g : String) (args : List RawExpr) (rets : List (RawTy × String))
    (ok err : List RawStmt) (code : Option String) (pnc other : List RawStmt) (sc : ElabScope)
    (bound : α) : Prop where
  /-- What hoisting the receiver or an argument requests, after the pure preprocessing. -/
  operand : ∀ s' Γ, Prepared C sc Γ (.tryCall e g args rets ok err code pnc other) s' →
    ∀ a ∈ s'.exprs, ∀ i, Requests C R a i → WellFoundedRelation.rel (p i sc) bound
  /-- The attempted self call: an external entry in scope, on as many simple values
  as there are arguments. -/
  attempt : sc.funs.any (·.1 == g) = true → fnExternalEntry C g = true →
    ∀ raw targets, raw.length = args.length → (∀ a ∈ raw, SimpleRaw a) →
      WellFoundedRelation.rel (p (.callRet g raw none 256 targets false false true) sc) bound
  /-- The generated decode checks, at the statement's own reader. -/
  check : ∀ t, DecodeCheck rets t → WellFoundedRelation.rel (p (.stmt t) sc) bound
  /-- The success block and a `Panic` clause that binds no data keep the reader, `top` included. -/
  own : ∀ t, t ∈ ok ∨ (RawStmt.catchBinder? pnc).1 = none ∧ t ∈ pnc →
    WellFoundedRelation.rel (p (.stmt t) sc) bound
  /-- The clauses elaborated in a scope of their own, below the top. -/
  clause : ∀ t, t ∈ err ∨ t ∈ pnc ∨ t ∈ other →
    WellFoundedRelation.rel (p (.stmt t) {sc with top := false}) bound
  /-- A clause's data binder, elaborated as a bare declaration. -/
  binder : ∀ T x n, .declMemory T x (some (.name n)) ∈ err ++ pnc ++ other →
    WellFoundedRelation.rel (p (.stmt (.declMemory T x none)) {sc with top := false}) bound

variable [FreshNames]

/-- Version 1 is version 2 on natural numbers. -/
theorem tryBoundsV2_iff {p : Call → ElabScope → Nat} {bound : Nat} :
    TryBoundsV2 C R p e g args rets ok err code pnc other sc bound ↔
      TryBounds C R p e g args rets ok err code pnc other sc bound :=
  ⟨fun b => ⟨b.operand, b.attempt, b.check, b.own, b.clause, b.binder⟩,
    fun b => ⟨b.operand, b.attempt, b.check, b.own, b.clause, b.binder⟩⟩

namespace AnyOrder

/-- The sites admitted below a statement entry; `StmtDecreases.Under` in any order. -/
def Under (C : Contract) (p : Call → ElabScope → α) (s : RawStmt) (sc : ElabScope)
    (site : DecodeSite) : Prop :=
  WellFoundedRelation.rel (ElabV3.weightedRank C p site.entry site.scope)
    (ElabV3.weightedRank C p (.stmt s) sc)

omit [FreshNames] in
/-- `StmtDecreases.under_branch` in any order, for a reader that only leaves the top. -/
theorem under_branch {s t : RawStmt} {st memo}
    (h : WellFoundedRelation.rel (p (.stmt t) {sc with top := false}) (p (.stmt s) sc)) :
    Under C p s sc ⟨.stmt t, {sc with top := false}, st, memo⟩ := by
  change WellFoundedRelation.rel
    (({sc with top := false} : ElabScope).callRank C false, p (.stmt t) {sc with top := false})
    (sc.callRank C false, p (.stmt s) sc)
  rcases callRank_branch C sc with e | l
  · rw [e]; exact Prod.Lex.right _ h
  · exact Prod.Lex.left _ _ l

omit [FreshNames] in
/-- A request keeps the reader, and is no constructor call. -/
theorem request_under {a : RawExpr} {i : Call} (h : Requests C R a i) {s : RawStmt}
    {st memo} (lower : WellFoundedRelation.rel (p i sc) (p (.stmt s) sc)) :
    Under C p s sc ⟨i, sc, st, memo⟩ := by
  induction h with
  | operand _ _ ih => exact ih lower
  | _ => exact Prod.Lex.right _ lower

end AnyOrder

/-- **The Stmt arm's decreases at a `try` entry**, for every potential within its
`TryBoundsV2`, in any well-founded order. `outputs` is the one fact that is not an
inequality, as in `tryCall`. The order is decidable because the statement mentions the
measured knot, whose cut tests it. -/
theorem tryCallV2 [DecidableRel (WellFoundedRelation.rel (α := α))]
    (b : TryBoundsV2 C R p e g args rets ok err code pnc other sc
      (p (.stmt (.tryCall e g args rets ok err code pnc other)) sc))
    (outputs : OutputsWithin R (knotWith (ElabV3.weightedRank C p) C)) (st memo) :
    StmtSelectedDecreasesAt C p (.tryCall e g args rets ok err code pnc other) sc st memo :=
  tryCall_below e g args rets ok err code pnc other sc st memo (R := R)
    (B := AnyOrder.Under C p (.tryCall e g args rets ok err code pnc other) sc)
    (fun a sc st m v st' m' run => outputs a sc v ⟨st, m, st', m', run⟩)
    (fun s' prep a ha i hi _ _ => AnyOrder.request_under hi (b.operand s' st.1 prep a ha i hi))
    { attempt := fun declared entry raw targets len simple _ _ =>
        Prod.Lex.right _ (b.attempt declared entry raw targets len simple)
      check := fun t ht _ _ => Prod.Lex.right _ (b.check t ht)
      success := fun t ht _ _ => Prod.Lex.right _ (b.own t (.inl ht))
      panic := fun unbound t ht _ _ => Prod.Lex.right _ (b.own t (.inr
        ⟨unbound, (catchBinder_mem ht).resolve_right fun bound => bound.1 unbound⟩))
      clause := fun ss hss t ht _ _ => AnyOrder.under_branch <| by
        rcases catchBinder_mem ht with ht | ⟨_, T, x, n, hm, rfl⟩
        · exact b.clause t (by rcases hss with rfl | rfl | rfl <;> simp [ht])
        · exact b.binder T x n (by rcases hss with rfl | rfl | rfl <;> simp [hm]) }

/-- info: 'Solidity.ElabAgree.TryDecreases.tryBoundsV2_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tryBoundsV2_iff

/-- info: 'Solidity.ElabAgree.TryDecreases.tryCallV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tryCallV2

end Solidity.ElabAgree.TryDecreases
