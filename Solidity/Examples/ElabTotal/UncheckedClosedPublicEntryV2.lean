import Solidity.Semantics.Run
import Solidity.Syntax.Elab.UncheckedEntryV2
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace
import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence.Hoist

/-! Controls for the public entry at a closed triple. Each takes the
fixed-point hypothesis `Closed D k`; no closed triple is exhibited here. -/
namespace Solidity.Examples.ElabTotal.UncheckedClosedPublicEntryV2
open Solidity.UncheckedPublicEntryV2 Solidity.UncheckedClosedPublicEntryV2
  UncheckedNegationProducerV2
variable [FreshNames]

/-- Recursive callback use, written out: `unchecked { unchecked { d = -a; } }`
runs the producer under two branch scopes, for every signed width. -/
theorem doubly_nested (D : Contract) (k : Callbacks D) (h : Closed D k) (rc : ElabRec D)
    (Γ : ECtx) (d a : String) (m n counter : Nat) (rd ra : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    k.statement (.unchecked [.unchecked [.assign (.name d) (.unop .neg (.name a))]])
      sc (Γ,counter) memo =
    uncheckedScope (uncheckedScope (produceRaw D rc n d a)) sc (Γ,counter) memo :=
  h.nested rc Γ d a m n counter rd ra memo hd ha 1 sc

/-- The doubly nested route with its complete result: the exact emitted
program, the caller's context, the final counter, the memo and the fit error. -/
theorem doubly_nested_exact (D : Contract) (k : Callbacks D) (h : Closed D k)
    (Γ : ECtx) (d a : String) (m n counter : Nat)
    (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256) (rd ra : List (String × Nat))
    (ia id : Idx Γ.toNCtx.ctx (.val .int))
    (ha : rawFind Γ a = some ⟨.val .int n ra,ia⟩)
    (hd : rawFind Γ d = some ⟨.val .int m rd,id⟩) (sc : ElabScope) (memo : CallMemo) :
    let mode := {sc with unchecked := true, top := false}
    let j := start D Γ mode d a counter
    let y := toString (Var.fresh "se" (j+1))
    let after : ECtx := (y,.val .int n)::(toString (Var.fresh "se" j),.val .uint 256)::Γ
    k.statement (.unchecked [.unchecked [.assign (.name d) (.unop .neg (.name a))]])
      sc (Γ,counter) memo = (do
        fitCheck D after .int m (.name y)
        pure ((emitted D Γ n j ia id,(Γ,j+2)),memo)) := by
  have la := rawFind_type Γ a
  have ld := rawFind_type Γ d
  rw [ha] at la
  rw [hd] at ld
  dsimp only
  rw [doubly_nested D k h (callbacks D k) Γ d a m n counter rd ra sc memo ld.symm la.symm,
    uncheckedScope_run, uncheckedScope_run,
    produceRaw_run D (callbacks D k) Γ d a n m counter valid ra rd ia id ha hd]
  simp only [bind_assoc, pure_bind]

/-- A nested preprocessing error surfaces before any callback runs. -/
theorem nested_preprocessing_error (D : Contract) (k : Callbacks D) (h : Closed D k)
    (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    k.statement (.unchecked [.unchecked [.checked .checking []]]) sc (Γ,n) memo =
      .error "`checked { … }` inside `unchecked { … }`: its operations wrap there" := by
  rw [h.unchecked]
  simp only [uncheckStmts]
  rfl

/-- The closed-self equation, the call route and the hoist route hold together
at the triple. -/
theorem self_and_call (D : Contract) (k : Callbacks D) (h : Closed D k) :
    k.statement = statementRaw D {callbacks D k with elabStmtP := k.statement} ∧
    @PanicProducerRec.elabCallRet D (panicProducerWithCallbacks D k.statement k.callRet) =
      (fun f args res w t c rn sf =>
        elabCallRetWith D (callbacks D k) f args res w t c rn sf) ∧
    k.hoistCall = hoistWith D (callbacks D k) :=
  ⟨h.closed_self, h.panic.1, h.hoistCall⟩

/-- A statement in checked mode at the triple is the frozen closed action. -/
theorem checked_top (D : Contract) (k : Callbacks D) (h : Closed D k) (s : RawStmt)
    (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    k.statement s {sc with unchecked := false} (Γ,n) memo =
      elabStmtPClosedWith D (callbacks D k) s {sc with unchecked := false} (Γ,n) memo :=
  h.checked s {sc with unchecked := false} Γ n memo rfl

/-- The triple's own record places the negation at every signed width. -/
theorem placed_at_record (D : Contract) (k : Callbacks D) (h : Closed D k) (Γ : ECtx)
    (d a : String) (m n counter : Nat) (rd ra : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    (callbacks D k).elabScope Γ.toNCtx
      [.unchecked [.assign (.name d) (.unop .neg (.name a))]] sc (Γ,counter) memo = (do
      let ((program, st), mm) ← placedRaw D (callbacks D k) n d a
        {sc with unchecked := true, top := false} Γ counter memo
      pure ((program, (Γ,st.2)),mm)) :=
  h.placed (callbacks D k) Γ d a m n counter rd ra sc memo hd ha

/-- At any fixed point of the indexed functional, the statement entry of the
knot itself runs the doubly nested negation through two unchecked scopes. -/
theorem knot_doubly_nested (D : Contract)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res D))
    (fixed : ModifiedCallbackClosureV2.modifiedKnotF D K = K) (rc : ElabRec D)
    (Γ : ECtx) (d a : String) (m n counter : Nat) (rd ra : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    K (.stmt (.unchecked [.unchecked [.assign (.name d) (.unop .neg (.name a))]]))
      sc (Γ,counter) memo =
    scopes 2 (produceRaw D rc n d a) sc (Γ,counter) memo :=
  (Closed.of_knot D K fixed).nested rc Γ d a m n counter rd ra memo hd ha 1 sc

#print axioms knot_doubly_nested
#print axioms doubly_nested_exact
#print axioms nested_preprocessing_error
end Solidity.Examples.ElabTotal.UncheckedClosedPublicEntryV2
