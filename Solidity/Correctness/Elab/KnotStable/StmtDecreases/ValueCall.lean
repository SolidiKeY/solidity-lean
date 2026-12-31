import Solidity.Correctness.Elab.KnotStable.StmtDecreases.AnyHoist
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Discard
import Solidity.Correctness.Elab.KnotStable.TryDecreases.Arm
import Solidity.Correctness.Elab.ModifiedCallbackClosureV2.Functional

/-! Callback bounds for a send that forwards all the gas. Production can
attempt a self-call to a `receive` with no parameters, returns, or modifiers.
A usable self-call body leads to outcome assignments at the statement and
branch readers. Production can fall back to a plain send. `anyValueSend`
takes the `Within` premise and bounds the hoists and selected callbacks. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence
open HoistCallTailDecreases (Requests)

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- The reader production elaborates `receive`'s body `d` at. -/
def receiveReader (d : FunDecl) (sc : ElabScope) : ElabScope :=
  { sc with
    funs := sc.funs.map fun (n, e) => if n == "receive" then (n, { d with
      params := [("msgValue$", .prim .uint)], body := d.body.map (RawStmt.selfFrame (.name "msgValue$")) }) else (n, e)
    selfValue := .name ("msgValue$" ++ "nested") }

omit [FreshNames] in
/-- A caught stage: a refusal is replaced by a known outcome. -/
theorem caught_below {β : Type} {F : DecodeKnot C → ElabM β} (h : ElabM β) {sc st memo}
    (inner : Below C k B F sc st memo) : Below C k B (fun K => tryCatch (F K) fun _ => h) sc st memo :=
  TryDecreases.recover_below (H := fun _ _ => h) inner (fun _ _ => .const _ _ _ _)

theorem receive_below {Γ : NCtx} (v : RawExpr) (sc st memo)
    (body : ∀ d, sc.funs.find? (·.1 == "receive") = some ("receive", d) → (d.params.isEmpty && d.rets.isEmpty && d.mods.isEmpty) = true →
      ∀ st memo, B ⟨.callRet "receive" [v] none 256 true false false true, receiveReader d sc, st, memo⟩) :
    Below C k B (fun K => receiveSelfBodyWith C (ElabRefine.prodOf K)
        (Γ := Γ) v) sc st memo := by
  unfold receiveSelfBodyWith
  refine .bind (.const _ _ _ _) fun sc' _ _ here => ?_
  cases here
  dsimp only
  split
  · rename_i n d found
    have name : n = "receive" := by simpa using List.find?_some found
    subst name
    refine .ite (fun plain => .known rfl ?_) fun _ => .const _ _ _ _
    refine .bind (caught_below _ (.bind (.reader _ (.call _ _ _ _ (body d found plain _ _))) fun _ _ _ _ => .const _ _ _ _))
      fun _ _ _ _ => .const _ _ _ _
  · exact .const _ _ _ _

/-- Sufficient bounds for an eligible receive call and the outcome assignments
at the statement and branch readers. -/
structure ValueCallBelow (C : Contract) (sc : ElabScope) (x a : RawExpr) (B : DecodeSite → Prop) : Prop where
  body : ∀ d, sc.funs.find? (·.1 == "receive") = some ("receive", d) → (d.params.isEmpty && d.rets.isEmpty && d.mods.isEmpty) = true →
    ∀ st memo, B ⟨.callRet "receive" [a] none 256 true false false true, receiveReader d sc, st, memo⟩
  write : ∀ b st memo, B ⟨.stmt (.assign x (.bool b)), sc, st, memo⟩
  nested : ∀ st memo, B ⟨.stmt (.assign x (.bool false)), {sc with top := false}, st, memo⟩

theorem valueCall_below {Γ : NCtx} (ix) (x e a : RawExpr) (sc st memo) (own : ValueCallBelow C sc x a B) :
    Below C k B (fun K => (callBodyRec C K).elabValueCall Γ ix x e a) sc st memo := by
  change Below C k B (fun K => elabValueCallWith C (ElabRefine.prodOf K)
    Γ ix x e a) sc st memo
  have write b := fun st memo => stmts_below (C := C) (k := k) (B := B) [.assign x (.bool b)] sc st memo
    fun _ m => List.mem_singleton.mp m ▸ own.write b
  have nested Γ := fun st memo => scope_below (C := C) (k := k) (B := B) Γ [.assign x (.bool false)] sc st memo
    fun _ m => List.mem_singleton.mp m ▸ own.nested
  unfold elabValueCallWith
  repeat' first
    | exact .const _ _ _ _
    | refine .bind (receive_below a sc _ _ own.body) fun _ _ _ _ => ?_
    | refine .bind (write _ _ _) fun _ _ _ _ => ?_
    | refine .bind (nested _ _ _) fun _ _ _ _ => ?_
    | refine .bind (.const _ _ _ _) fun _ _ _ here => ?_
    | refine .ite (fun _ => ?_) fun _ => ?_
    | split

/-- The arm of a send that forwards all the gas. -/
theorem gas_final (T : Option RawTy) (x r a : RawExpr) (sc st memo) (own : ValueCallBelow C sc x a B) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.send T x r a true)) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  unfold elabStmt1With
  dsimp only
  repeat' first
    | exact .const _ _ _ _
    | exact valueCall_below _ _ _ _ _ _ _ own
    | refine .bind (valueCall_below _ _ _ _ _ _ _ own) fun _ _ _ _ => ?_
    | refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    | refine .ite (fun _ => ?_) fun _ => ?_
    | split

section Potential
variable {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat}

omit [FreshNames] in
/-- `receive`'s reader has the statement's scope rank. -/
theorem under_receive {s : RawStmt} {d : FunDecl} {sc : ElabScope} {f as res w targets new self st memo}
    (h : p (.callRet f as res w targets false new self) (receiveReader d sc) < p (.stmt s) sc) :
    Under C p s sc ⟨.callRet f as res w targets false new self, receiveReader d sc, st, memo⟩ := by
  have level : (receiveReader d sc).callRank C = sc.callRank C := by
    simp [ElabScope.callRank, receiveReader, ElabScope.unframedCount]
  change Prod.Lex _ _ ((receiveReader d sc).callRank C, _) _
  rw [level]
  exact Prod.Lex.right _ h

/-- **`(x, ) = r.call{value: a}("");`**: bounds for the receiver and amount hoists, the eligible
receive callback and the outcome assignments. -/
theorem anyValueSend (out : Within C R p) (T : Option RawTy) (x r a : RawExpr) (sc st memo)
    (low : ∀ Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
      ∀ e, e = r' ∨ e = a' → ∀ i, Requests C R e i → p i sc < p (.stmt (.send T x r a true)) sc)
    (body : ∀ Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) → ∀ v, R a' v →
      ∀ d, sc.funs.find? (·.1 == "receive") = some ("receive", d) → (d.params.isEmpty && d.rets.isEmpty && d.mods.isEmpty) = true →
        p (.callRet "receive" [v] none 256 true false false true) (receiveReader d sc) < p (.stmt (.send T x r a true)) sc)
    (write : ∀ Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) → ∀ b,
      p (.stmt (.assign x' (.bool b))) sc < p (.stmt (.send T x r a true)) sc)
    (nested : ∀ Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
      p (.stmt (.assign x' (.bool false))) {sc with top := false} < p (.stmt (.send T x r a true)) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.send T x r a true) sc st memo := by
  refine send_route T x r a true sc st memo (fun x' r' a' prep e he => low_hoists out (low _ x' r' a' prep e he))
    fun x' r' a' prep c v ⟨_, _, _, _, _, run⟩ st memo => gas_final T x' c v sc st memo ⟨?_, ?_, ?_⟩
  · exact fun d found plain _ _ => under_receive (body _ x' r' a' prep v (out a' sc _ ⟨_, _, _, _, run⟩) d found plain)
  · exact fun b _ _ => Prod.Lex.right _ (write _ x' r' a' prep b)
  · exact fun _ _ => under_branch rfl rfl rfl (nested _ x' r' a' prep)
end Potential

end Solidity.ElabAgree.StmtDecreases
