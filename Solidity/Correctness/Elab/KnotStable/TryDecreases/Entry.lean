import Solidity.Correctness.Elab.KnotStable.TryDecreases.Arm
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Own
import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreases.Hoisting

/-! The certificate of a whole `try` entry, at any knot: the pure preprocessing,
the hoisted receiver and arguments in order, then the final arm. -/
namespace Solidity.ElabAgree.TryDecreases
open Semantics ElabV2 StmtTraceExistence StmtDecreases ElabControlProof
open HoistCallTailDecreases (Requests hoist_covered)

/-- A clause runs statements it was written with, or its data binder as a bare declaration. -/
theorem catchBinder_mem {ss : List RawStmt} {t : RawStmt} (h : t ∈ (RawStmt.catchBinder? ss).2) :
    t ∈ ss ∨ ((RawStmt.catchBinder? ss).1 ≠ none ∧
      ∃ T x n, .declMemory T x (some (.name n)) ∈ ss ∧ t = .declMemory T x none) := by
  unfold RawStmt.catchBinder? at h ⊢
  repeat' split at h
  all_goals first
    | exact .inl h
    | exact .inl (List.mem_cons_of_mem _ h)
    | rcases List.mem_cons.mp h with rfl | h
      · exact .inr ⟨by simp_all, _, _, _, List.mem_cons_self, rfl⟩
      · exact .inl (List.mem_cons_of_mem _ h)

private theorem mapM_length {f : RawExpr → Except String RawExpr} {as out : List RawExpr}
    (h : as.mapM f = .ok out) : out.length = as.length := by
  induction as generalizing out with
  | nil => cases h; rfl
  | cons a as ih =>
    rw [List.mapM_cons] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, rest, h⟩ := bind_ok h
    cases h
    simp [ih rest]

/-- A pure pass over a `try` keeps everything but its operands. -/
theorem pass_shape {f : RawExpr → Except String RawExpr} {e g args rets ok err code pnc other s'}
    (h : RawStmt.mapExprsM f (.tryCall e g args rets ok err code pnc other) = .ok s') :
    ∃ e' args', s' = .tryCall e' g args' rets ok err code pnc other ∧ args'.length = args.length := by
  obtain ⟨e', _, h⟩ := bind_ok h
  obtain ⟨args', many, h⟩ := bind_ok h
  cases h
  exact ⟨e', args', rfl, mapM_length many⟩

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- Hoisting one operand of a statement, its captures appended. -/
private abbrev walk (K : DecodeKnot C) (e : RawExpr) : StateT (SProg C) ElabM RawExpr := do
  let (Q, e) ← (callBodyRec C K).hoist e
  modify (· ++ Q)
  pure e

private theorem walk_below (e : RawExpr) (P : SProg C) (sc st memo)
    (h : ∀ st memo, Below C k B (fun K => (callBodyRec C K).hoist e) sc st memo) :
    Below C k B (fun K => (walk K e).run P) sc st memo := by
  simp only [walk, StateT.run_bind, liftM, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
  exact .bind (h _ _) fun _ _ _ _ => .const _ _ _ _

private theorem walks_below (es : List RawExpr) (P : SProg C) (sc st memo)
    (h : ∀ e ∈ es, ∀ st memo, Below C k B (fun K => (callBodyRec C K).hoist e) sc st memo) :
    Below C k B (fun K => (es.mapM (walk K)).run P) sc st memo := by
  induction es generalizing P st memo with
  | nil => exact .const _ _ _ _
  | cons e es ih =>
    simp only [List.mapM_cons, StateT.run_bind]
    refine .bind (walk_below e P sc st memo (h e (by simp))) fun _ _ _ _ => ?_
    exact .bind (ih _ _ _ fun a ha => h a (by simp [ha])) fun _ _ _ _ => .const _ _ _ _

private theorem walks_length (K : DecodeKnot C) (es : List RawExpr) (P : SProg C) :
    Obs ((es.mapM (walk K)).run P) (fun out => out.1.length = es.length) := by
  induction es generalizing P with
  | nil => exact obs_pure rfl
  | cons e es ih =>
    simp only [List.mapM_cons, StateT.run_bind]
    refine obs_any fun _ => obs_bind (ih _) fun _ h => obs_pure ?_
    simpa using h

variable (e : RawExpr) (g : String) (args : List RawExpr) (rets : List (RawTy × String))
  (ok err : List RawStmt) (code : Option String) (pnc other : List RawStmt)

private theorem hoists_eq (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (.tryCall e g args rets ok err code pnc other) =
      (walk K e).run [] >>= fun v => (args.mapM (walk K)).run v.2 >>= fun w =>
        pure (w.2, .tryCall v.1 g w.1 rets ok err code pnc other) := by
  rw [StmtConditional.statementPrepare_eq]
  unfold hoistStmtWith
  simp only [RawStmt.mapExprsM, StateT.run_bind, bind_assoc]
  rfl

/-- The receiver, then the arguments, keep the statement's shape and arity. -/
theorem hoists_below (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (sc st memo)
    (h : ∀ a ∈ e :: args, ∀ st memo, Below C k B (fun K => (callBodyRec C K).hoist a) sc st memo)
    (tail : ∀ P e' args' st memo, args'.length = args.length → Below C k B
      (fun K => G K (P, .tryCall e' g args' rets ok err code pnc other)) sc st memo) :
    Below C k B (fun K => (callBodyRec C K).hoistStmt
      (.tryCall e g args rets ok err code pnc other) >>= G K) sc st memo := by
  simp only [hoists_eq, bind_assoc, pure_bind]
  refine .bind (walk_below e _ sc st memo (h e (by simp))) fun _ _ _ _ => ?_
  refine .bind (walks_below args _ sc _ _ fun a ha => h a (by simp [ha])) fun _ _ _ run => ?_
  exact tail _ _ _ _ _ (walks_length k args _ _ _ _ _ _ _ run)

/-- One stage before the hoists: known, or a rewriting pass whose outcome is recorded. -/
local macro "try_stage" : tactic => `(tactic|
  first
  | refine Below.known rfl ?_
  | (refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
     obtain ⟨fact, same⟩ := lift_ok run; cases same; clear run
     first
     | (obtain ⟨_, _, eq, _⟩ := pass_shape fact; cases eq)
     | (obtain ⟨_, inner, eq'⟩ := bind_ok fact
        obtain ⟨_, _, eq, _⟩ := pass_shape inner; cases eq; cases eq'))
  | own_stage)

/-- **The certificate of a `try` entry**, at any knot whose hoisted outputs respect
`R`. The other premises ask `B` at every site production may issue, from every state. -/
theorem tryCall_below {R : RawExpr → RawExpr → Prop} (sc st memo)
    (outputs : ∀ a, Obs ((callBodyRec C k).hoist a) (fun out => R a out.2))
    (operand : ∀ s', Prepared C sc st.1 (.tryCall e g args rets ok err code pnc other) s' →
      ∀ a ∈ s'.exprs, ∀ i, Requests C R a i → ∀ st memo, B ⟨i, sc, st, memo⟩)
    (sites : ArmSites C B sc g args rets ok err pnc other) :
    Below C k B (fun K => knotF C K (.stmt (.tryCall e g args rets ok err code pnc other)))
      sc st memo := by
  refine .transfer (fun K => elabStmtPClosedWith_fallback C _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat' first
    | try_stage
    | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
  all_goals
    refine hoists_below _ g _ rets ok err code pnc other _ sc _ _ (fun a ha st memo => ?_)
      fun P e' args' st memo len => ?_
    · obtain ⟨sites, traced, all⟩ := hoist_covered outputs a sc st memo
      refine ⟨sites, .ofV1 traced, fun ⟨i, _, st, memo⟩ hs => ?_⟩
      obtain ⟨rfl, req⟩ := all _ hs
      exact operand (.tryCall _ g _ rets ok err code pnc other) own_recorded a ha i req st memo
    · refine .known rfl (.known rfl (.bind ?_ fun _ _ _ _ => .known rfl (.known rfl (.const _ _ _ _))))
      refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
      exact arm_below e' g args' rets ok err code pnc other sc st memo
        {sites with attempt := fun declared entry raw targets same =>
          sites.attempt declared entry raw targets (by omega)}

end Solidity.ElabAgree.TryDecreases
