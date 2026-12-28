import Solidity.Correctness.Elab.KnotStable.StmtDecreases.AnyHoist
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Call
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncodedSyntax
import Solidity.Correctness.Elab.ModifiedCallbackClosureV2.Functional

/-! `tuple_literal` bounds the final tuple-of-values arm's callbacks. Present
targets can be assigned directly or written after capture, depending on the
path. An effectful component with an omitted target can request evaluation. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence ElabControlProof

/-- Statement candidates admitted by the bound for a tuple of values. The
capture and write cases admit any type and fresh name of the stated form. -/
inductive Component (direct : Bool) (ts : List (Option RawExpr)) (es : List RawExpr) : RawStmt → Prop
  | direct {t e} (m : (some t, e) ∈ ts.zip es) (on : direct = true) : Component direct ts es (.assign t e)
  | value {t e} (T : String) (x : String) (m : (some t, e) ∈ ts.zip es) (off : direct = false) : Component direct ts es (.decl (.named T) x (some e))
  | memory {t e} (T : RawTy) (x : String) (m : (some t, e) ∈ ts.zip es) (off : direct = false) : Component direct ts es (.declMemory T x (some e))
  | storage {t e} (T : RawTy) (x : String) (m : (some t, e) ∈ ts.zip es) (off : direct = false) : Component direct ts es (.declStorage T x (some e))
  | write {t e} (x : String) (m : (some t, e) ∈ ts.zip es) (off : direct = false) : Component direct ts es (.assign t (.name x))
  | drop {e} (m : (none, e) ∈ ts.zip es) (effect : e.isPure = false) : Component direct ts es (.eval [e])

/-- An invariant of a loop over a list. -/
theorem obs_loop {α β : Type} (I : β → Prop) (f : α → β → ElabM (ForInStep β)) (xs : List α)
    (step : ∀ a ∈ xs, ∀ b, I b → Obs (f a b) fun r => I r.value) (b : β) (start : I b) : Obs (forIn xs b f) I :=
  HoistBuiltinDecreases.obs_forIn xs b start fun a ha b hb sc st m r st' m' run r' equal => by
    rcases equal with h | h <;> cases h <;> exact step a ha b hb sc st m _ st' m' run

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- The producers production hands a statement's arms. -/
abbrev producers (C : Contract) [FreshNames] (K : DecodeKnot C) : PanicProducerRec C :=
  ElabRefine.prodOf K

/-- The tuple arm, at a record that prepares a call's arguments as the statement's does. -/
theorem tuple_shape (C : Contract) : ∃ rb : DecodeKnot C → ElabRec C,
    (∀ K ts rhs direct, (callBodyRec C K).elabTuple ts rhs direct = elabTupleWith C (rb K) (producers C K) ts rhs direct) ∧
      ∀ K, (rb K).hoistCallArgs = (callBodyRec C K).hoistCallArgs :=
  ⟨_, fun _ _ _ _ => rfl, fun _ => rfl⟩

/-- The target checks have no knot callbacks. -/
scoped macro "tuple_checks" : tactic => `(tactic|
  (refine .bind (.const _ _ _ _) fun counts _ _ run => ?_
   clear run
   obtain ⟨_, _⟩ := counts
   refine .ite (fun _ => .refused _ _ _ _ _) fun _ => .known rfl ?_
   refine .ite (fun _ => .known rfl ?_) fun _ => .refused _ _ _ _ _
   dsimp only))

/-- Callbacks of the final tuple arm with a syntactic `.tuple` right-hand side. -/
theorem tuple_literal (ts : List (Option RawExpr)) (es : List RawExpr) (direct : Bool) (sc st memo)
    (h : ∀ s, Component direct ts es s → ∀ st memo, B ⟨.stmt s, sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabTuple ts (.tuple es) direct) sc st memo := by
  obtain ⟨rb, shape, _⟩ := tuple_shape C
  refine .transfer (fun K => by rw [shape]) ?_
  unfold elabTupleWith
  tuple_checks
  refine .ite (fun _ => .known rfl ?_) fun _ => .refused _ _ _ _ _
  refine .bind (.const _ _ _ _) fun r _ _ run => ?_
  have parts := obs_loop (fun r : MProd (List RawStmt) (List RawStmt) =>
    (∀ s ∈ r.1, Component direct ts es s) ∧ ∀ s ∈ r.2, Component direct ts es s) _ _ ?_ _
      ⟨by simp, by simp⟩ _ _ _ _ _ _ run
  · refine stmts_below _ sc _ _ fun s m st memo => h s ?_ st memo
    rcases List.mem_append.mp m with m | m
    · exact parts.2 s m
    · refine parts.1 s ?_
      split at m
      · exact List.mem_reverse.mp m
      · exact m
  · intro ⟨target, e⟩ m ⟨asgs, tmps⟩ ⟨writes, holds⟩
    have more {xs s} (all : ∀ t ∈ xs, Component direct ts es t) (one : Component direct ts es s) :
        ∀ t ∈ xs ++ [s], Component direct ts es t := fun t m =>
      (List.mem_append.mp m).elim (all t) fun m => List.mem_singleton.mp m ▸ one
    dsimp only
    cases target with
    | none =>
      dsimp only
      split
      · exact obs_pure ⟨writes, holds⟩
      · exact obs_pure ⟨writes, more holds (.drop m (by simpa using ‹¬e.isPure = true›))⟩
    | some target =>
      dsimp only
      split
      · rename_i on
        exact obs_pure ⟨writes, more holds (.direct m on)⟩
      · have off : direct = false := by simpa using ‹¬direct = true›
        refine obs_any fun _ => obs_any fun _ => obs_any fun _ => ?_
        repeat' first
          | (intro _ _ _ _ _ _ run; cases run; done)
          | (simp only [pure_bind]
             refine obs_any fun _ => obs_pure ⟨more writes (.write _ m off), more holds ?_⟩
             first | exact .value _ _ m off | exact .memory _ _ m off | exact .storage _ _ m off)
          | split

end Solidity.ElabAgree.StmtDecreases
