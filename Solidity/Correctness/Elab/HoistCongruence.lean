import Solidity.Correctness.Elab.HoistEncodeCongruence
import Solidity.Correctness.Elab.HashCongruence
import Solidity.Correctness.Elab.AbiDecodeCongruence

/-! Complete call-arm agreement, including hash/ERC7201 and both decoder
entry points. The imported encoder lemmas complete the helper collection;
all premises compare lower callbacks at the actual run scope. -/
namespace Solidity.ElabAgree
open Solidity Semantics
variable (C : Contract) [FreshNames]

attribute [local irreducible] hoistERC7201With hoistHashWith abiDecodeWith

/-- Instantiate the hash lane at every argument shape, including refusals. -/
theorem hoistHashWith_callbacks_agree (rc rd : ElabRec C) (sc : ElabScope)
    (f : String) (args : List RawExpr)
    (hh : ∀ a, Agree sc (rc.hoist a) (rd.hoist a))
    (hb : ∀ a, Agree sc (rc.abiMemBytes a) (rd.abiMemBytes a))
    (hs : ∀ ss, Agree sc (rc.elabStmtsP ss) (rd.elabStmtsP ss)) :
    Agree sc (hoistHashWith C rc.hoist rc.abiMemBytes rc.elabStmtsP f args)
      (hoistHashWith C rd.hoist rd.abiMemBytes rd.elabStmtsP f args) := by
  by_cases hf : f = "ecrecover"
  · subst f
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
    all_goals first
      | exact hoistHashWith_ecrecover_agree C _ _ _ _ _ _ sc _ _ _ _
          (hh _) (fun _ _ => hb _) (fun _ _ _ _ _ _ => hs _)
      | (apply hoistHashWith_bad_arity_agree
         simp only [ite_true, List.length_cons, List.length_nil]
         intro h; cases h)
  · rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
    all_goals first
      | exact hoistHashWith_single_agree C _ _ _ _ _ _ sc f _ hf
          (hh _) (fun _ _ => hb _) (fun _ _ _ _ _ _ => hs _)
      | (apply hoistHashWith_bad_arity_agree
         simp only [if_neg hf, List.length_cons, List.length_nil]
         intro h; cases h)

/-- Instantiate public rewrite, internal decoding and malformed refusal lemmas. -/
theorem abiDecodeWith_callbacks_agree (rc rd : ElabRec C) (sc : ElabScope)
    (f : String) (args : List RawExpr)
    (hh : ∀ a, Agree sc (rc.hoist a) (rd.hoist a))
    (hb : ∀ a, Agree sc (rc.abiMemBytes a) (rd.abiMemBytes a))
    (hs : ∀ ss, Agree sc (rc.elabStmtsP ss) (rd.elabStmtsP ss))
    (hd : ∀ ty d i n, Agree sc (rc.abiDecodeBytes ty d i n) (rd.abiDecodeBytes ty d i n)) :
    Agree sc (abiDecodeWith C rc.hoist rc.abiMemBytes rc.elabStmtsP rc.abiDecodeBytes f args)
      (abiDecodeWith C rd.hoist rd.abiMemBytes rd.elabStmtsP rd.abiDecodeBytes f args) := by
  by_cases hf : f = "abi.decode"
  · subst f
    by_cases hp : (args matches [_, _]) = true
    · split at hp
      · exact abiDecodeWith_public_agree C _ _ _ _ _ _ _ _ sc _ _ (fun _ => hh _)
      · contradiction
    · apply abiDecodeWith_refusal_agree
      · intro _ b ty he; subst args; exact hp rfl
      · intro h; exact (h rfl).elim
  · by_cases hi : (args matches [_, _, .num _, .num _]) = true
    · split at hi
      · exact abiDecodeWith_agree C _ _ _ _ _ _ _ _ sc f _ _ _ _
          (fun _ _ => hh _) (fun _ _ _ _ _ => hb _)
          (fun _ _ _ _ _ _ => hs _) (fun _ _ _ _ _ _ => hd _ _ _ _)
      · contradiction
    · apply abiDecodeWith_refusal_agree
      · intro h; exact (hf h).elim
      · intro _ b ty i n he; subst args; exact hi rfl

/-- Every call arm, including shadowing, helper refusals, allocation and memo.
Only lower callback agreements are assumed; the helper arm results are proved. -/
theorem hoistWith_call_all_agree (rc rd : ElabRec C) (sc : ElabScope)
    (f : String) (args : List RawExpr)
    (hh : ∀ a, Agree sc (rc.hoist a) (rd.hoist a))
    (ha : ∀ as, Agree sc (rc.hoistArgs as) (rd.hoistArgs as))
    (hb : ∀ a, Agree sc (rc.abiMemBytes a) (rd.abiMemBytes a))
    (he : ∀ std strs as ms sel,
      Agree sc (rc.abiEncode std strs as ms sel) (rd.abiEncode std strs as ms sel))
    (hc : ∀ g as, Agree sc (rc.hoistCallArgs g as) (rd.hoistCallArgs g as))
    (hf : ∀ h ty as, Agree sc (rc.fnMemoryDispatch h ty as) (rd.fnMemoryDispatch h ty as))
    (hv : ∀ g as res n new,
      Agree sc (rc.elabCall g as res n new) (rd.elabCall g as res n new))
    (hm : ∀ g as R bind,
      Agree sc (rc.elabMemCall g as R bind) (rd.elabMemCall g as R bind))
    (hr : ∀ g as R bind,
      Agree sc (rc.elabStorageCall g as R bind) (rd.elabStorageCall g as R bind))
    (hs : ∀ ss, Agree sc (rc.elabStmtsP ss) (rd.elabStmtsP ss))
    (hd : ∀ ty d i n, Agree sc (rc.abiDecodeBytes ty d i n) (rd.abiDecodeBytes ty d i n)) :
    Agree sc (hoistWith C rc (.call f args)) (hoistWith C rd (.call f args)) := by
  have hfold : (liftM (RawExpr.call f args).foldConst : ElabM RawExpr) =
      pure (.call f args) := by rfl
  unfold hoistWith
  extract_lets
  rw [hfold]
  simp -zeta only [pure_bind]
  split <;> (try (rename_i heq; rcases heq with ⟨rfl, rfl⟩))
  all_goals run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    let g ← g.replaceTargetDefEq (← g.getType).consumeMData
    Lean.Elab.Tactic.replaceMainGoal (← Engine.run [] (← IO.mkRef 0) g)
  all_goals first
    | exact hh _
    | exact ha _
    | exact hb _
    | exact he _ _ _ _ _
    | exact hc _ _
    | exact hf _ _ _
    | exact hv _ _ _ _ _
    | exact hm _ _ _ _
    | exact hr _ _ _ _
    | exact hs _
    | exact hoistERC7201With_agree C _ _ sc _ (fun _ _ _ => hh _)
    | exact hoistHashWith_callbacks_agree C rc rd sc _ _ hh hb hs
    | exact abiDecodeWith_callbacks_agree C rc rd sc _ _ hh hb hs hd

end Solidity.ElabAgree
