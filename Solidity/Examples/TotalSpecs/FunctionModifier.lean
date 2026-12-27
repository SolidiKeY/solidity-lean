import Solidity.Calculus.Recursion
import Solidity.Examples.Benchmark.SolkeyMisc.FunctionModifier
import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Loops.LoopRun

/-!
# Total specifications behind a lock: `FunctionModifier`

`changeOwner_total` has the conditions of its two modifiers as `requires`.
`decrement` calls itself behind `noReentrancy`: a call in a locked state reverts
(`decrement_locked`), so a nested one does and with it the whole call.  The
`requires` of `decrement_total` is `!locked && i <= x && i <= 1`; there the body
runs to `.ok` (`decrement_runs`).  A caller uses the specification twice
(`decrement_twice`), and without `i <= 1` it is false (`decrement_not_total`).

A recursive call is a `Stmt.callRec`, which runs as the call of its body
(`Stmt.run_callRec`).  `TotalSpec` accepts that body.  `TotalSpec.ofValid'` does
not (a storage assignment, a block, an `if` and a recursive call are not
`Stmt.revOnly`), so the exceptional halves are proved on runs (`reverts_of_box`);
`total_contract` reads only a `Stmt.call`, so `rec_as_call` precedes it.
-/

namespace Solidity.Examples.TotalSpecs.FunctionModifier

open Solidity.Examples.Benchmark.SolkeyMisc.FunctionModifier
open Solidity.Taclets.LoopRun (run_cons_error run_ite ite_of_false ite_of_true)
open scoped Scoped

local instance : InContract := ⟨FunctionModifier⟩

/-! ## Runs that only revert -/

section Runs

variable {C : Contract} {Γ Γ₁ Γ₂ Γ' Γf rs ps : Ctx} {σ : State C Γ}

/-- A sequence reverts at most, if its first statement does and the rest does
from every state that one leaves. -/
theorem cons_revertOnly {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} (hs : (Stmt.run σ s).RevertOnly)
    (hP : ∀ o, Stmt.run σ s = .ok o → (Prog.run o.st P).RevertOnly) :
    (Prog.run σ (.cons s P)).RevertOnly := by
  cases h : Stmt.run σ s with
  | ok o => rw [Prog.run_cons_ok h]; exact (hP o h).map' _
  | error e => rw [run_cons_error h]; exact fun _ he => by cases he; exact hs e h

/-- …and reverts, if the rest does. -/
theorem cons_reverts {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} (hs : (Stmt.run σ s).RevertOnly)
    (hP : ∀ o, Stmt.run σ s = .ok o → Prog.run o.st P = .error .revert) :
    Prog.run σ (.cons s P) = .error .revert := by
  cases h : Stmt.run σ s with
  | ok o => rw [Prog.run_cons_ok h, hP o h]; rfl
  | error e => rw [run_cons_error h, hs e h]

/-- Two sequences run alike if they do from every state their first statement leaves. -/
theorem cons_rest {s : Stmt C Γ Γ₁} {P Q : Prog C Γ₁ Γ₂}
    (h : ∀ o, Stmt.run σ s = .ok o → Prog.run o.st P = Prog.run o.st Q) :
    Prog.run σ (.cons s P) = Prog.run σ (.cons s Q) := by
  cases hs : Stmt.run σ s with
  | ok o => rw [Prog.run_cons_ok hs, Prog.run_cons_ok hs, h o hs]
  | error e => rw [run_cons_error hs, run_cons_error hs]

theorem run_block {P : Prog C Γ Γ₁} :
    Stmt.run σ (.block P) = (Prog.run σ P).map fun o => ⟨o.st.drop P.ext, o.ext⟩ := rfl

/-- A sequence runs as another with a first statement that runs alike. -/
theorem cons_first {s s' : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} (h : Stmt.run σ s = Stmt.run σ s') :
    Prog.run σ (.cons s P) = Prog.run σ (.cons s' P) := by
  cases hs : Stmt.run σ s' with
  | ok o => rw [Prog.run_cons_ok hs, Prog.run_cons_ok (h.trans hs)]
  | error e => rw [run_cons_error hs, run_cons_error (h.trans hs)]

/-- `if (c) P` where `c` is false. -/
theorem if_skip {c : Val C Γ .bool} {P : Prog C Γ Γ₁} {Q : Prog C Γ Γ₂}
    (hc : c.evalT σ = .ok false) :
    Prog.run σ (.cons (.ite c P .nil) Q) = Prog.run σ Q := by
  have hs : Stmt.run σ (.ite c P .nil) = .ok ⟨σ, List.prefix_refl _⟩ := by
    rw [run_ite, ite_of_false hc]; rfl
  rw [Prog.run_cons_ok hs]
  show Except.map _ (Prog.run σ Q) = _
  cases Prog.run σ Q <;> rfl

/-- `if (c) P else Q` where `c` is true and `P` halts. -/
theorem if_error {c : Val C Γ .bool} {P : Prog C Γ Γ₁} {Q : Prog C Γ Γ₂} {e : THalt}
    (hc : c.evalT σ = .ok true) (h : Prog.run σ P = .error e) :
    Stmt.run σ (.ite c P Q) = .error e := by
  rw [run_ite, ite_of_true hc]
  show Except.map _ (Prog.run σ P) = _
  rw [h]; rfl

theorem assign_revertOnly {T : Ty} (l : Loc C Γ T) (r : Src C Γ T) :
    (Stmt.run σ (.assign l r)).RevertOnly :=
  (Src.valueT_revertOnly σ r).bind fun _ => (Loc.resolveT_revertOnly σ l).bind fun _ =>
    (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _

/-- A call whose body reverts on every argument reverts, whatever expression
the arguments are: reading them can only revert. -/
theorem callRec_reverts {f : Name} {d : Nat} {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Unit → Prog C (rs ++ ps) (rs ++ ps)}
    (h : ∀ a, Prog.run (ret.enterT (σ.withEnv a)).st (body ()) = .error .revert) :
    Stmt.run σ (.callRec f d args ret body) = .error .revert := by
  rw [Stmt.run_callRec]
  show TRun.call args ret (body ()).ext (body ()).runR σ = _
  rw [TRun.call_eq]
  cases ha : args.evalT σ with
  | error e => rw [Args.evalT_revertOnly σ args e ha]; rfl
  | ok a =>
    show (Prog.run (ret.enterT (σ.withEnv a)).st (body ()) >>= _) = _
    rw [h a]; rfl

/-- A run that reverts at most and meets `[ … ] false` reverts. -/
theorem reverts_of_box {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf} {req : Fml C ps}
    {σ : State C ps} (hc : FunContract ret body req .ff .box) (hq : holds σ req)
    (hb : (Prog.run (ret.enterT σ).st body).RevertOnly) :
    Prog.run (ret.enterT σ).st body = .error .revert := by
  have h := hc σ hq
  revert h hb
  cases Prog.run (ret.enterT σ).st body with
  | ok o => exact fun _ h => absurd h.1 (fun hf => hf trivial)
  | error e => exact fun hb _ => congrArg _ (hb e rfl)

/-- `TotalSpec.ofValid'` for a body whose runs, not whose syntax, only revert. -/
theorem total_of_revertOnly {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))}
    (hn : FunContract ret body req (.and ens frame) .diamond)
    (hr : FunContract ret body (.not req) .ff .box)
    (hb : ∀ σ : State C ps, (Prog.run (ret.enterT σ).st body).RevertOnly) :
    TotalSpec ret body req ens frame :=
  ⟨hn, fun σ hq => ⟨_, reverts_of_box hr hq (hb σ), .inl rfl⟩⟩

end Runs

/-! ## `changeOwner` -/

def changeCall : Fml FunctionModifier [] := dl!{ [ changeOwner(a); ] true }

/-- `requires msg.sender == owner && _newOwner != address(0);
ensures owner == _newOwner; assignable owner;` (`x` and `locked` keep their
values), a revert otherwise. -/
theorem changeOwner_total :
    TotalSpec (call_part% 1 changeCall) (call_part% 2 changeCall)
      cdlIn![address se1]{ msg.sender == owner ∧ se1 != 0 }
      cdlIn![address se1, old, oldNet]{ find(storage, owner) = se1 }
      cdlIn![address se1, old, oldNet]{
        find(storage, x) = find(old, x) ∧ find(storage, locked) = find(old, locked) } := by
  refine total_of_revertOnly (FunContract.ofValid' (args := call_part% 0 changeCall) ?_)
    (FunContract.ofValid' (args := call_part% 0 changeCall) ?_) fun σ => ?_
  · sol_symex; sol_close
  · sol_symex; sol_close
  · refine cons_revertOnly (Stmt.run_revertOnly _ rfl _) fun _ _ => ?_
    refine cons_revertOnly (TRes.RevertOnly.ok _) fun _ _ => ?_
    refine cons_revertOnly (Stmt.run_revertOnly _ rfl _) fun _ _ => ?_
    exact cons_revertOnly (assign_revertOnly _ _) fun _ _ => TRes.RevertOnly.ok _

/-! ## `decrement`, one frame -/

/-- A state of `decrement`'s frame: the local `i`. -/
abbrev Frame := State FunctionModifier [.val .uint]
abbrev Step := Stmt FunctionModifier [.val .uint] [.val .uint]
abbrev Body := Prog FunctionModifier [.val .uint] [.val .uint]

/-- `require(!locked);` -/
abbrev guard : Step := .require (.unop .not rfl rfl (.read (.root "locked" rfl)))
/-- `locked = b;` -/
abbrev setLock (b : Bool) : Step := .assign (.root "locked" rfl) (.val (.simple (.bool b)))
/-- `x -= i;` -/
abbrev lower : Step := .opAssign .sub rfl rfl (.root "x" rfl) (.simple (.local .here))
/-- `i > 1` -/
abbrev again : Val FunctionModifier [.val .uint] .bool :=
  .binop .gt rfl rfl (.simple (.local .here)) (.simple (.lit 1 rfl))

/-- `require(!locked); locked = true; x -= i;`, `rest`, `locked = false;` -/
abbrev inner (rest : Body → Body) : Body :=
  .cons guard (.cons (setLock true) (.cons lower (rest (.cons (setLock false) .nil))))
/-- A body of `decrement`: `inner rest` as the modifier's block. -/
abbrev around (rest : Body → Body) : Body := .cons (.block (inner rest)) .nil

/-- `if (i > 1) { decrement(i - 1); }`, the call's argument captured as `se`,
`n` frames left and `t` the body of the next. -/
abbrev recurse (se : Var) (n : Nat) (t : Unit → Body) (P : Body) : Body :=
  .cons (.ite again (.cons (.callRec "decrement" n (Args.nil.snoc .uint se
    (.binop .sub rfl rfl (.simple (.local .here)) (.simple (.lit 1 rfl)))) .none t) .nil) .nil) P

/-- `decrement`'s body, unrolled to `n` frames as the elaborator does. -/
def decBody (se : Var) (n : Nat) : Body :=
  recUnroll Prog.recBase (fun n t => around (recurse se n t)) n

/-- `decrement(e);` as the elaborator writes it, by the `example` below. -/
abbrev decStmt {Γ : Ctx} (se : Var) (e : Val FunctionModifier Γ .uint) :
    Stmt FunctionModifier Γ Γ :=
  .callRec "decrement" recDepth (Args.nil.snoc .uint se e) .none fun _ => decBody se recDepth

/-- The source's calls are `decStmt`s, each with a capture of its own. -/
example : sol{ decrement(1); decrement(2); } =
    .cons (decStmt (.fresh "se" 1) (.simple (.lit 1 rfl)))
      (.cons (decStmt (.fresh "se" 2) (.simple (.lit 2 rfl))) .nil) := rfl

abbrev isLocked : Fml FunctionModifier [.val .uint] := cdlIn![uint i]{ locked == true }

/-- From a locked state a frame reverts at `require(!locked);`. -/
theorem around_locked {rest : Body → Body} {σ : Frame} (h : holds σ isLocked) :
    Prog.run σ (around rest) = .error .revert := by
  have hg : Prog.run σ (.cons guard .nil : Body) = .error .revert :=
    reverts_of_box (ret := .none (Γ := [])) (req := isLocked)
      (FunContract.ofValidCtx [.user "i"] (by sol_symex; sol_close)) h
      (Prog.run_revertOnly _ rfl _)
  have hs : Stmt.run σ guard = .error .revert := by
    cases hs : Stmt.run σ guard with
    | ok o => rw [Prog.run_cons_ok hs] at hg; cases hg
    | error e => rw [run_cons_error hs] at hg; exact hg
  exact run_cons_error (by rw [run_block, run_cons_error hs]; rfl)

/-- What `req { s } ens` says of the state `s` leaves. -/
theorem after {s : Step} {req ψ : Fml FunctionModifier [.val .uint]}
    {ens : Fml FunctionModifier (Olds ++ [.val .uint])}
    (hc : FunContract (Γ := []) .none (.cons s .nil : Body) req ens .box)
    (hψ : ∀ {τ : Frame} {n st},
      holds ((τ.drop (Prog.cons s .nil : Body).ext).withOlds [] n st) ens → holds τ ψ)
    {σ : Frame} (hq : holds σ req) {o} (h : Stmt.run σ s = .ok o) : holds o.st ψ := by
  have h' := hc σ hq
  rw [show Prog.run (CallRet.none.enterT σ).st (.cons s .nil : Body) = _ from
    Prog.run_cons_ok (P := .nil) h] at h'
  exact hψ h'.1

/-- `i`'s value is the same after `require(!locked); locked = true; x -= i;`,
and the lock is taken. -/
theorem after_lower {σ : Frame} {o₁ o₂ o₃} (h₁ : Stmt.run σ guard = .ok o₁)
    (h₂ : Stmt.run o₁.st (setLock true) = .ok o₂) (h₃ : Stmt.run o₂.st lower = .ok o₃) :
    (o₃.st.env.1 : PrimTy.uint.Denote) = σ.env.1 ∧ holds o₃.st isLocked := by
  have l₂ : holds o₂.st isLocked := after (req := .tt) (ψ := isLocked)
    (ens := cdlIn![uint i, old, oldNet]{ locked == true })
    (FunContract.ofValidCtx [.user "i"] (by sol_symex; sol_close)) (fun h => h) trivial h₂
  have l₃ : holds o₃.st isLocked := after (req := isLocked) (ψ := isLocked)
    (ens := cdlIn![uint i, old, oldNet]{ locked == true })
    (FunContract.ofValidCtx [.user "i"] (by sol_symex; sol_close)) (fun h => h) l₂ h₃
  refine ⟨?_, l₃⟩
  clear l₂ l₃
  obtain ⟨v, _, h₁⟩ := tbind_ok_inv h₁
  have h₁ : (if boolT v then _ else _ : TRes _) = _ := h₁
  split at h₁ <;> cases h₁
  cases h₂
  obtain ⟨_, _, h₃⟩ := tbind_ok_inv h₃
  obtain ⟨_, _, h₃⟩ := tbind_ok_inv h₃
  obtain ⟨_, _, h₃⟩ := tbind_ok_inv h₃
  obtain ⟨_, _, h₃⟩ := tbind_ok_inv h₃
  cases h₃; rfl

/-- `i <= 1`: the frame runs as the one without its `if`. -/
theorem around_small {se : Var} {n : Nat} {t : Unit → Body} {σ : Frame}
    (h : (σ.env.1 : PrimTy.uint.Denote).1 ≤ 1) :
    Prog.run σ (around (recurse se n t)) = Prog.run σ (around id) := by
  have e : Prog.run σ (inner (recurse se n t)) = Prog.run σ (inner id) := by
    refine cons_rest fun o₁ h₁ => cons_rest fun o₂ h₂ => cons_rest fun o₃ h₃ => if_skip ?_
    rw [← (after_lower h₁ h₂ h₃).1] at h
    exact congrArg Except.ok (decide_eq_false (Int.not_lt.2 h))
  exact cons_first (by rw [run_block, run_block, e]; rfl)

/-- `i > 1`: the frame reverts, at the lock, at `x -= i;` or at the nested call,
where the lock is taken. -/
theorem around_big {se : Var} {n : Nat} {t : Unit → Body} {σ : Frame}
    (ht : ∀ τ, holds τ isLocked → Prog.run τ (t ()) = .error .revert)
    (h : ¬ (σ.env.1 : PrimTy.uint.Denote).1 ≤ 1) :
    Prog.run σ (around (recurse se n t)) = .error .revert := by
  have e : Prog.run σ (inner (recurse se n t)) = .error .revert := by
    refine cons_reverts (Stmt.run_revertOnly _ rfl _) fun o₁ h₁ => ?_
    refine cons_reverts (assign_revertOnly _ _) fun o₂ h₂ => ?_
    refine cons_reverts (Stmt.run_revertOnly _ rfl _) fun o₃ h₃ => ?_
    obtain ⟨hi, hl⟩ := after_lower h₁ h₂ h₃
    rw [← hi] at h
    exact run_cons_error (if_error (congrArg Except.ok (decide_eq_true (Int.not_le.1 h)))
      (run_cons_error (callRec_reverts fun _ => ht _ hl)))
  exact run_cons_error (by rw [run_block, e]; rfl)

/-- A nested frame, with a frame left below it, reverts where the lock is taken. -/
theorem nested_locked (se : Var) (n : Nat) (τ : Frame) (h : holds τ isLocked) :
    Prog.run τ (decBody se (n + 1)) = .error .revert := around_locked h

theorem decrement_small {se : Var} {σ : Frame} (h : (σ.env.1 : PrimTy.uint.Denote).1 ≤ 1) :
    Prog.run σ (decBody se recDepth) = Prog.run σ (around id) := around_small h

theorem decrement_big {se : Var} {σ : Frame} (h : ¬ (σ.env.1 : PrimTy.uint.Denote).1 ≤ 1) :
    Prog.run σ (decBody se recDepth) = .error .revert := around_big (nested_locked se 1022) h

theorem straight_revertOnly (σ : Frame) : (Prog.run σ (around id)).RevertOnly := by
  refine cons_revertOnly (.map' (t := Prog.run σ (inner id)) ?_ _) fun _ _ => TRes.RevertOnly.ok _
  refine cons_revertOnly (Stmt.run_revertOnly _ rfl _) fun _ _ => ?_
  refine cons_revertOnly (assign_revertOnly _ _) fun _ _ => ?_
  refine cons_revertOnly (Stmt.run_revertOnly _ rfl _) fun _ _ => ?_
  exact cons_revertOnly (assign_revertOnly _ _) fun _ _ => TRes.RevertOnly.ok _

/-- `decrement` returns or reverts: its 1024 frames are never exhausted. -/
theorem decrement_revertOnly (se : Var) (σ : Frame) :
    (Prog.run σ (decBody se recDepth)).RevertOnly := by
  by_cases h : (σ.env.1 : PrimTy.uint.Denote).1 ≤ 1
  · rw [decrement_small h]; exact straight_revertOnly σ
  · rw [decrement_big h]; exact fun _ he => by cases he; rfl

/-! ## `decrement`, specified -/

/-- `requires !locked && i <= x && i <= 1;` -/
abbrev decReq : Fml FunctionModifier [.val .uint] :=
  cdlIn![uint i]{ (locked == false ∧ i <= x) ∧ i <= 1 }
/-- `ensures x == \old(x) - i && !locked;` -/
abbrev decEns : Fml FunctionModifier (Olds ++ [.val .uint]) :=
  cdlIn![uint i, old, oldNet]{ find(storage, x) = find(old, x) - i ∧ find(storage, locked) = false }
/-- `owner` keeps its value. -/
abbrev decFrame : Fml FunctionModifier (Olds ++ [.val .uint]) :=
  cdlIn![uint i, old, oldNet]{ find(storage, owner) = find(old, owner) }

theorem straight_normal :
    FunContract (.none (Γ := [])) (around id) decReq (.and decEns decFrame) .diamond := by
  apply FunContract.ofValidCtx [.user "i"]
  sol_symex; sol_close

theorem straight_reverts :
    FunContract (.none (Γ := [])) (around id)
      cdlIn![uint i]{ ¬ (locked == false ∧ i <= x) ∧ i <= 1 } .ff .box := by
  apply FunContract.ofValidCtx [.user "i"]
  sol_symex; sol_close

theorem decrement_total {Γ : Ctx} (se : Var) :
    TotalSpec (.none (Γ := Γ)) (decBody se recDepth) decReq decEns decFrame := by
  refine ⟨fun σ hq => ?_, fun σ hq => ⟨.revert, ?_, .inl rfl⟩⟩
  · have hs : (σ.env.1 : PrimTy.uint.Denote).1 ≤ 1 := of_decide_eq_true (Option.some.inj hq.2)
    have h := straight_normal σ hq
    show Modality.diamond.afterRunTR _ ((Prog.run σ (decBody se recDepth)).map _)
    rw [decrement_small hs]
    exact h
  · show Prog.run σ (decBody se recDepth) = _
    by_cases hs : (σ.env.1 : PrimTy.uint.Denote).1 ≤ 1
    · rw [decrement_small hs]
      exact reverts_of_box straight_reverts
        ⟨fun h => hq ⟨h, congrArg some (decide_eq_true hs)⟩, congrArg some (decide_eq_true hs)⟩
        (straight_revertOnly σ)
    · exact decrement_big hs

/-- Strictly: where `requires` holds the source's body runs to `.ok`; a
diamond alone also accepts an exhausted run. -/
theorem decrement_runs (se : Var) (σ : Frame) (hq : holds σ decReq) :
    ∃ o, Prog.run σ (decBody se recDepth) = .ok o := by
  have h := (decrement_total (Γ := []) se).normal σ hq
  have hr := decrement_revertOnly se σ
  change Modality.diamond.afterRunTR _ ((Prog.run σ (decBody se recDepth)).map _) at h
  cases e : Prog.run σ (decBody se recDepth) with
  | ok o => exact ⟨o, rfl⟩
  | error e' => rw [e] at h; cases hr e' e; cases h.1

/-- **The lock**: from a locked state `decrement(e);` reverts, in any context
and whatever expression `e` is. -/
theorem decrement_locked {Γ : Ctx} (se : Var) (e : Val FunctionModifier Γ .uint)
    (σ : State FunctionModifier Γ)
    (h : holds (Γ := []) (σ.withEnv (() : TEnv FunctionModifier σ.H [])) dl!{ locked == true }) :
    Stmt.run σ (decStmt se e) = .error .revert :=
  callRec_reverts fun _ => nested_locked se 1023 _ h

/-! ## The specification used, twice -/

theorem decBody_within (se : Var) (n : Nat) : Prog.within .nonpayable (decBody se n) = true :=
  Prog.within_recUnroll (fun n t h => by
    simp only [Prog.within, Stmt.within, h, Bool.and_true]; rfl) n

/-- A recursive call at the head of a modality, from the call of its body. -/
theorem valid_callRec {C : Contract} {Γ Γ' Γ₂ Γ₀ rs ps : Ctx} {H : Hyps C [] Γ} {m : Modality}
    {f : Name} {d : Nat} {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Unit → Prog C (rs ++ ps) (rs ++ ps)} {ω : Prog C Γ' Γ₂} {κ : Frames C Γ₂ Γ₀}
    {φ : Fml C Γ₀}
    (h : Fml.Valid (H.wrap (.modal m (.cons (.call f args ret (body ())) ω) κ φ))) :
    Fml.Valid (H.wrap (.modal m (.cons (.callRec f d args ret body) ω) κ φ)) := fun σ =>
  H.wrap_mono (φ := .modal m (.cons (.call f args ret (body ())) ω) κ φ)
    (ψ := .modal m (.cons (.callRec f d args ret body) ω) κ φ) (fun _ h => h) σ (h σ)

open Lean Elab Tactic Meta in
/-- The recursive call at the head of the goal as a `Stmt.call`, for `total_contract`. -/
elab "rec_as_call" : tactic => withMainContext do
  let some (_, H, _) ← Recursion.goalParts (← getMainGoal) | throwError "rec_as_call: not `⊨ᶠ φ`"
  let H ← Term.exprToSyntax H
  evalTactic (← `(tactic| (refine valid_callRec (H := $H) ?_; dsimp only [Hyps.wrap])))

/-- `total_contract`'s side condition `Prog.within`, 1024 frames deep, by induction:
unfolding them is past the recursion limit. -/
local macro_rules | `(tactic| rfl) => `(tactic| exact decBody_within _ _)

/-- `!locked && x >= 2 && v == x → ⟨ decrement(1); decrement(1); ⟩ x == v - 2`:
the first call's `ensures` has the lock released, which the second requires.
A diamond: it also accepts an exhausted run (`decrement_runs` is about one body). -/
theorem decrement_twice : ⊨ᶠ dl!{ locked == false → x >= 2 → v == x →
    ⟨ decrement(1); decrement(1); ⟩ x == v - 2 } := by
  rec_as_call
  total_contract .nonpayable (decrement_total (.fresh "se" 1))
  case pre => sol_symex; sol_close
  case post =>
    sol_symex_rec
    rec_as_call
    total_contract .nonpayable (decrement_total (.fresh "se" 2))
    case pre => sol_symex; sol_close
    case post => sol_symex; sol_close

/-! ## Without `i <= 1` -/

/-- A typed state: `x == 2`, unlocked, entered with `i == 2`. -/
def two : Frame :=
  { storage := SFields.set (f := "x") (T := .prim .uint) (Storage.init FunctionModifier) rfl
      (.prim ⟨2, rfl⟩)
    H := [], heap := Heap.empty, env := (⟨2, rfl⟩, ()) }

/-- **`i <= 1` is needed**: `requires !locked && i <= x;` alone (the source's
`requires i <= x`, with the lock free) is no total specification: it holds at
`two`, where `i == 2`, and the body reverts.  This is the source's intended
demonstration of the lock: `noReentrancy` stops the function's own recursion. -/
theorem decrement_not_total {Γ : Ctx} (se : Var) :
    ¬ TotalSpec (.none (Γ := Γ)) (decBody se recDepth) cdlIn![uint i]{ locked == false ∧ i <= x }
      decEns decFrame :=
  TotalSpec.not_of_reverts two ⟨rfl, rfl⟩
    ⟨.revert, decrement_big (show ¬ (2 : Int) ≤ 1 by decide), .inl rfl⟩

/--
info: 'Solidity.Examples.TotalSpecs.FunctionModifier.changeOwner_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms changeOwner_total
/--
info: 'Solidity.Examples.TotalSpecs.FunctionModifier.decrement_locked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decrement_locked
/--
info: 'Solidity.Examples.TotalSpecs.FunctionModifier.decrement_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decrement_total
/--
info: 'Solidity.Examples.TotalSpecs.FunctionModifier.decrement_runs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decrement_runs
/--
info: 'Solidity.Examples.TotalSpecs.FunctionModifier.decrement_twice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decrement_twice
/--
info: 'Solidity.Examples.TotalSpecs.FunctionModifier.decrement_not_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decrement_not_total

end Solidity.Examples.TotalSpecs.FunctionModifier
