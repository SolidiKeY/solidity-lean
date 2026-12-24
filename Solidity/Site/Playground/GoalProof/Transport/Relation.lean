import Solidity.Site.Playground.GoalProof.Transport.Program
import Solidity.Site.Playground.GoalProof.Transport.Update

/-! # Programs that run alike in two contracts

Toward `RetryAgreeProof.ObligationsAgree` (plan step `pg2-contract-transport`).
`RelP P Q`: `Q`, over `withFuns C fs`, runs as `P` does over `C`, statement by
statement, whatever the loops' annotations. A program is so related to its map
(`relP_prog`), and the relation is symmetric (`RelP.symm`), so one simulation of
the runs with callbacks serves both ways. -/

namespace Solidity.Site.Playground.GoalProof.Transport

open Solidity

variable {C : Contract} {fs : List (Name × FunDecl)} {Γ Γ' : Ctx} {H : HTy}

/-! ## There and back -/

variable (fs) in
theorem step_back {X : HTy → Type} (F : (σ : State C Γ) → X σ.H) (σ : State C Γ) :
    F (unstate fs (state fs σ)) = F σ := by
  show (F (⟨σ.storage, σ.H, σ.heap, unenv fs (env fs σ.env), σ.net, σ.selfBalance, σ.tx⟩ :
    State C Γ) : X σ.H) = _
  rw [unenv_env]

variable (fs) in
theorem out_back (o : Out C H Γ) : (out (C := withFuns C fs) C.funs (out fs o) : Out C H Γ) = o :=
  congrArg (fun e => (⟨⟨o.st.storage, o.st.H, o.st.heap, e, o.st.net, o.st.selfBalance, o.st.tx⟩,
    o.ext⟩ : Out C H Γ)) (unenv_env fs o.st.env)

theorem map_back {α β : Type} (f : α → β) (g : β → α) (h : ∀ a, g (f a) = a) (r : TRes α) :
    (r.map f).map g = r := by
  cases r with
  | error => rfl
  | ok a => exact congrArg Except.ok (h a)

theorem Comm.symm {F : TStep C Γ Γ'} {F' : TStep (withFuns C fs) Γ Γ'} (h : Comm fs F F') :
    Comm (C := withFuns C fs) C.funs F' F :=
  (forall_state fs (p := fun τ => F (unstate fs τ) =
    ((F' τ).map (out (C := withFuns C fs) C.funs) : TRes (Out C τ.H Γ')))).2 fun σ => by
    rw [h σ]
    exact (step_back fs (X := fun H => TRes (Out C H Γ')) F σ).trans (map_back _ _ (out_back fs) _).symm

/-- `x'` reads in a carried state what `x` reads. -/
def Same {α : Type} (x : State C Γ → α) (x' : State (withFuns C fs) Γ → α) : Prop :=
  ∀ σ, x' (state fs σ) = x σ

theorem Same.symm {α : Type} {x : State C Γ → α} {x' : State (withFuns C fs) Γ → α}
    (h : Same x x') : Same (C := withFuns C fs) (fs := C.funs) x' x := fun τ =>
  (h (unstate fs τ)).symm.trans (congrArg x' (state_unstate fs τ))

/-- The arguments `as'` read those of `as`, carried over. -/
def SameArgs {ps : Ctx} (as : Args C Γ ps) (as' : Args (withFuns C fs) Γ ps) : Prop :=
  ∀ σ, as'.evalT (state fs σ) = (as.evalT σ).map (env fs)

theorem SameArgs.symm {ps : Ctx} {as : Args C Γ ps} {as' : Args (withFuns C fs) Γ ps}
    (h : SameArgs as as') : SameArgs (C := withFuns C fs) (fs := C.funs) as' as :=
  (forall_state fs (p := fun τ => as.evalT (unstate fs τ) =
    ((as'.evalT τ).map (unenv fs) : TRes (TEnv C τ.H ps)))).2 fun σ => by
    rw [h σ]
    exact (step_back fs (X := fun H => TRes (TEnv C H ps)) (fun σ => as.evalT σ) σ).trans
      (map_back _ _ (unenv_env fs) _).symm

/-! ## The relation -/

/-- What every related pair of statements shares. -/
structure Core (s : Stmt C Γ Γ') (t : Stmt (withFuns C fs) Γ Γ') : Prop where
  run : Comm fs s.runR t.runR
  ext : t.ext = s.ext
  forks : ∀ pay, t.forksIn pay = s.forksIn pay
  back : ∀ pay, t.callsBack pay = s.callsBack pay

theorem Core.symm {s : Stmt C Γ Γ'} {t : Stmt (withFuns C fs) Γ Γ'} (h : Core s t) :
    Core (C := withFuns C fs) (fs := C.funs) t s :=
  ⟨h.run.symm, h.ext.symm, fun p => (h.forks p).symm, fun p => (h.back p).symm⟩

/-- A statement whose runs with callbacks are its run, always. -/
def leaf : Stmt C Γ Γ' → Bool
  | .transfer .. | .send .. | .ite .. | .call .. | .callRec .. | .callReceiver ..
  | .callReceiverPush .. | .tryCall .. | .loop .. | .block .. | .catchData .. => false
  | _ => true

/-- An operation after a receiver call, read at the call's alias. -/
abbrev atAlias {E : Ty} (op : ReceiverOp C Γ E) :
    TStep C (.alias (.array E) :: Γ) (.alias (.array E) :: Γ) :=
  TRun.receiverOp (op.wk (.drop .refl)) (.alias .here)

variable (fs)

mutual

/-- Statements that run alike, part by part. -/
inductive RelS : {Γ Γ' : Ctx} → Stmt C Γ Γ' → Stmt (withFuns C fs) Γ Γ' → Prop where
  | leaf {Γ Γ' : Ctx} {s : Stmt C Γ Γ'} {t : Stmt (withFuns C fs) Γ Γ'} :
      Core s t → leaf s = true → leaf t = true → RelS s t
  | transfer {Γ : Ctx} {r a : Val C Γ .uint} {r' a' : Val (withFuns C fs) Γ .uint} :
      Core (.transfer r a) (.transfer r' a') → RelS (.transfer r a) (.transfer r' a')
  | send {Γ : Ctx} {pv : Idx Γ (.val .bool)} {r a : Val C Γ .uint}
      {r' a' : Val (withFuns C fs) Γ .uint} {full : Bool} :
      Core (.send pv r a full) (.send pv r' a' full) →
      Comm fs (TRun.transfer r a) (TRun.transfer r' a') →
      RelS (.send pv r a full) (.send pv r' a' full)
  | ite {Γ Γ₁ Γ₂ : Ctx} {c : Val C Γ .bool} {c' : Val (withFuns C fs) Γ .bool} {P : Prog C Γ Γ₁}
      {P' : Prog (withFuns C fs) Γ Γ₁} {Q : Prog C Γ Γ₂} {Q' : Prog (withFuns C fs) Γ Γ₂} :
      Core (.ite c P Q) (.ite c' P' Q') → Same (c.evalT ·) (c'.evalT ·) → RelP P P' → RelP Q Q' →
      RelS (.ite c P Q) (.ite c' P' Q')
  | call {Γ Γ' ps rs Γf : Ctx} {f : Name} {as : Args C Γ ps} {as' : Args (withFuns C fs) Γ ps}
      {ret : CallRet Γ rs Γ'} {P : Prog C (rs ++ ps) Γf} {P' : Prog (withFuns C fs) (rs ++ ps) Γf} :
      Core (.call f as ret P) (.call f as' ret P') → SameArgs as as' → RelP P P' →
      RelS (.call f as ret P) (.call f as' ret P')
  | callRec {Γ Γ' ps rs : Ctx} {f : Name} {d : Nat} {as : Args C Γ ps}
      {as' : Args (withFuns C fs) Γ ps} {ret : CallRet Γ rs Γ'}
      {P : Unit → Prog C (rs ++ ps) (rs ++ ps)} {P' : Unit → Prog (withFuns C fs) (rs ++ ps) (rs ++ ps)} :
      Core (.callRec f d as ret P) (.callRec f d as' ret P') →
      RelS (.call f as ret (P ())) (.call f as' ret (P' ())) →
      RelS (.callRec f d as ret P) (.callRec f d as' ret P')
  | callReceiver {Γ ps Γf : Ctx} {E : Ty} {f : Name} {as : Args C Γ ps}
      {as' : Args (withFuns C fs) Γ ps} {r : Var} {P : Prog C ([.alias (.array E)] ++ ps) Γf}
      {P' : Prog (withFuns C fs) ([.alias (.array E)] ++ ps) Γf} {op : ReceiverOp C Γ E}
      {op' : ReceiverOp (withFuns C fs) Γ E} :
      Core (.callReceiver f as r P op) (.callReceiver f as' r P' op') →
      RelS (.call f as (.storage _ r) P) (.call f as' (.storage _ r) P') →
      Comm fs (atAlias op) (atAlias op') →
      RelS (.callReceiver f as r P op) (.callReceiver f as' r P' op')
  | callReceiverPush {Γ ps Γf Γv : Ctx} {E : Ty} {f : Name} {as : Args C Γ ps}
      {as' : Args (withFuns C fs) Γ ps} {r : Var} {P : Prog C ([.alias (.array E)] ++ ps) Γf}
      {P' : Prog (withFuns C fs) ([.alias (.array E)] ++ ps) Γf} {Q : Prog C Γ Γv}
      {Q' : Prog (withFuns C fs) Γ Γv} {v : Src C Γv E} {v' : Src (withFuns C fs) Γv E} :
      Core (.callReceiverPush f as r P Q v) (.callReceiverPush f as' r P' Q' v') →
      RelS (.call f as (.storage _ r) P) (.call f as' (.storage _ r) P') → RelP Q Q' →
      Same (v.valueT ·) (v'.valueT ·) →
      RelS (.callReceiverPush f as r P Q v) (.callReceiverPush f as' r P' Q' v')
  | tryCall {Γ ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Ctx} {c : ExtCall C Γ} {c' : ExtCall (withFuns C fs) Γ}
      {rets : Binders ρ} {ok : Prog C (ρ ++ Γ) Γ₁} {ok' : Prog (withFuns C fs) (ρ ++ Γ) Γ₁}
      {err : Prog C Γ Γ₂} {err' : Prog (withFuns C fs) Γ Γ₂} {code : CodeBinder κ}
      {pnc : Prog C (κ ++ Γ) Γ₃} {pnc' : Prog (withFuns C fs) (κ ++ Γ) Γ₃} {other : Prog C Γ Γ₄}
      {other' : Prog (withFuns C fs) Γ Γ₄} {as : Args C Γ ps} {as' : Args (withFuns C fs) Γ ps}
      {P : Prog C (ρ ++ ps) Γf} {P' : Prog (withFuns C fs) (ρ ++ ps) Γf} {self : Bool} :
      Core (.tryCall c rets ok err code pnc other as P self)
        (.tryCall c' rets ok' err' code pnc' other' as' P' self) →
      Same (c.addr.evalT ·) (c'.addr.evalT ·) →
      RelS (.call c.fn as (.rets rets.toRet) P) (.call c'.fn as' (.rets rets.toRet) P') →
      RelP ok ok' → RelP err err' → RelP pnc pnc' → RelP other other' →
      RelS (.tryCall c rets ok err code pnc other as P self)
        (.tryCall c' rets ok' err' code pnc' other' as' P' self)
  | loop {Γ Γ₁ : Ctx} {a : LoopAnn C Γ} {a' : LoopAnn (withFuns C fs) Γ} {c : Val C Γ .bool}
      {c' : Val (withFuns C fs) Γ .bool} {P : Prog C Γ Γ₁} {P' : Prog (withFuns C fs) Γ Γ₁} :
      Core (.loop a c P) (.loop a' c' P') → Same (c.evalT ·) (c'.evalT ·) → RelP P P' →
      RelS (.loop a c P) (.loop a' c' P')
  | block {Γ Γ₁ : Ctx} {P : Prog C Γ Γ₁} {P' : Prog (withFuns C fs) Γ Γ₁} :
      Core (.block P) (.block P') → RelP P P' → RelS (.block P) (.block P')
  | catchData {Γ ρ ps Γf Γ₁ : Ctx} {c : ExtCall C Γ} {c' : ExtCall (withFuns C fs) Γ}
      {rets : Binders ρ} {as : Args C Γ ps} {as' : Args (withFuns C fs) Γ ps}
      {S : Prog C (ρ ++ ps) Γf} {S' : Prog (withFuns C fs) (ρ ++ ps) Γf} {self : Bool}
      {kind : CatchKind} {x : Var} {P : Prog C (.mem bytesR :: Γ) Γ₁}
      {P' : Prog (withFuns C fs) (.mem bytesR :: Γ) Γ₁} :
      Core (.catchData c rets as S self kind x P) (.catchData c' rets as' S' self kind x P') →
      RelP P P' →
      RelS (.catchData c rets as S self kind x P) (.catchData c' rets as' S' self kind x P')

/-- Programs that run alike, statement by statement. -/
inductive RelP : {Γ Γ' : Ctx} → Prog C Γ Γ' → Prog (withFuns C fs) Γ Γ' → Prop where
  | nil {Γ : Ctx} : RelP (.nil (Γ := Γ)) .nil
  | cons {Γ Γ₁ Γ' : Ctx} {s : Stmt C Γ Γ₁} {t : Stmt (withFuns C fs) Γ Γ₁} {P : Prog C Γ₁ Γ'}
      {Q : Prog (withFuns C fs) Γ₁ Γ'} : RelS s t → RelP P Q → RelP (.cons s P) (.cons t Q)

end

variable {fs}

theorem RelS.core {s : Stmt C Γ Γ'} {t : Stmt (withFuns C fs) Γ Γ'} (h : RelS fs s t) :
    Core s t := by cases h <;> assumption

theorem RelP.ext : {Γ Γ' : Ctx} → {P : Prog C Γ Γ'} → {Q : Prog (withFuns C fs) Γ Γ'} →
    RelP fs P Q → Q.ext = P.ext
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons (s := s) (t := t) (P := P) (Q := Q) h hP => by
    show t.ext.trans Q.ext = s.ext.trans P.ext
    rw [h.core.ext, RelP.ext hP]

theorem RelP.back {pay : Bool} : {Γ Γ' : Ctx} → {P : Prog C Γ Γ'} →
    {Q : Prog (withFuns C fs) Γ Γ'} → RelP fs P Q → Q.callsBack pay = P.callsBack pay
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons h hP => by
    rw [Prog.callsBack_cons, Prog.callsBack_cons, h.core.back, RelP.back hP]

mutual

theorem RelS.symm : {Γ Γ' : Ctx} → {s : Stmt C Γ Γ'} → {t : Stmt (withFuns C fs) Γ Γ'} →
    RelS fs s t → RelS (C := withFuns C fs) C.funs t s
  | _, _, _, _, .leaf h hs ht => .leaf h.symm ht hs
  | _, _, _, _, .transfer h => .transfer h.symm
  | _, _, _, _, .send h ht => .send h.symm ht.symm
  | _, _, _, _, .ite h hc hP hQ => .ite h.symm hc.symm (RelP.symm hP) (RelP.symm hQ)
  | _, _, _, _, .call h ha hP => .call h.symm ha.symm (RelP.symm hP)
  | _, _, _, _, .callRec h hc => .callRec h.symm (RelS.symm hc)
  | _, _, _, _, .callReceiver h hc ho => .callReceiver h.symm (RelS.symm hc) ho.symm
  | _, _, _, _, .callReceiverPush h hc hQ hv =>
    .callReceiverPush h.symm (RelS.symm hc) (RelP.symm hQ) hv.symm
  | _, _, _, _, .tryCall h ha hc h₁ h₂ h₃ h₄ => .tryCall h.symm ha.symm (RelS.symm hc)
      (RelP.symm h₁) (RelP.symm h₂) (RelP.symm h₃) (RelP.symm h₄)
  | _, _, _, _, .loop h hc hP => .loop h.symm hc.symm (RelP.symm hP)
  | _, _, _, _, .block h hP => .block h.symm (RelP.symm hP)
  | _, _, _, _, .catchData h hP => .catchData h.symm (RelP.symm hP)

theorem RelP.symm : {Γ Γ' : Ctx} → {P : Prog C Γ Γ'} → {Q : Prog (withFuns C fs) Γ Γ'} →
    RelP fs P Q → RelP (C := withFuns C fs) C.funs Q P
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons h hP => .cons (RelS.symm h) (RelP.symm hP)

end

/-! ## A program and its map -/

variable (fs)

mutual

theorem stmt_back (pay : Bool) : {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') →
    (stmt fs s).callsBack pay = s.callsBack pay
  | _, _, .ite _ P Q => congr (congrArg or (prog_back pay P)) (prog_back pay Q)
  | _, _, .call _ _ _ P | _, _, .callReceiver _ _ _ P _ | _, _, .loop _ _ P | _, _, .block P =>
    prog_back pay P
  | _, _, .callReceiverPush _ _ _ P Q _ => congr (congrArg or (prog_back pay P)) (prog_back pay Q)
  | _, _, .callRec _ _ _ _ P => prog_back pay (P ())
  | _, _, .catchData _ _ _ S _ _ _ P => congr (congrArg or (prog_back pay S)) (prog_back pay P)
  | _, _, .assign .. | _, _, .rebind .. | _, _, .assignLocal .. | _, _, .declLocal ..
  | _, _, .declStorage .. | _, _, .opAssign .. | _, _, .incDec .. | _, _, .assignIncDec ..
  | _, _, .assignLocalPush .. | _, _, .push .. | _, _, .pop .. | _, _, .transfer ..
  | _, _, .send .. | _, _, .declMem .. | _, _, .rebindMem .. | _, _, .assignFromMem ..
  | _, _, .assignMem .. | _, _, .delete .. | _, _, .deleteMem .. | _, _, .assignNew ..
  | _, _, .require .. | _, _, .assert .. | _, _, .revert | _, _, .assumeFalse | _, _, .tryCall ..
  | _, _, .pushOpAssign .. | _, _, .pushIncDec .. | _, _, .revertData .. => rfl

theorem prog_back (pay : Bool) : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') →
    (prog fs P).callsBack pay = P.callsBack pay
  | _, _, .nil => rfl
  | _, _, .cons s P => congr (congrArg or (stmt_back pay s)) (prog_back pay P)

end

theorem stmt_forks (pay : Bool) (s : Stmt C Γ Γ') :
    (stmt fs s).forksIn pay = s.forksIn pay := by
  cases s with
  | call _ _ _ P | loop _ _ P | block P => exact prog_back fs pay P
  | catchData _ _ _ S _ _ _ P => exact congr (congrArg or (prog_back fs pay S)) (prog_back fs pay P)
  | _ => rfl

theorem stmt_core (s : Stmt C Γ Γ') : Core s (stmt fs s) :=
  ⟨stmt_run fs s, stmt_ext fs s, fun p => stmt_forks fs p s, fun p => stmt_back fs p s⟩

theorem relCall {ps rs Γf : Ctx} (f : Name) (as : Args C Γ ps) (ret : CallRet Γ rs Γ')
    (P : Prog C (rs ++ ps) Γf) (h : RelP fs P (prog fs P)) :
    RelS fs (.call f as ret P) (.call f (args fs as) ret (prog fs P)) :=
  .call (stmt_core fs (.call f as ret P)) (fun σ => args_evalT fs σ as) h

mutual

/-- A statement and its map are related. -/
theorem relS_stmt : {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') → RelS fs s (stmt fs s)
  | _, _, .transfer r a => .transfer (stmt_core fs (.transfer r a))
  | _, _, .send pv r a full => .send (stmt_core fs (.send pv r a full)) (transfer_run fs r a)
  | _, _, .ite c P Q => .ite (stmt_core fs (.ite c P Q)) (fun σ => val_evalT fs σ c)
      (relP_prog P) (relP_prog Q)
  | _, _, .call f as ret P => relCall fs f as ret P (relP_prog P)
  | _, _, .callRec f d as ret P => .callRec (stmt_core fs (.callRec f d as ret P))
      (relCall fs f as ret (P ()) (relP_prog (P ())))
  | _, _, .callReceiver f as r P op => .callReceiver (stmt_core fs (.callReceiver f as r P op))
      (relCall fs f as (.storage _ r) P (relP_prog P)) (by
        rw [atAlias, atAlias, ← receiverOp_wk]
        exact receiverOp_run fs (op.wk (.drop .refl)) (.alias .here))
  | _, _, .callReceiverPush f as r P Q v =>
    .callReceiverPush (stmt_core fs (.callReceiverPush f as r P Q v))
      (relCall fs f as (.storage _ r) P (relP_prog P)) (relP_prog Q) fun σ => src_valueT fs σ v
  | _, _, .tryCall c rets ok err code pnc other as P self =>
    .tryCall (stmt_core fs (.tryCall c rets ok err code pnc other as P self)) (addr_state c)
      (relCall fs c.fn as (.rets rets.toRet) P (relP_prog P)) (relP_prog ok) (relP_prog err)
      (relP_prog pnc) (relP_prog other)
  | _, _, .loop a c P => .loop (stmt_core fs (.loop a c P)) (fun σ => val_evalT fs σ c)
      (relP_prog P)
  | _, _, .block P => .block (stmt_core fs (.block P)) (relP_prog P)
  | _, _, .catchData c rets as S self kind x P =>
    .catchData (stmt_core fs (.catchData c rets as S self kind x P)) (relP_prog P)
  | _, _, .assign a b => .leaf (stmt_core fs (.assign a b)) rfl rfl
  | _, _, .rebind a b => .leaf (stmt_core fs (.rebind a b)) rfl rfl
  | _, _, .assignLocal a b => .leaf (stmt_core fs (.assignLocal a b)) rfl rfl
  | _, _, .declLocal a b c => .leaf (stmt_core fs (.declLocal a b c)) rfl rfl
  | _, _, .declStorage a b c => .leaf (stmt_core fs (.declStorage a b c)) rfl rfl
  | _, _, .opAssign a b c d e => .leaf (stmt_core fs (.opAssign a b c d e)) rfl rfl
  | _, _, .incDec a b c => .leaf (stmt_core fs (.incDec a b c)) rfl rfl
  | _, _, .assignIncDec a b c d e => .leaf (stmt_core fs (.assignIncDec a b c d e)) rfl rfl
  | _, _, .assignLocalPush a b => .leaf (stmt_core fs (.assignLocalPush a b)) rfl rfl
  | _, _, .push a b c => .leaf (stmt_core fs (.push a b c)) rfl rfl
  | _, _, .pop a => .leaf (stmt_core fs (.pop a)) rfl rfl
  | _, _, .declMem a b c d e => .leaf (stmt_core fs (.declMem a b c d e)) rfl rfl
  | _, _, .rebindMem a b => .leaf (stmt_core fs (.rebindMem a b)) rfl rfl
  | _, _, .assignFromMem a b => .leaf (stmt_core fs (.assignFromMem a b)) rfl rfl
  | _, _, .assignMem a b => .leaf (stmt_core fs (.assignMem a b)) rfl rfl
  | _, _, .delete a => .leaf (stmt_core fs (.delete a)) rfl rfl
  | _, _, .deleteMem a b => .leaf (stmt_core fs (.deleteMem a b)) rfl rfl
  | _, _, .assignNew a b c => .leaf (stmt_core fs (.assignNew a b c)) rfl rfl
  | _, _, .require a => .leaf (stmt_core fs (.require a)) rfl rfl
  | _, _, .assert a => .leaf (stmt_core fs (.assert a)) rfl rfl
  | _, _, .pushOpAssign a b c d e => .leaf (stmt_core fs (.pushOpAssign a b c d e)) rfl rfl
  | _, _, .pushIncDec a b c => .leaf (stmt_core fs (.pushIncDec a b c)) rfl rfl
  | _, _, .revertData a => .leaf (stmt_core fs (.revertData a)) rfl rfl
  | _, _, .revert => .leaf (stmt_core fs (.revert)) rfl rfl
  | _, _, .assumeFalse => .leaf (stmt_core fs (.assumeFalse)) rfl rfl

theorem relP_prog : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → RelP fs P (prog fs P)
  | _, _, .nil => .nil
  | _, _, .cons s P => .cons (relS_stmt s) (relP_prog P)

end

end Solidity.Site.Playground.GoalProof.Transport
