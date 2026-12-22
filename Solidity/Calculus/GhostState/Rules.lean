import Solidity.Calculus.GhostState.Erase
import Solidity.Calculus.GhostState.Spec
import Lean.PrettyPrinter.Delaborator.Builtins

/-!
# Rules for ghost code

One constructor of `GhostTaclet` per rule, read backwards as a taclet:
`dl{ φ ⇝ ψ }`.  A ghost assignment becomes a ghost update, as KeY's `set`
statement does; `ghostErasure` drops all ghost code in front of a statement
that names none, and leaves the plain program to the calculus of
`Calculus/Rules.lean`.  Every rule is an equivalence in every state
(`GhostTaclet.sound`), under both modalities.

A ghost update is resolved by substitution (`GExp.subst`), KeY's update
application on a rigid equation; it passes through the connectives, and is
dropped by a statement that names no ghost variable.  `GhostSteps` chains the
rules, at any position.

No rule runs a runtime statement before a postcondition that names ghost
state, or enters an annotated body: those steps are by the run
(`sat_modal_code`, `sat_modal_stmt`).
-/

namespace Solidity.GhostState

variable {C : Contract} {F : GCtx}

/-! ## Substitution -/

/-- `b` with the variable at `i` replaced by `e`, for the variable at `j`. -/
def GIdx.subst {A : GTy → Type} : {Δ : GCtx} → {T S : GTy} → GIdx Δ T → A T → GIdx Δ S → A S → A S
  | _, _, _, .here, e, .here, _ => e
  | _, _, _, .here, _, .there _, b => b
  | _, _, _, .there _, _, .here, b => b
  | _, _, _, .there i, e, .there j, b => subst i e j b

/-- The variable `y` with `x := e`. -/
def GVar.subst {ρ : GTy → Type} {Δ : GCtx} {T S : GTy} (x : GVar F Δ T) (e : GExp ρ F Δ T)
    (y : GVar F Δ S) : GExp ρ F Δ S :=
  match x, y with
  | .field i, .field j => GIdx.subst (A := GExp ρ F Δ) i e j (.var (.field j))
  | .local i, .local j => GIdx.subst (A := GExp ρ F Δ) i e j (.var (.local j))
  | _, y => .var y

/-- Every ghost variable of `a` replaced. -/
def GExp.bind {ρ : GTy → Type} {Δ Δ' : GCtx} (s : {S : GTy} → GVar F Δ S → GExp ρ F Δ' S) :
    {T : GTy} → GExp ρ F Δ T → GExp ρ F Δ' T
  | _, .var x => s x
  | _, .read r => .read r
  | _, .lit v => .lit v
  | _, .num n => .num n
  | _, .toInt a => .toInt (a.bind s)
  | _, .op o a b => .op o (a.bind s) (b.bind s)
  | _, .le a b => .le (a.bind s) (b.bind s)
  | _, .beq a b => .beq (a.bind s) (b.bind s)
  | _, .ite c a b => .ite (c.bind s) (a.bind s) (b.bind s)
  | _, .empty => .empty
  | _, .snoc a b => .snoc (a.bind s) (b.bind s)
  | _, .len a => .len (a.bind s)
  | _, .at a i => .at (a.bind s) (i.bind s)
  | _, .sum a => .sum (a.bind s)
  | _, .const a => .const (a.bind s)
  | _, .select m k => .select (m.bind s) (k.bind s)
  | _, .store m k a => .store (m.bind s) (k.bind s) (a.bind s)
  | _, .mk a b => .mk (a.bind s) (b.bind s)
  | _, .fst a => .fst (a.bind s)
  | _, .snd a => .snd (a.bind s)

/-- `a[x := e]` -/
def GExp.subst {ρ : GTy → Type} {Δ : GCtx} {T S : GTy} (a : GExp ρ F Δ S) (x : GVar F Δ T)
    (e : GExp ρ F Δ T) : GExp ρ F Δ S := a.bind (x.subst e)

/-- A variable out of the scope of the innermost ghost local, which is `e`. -/
def GVar.inst {ρ : GTy → Type} {Δ : GCtx} {T : GTy} (e : GExp ρ F Δ T) :
    {S : GTy} → GVar F (T :: Δ) S → GExp ρ F Δ S
  | _, .field i => .var (.field i)
  | _, .local .here => e
  | _, .local (.there i) => .var (.local i)

/-- `a` out of the scope of its innermost ghost local, which is `e`. -/
def GExp.inst {ρ : GTy → Type} {Δ : GCtx} {T S : GTy} (a : GExp ρ F (T :: Δ) S)
    (e : GExp ρ F Δ T) : GExp ρ F Δ S := a.bind (GVar.inst e)

/-- A substitution evaluates as the state that holds its values. -/
theorem GExp.eval_bind {ρ : GTy → Type} {Δ Δ' : GCtx} (r : {T : GTy} → ρ T → T.Den)
    {s : {S : GTy} → GVar F Δ S → GExp ρ F Δ' S} {g : GSt F Δ'} {g' : GSt F Δ}
    (h : ∀ {S : GTy} (x : GVar F Δ S), (s x).eval r g = g'.get x) :
    {T : GTy} → (a : GExp ρ F Δ T) → (a.bind s).eval r g = a.eval r g'
  | _, .var x => h x
  | _, .read _ => rfl
  | _, .lit _ => rfl
  | _, .num _ => rfl
  | _, .toInt a => congrArg GhostState.toInt (eval_bind r h a)
  | _, .op o a b => congr (congrArg o.den (eval_bind r h a)) (eval_bind r h b)
  | _, .le a b => congr (congrArg (fun (x y : Int) => decide (x ≤ y)) (eval_bind r h a))
      (eval_bind r h b)
  | _, .beq (p := p) a b => congr (congrArg (fun (x y : p.Denote) => decide (x = y))
      (eval_bind r h a)) (eval_bind r h b)
  | T, .ite c a b => congr (congr (congrArg (fun (z : Bool) (x y : T.Den) => if z then x else y)
      (eval_bind r h c)) (eval_bind r h a)) (eval_bind r h b)
  | _, .empty => rfl
  | _, .snoc (T := T) a b => congr (congrArg (fun (x : List T.Den) y => List.append x [y])
      (eval_bind r h a)) (eval_bind r h b)
  | _, .len (T := T) a => congrArg (fun x : List T.Den => (x.length : Int)) (eval_bind r h a)
  | T, .at a i => congr (congrArg (fun (x : List T.Den) (n : Int) =>
      if n < 0 then T.dflt else x.getD n.toNat T.dflt) (eval_bind r h a)) (eval_bind r h i)
  | _, .sum a => congrArg (List.sum (α := Int)) (eval_bind r h a)
  | _, .const a => congrArg (fun x _ => x) (eval_bind r h a)
  | _, .select m k => congr (eval_bind r h m) (eval_bind r h k)
  | _, .store (K := K) (T := T) m k a => congr (congr (congrArg
      (fun (x : K.Denote → T.Den) y z (j : K.Denote) => if j = y then z else x j)
      (eval_bind r h m)) (eval_bind r h k)) (eval_bind r h a)
  | _, .mk a b => congr (congrArg Prod.mk (eval_bind r h a)) (eval_bind r h b)
  | _, .fst a => congrArg Prod.fst (eval_bind r h a)
  | _, .snd a => congrArg Prod.snd (eval_bind r h a)

/-- One variable of an environment replaced. -/
private theorem GIdx.eval_subst {ρ : GTy → Type} {Δ₀ : GCtx} (r : {T : GTy} → ρ T → T.Den)
    (g : GSt F Δ₀) : {Δ : GCtx} → {T S : GTy} → (i : GIdx Δ T) → (e : GExp ρ F Δ₀ T) →
    (j : GIdx Δ S) → (b : GExp ρ F Δ₀ S) → (env : GEnv Δ) → b.eval r g = GEnv.get j env →
    (GIdx.subst (A := GExp ρ F Δ₀) i e j b).eval r g = GEnv.get j (GEnv.set i (e.eval r g) env)
  | _, _, _, .here, _, .here, _, _, _ => rfl
  | _, _, _, .here, _, .there _, _, _, h => h
  | _, _, _, .there _, _, .here, _, _, h => h
  | _, _, _, .there i, e, .there j, b, env, h => eval_subst r g i e j b env.2 h

/-- The value of `a[x := e]` is that of `a` after `x := e`. -/
theorem GExp.eval_subst {ρ : GTy → Type} {Δ : GCtx} (r : {T : GTy} → ρ T → T.Den) (g : GSt F Δ)
    {T S : GTy} (x : GVar F Δ T) (e : GExp ρ F Δ T) (a : GExp ρ F Δ S) :
    (a.subst x e).eval r g = a.eval r (g.set x (e.eval r g)) := by
  refine GExp.eval_bind r (fun y => ?_) a
  cases x <;> cases y
  · exact GIdx.eval_subst r g _ _ _ _ _ rfl
  · rfl
  · rfl
  · exact GIdx.eval_subst r g _ _ _ _ _ rfl

/-- `h + 1` with the declared `h` replaced by `e` is `e + 1`. -/
theorem GExp.eval_inst {ρ : GTy → Type} {Δ : GCtx} (r : {T : GTy} → ρ T → T.Den) (g : GSt F Δ)
    {T S : GTy} (e : GExp ρ F Δ T) (a : GExp ρ F (T :: Δ) S) :
    (a.inst e).eval r g = a.eval r (g.push (e.eval r g)) := by
  refine GExp.eval_bind r (fun y => ?_) a
  rcases y with i | (_ | i) <;> rfl

/-- The default of a ghost type, as an expression. -/
def GExp.dflt {ρ : GTy → Type} {Δ : GCtx} : (T : GTy) → GExp ρ F Δ T
  | .val p => .lit (PrimTy.dflt p)
  | .int => .num 0
  | .seq _ => .empty
  | .map _ T => .const (dflt T)
  | .pair S T => .mk (dflt S) (dflt T)

/-- `ghost seq<int> h;` holds `[]`. -/
theorem GExp.eval_dflt {ρ : GTy → Type} {Δ : GCtx} (r : {T : GTy} → ρ T → T.Den) (g : GSt F Δ) :
    (T : GTy) → (GExp.dflt (ρ := ρ) T).eval r g = T.dflt
  | .val _ => rfl
  | .int => rfl
  | .seq _ => rfl
  | .map _ T => funext fun _ => eval_dflt r g T
  | .pair S T => Prod.ext (eval_dflt r g S) (eval_dflt r g T)

/-! ## Notation -/

section Notation

/-- `gp{ s P }`: a runtime statement, then `P`. -/
scoped syntax "gp{" "}" : term
scoped syntax "gp{" term " ; " term " }" : term
scoped syntax "gp{" &"ghost " term " := " term " ; " term " }" : term
scoped syntax "gp{" &"ghostVar " term " := " term " ; " term " }" : term
/-- `dl{ ⟨[ P ]⟩ₘ φ }` under a modality `m`, written first. -/
scoped syntax "dl{" &"ghostRun" "[" term "] " term " ; " term " }" : term
scoped syntax "dl{" &"ghostUpd " term " := " term " ; " term " }" : term
scoped syntax "dl{" &"ghostDecl " term " := " term " ; " term " }" : term
/-- The formulas: one that names no ghost variable, the ghost atoms, the
connectives. -/
scoped syntax "dl{" &"ghostFree " term " }" : term
scoped syntax "dl{" &"ghostEq " term " , " term " }" : term
scoped syntax "dl{" &"ghostLe " term " , " term " }" : term
scoped syntax "dl{" &"ghostNot " term " }" : term
scoped syntax "dl{" &"ghostAnd " term " , " term " }" : term
scoped syntax "dl{" &"ghostImp " term " , " term " }" : term
/-- A ghost rule, conclusion first. -/
scoped syntax "dl{" &"ghostRule " term " ⇝ " term " }" : term

macro_rules
  | `(gp{ }) => `(GProg.nil)
  | `(gp{ $s ; $P }) => `(GProg.stmt $s $P)
  | `(gp{ ghost $x := $e ; $P }) => `(GProg.ghost (GhostStmt.set $x $e) $P)
  | `(gp{ ghostVar $x := $e ; $P }) => `(GProg.ghost (GhostStmt.decl _ $x $e) $P)
  | `(dl{ ghostRun[$m] $P ; $φ }) => `(GSpec.modal $m $P $φ)
  | `(dl{ ghostUpd $x := $e ; $φ }) => `(GSpec.upd $x $e $φ)
  | `(dl{ ghostDecl $x := $e ; $φ }) => `(GSpec.decl $x $e $φ)
  | `(dl{ ghostFree $φ }) => `(GSpec.base $φ)
  | `(dl{ ghostEq $a , $b }) => `(GSpec.eq $a $b)
  | `(dl{ ghostLe $a , $b }) => `(GSpec.le $a $b)
  | `(dl{ ghostNot $φ }) => `(GSpec.not $φ)
  | `(dl{ ghostAnd $φ , $ψ }) => `(GSpec.and $φ $ψ)
  | `(dl{ ghostImp $φ , $ψ }) => `(GSpec.imp $φ $ψ)

open Lean PrettyPrinter

@[app_unexpander GProg.nil] def printNil : Unexpander
  | `($_) => `(gp{ })
@[app_unexpander GProg.stmt] def printStmt : Unexpander
  | `($_ $s $P) => `(gp{ $s ; $P })
  | _ => throw ()
@[app_unexpander GProg.ghost] def printGhost : Unexpander
  | `($_ $s $P) => match s with
    | `($_ $_ $x $e) => `(gp{ ghostVar $x := $e ; $P })
    | `($_ $x $e) => `(gp{ ghost $x := $e ; $P })
    | _ => throw ()
  | _ => throw ()
@[app_unexpander GSpec.modal] def printModal : Unexpander
  | `($_ $m $P $φ) => `(dl{ ghostRun[$m] $P ; $φ })
  | _ => throw ()
@[app_unexpander GSpec.upd] def printUpd : Unexpander
  | `($_ $x $e $φ) => `(dl{ ghostUpd $x := $e ; $φ })
  | _ => throw ()
@[app_unexpander GSpec.decl] def printDecl : Unexpander
  | `($_ $x $e $φ) => `(dl{ ghostDecl $x := $e ; $φ })
  | _ => throw ()
@[app_unexpander GSpec.base] def printFree : Unexpander
  | `($_ $φ) => `(dl{ ghostFree $φ })
  | _ => throw ()
@[app_unexpander GSpec.eq] def printEq : Unexpander
  | `($_ $a $b) => `(dl{ ghostEq $a , $b })
  | _ => throw ()
@[app_unexpander GSpec.le] def printLe : Unexpander
  | `($_ $a $b) => `(dl{ ghostLe $a , $b })
  | _ => throw ()
@[app_unexpander GSpec.not] def printNot : Unexpander
  | `($_ $φ) => `(dl{ ghostNot $φ })
  | _ => throw ()
@[app_unexpander GSpec.and] def printAnd : Unexpander
  | `($_ $φ $ψ) => `(dl{ ghostAnd $φ , $ψ })
  | _ => throw ()
@[app_unexpander GSpec.imp] def printImp : Unexpander
  | `($_ $φ $ψ) => `(dl{ ghostImp $φ , $ψ })
  | _ => throw ()

end Notation

/-! ## The rules -/

set_option hygiene false in
macro_rules
  | `(dl{ ghostRule $φ ⇝ $ψ }) => `(GhostTaclet $φ $ψ)

/-- **The ghost rules**: `GhostTaclet φ ψ` rewrites the goal `φ` to `ψ`. -/
inductive GhostTaclet : {Γ : Ctx} → {Δ : GCtx} → GSpec C F Γ Δ → GSpec C F Γ Δ → Prop where
  /-- KeY's `set x = e;` (`SetStatementRule`), or an `assignment` to a ghost
  variable: the update `{x := e}`. -/
  | ghostAssignment {Γ Γ' : Ctx} {Δ Δ' : GCtx} {T : GTy} (m : Modality) (x : GVar F Δ T)
      (e : GExp (Read C Γ) F Δ T) (P : GProg C F Γ Δ Γ' Δ') (φ : GSpec C F Γ' Δ') :
      dl{ ghostRule dl{ ghostRun[m] gp{ ghost x := e ; P } ; φ } ⇝
        dl{ ghostUpd x := e ; dl{ ghostRun[m] P ; φ } } }
  /-- KeY's `variableDeclarationGhost` and `variableDeclarationGhostAssign`. -/
  | ghostVariableDeclaration {Γ Γ' : Ctx} {Δ Δ' : GCtx} {T : GTy} (m : Modality) (x : Var)
      (e : Option (GExp (Read C Γ) F Δ T)) (P : GProg C F Γ (T :: Δ) Γ' Δ')
      (φ : GSpec C F Γ' Δ') :
      dl{ ghostRule dl{ ghostRun[m] gp{ ghostVar x := e ; P } ; φ } ⇝
        dl{ ghostDecl x := e ; dl{ ghostRun[m] P ; φ } } }
  /-- **Erasure**: before a statement that names no ghost variable, the ghost
  code is deleted. -/
  | ghostErasure {Γ Γ' : Ctx} {Δ Δ' : GCtx} (m : Modality) (P : GProg C F Γ Δ Γ' Δ')
      (φ : Spec C Γ') :
      dl{ ghostRule dl{ ghostRun[m] P ; .base φ } ⇝ .base (specModal m P.erase φ) }
  /-- A runtime statement split from the program after it. -/
  | ghostSequence {Γ Γ₁ Γ' : Ctx} {Δ Δ' : GCtx} (m : Modality) (s : GStmt C F Γ Δ Γ₁)
      (P : GProg C F Γ₁ Δ Γ' Δ') (φ : GSpec C F Γ' Δ') :
      dl{ ghostRule dl{ ghostRun[m] gp{ s ; P } ; φ } ⇝
        dl{ ghostRun[m] gp{ s ; gp{ } } ; dl{ ghostRun[m] P ; φ } } }
  /-- KeY's `emptyModality`. -/
  | ghostEmptyModality {Γ : Ctx} {Δ : GCtx} (m : Modality) (φ : GSpec C F Γ Δ) :
      dl{ ghostRule dl{ ghostRun[m] gp{ } ; φ } ⇝ φ }
  /-- KeY's `simplifyUpdate1`: an update of a ghost variable `φ` does not name. -/
  | ghostUpdateDrop {Γ : Ctx} {Δ : GCtx} {T : GTy} (x : GVar F Δ T) (e : GExp (Read C Γ) F Δ T)
      (φ : Spec C Γ) : dl{ ghostRule dl{ ghostUpd x := e ; .base φ } ⇝ .base φ }
  | ghostDeclDrop {Γ : Ctx} {Δ : GCtx} {T : GTy} (x : Var)
      (e : Option (GExp (Read C Γ) F Δ T)) (φ : Spec C Γ) :
      dl{ ghostRule dl{ ghostDecl x := e ; .base φ } ⇝ .base φ }
  /-- KeY's `applyOnRigidFormula`, on an equation. -/
  | ghostUpdateEq {Γ : Ctx} {Δ : GCtx} {T S : GTy} (x : GVar F Δ T) (e : GExp (Read C Γ) F Δ T)
      (a b : GExp (Read C Γ) F Δ S) :
      dl{ ghostRule dl{ ghostUpd x := e ; .eq a b } ⇝ .eq (a.subst x e) (b.subst x e) }
  | ghostUpdateLe {Γ : Ctx} {Δ : GCtx} {T : GTy} (x : GVar F Δ T) (e : GExp (Read C Γ) F Δ T)
      (a b : GExp (Read C Γ) F Δ .int) :
      dl{ ghostRule dl{ ghostUpd x := e ; .le a b } ⇝ .le (a.subst x e) (b.subst x e) }
  | ghostDeclEq {Γ : Ctx} {Δ : GCtx} {T S : GTy} (x : Var) (e : Option (GExp (Read C Γ) F Δ T))
      (a b : GExp (Read C Γ) F (T :: Δ) S) :
      dl{ ghostRule dl{ ghostDecl x := e ; .eq a b } ⇝
        .eq (a.inst (e.getD (.dflt T))) (b.inst (e.getD (.dflt T))) }
  | ghostDeclLe {Γ : Ctx} {Δ : GCtx} {T : GTy} (x : Var) (e : Option (GExp (Read C Γ) F Δ T))
      (a b : GExp (Read C Γ) F (T :: Δ) .int) :
      dl{ ghostRule dl{ ghostDecl x := e ; .le a b } ⇝
        .le (a.inst (e.getD (.dflt T))) (b.inst (e.getD (.dflt T))) }
  /-- KeY's `applyOnRigidFormula`, on a connective. -/
  | ghostUpdateNot {Γ : Ctx} {Δ : GCtx} {T : GTy} (x : GVar F Δ T) (e : GExp (Read C Γ) F Δ T)
      (φ : GSpec C F Γ Δ) :
      dl{ ghostRule dl{ ghostUpd x := e ; .not φ } ⇝ .not dl{ ghostUpd x := e ; φ } }
  | ghostUpdateAnd {Γ : Ctx} {Δ : GCtx} {T : GTy} (x : GVar F Δ T) (e : GExp (Read C Γ) F Δ T)
      (φ ψ : GSpec C F Γ Δ) :
      dl{ ghostRule dl{ ghostUpd x := e ; .and φ ψ } ⇝
        .and dl{ ghostUpd x := e ; φ } dl{ ghostUpd x := e ; ψ } }
  | ghostUpdateImp {Γ : Ctx} {Δ : GCtx} {T : GTy} (x : GVar F Δ T) (e : GExp (Read C Γ) F Δ T)
      (φ ψ : GSpec C F Γ Δ) :
      dl{ ghostRule dl{ ghostUpd x := e ; .imp φ ψ } ⇝
        .imp dl{ ghostUpd x := e ; φ } dl{ ghostUpd x := e ; ψ } }
  | ghostDeclNot {Γ : Ctx} {Δ : GCtx} {T : GTy} (x : Var) (e : Option (GExp (Read C Γ) F Δ T))
      (φ : GSpec C F Γ (T :: Δ)) :
      dl{ ghostRule dl{ ghostDecl x := e ; .not φ } ⇝ .not dl{ ghostDecl x := e ; φ } }
  | ghostDeclAnd {Γ : Ctx} {Δ : GCtx} {T : GTy} (x : Var) (e : Option (GExp (Read C Γ) F Δ T))
      (φ ψ : GSpec C F Γ (T :: Δ)) :
      dl{ ghostRule dl{ ghostDecl x := e ; .and φ ψ } ⇝ 
        .and dl{ ghostDecl x := e ; φ } dl{ ghostDecl x := e ; ψ } }
  | ghostDeclImp {Γ : Ctx} {Δ : GCtx} {T : GTy} (x : Var) (e : Option (GExp (Read C Γ) F Δ T))
      (φ ψ : GSpec C F Γ (T :: Δ)) :
      dl{ ghostRule dl{ ghostDecl x := e ; .imp φ ψ } ⇝ 
        .imp dl{ ghostDecl x := e ; φ } dl{ ghostDecl x := e ; ψ } }

@[app_unexpander GhostTaclet] def printRule : Lean.PrettyPrinter.Unexpander
  | `($_ $φ $ψ) => `(dl{ ghostRule $φ ⇝ $ψ })
  | _ => throw ()

/-! ## Soundness -/

/-- A run mapped, its postcondition read through the map. -/
theorem afterRunTR_map {α β : Type} (m : Modality) (p : β → Prop) (f : α → β) (r : TRes α) :
    m.afterRunTR p (r.map f) ↔ m.afterRunTR (fun a => p (f a)) r := by
  unfold Modality.afterRunTR
  rcases r with e | a
  · cases e <;> simp [Except.map]
  · simp [Except.map]

/-- A sequenced run, its postcondition read after the second part. -/
theorem afterRunTR_bind {α β : Type} (m : Modality) (p : β → Prop) (r : TRes α)
    (k : α → TRes β) :
    m.afterRunTR p (r >>= k) ↔ m.afterRunTR (fun a => m.afterRunTR p (k a)) r := by
  unfold Modality.afterRunTR
  rcases r with e | a
  · cases e <;> simp [bind, Except.bind]
  · simp [bind, Except.bind]

/-- **What a ghost-free property says of the annotated program is what it
says of the erased one.** -/
theorem sat_modal_base {Γ Γ' : Ctx} {Δ Δ' : GCtx} (m : Modality) (P : GProg C F Γ Δ Γ' Δ')
    (φ : Spec C Γ') (σ : State C Γ) (g : GSt F Δ) :
    (GSpec.modal m P (.base φ)).sat σ g ↔ (specModal m P.erase φ).sat σ := by
  rw [specModal_sat, ← P.run_erase σ g, afterRunTR_map]
  rfl

/-- A program split at a statement: its rest runs where the statement ends. -/
theorem sat_modal_stmt {Γ Γ₁ Γ' : Ctx} {Δ Δ' : GCtx} (m : Modality) (s : GStmt C F Γ Δ Γ₁)
    (P : GProg C F Γ₁ Δ Γ' Δ') (φ : GSpec C F Γ' Δ') (σ : State C Γ) (g : GSt F Δ) :
    (GSpec.modal m (.stmt s P) φ).sat σ g ↔
      m.afterRunTR (fun o => (GSpec.modal m P φ).sat o.1.st o.2) (s.run σ g) := by
  show m.afterRunTR _ (s.run σ g >>= fun o => P.run o.1.st o.2 >>= _) ↔ _
  rw [afterRunTR_bind]
  refine iff_of_eq (congrArg (m.afterRunTR · _) (funext fun o => propext ?_))
  exact afterRunTR_bind m _ _ _ |>.trans (by
    refine iff_of_eq (congrArg (m.afterRunTR · _) (funext fun o' => propext ?_))
    simp [Modality.afterRunTR, pure, Except.pure])

/-- A statement with no ghost code in it: the ghost state waits. -/
theorem sat_modal_code {Γ Γ₁ Γ' : Ctx} {Δ Δ' : GCtx} (m : Modality) (s : Stmt C Γ Γ₁)
    (P : GProg C F Γ₁ Δ Γ' Δ') (φ : GSpec C F Γ' Δ') (σ : State C Γ) (g : GSt F Δ) :
    (GSpec.modal m (.stmt (.code s) P) φ).sat σ g ↔
      m.afterRunTR (fun o => (GSpec.modal m P φ).sat o.st g) (s.runR σ) :=
  (sat_modal_stmt m (.code s) P φ σ g).trans (afterRunTR_map m _ _ _)

/-- `ghost x := e; P` runs `P` where the assignment left the ghost state. -/
private theorem run_ghost {Γ Γ' : Ctx} {Δ Δ₁ Δ' : GCtx} (s : GhostStmt (Read C Γ) F Δ Δ₁)
    (P : GProg C F Γ Δ₁ Γ' Δ') (σ : State C Γ) (g : GSt F Δ) :
    (GProg.ghost s P).run σ g = P.run σ (s.run (Read.eval σ) g) := by
  show (P.run σ (s.run (Read.eval σ) g) >>= _ : TRes _) = _
  cases P.run σ (s.run (Read.eval σ) g) <;> rfl

/-- **The ghost rules are sound**, and lose nothing: goal and premise hold in
the same states. -/
theorem GhostTaclet.sound {Γ : Ctx} {Δ : GCtx} {φ ψ : GSpec C F Γ Δ} (h : GhostTaclet φ ψ)
    (σ : State C Γ) (g : GSt F Δ) : φ.sat σ g ↔ ψ.sat σ g := by
  cases h with
  | ghostAssignment m x e P φ =>
    show m.afterRunTR _ (GProg.run _ σ g) ↔ _
    rw [run_ghost]; rfl
  | ghostVariableDeclaration m x e P φ =>
    show m.afterRunTR _ (GProg.run _ σ g) ↔ _
    rw [run_ghost]; rfl
  | ghostErasure m P φ => exact sat_modal_base m P φ σ g
  | ghostSequence m s P φ =>
    rw [sat_modal_stmt, sat_modal_stmt]
    refine iff_of_eq (congrArg (m.afterRunTR · _) (funext fun o => propext ?_))
    show _ ↔ m.afterRunTR _ (.ok _)
    simp [Modality.afterRunTR]
  | ghostEmptyModality m φ =>
    show m.afterRunTR _ (.ok _) ↔ _
    simp [Modality.afterRunTR]
  | ghostUpdateDrop => rfl
  | ghostDeclDrop => rfl
  | ghostUpdateEq x e a b =>
    show _ = _ ↔ _ = _
    rw [GExp.eval_subst, GExp.eval_subst]
  | ghostUpdateLe x e a b =>
    simp only [GSpec.sat]
    rw [GExp.eval_subst, GExp.eval_subst]
  | ghostDeclEq x e a b =>
    show _ = _ ↔ _ = _
    rw [GExp.eval_inst, GExp.eval_inst]
    cases e with
    | none => rw [Option.getD_none, GExp.eval_dflt]; rfl
    | some e => rfl
  | ghostDeclLe x e a b =>
    simp only [GSpec.sat]
    rw [GExp.eval_inst, GExp.eval_inst]
    cases e with
    | none => rw [Option.getD_none, GExp.eval_dflt]; rfl
    | some e => rfl
  | ghostUpdateNot => rfl
  | ghostUpdateAnd => rfl
  | ghostUpdateImp => rfl
  | ghostDeclNot => rfl
  | ghostDeclAnd => rfl
  | ghostDeclImp => rfl

/-- **A derivation by the ghost rules**: rules in sequence, applied anywhere
in a formula, as KeY's `\find` rewrites at any position. -/
inductive GhostSteps : {Γ : Ctx} → {Δ : GCtx} → GSpec C F Γ Δ → GSpec C F Γ Δ → Prop where
  | refl {Γ : Ctx} {Δ : GCtx} (φ : GSpec C F Γ Δ) : GhostSteps φ φ
  | rule {Γ : Ctx} {Δ : GCtx} {φ ψ : GSpec C F Γ Δ} (h : GhostTaclet φ ψ) : GhostSteps φ ψ
  | trans {Γ : Ctx} {Δ : GCtx} {φ ψ χ : GSpec C F Γ Δ} (h : GhostSteps φ ψ)
      (h' : GhostSteps ψ χ) : GhostSteps φ χ
  | not {Γ : Ctx} {Δ : GCtx} {φ φ' : GSpec C F Γ Δ} (h : GhostSteps φ φ') :
      GhostSteps (.not φ) (.not φ')
  | and {Γ : Ctx} {Δ : GCtx} {φ φ' ψ ψ' : GSpec C F Γ Δ} (h : GhostSteps φ φ')
      (h' : GhostSteps ψ ψ') : GhostSteps (.and φ ψ) (.and φ' ψ')
  | imp {Γ : Ctx} {Δ : GCtx} {φ φ' ψ ψ' : GSpec C F Γ Δ} (h : GhostSteps φ φ')
      (h' : GhostSteps ψ ψ') : GhostSteps (.imp φ ψ) (.imp φ' ψ')
  | modal {Γ Γ' : Ctx} {Δ Δ' : GCtx} (m : Modality) (P : GProg C F Γ Δ Γ' Δ')
      {φ φ' : GSpec C F Γ' Δ'} (h : GhostSteps φ φ') :
      GhostSteps (.modal m P φ) (.modal m P φ')
  | upd {Γ : Ctx} {Δ : GCtx} {T : GTy} (x : GVar F Δ T) (e : GExp (Read C Γ) F Δ T)
      {φ φ' : GSpec C F Γ Δ} (h : GhostSteps φ φ') : GhostSteps (.upd x e φ) (.upd x e φ')
  | decl {Γ : Ctx} {Δ : GCtx} {T : GTy} (x : Var) (e : Option (GExp (Read C Γ) F Δ T))
      {φ φ' : GSpec C F Γ (T :: Δ)} (h : GhostSteps φ φ') :
      GhostSteps (.decl x e φ) (.decl x e φ')

/-- **A derivation is sound**: its two ends hold in the same states. -/
theorem GhostSteps.sound {Γ : Ctx} {Δ : GCtx} {φ ψ : GSpec C F Γ Δ} (h : GhostSteps φ ψ) :
    ∀ (σ : State C Γ) (g : GSt F Δ), φ.sat σ g ↔ ψ.sat σ g := by
  induction h with
  | refl => exact fun _ _ => Iff.rfl
  | rule h => exact h.sound
  | trans _ _ ih ih' => exact fun σ g => (ih σ g).trans (ih' σ g)
  | not _ ih => exact fun σ g => not_congr (ih σ g)
  | and _ _ ih ih' => exact fun σ g => and_congr (ih σ g) (ih' σ g)
  | imp _ _ ih ih' => exact fun σ g => imp_congr (ih σ g) (ih' σ g)
  | modal m P _ ih =>
    exact fun σ g => iff_of_eq (congrArg (m.afterRunTR · _) (funext fun o => propext (ih _ _)))
  | upd x e _ ih => exact fun σ g => ih σ _
  | decl x e _ ih => exact fun σ g => ih σ _

end Solidity.GhostState
