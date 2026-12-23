import Solidity.Calculus.LabelledOld.Program
import Solidity.Calculus.SoundLoops

/-!
# The rules of labelled programs

A labelled program is proved in the calculus of `Fml` over a ghost context
`Δ`: its own locals `Γ` (`θ : Thin Γ Δ`) and a pair of snapshot locals per
label in scope (`Scope Δ`).  `Derives θ Λ P post φ`, printed
`dl{ labelled Λ, θ ⊢ [ P ] post ⇝ φ }`, has one rule a mark, each named after its
nearest KeY rule where there is one:

* `labelCapture`: `[ label L: ω ] φ ⇝ {old@L := storage ‖ oldNet@L := net} [ ω ] φ`, the
  update solkey's obligations take at a function's entry (`{old := storage ‖ …}`), anywhere;
* `labelAssert`: `[ assert A; ω ] φ ⇝ A ∧ (A → [ ω ] φ)`, as KeY treats a JML assertion;
* `ifElseSplit` and `whileInvariantBox`: solkey's, the invariant a claim over labels;
* `labelCode`: statements without marks, `[ P ω ] φ ⇝ [ P ][ ω ] φ`.

A claim is resolved to a formula by the labels in scope (`Scope.resolve`): a
label of a scope that ended is not there, so a read of it has no formula.
`Labelled.vc` computes the derivation or says why there is none (`Refusal`).
-/

namespace Solidity.LabelledOld

open Solidity.Decide (Ren)

variable {C : Contract}

/-! ## Labels in scope -/

/-- Where a label's snapshots are: the storage's local and the ledger's. -/
structure At (Δ : Ctx) where
  store : Idx Δ .old
  ledger : Idx Δ .oldNet

/-- The positions past the locals pushed. -/
def At.ext {Δ Δ' : Ctx} (a : At Δ) (e : Ext Δ Δ') : At Δ' := ⟨a.store.ext e, a.ledger.ext e⟩

/-- What the label's locals hold. -/
def At.read {Δ : Ctx} (a : At Δ) (σ : State C Δ) : Snapshot C :=
  (TEnv.get a.store σ.env, TEnv.get a.ledger σ.env)

/-- The labels in scope, the last captured first. -/
abbrev Scope (Δ : Ctx) := List (Label × At Δ)

/-- The scope past the locals pushed. -/
def Scope.ext {Δ Δ' : Ctx} (Λ : Scope Δ) (e : Ext Δ Δ') : Scope Δ' :=
  Λ.map fun x => (x.1, x.2.ext e)

/-- The scope with `L` captured on top. -/
def Scope.capture {Δ : Ctx} (L : Label) (Λ : Scope Δ) : Scope (Olds ++ Δ) :=
  (L, ⟨.there .here, .here⟩) :: Λ.ext (Ext.append Δ Olds)

/-- Where `L` was captured. -/
def Scope.at? {Δ : Ctx} (Λ : Scope Δ) (L : Label) : Option (At Δ) :=
  (Λ.find? fun x => x.1 = L).map (·.2)

/-- A label found is in scope. -/
theorem Scope.at?_mem {Δ : Ctx} {Λ : Scope Δ} {L : Label} {a : At Δ} (h : Λ.at? L = some a) :
    (L, a) ∈ Λ := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.find?_some hx
  simp only [decide_eq_true_eq] at this
  subst this
  exact List.mem_of_find?_eq_some hx

/-- Why a labelled program has no derivation. -/
inductive Refusal where
  /-- A read of a label not in scope: some path to it does not capture it, or
  only a scope that ended does. -/
  | outOfScope (L : Label)
  /-- `label L:` where `L` is in scope. -/
  | redeclared (L : Name)
  /-- A claim that is no first-order formula. -/
  | notFirstOrder
  /-- A loop whose body has no frame (`Prog.frame`). -/
  | noFrame
  deriving DecidableEq, Repr

/-- One more local on top, read at `i`. -/
def consRen {Γ Δ : Ctx} {u : LTy} (i : Idx Δ u) (r : Ren Γ Δ) : Ren (u :: Γ) Δ where
  f := fun {_} j => match j with
    | .here => i
    | .there j => r.f j

/-- One more local under the snapshots. -/
def underOlds (Δ : Ctx) (u : LTy) : Ren (Olds ++ Δ) (Olds ++ (u :: Δ)) :=
  consRen .here (consRen (.there .here) ⟨fun j => .there (.there (.there j))⟩)

/-- **The snapshots moved to the top**: from the frame a contract's
postcondition reads (returns, `Olds`, parameters) to the frame of a claim at
`entry` (`Olds`, returns, parameters). -/
def Ren.olds : (rs ps : Ctx) → Ren (rs ++ (Olds ++ ps)) (Olds ++ (rs ++ ps))
  | [], _ => ⟨fun i => i⟩
  | u :: rs, ps => consRen (.there (.there .here)) ⟨fun i => (underOlds _ u).f ((Ren.olds rs ps).f i)⟩

/-- The locals a claim at the labels `Ls` reads, as the locals in scope. -/
def Scope.ren {Γ Δ : Ctx} (Λ : Scope Δ) (θ : Thin Γ Δ) :
    (Ls : List Label) → Except Refusal (Ren (Snaps Ls Γ) Δ)
  | [] => .ok ⟨fun i => i.wk θ⟩
  | L :: Ls => match Λ.at? L, Λ.ren θ Ls with
    | none, _ => .error (.outOfScope L)
    | some _, .error e => .error e
    | some a, .ok r => .ok (consRen a.ledger (consRen a.store r))

/-- **A claim resolved**: the formula reading each label's snapshots where
they are in scope, `total == \old@L(total)` as `find(storage, total) = find(old@L, total)`. -/
def Scope.resolve {Γ Δ : Ctx} (Λ : Scope Δ) (θ : Thin Γ Δ) (A : Claim C Γ) :
    Except Refusal (Fml C Δ) :=
  match Λ.ren θ A.labels with
  | .error e => .error e
  | .ok r => match A.body.ren? r with
    | none => .error .notFirstOrder
    | some φ => .ok φ

/-! ## The formulas the rules leave -/

/-- The names of a label's two locals: today's `old` and `oldNet` for the entry. -/
def Label.vars : Label → Var × Var
  | .entry => (.user "old", .user "oldNet")
  | .named L => (.user s!"old@{L}", .user s!"oldNet@{L}")

/-- `{old@L := storage ‖ oldNet@L := net}`. -/
def snapAt {Δ : Ctx} (L : Label) : Upd C Δ (Olds ++ Δ) :=
  (Upd.nil.decl L.vars.1 (.store (.app0 .storage))).decl L.vars.2 .saveNet

/-- What follows a program's end: the formula of the context it leaves. -/
abbrev Post (C : Contract) (Γ' Δ : Ctx) :=
  {Δ' : Ctx} → Ext Δ Δ' → Thin Γ' Δ' → Scope Δ' → Fml C Δ' → Prop

/-- A scope's end: its locals and labels popped, then `φ`. -/
def Post.pop {Γ' Δ : Ctx} (φ : Fml C Δ) : Post C Γ' Δ :=
  fun e _ _ ψ => ψ = .upd .box (Upd.nil.pop e) φ

/-- `(c → φ) ∧ (¬c → ψ)`. -/
def splitFml {Δ : Ctx} (c : Val C Δ .bool) (φ ψ : Fml C Δ) : Fml C Δ :=
  .and (.imp (.isBool c.lower true) φ) (.imp (.isBool c.lower false) ψ)

/-- **`dl{ labelled Λ, θ ⊢ [ P ] post ⇝ φ }`**: `φ` is what the rules leave of `[ P ] post`
where the labels `Λ` are in scope and `P`'s locals are `θ`'s. -/
inductive Derives {C : Contract} : {Γ Γ' Δ : Ctx} → Thin Γ Δ → Scope Δ → Labelled C Γ Γ' →
    Post C Γ' Δ → Fml C Δ → Prop where
  /-- `[ ] φ ⇝ φ` -/
  | emptyModality {Γ Δ : Ctx} {θ : Thin Γ Δ} {Λ : Scope Δ} {post : Post C Γ Δ} {φ : Fml C Δ}
      (h : post .refl θ Λ φ) : Derives θ Λ .nil post φ
  /-- `[ P ω ] φ ⇝ [ P ][ ω ] φ`, `P` without marks. -/
  | labelCode {Γ Γ₁ Γ' Δ : Ctx} {θ : Thin Γ Δ} {Λ : Scope Δ} {P : Prog C Γ Γ₁}
      {Q : Labelled C Γ₁ Γ'} {post : Post C Γ' Δ} {φ : Fml C (P.wk θ).1}
      (h : Derives (P.wk θ).2.1 (Λ.ext (P.wk θ).2.2.ext) Q
        (fun e => post ((P.wk θ).2.2.ext.trans e)) φ) :
      Derives θ Λ (.code P Q) post (.modal .box (P.wk θ).2.2 .nil φ)
  /-- `[ label L: ω ] φ ⇝ {old@L := storage ‖ oldNet@L := net} [ ω ] φ`, `L` not in scope. -/
  | labelCapture {Γ Γ' Δ : Ctx} {θ : Thin Γ Δ} {Λ : Scope Δ} {L : Name} {Q : Labelled C Γ Γ'}
      {post : Post C Γ' Δ} {φ : Fml C (Olds ++ Δ)} (hL : Λ.at? (.named L) = none)
      (h : Derives θ.drop.drop (Λ.capture (.named L)) Q
        (fun e => post ((Ext.append Δ Olds).trans e)) φ) :
      Derives θ Λ (.label L Q) post (.upd .box (snapAt (.named L)) φ)
  /-- `[ assert A; ω ] φ ⇝ A ∧ (A → [ ω ] φ)` -/
  | labelAssert {Γ Γ' Δ : Ctx} {θ : Thin Γ Δ} {Λ : Scope Δ} {A : Claim C Γ} {Q : Labelled C Γ Γ'}
      {post : Post C Γ' Δ} {α φ : Fml C Δ} (hA : Λ.resolve θ A = .ok α) (h : Derives θ Λ Q post φ) :
      Derives θ Λ (.assert A Q) post (.and α (.imp α φ))
  /-- `[ if (c) P₁ else P₂ ω ] φ ⇝ (c → [ P₁ ][ ω ] φ) ∧ (¬c → [ P₂ ][ ω ] φ)`, the
  branch's labels out of scope in `ω`. -/
  | ifElseSplit {Γ Γ₁ Γ₂ Γ' Δ : Ctx} {θ : Thin Γ Δ} {Λ : Scope Δ} {c : Val C Γ .bool}
      {thn : Labelled C Γ Γ₁} {els : Labelled C Γ Γ₂} {Q : Labelled C Γ Γ'} {post : Post C Γ' Δ}
      {φ φ₁ φ₂ : Fml C Δ} (h : Derives θ Λ Q post φ) (h₁ : Derives θ Λ thn (Post.pop φ) φ₁)
      (h₂ : Derives θ Λ els (Post.pop φ) φ₂) :
      Derives θ Λ (.ite c thn els Q) post (splitFml (c.wk θ) φ₁ φ₂)
  /-- `[ while (c) I P ω ] φ ⇝ I ∧ {anon(P)} (I → (c → [ P ] I) ∧ (¬c → [ ω ] φ))`; the
  labels `I` reads are of the loop's scope, which no turn anonymises. -/
  | whileInvariantBox {Γ Γ₁ Γ' Δ : Ctx} {θ : Thin Γ Δ} {Λ : Scope Δ} {I : Claim C Γ}
      {c : Val C Γ .bool} {body : Labelled C Γ Γ₁} {Q : Labelled C Γ Γ'} {post : Post C Γ' Δ}
      {ι φ φ₁ : Fml C Δ} {xs : List ((t : LTy) × Idx Δ t)} {hv : Option (List Name)}
      (hI : Λ.resolve θ I = .ok ι) (hf : (body.erase.wk θ).2.2.frame = some (xs, hv))
      (h : Derives θ Λ Q post φ) (h₁ : Derives θ Λ body (Post.pop ι) φ₁) :
      Derives θ Λ (.loop I c body Q) post
        (.and ι (Fml.anonHavoc xs hv (.imp ι (splitFml (c.wk θ) φ₁ φ))))

/-! ## The strategy -/

/-- What follows a program's end, computed. -/
abbrev PostC (C : Contract) (Γ' Δ : Ctx) :=
  {Δ' : Ctx} → Ext Δ Δ' → Thin Γ' Δ' → Scope Δ' → Except Refusal (Fml C Δ')

/-- **The rules, run**: the formula they leave, or why there is none. -/
def Labelled.vc : {Γ Γ' Δ : Ctx} → Labelled C Γ Γ' → Thin Γ Δ → Scope Δ → PostC C Γ' Δ →
    Except Refusal (Fml C Δ)
  | _, _, _, .nil, θ, Λ, post => post .refl θ Λ
  | _, _, _, .code P Q, θ, Λ, post =>
    match Q.vc (P.wk θ).2.1 (Λ.ext (P.wk θ).2.2.ext) (fun e => post ((P.wk θ).2.2.ext.trans e)) with
    | .error e => .error e
    | .ok φ => .ok (.modal .box (P.wk θ).2.2 .nil φ)
  | _, _, Δ, .label L Q, θ, Λ, post => match Λ.at? (.named L) with
    | some _ => .error (.redeclared L)
    | none => match Q.vc θ.drop.drop (Λ.capture (.named L))
        (fun e => post ((Ext.append Δ Olds).trans e)) with
      | .error e => .error e
      | .ok φ => .ok (.upd .box (snapAt (.named L)) φ)
  | _, _, _, .assert A Q, θ, Λ, post => match Λ.resolve θ A, Q.vc θ Λ post with
    | .error e, _ | .ok _, .error e => .error e
    | .ok α, .ok φ => .ok (.and α (.imp α φ))
  | _, _, _, .ite c thn els Q, θ, Λ, post => match Q.vc θ Λ post with
    | .error e => .error e
    | .ok φ =>
      match thn.vc θ Λ (fun e _ _ => .ok (.upd .box (Upd.nil.pop e) φ)),
        els.vc θ Λ (fun e _ _ => .ok (.upd .box (Upd.nil.pop e) φ)) with
      | .error e, _ | .ok _, .error e => .error e
      | .ok φ₁, .ok φ₂ => .ok (splitFml (c.wk θ) φ₁ φ₂)
  | _, _, _, .loop I c body Q, θ, Λ, post => match Λ.resolve θ I with
    | .error e => .error e
    | .ok ι => match (body.erase.wk θ).2.2.frame with
      | none => .error .noFrame
      | some (xs, hv) =>
        match Q.vc θ Λ post, body.vc θ Λ (fun e _ _ => .ok (.upd .box (Upd.nil.pop e) ι)) with
        | .error e, _ | .ok _, .error e => .error e
        | .ok φ, .ok φ₁ =>
          .ok (.and ι (Fml.anonHavoc xs hv (.imp ι (splitFml (c.wk θ) φ₁ φ))))

/-- What the strategy computes, the rules derive. -/
theorem Labelled.vc_derives : {Γ Γ' Δ : Ctx} → (P : Labelled C Γ Γ') → (θ : Thin Γ Δ) →
    (Λ : Scope Δ) → (post : PostC C Γ' Δ) → {φ : Fml C Δ} → P.vc θ Λ post = .ok φ →
    Derives θ Λ P (fun e θ' Λ' ψ => post e θ' Λ' = .ok ψ) φ
  | _, _, _, .nil, _, _, _, _, h => .emptyModality h
  | _, _, _, .code P Q, θ, Λ, post, _, h => by
    unfold Labelled.vc at h
    split at h
    · cases h
    · next hq => cases h; exact .labelCode (Q.vc_derives _ _ _ hq)
  | _, _, Δ, .label L Q, θ, Λ, post, _, h => by
    unfold Labelled.vc at h
    split at h
    · cases h
    · next hL =>
      split at h
      · cases h
      · next hq => cases h; exact .labelCapture hL (Q.vc_derives _ _ _ hq)
  | _, _, _, .assert A Q, θ, Λ, post, _, h => by
    unfold Labelled.vc at h
    split at h
    · cases h
    · cases h
    · next hA hq => cases h; exact .labelAssert hA (Q.vc_derives _ _ _ hq)
  | _, _, _, .ite c thn els Q, θ, Λ, post, _, h => by
    unfold Labelled.vc at h
    split at h
    · cases h
    · next hq =>
      split at h
      · cases h
      · cases h
      · next h₁ h₂ =>
        cases h
        have d₁ := thn.vc_derives _ _ _ h₁
        have d₂ := els.vc_derives _ _ _ h₂
        simp only [Except.ok.injEq] at d₁ d₂
        exact .ifElseSplit (Q.vc_derives _ _ _ hq) (by simpa only [Post.pop, eq_comm] using d₁)
          (by simpa only [Post.pop, eq_comm] using d₂)
  | _, _, _, .loop I c body Q, θ, Λ, post, _, h => by
    unfold Labelled.vc at h
    split at h
    · cases h
    · next hI =>
      split at h
      · cases h
      · next hf =>
        split at h
        · cases h
        · cases h
        · next hq h₁ =>
          cases h
          have d₁ := body.vc_derives _ _ _ h₁
          simp only [Except.ok.injEq] at d₁
          exact .whileInvariantBox hI hf (Q.vc_derives _ _ _ hq)
            (by simpa only [Post.pop, eq_comm] using d₁)

/-- **The obligation of a labelled program**, today's with labels in the body:
`req → {old := storage ‖ oldNet := net} [ P ] ens`, or why it has none. -/
def Labelled.obligation {Γ Γ' : Ctx} (req : Fml C Γ) (P : Labelled C Γ Γ') (ens : Claim C Γ') :
    Except Refusal (Fml C Γ) :=
  match P.vc (.drop (.drop .refl)) (Scope.capture .entry ([] : Scope Γ))
      (fun _ θ Λ => Λ.resolve θ ens) with
  | .error e => .error e
  | .ok φ => .ok (.imp req (.upd .box (snapAt .entry) φ))

end Solidity.LabelledOld
