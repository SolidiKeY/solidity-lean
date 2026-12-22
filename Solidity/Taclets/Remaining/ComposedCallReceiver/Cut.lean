import Solidity.Calculus.ProvesDerive

/-!
# A walk whose leaves are cut at one state

`sol_prove` closes each leaf of a walk from the state the program starts in, so a
leaf reads through every write before it.  Here the walk only collects its leaves
(`leaves`), and each is cut (`valid_of_cut`): the context's first entries prove a
short invariant, and the rest of the leaf is proved from the invariant alone.
-/

namespace Solidity.Taclets.Remaining.ComposedCallReceiver

open Solidity

variable {C : Contract}

/-- The leaves of the walk of `⊢ φ`, none tried by the closer and no branch refuted. -/
def leaves (steps : Nat) (φ : Fml C []) : Option (List (Seq.SLeaf C)) :=
  (Seq.run .all (fun {Γ} H φ => some [(⟨Γ, H, φ⟩ : Seq.SLeaf C)]) (fun _ _ => false)
    steps .nil φ steps).map Prod.fst

/-- The leaves, each a formula: its context wrapped around its goal. -/
def leafFmls (steps : Nat) (φ : Fml C []) : Option (List (Fml C [])) :=
  (leaves steps φ).map (·.map fun l => l.2.1.wrap l.2.2)

/-- **A walk's leaves prove its formula**: each is valid and has no modality. -/
theorem of_leafFmls (steps : Nat) {φ : Fml C []} {ψs : List (Fml C [])}
    (h : leafFmls steps φ = some ψs) (hv : ∀ ψ ∈ ψs, Fml.Valid ψ)
    (hm : ψs.all Fml.modalFree = true) : Proves C .all [] .nil φ := by
  obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨⟨ls', b⟩, hr, he⟩ := Option.map_eq_some_iff.1 hls
  cases he
  refine Seq.run_sound (P := fun l : Seq.SLeaf C => Proves C .all [] l.2.1 l.2.2)
    ?_ ?_ _ .nil φ _ _ _ hr fun l hl => ?_
  · intro Γ H φ ls h hl
    cases h
    exact hl _ (List.mem_singleton_self _)
  · intro Γ H c h
    cases h
  · have hmem := List.mem_map_of_mem (f := fun l : Seq.SLeaf C => l.2.1.wrap l.2.2) hl
    exact .closeHolds (hv _ hmem) (List.all_eq_true.1 hm _ hmem)

/-- **The cut**: the context `H` proves `I`, and `I` alone proves `φ`. -/
theorem valid_of_cut {H : Hyps C [] []} {I φ : Fml C []} (hI : Fml.Valid (H.wrap I))
    (hφ : Fml.Valid (.imp I φ)) : Fml.Valid (H.wrap φ) :=
  fun σ => H.wrap_mono (fun τ h => hφ τ h) σ (hI σ)

/-- How many entries a context has. -/
def entries {Γ₀ : Ctx} : {Γ : Ctx} → Hyps C Γ₀ Γ → Nat
  | _, .nil => 0
  | _, .pre H _ | _, .upd H _ _ | _, .havoc H | _, .all H _ _ | _, .bind H _ _ _ | _, .anon H _
  | _, .allocAll H _ _ | _, .grow H => entries H + 1

/-- The sequent with its innermost entries moved into the goal until `n` are left. -/
def cutAt (n : Nat) : {Γ : Ctx} → Hyps C [] Γ → Fml C Γ → Seq.SLeaf C
  | _, .nil, φ => ⟨_, .nil, φ⟩
  | _, .pre H a, φ => if entries H < n then ⟨_, .pre H a, φ⟩ else cutAt n H (.imp a φ)
  | _, .upd H m U, φ => if entries H < n then ⟨_, .upd H m U, φ⟩ else cutAt n H (.upd m U φ)
  | _, .havoc H, φ => if entries H < n then ⟨_, .havoc H, φ⟩ else cutAt n H (.havoc φ)
  | _, .all H x p, φ => if entries H < n then ⟨_, .all H x p, φ⟩ else cutAt n H (.all x p φ)
  | _, .bind H m x t, φ =>
    if entries H < n then ⟨_, .bind H m x t, φ⟩ else cutAt n H (.bind m x t φ)
  | _, .anon H xs, φ => if entries H < n then ⟨_, .anon H xs, φ⟩ else cutAt n H (.anon xs φ)
  | _, .allocAll H x A, φ =>
    if entries H < n then ⟨_, .allocAll H x A, φ⟩ else cutAt n H (.allocAll x A φ)
  | _, .grow H, φ => if entries H < n then ⟨_, .grow H, φ⟩ else cutAt n H (.grow φ)

/-- The walk's leaves, each cut after `n` entries and quoted. -/
def quoteCut (steps n : Nat) (c : Lean.Expr) (np : Option Nat) (φ : Fml C []) :
    Option (List Lean.Expr) :=
  (leaves steps φ).map (·.map fun l =>
    let s := cutAt n l.2.1 l.2.2
    Seq.SLeaf.quote c np s.2.1 s.2.2)

open Lean Meta Elab Command in
/-- `#cut_leaves steps n φ`: walks `⊢ φ` and defines `entry`, the first `n` entries of
every leaf's context, and `tail0`, `tail1`, …, the rest of each leaf.  Nothing is
trusted: that they are the walk's leaves is for the kernel to check (`leafFmls`). -/
elab "#cut_leaves " steps:num n:num φ:term:max : command => liftTermElabM do
  let e ← Term.elabTerm φ none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let ty ← whnf (← inferType e)
  let_expr Fml C _ := ty | throwError "#cut_leaves: not a formula: {e}"
  let some c := C.constName? | throwError "#cut_leaves: the contract is not a named constant"
  let φe ← Symex.evaluable e
  let nil := mkApp2 (mkConst ``Hyps.nil) C (ctxE [])
  let np := toExpr (← Seq.paramCount nil φe)
  let qTy := mkApp (mkConst ``Option [0]) (mkApp (mkConst ``List [0]) (mkConst ``Expr))
  let some ls ← unsafe evalExpr (Option (List Expr)) qTy (mkAppN (mkConst ``quoteCut)
      #[C, toExpr steps.getNat, toExpr n.getNat, quoteConstName c, np, φe])
    | throwError "#cut_leaves: the walk does not end within {steps.getNat} steps"
  let define (x : Lean.Name) (type value : Expr) : MetaM Unit := do
    addAndCompile <| .defnDecl {
      name := (← getCurrNamespace) ++ x, levelParams := [], type, value
      hints := .abbrev, safety := .safe }
  let mut first : Option Expr := none
  for l in ls, i in [0:ls.length] do
    let Γ := l.getArg! 2
    let pr := l.getArg! 3
    let H := pr.getArg! 2
    match first with
    | none =>
      define `entry (mkApp3 (mkConst ``Hyps) C (ctxE []) Γ) H
      first := some H
    | some H' => unless H == H' do throwError "#cut_leaves: the leaves' first entries differ"
    define (.mkSimple s!"tail{i}") (mkApp2 (mkConst ``Fml) C Γ) (pr.getArg! 3)

open Lean Meta Elab Tactic in
/-- `kernel_eq`: closes a closed `a = b` by `Eq.refl`, evaluated by the kernel alone, as
`sol_prove` checks its walk (`Derive.kernelLemma`). -/
elab "kernel_eq" : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let_expr Eq α a _ := ty | throwError "kernel_eq: not an equation"
  if ty.hasFVar || ty.hasMVar then throwError "kernel_eq: the equation is not closed"
  let .sort u ← whnf (← inferType α) | throwError "kernel_eq: not a type"
  g.assign (← Derive.kernelLemma ty (mkApp2 (mkConst ``Eq.refl [u]) α a))

end Solidity.Taclets.Remaining.ComposedCallReceiver
