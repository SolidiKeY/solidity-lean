import Solidity.Calculus.GhostState.Source
import Solidity.Source.Hoare

/-!
# Noninterference for Source bodies

`GItems.exec_erase`: at every fuel, an annotated Source body, its ghost state
forgotten, is the evaluator's own computation on its erasure: from every
state the same end or halt (a revert with the same data, a timeout), the same
locals and the same transaction state, so the same accounts and balances,
journal, events and logs.
-/

namespace Solidity.GhostState.Src

open Solidity.Source
open Solidity.Source.EM

variable {E : Env} {F : GCtx} {R : List STy} {M : Bool}

section Map

variable {Γ : RCtx} {α β γ δ : Type}

/-- A bind mapped through both its parts. -/
private theorem map_bind₂ {p : γ → δ} {f : α → β} {m' : EM E Γ α} {m : EM E Γ β}
    {k' : α → EM E Γ γ} {k : β → EM E Γ δ} (h : f <$> m' = m) (hk : ∀ a, p <$> k' a = k (f a)) :
    p <$> (m' >>= k') = m >>= k := by
  rw [← h, map_bind, bind_map_left]
  exact bind_congr hk

/-- A bind on the same first computation. -/
private theorem map_bind₁ {p : γ → δ} {m : EM E Γ α}
    {k' : α → EM E Γ γ} {k : α → EM E Γ δ} (hk : ∀ a, p <$> k' a = k a) :
    p <$> (m >>= k') = m >>= k := by
  rw [map_bind]
  exact bind_congr hk

/-- A halt has no result to map: `revert();`. -/
private theorem map_halt {p : γ → δ} (e : Halt) : p <$> (halt e : EM E Γ γ) = halt e := rfl

/-- A map passes a lifted read. -/
private theorem map_lift {p : γ → δ} {r' : Source.R γ} {r : Source.R δ} (h : p <$> r' = r) :
    p <$> (lift r' : EM E Γ γ) = lift r := by
  subst h; cases r' <;> rfl

end Map

namespace GOut

variable {D : Layout} {Γ Γ' : RCtx} {Δ Δ' : GCtx}

@[simp] theorem rt_of (g : GSt F Δ) (o : Source.Out D Γ Γ') : (of g o).rt = o := by
  cases o <;> rfl

/-- Ghost scope `k` left, the runtime end is the same. -/
theorem rt_up (Γ₀ : RCtx) {Δ₀ : GCtx} (k : GExt Δ₀ Δ) (o : GOut D F Γ Δ Γ' Δ') :
    rt <$> o.up Γ₀ k = o.rt.up Γ₀ := by
  cases o with
  | normal => rfl
  | brk l => show rt <$> (l.restore Γ₀ >>= _) = (l.restore Γ₀ >>= _); cases l.restore Γ₀ <;> rfl
  | cont l => show rt <$> (l.restore Γ₀ >>= _) = (l.restore Γ₀ >>= _); cases l.restore Γ₀ <;> rfl
  | ret l => show rt <$> (l.restore Γ₀ >>= _) = (l.restore Γ₀ >>= _); cases l.restore Γ₀ <;> rfl

/-- A block closed, the runtime end is the same. -/
theorem rt_close (k : GExt Δ Δ') (o : GOut D F Γ Δ Γ' Δ') : rt <$> o.close k = o.rt.close := by
  cases o with
  | normal l => show rt <$> (l.restore Γ >>= _) = (l.restore Γ >>= _); cases l.restore Γ <;> rfl
  | brk => rfl
  | cont => rfl
  | ret => rfl

/-- Ghost locals popped, the runtime end is the same. -/
theorem rt_pop {Δ₀ : GCtx} (k : GExt Δ₀ Δ) (o : GOut D F Γ Δ Γ' Δ') : (o.pop k).rt = o.rt := by
  cases o <;> rfl

end GOut

/-- What the three evaluators owe at the fuel `n`. -/
private structure Erases (G : Glob E) (n : Nat) : Prop where
  stmt : ∀ {k : SCtx} {Γ Γ' : RCtx} {Δ : GCtx} (Fr₀ : Fr) (nps : Nat) (ph : Option (Ph E))
    (s : GStmt E F R M k Γ Δ Γ') (l : Locals E.layout Γ) (g : GSt F Δ)
    (plan : FailureExecution.RuntimePlan) (cd : Bool),
    GOut.rt <$> s.exec G Fr₀ n nps ph l g plan cd = execS G Fr₀ n nps ph s.erase l plan cd
  iter : ∀ {u : Bool} {Γ₁ Γ₂ : RCtx} {Δ : GCtx} (Fr₀ : Fr) (nps : Nat) (ph : Option (Ph E))
    (c : ROptBool E Γ₁) (post : ROptExpr E Γ₁) (s : GStmt E F R M ⟨true, u⟩ Γ₁ Δ Γ₂)
    (l : Locals E.layout Γ₁) (g : GSt F Δ) (plan : FailureExecution.RuntimePlan) (cd : Bool),
    GOut.rt <$> GStmt.forIter G Fr₀ n nps ph c post s l g plan cd =
      Source.forIter G Fr₀ n nps ph c post s.erase l plan cd
  items : ∀ {k : SCtx} {Γ Γ' : RCtx} {Δ Δ' : GCtx} (Fr₀ : Fr) (nps : Nat) (ph : Option (Ph E))
    (b : GItems E F R M k Γ Δ Γ' Δ') (l : Locals E.layout Γ) (g : GSt F Δ)
    (plan : FailureExecution.RuntimePlan) (cd : Bool),
    GOut.rt <$> b.exec G Fr₀ n nps ph l g plan cd = execItems G Fr₀ n nps ph b.erase l plan cd

variable {G : Glob E}

/-- A value of type `bool` is a boolean. -/
private theorem bool_cases {D : Layout} (v : Source.Val D .bool) : ∃ b, v = .bool b := by
  cases v <;> first | exact ⟨_, rfl⟩ | (rename_i h; cases h)

/-- The end of a scope, after its annotated body. -/
private theorem closes {Γ Γ' : RCtx} {Δ Δ' : GCtx} {m' : EM E [] (GOut E.layout F Γ Δ Γ' Δ')}
    {m : EM E [] (Source.Out E.layout Γ Γ')} (k : GExt Δ Δ') (h : GOut.rt <$> m' = m) :
    GOut.rt <$> (do lift ((← m').close k)) = (do lift (← m).close) :=
  map_bind₂ h fun o => map_lift (o.rt_close k)

/-- A nested block's end: `{ ghost h := e; return x; }`. -/
private theorem upCloses {Γ₀ Γ Γ' : RCtx} {Δ Δ' : GCtx}
    {m' : EM E [] (GOut E.layout F Γ Δ Γ' Δ')} {m : EM E [] (Source.Out E.layout Γ Γ')}
    (k : GExt Δ Δ') (h : GOut.rt <$> m' = m) :
    GOut.rt <$> (do lift ((← lift ((← m').up Γ₀ .refl)).close k)) =
      (do lift (← lift ((← m).up Γ₀)).close) :=
  map_bind₂ h fun o => map_bind₂ (map_lift (o.rt_up Γ₀ .refl)) fun o => map_lift (o.rt_close k)

/-- A statement at the next fuel. -/
private theorem stmt_succ {n : Nat} (ih : Erases (F := F) (R := R) (M := M) G n) {k : SCtx}
    {Γ Γ' : RCtx} {Δ : GCtx} (Fr₀ : Fr) (nps : Nat) (ph : Option (Ph E))
    (s : GStmt E F R M k Γ Δ Γ') (l : Locals E.layout Γ) (g : GSt F Δ)
    (plan : FailureExecution.RuntimePlan) (cd : Bool) :
    GOut.rt <$> s.exec G Fr₀ (n + 1) nps ph l g plan cd =
      execS G Fr₀ (n + 1) nps ph s.erase l plan cd := by
  cases s with
  | code s =>
    show GOut.rt <$> (GOut.of g <$> _) = _
    rw [← comp_map]
    exact (congrArg (· <$> _) (funext fun o => GOut.rt_of g o)).trans (id_map _)
  | block b => exact closes _ (ih.items ..)
  | ifThen c t =>
    refine map_bind₁ fun r => map_bind₁ fun v => ?_
    obtain ⟨_ | _, rfl⟩ := bool_cases v
    · rfl
    · exact closes _ (ih.stmt ..)
  | ifElse c t f =>
    refine map_bind₁ fun r => map_bind₁ fun v => ?_
    obtain ⟨_ | _, rfl⟩ := bool_cases v
    · exact closes _ (ih.stmt ..)
    · exact closes _ (ih.stmt ..)
  | whileLoop c body =>
    refine map_bind₁ fun r => map_bind₁ fun v => ?_
    obtain ⟨_ | _, rfl⟩ := bool_cases v
    · rfl
    · refine map_bind₂ (ih.stmt ..) fun o => ?_
      cases o with
      | normal l2 g' => exact map_bind₁ fun l => ih.stmt Fr₀ nps ph (.whileLoop c body) l g' plan cd
      | cont l2 g' => exact ih.stmt Fr₀ nps ph (.whileLoop c body) l2 g' plan cd
      | brk => rfl
      | ret => rfl
  | doWhile body c =>
    rename_i lp _ _
    refine map_bind₂ (ih.stmt ..) fun o => ?_
    have again : ∀ (l1 : Locals E.layout Γ) (g' : GSt F Δ), GOut.rt <$> (do
        let (cv, l3) ← sub l1 (evalE G Fr₀ n c plan cd)
        match ← getV cv with
        | .bool true => GStmt.exec G Fr₀ n nps ph (.doWhile (l := lp) body c) l3 g' plan cd
        | _ => pure (.normal l3 g')) = (do
        let (cv, l3) ← sub l1 (evalE G Fr₀ n c plan cd)
        match ← getV cv with
        | .bool true => execS G Fr₀ n nps ph (GStmt.doWhile (l := lp) body c).erase l3 plan cd
        | _ => pure (.normal l3)) := by
      intro l1 g'
      refine map_bind₁ fun r => map_bind₁ fun v => ?_
      obtain ⟨_ | _, rfl⟩ := bool_cases v
      · rfl
      · exact ih.stmt Fr₀ nps ph (.doWhile body c) _ g' plan cd
    cases o with
    | normal l2 g' => exact map_bind₁ fun l1 => again l1 g'
    | cont l2 g' => exact again l2 g'
    | brk => rfl
    | ret => rfl
  | forLoop init c post body =>
    refine map_bind₂ (ih.stmt ..) fun o => ?_
    cases o with
    | normal l1 g₁ =>
      refine map_bind₂ (ih.iter ..) fun o => ?_
      cases o with
      | normal => exact map_bind₁ fun _ => rfl
      | ret => exact map_bind₁ fun _ => rfl
      | brk => rfl
      | cont => rfl
    | brk => rfl
    | cont => rfl
    | ret => rfl
  | tryLibrary d h boundary args ok cat =>
    refine map_bind₁ fun r => map_bind₁ fun v => ?_
    rcases v with data | values
    · dsimp only
      cases errorStringBytes data with
      | none => rfl
      | some message => exact map_bind₁ fun text => upCloses _ (ih.items ..)
    · exact upCloses _ (ih.items ..)
  | tryCall target d h args ok cbind cat =>
    refine map_bind₁ fun r => ?_
    obtain ⟨out, l1⟩ := r
    cases out with
    | success data =>
      dsimp only
      split
      · rfl
      · exact map_bind₁ fun _ => map_bind₁ fun _ => upCloses _ (ih.items ..)
    | revert data =>
      cases cbind with
      | true => exact map_bind₁ fun text => upCloses _ (ih.items ..)
      | false => exact closes _ (ih.items ..)

/-- A `for` turn at the next fuel. -/
private theorem iter_succ {n : Nat} (ih : Erases (F := F) (R := R) (M := M) G n) {u : Bool}
    {Γ₁ Γ₂ : RCtx} {Δ : GCtx} (Fr₀ : Fr) (nps : Nat) (ph : Option (Ph E)) (c : ROptBool E Γ₁)
    (post : ROptExpr E Γ₁) (s : GStmt E F R M ⟨true, u⟩ Γ₁ Δ Γ₂) (l : Locals E.layout Γ₁)
    (g : GSt F Δ) (plan : FailureExecution.RuntimePlan) (cd : Bool) :
    GOut.rt <$> GStmt.forIter G Fr₀ (n + 1) nps ph c post s l g plan cd =
      Source.forIter G Fr₀ (n + 1) nps ph c post s.erase l plan cd := by
  unfold GStmt.forIter Source.forIter
  cases c
  case' some ce =>
    refine map_bind₁ fun r => map_bind₁ fun v => ?_
    obtain ⟨_ | _, rfl⟩ := bool_cases v
    · rfl
  all_goals
    simp only [pure_bind, Bool.not_true, Bool.false_eq_true, if_false]
    refine map_bind₂ (ih.stmt ..) fun o => ?_
    cases o with
    | normal l2 g' =>
      refine map_bind₁ fun _ => ?_
      cases post
      · exact ih.iter ..
      · exact map_bind₁ fun _ => ih.iter ..
    | cont l2 g' =>
      cases post
      · exact ih.iter ..
      · exact map_bind₁ fun _ => ih.iter ..
    | brk => rfl
    | ret => rfl

/-- A sequence at the next fuel. -/
private theorem items_succ {n : Nat} (ih : Erases (F := F) (R := R) (M := M) G n) {k : SCtx}
    {Γ Γ' : RCtx} {Δ Δ' : GCtx} (Fr₀ : Fr) (nps : Nat) (ph : Option (Ph E))
    (b : GItems E F R M k Γ Δ Γ' Δ') (l : Locals E.layout Γ) (g : GSt F Δ)
    (plan : FailureExecution.RuntimePlan) (cd : Bool) :
    GOut.rt <$> b.exec G Fr₀ (n + 1) nps ph l g plan cd =
      execItems G Fr₀ (n + 1) nps ph b.erase l plan cd := by
  have look : ∀ {α : Type} {k' : St E → EM E [] α} {m : EM E [] (Source.Out E.layout Γ Γ')}
      {p : α → Source.Out E.layout Γ Γ'}, (∀ s, p <$> k' s = m) → p <$> (st >>= k') = m := by
    intro α k' m p h
    funext x
    exact congrFun (h x.2) x
  refine look fun s₀ => ?_
  cases b with
  | nil => rfl
  | stmt gs s rest =>
    refine map_bind₂ (ih.stmt ..) fun o => ?_
    cases o with
    | normal => exact map_bind₂ (ih.items ..) fun o => map_lift (o.rt_up _ _)
    | brk => rfl
    | cont => rfl
    | ret => rfl
  | unchecked gs inner rest =>
    refine map_bind₂ (ih.items ..) fun o => ?_
    cases o with
    | normal =>
      refine map_bind₁ fun l' => ?_
      rw [← ih.items Fr₀ nps ph rest l' _ plan cd, map_bind]
      rw [← bind_pure_comp]
      exact bind_congr fun o => (map_pure _ _).trans (congrArg pure (o.rt_pop _))
    | brk => rfl
    | cont => rfl
    | ret => rfl

/-- Every annotated form erases, at every fuel. -/
private theorem erases (G : Glob E) : (n : Nat) → Erases (F := F) (R := R) (M := M) G n
  | 0 => ⟨by intros; rfl, by intros; rfl, by intros; rfl⟩
  | n + 1 => ⟨stmt_succ (erases G n), iter_succ (erases G n), items_succ (erases G n)⟩

/-- **Noninterference**: an annotated Source body, its ghost state forgotten,
is the evaluator's computation on its erasure. -/
theorem GItems.exec_erase (G : Glob E) (Fr₀ : Fr) (n nps : Nat) (ph : Option (Ph E)) {k : SCtx}
    {Γ Γ' : RCtx} {Δ Δ' : GCtx} (b : GItems E F R M k Γ Δ Γ' Δ') (l : Locals E.layout Γ)
    (g : GSt F Δ) (plan : FailureExecution.RuntimePlan) (cd : Bool) :
    GOut.rt <$> b.exec G Fr₀ n nps ph l g plan cd = execItems G Fr₀ n nps ph b.erase l plan cd :=
  (erases G n).items ..

end Solidity.GhostState.Src
