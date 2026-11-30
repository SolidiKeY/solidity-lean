import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr

/-! Tuple contexts and components. These one-step inference equations retain
child equations at the recursive fuel. Empty and singleton raw tuples are not
expression spellings: the frozen decoder deliberately refuses them. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Tuple

open Source (Syn STy Typed TypedSlots LVal)
open CallSpellExt

variable {Γ : Source.Ctx} {n : Nat} {a : Syn .expr} {τ : STy}

/-- Source tries constant inference before the singleton parenthesis branch. -/
theorem inferN_paren {d : Typed Γ a τ}
    (ha : Typed.inferN n Γ a = some ⟨τ, d⟩) :
    Typed.inferN (n + 1) Γ (.tuple (.some a) .nil) =
      (Source.tryConst Γ (.tuple (.some a) .nil)).orElse
        (fun _ => some ⟨τ, .paren d⟩) := by
  change (Source.tryConst Γ _).orElse (fun _ => Typed.inferN n Γ a >>= _) = _
  simp only [ha, Option.bind_eq_bind, Option.bind_some]
  rfl

private theorem tryConst_types (e : Syn .expr) :
    (Source.tryConst Γ e).map (fun p : Source.Inferred Γ e => p.1) =
      (match e.const, e.isAddressLit, e.hexLen? with
       | some q, false, none => some (.rational q)
       | _, _, _ => none) := by
  unfold Source.tryConst
  split <;> split <;> simp_all

/-- Constant inference sees identical literal guards and constant types through
parentheses, even though its derivation lives at a different syntax node. -/
theorem tryConst_paren_types :
    (Source.tryConst Γ (.tuple (.some a) .nil)).map
      (fun p : Source.Inferred Γ (.tuple (.some a) .nil) => p.1) =
      (Source.tryConst Γ a).map (fun p : Source.Inferred Γ a => p.1) := by
  rw [tryConst_types, tryConst_types]
  rfl

/-- Successful child inference preserves its type through parentheses,
including the constant-first branch; the returned derivation need not be paren. -/
theorem inferN_paren_success {d : Typed Γ a τ}
    (ha : Typed.inferN n Γ a = some ⟨τ, d⟩) :
    ∃ d', Typed.inferN (n + 1) Γ (.tuple (.some a) .nil) = some ⟨τ, d'⟩ := by
  cases n with
  | zero => cases ha
  | succ k =>
    have hp := tryConst_paren_types (Γ := Γ) (a := a)
    cases hc : Source.tryConst Γ a with
    | none =>
      cases ht : Source.tryConst Γ (.tuple (.some a) .nil) with
      | none => exact ⟨_, by rw [inferN_paren ha, ht]; rfl⟩
      | some v => simp [hc, ht] at hp
    | some v =>
      obtain ⟨σ, dc⟩ := v
      have hi : Typed.inferN (k + 1) Γ a = some ⟨σ, dc⟩ := by
        change (Source.tryConst Γ a).orElse _ = _
        rw [hc]; rfl
      have hσ : σ = τ := Option.some.inj
        (congrArg (fun x : Option (Source.Inferred Γ a) => x.map (fun p : Source.Inferred Γ a => p.1))
          (hi.symm.trans ha))
      subst σ
      cases ht : Source.tryConst Γ (.tuple (.some a) .nil) with
      | none => simp [hc, ht] at hp
      | some v =>
        obtain ⟨σ, dp⟩ := v
        have hs : σ = τ := Option.some.inj (by simpa [hc, ht] using hp)
        subst σ
        exact ⟨dp, by rw [inferN_paren ha, ht]; rfl⟩

/-- Parentheses preserve lvalue inference as well as expression inference. -/
theorem inferN_lvalParen {d : LVal Γ a τ}
    (ha : LVal.inferN n Γ a = some ⟨τ, d⟩) :
    LVal.inferN (n + 1) Γ (.tuple (.some a) .nil) =
      some ⟨τ, .paren d⟩ :=
  show (LVal.inferN n Γ a >>= _) = _ from by simp [ha]

/-- The zero-component context has an empty derivation at positive fuel. -/
theorem inferN_slots_nil :
    TypedSlots.inferN (n + 1) Γ .nil = some ⟨[], .nil⟩ := rfl

/-- A present component uses the actual child and tail equations. -/
theorem inferN_slots_cons {s : Syn (.list (.opt .expr))} {τs : List STy}
    {d : Typed Γ a τ} {ds : TypedSlots Γ s τs}
    (ha : Typed.inferN n Γ a = some ⟨τ, d⟩)
    (hs : TypedSlots.inferN n Γ s = some ⟨τs, ds⟩) :
    TypedSlots.inferN (n + 1) Γ (.cons (.some a) s) =
      some ⟨τ :: τs, .cons d ds⟩ :=
  show (Typed.inferN n Γ a >>= _) = _ from by simp [ha, hs]

/-- A singleton component context needs positive tail fuel, not a tuple type. -/
theorem inferN_slots_singleton {d : Typed Γ a τ}
    (ha : Typed.inferN (n + 1) Γ a = some ⟨τ, d⟩) :
    TypedSlots.inferN (n + 2) Γ (.cons (.some a) .nil) =
      some ⟨[τ], .cons d .nil⟩ := inferN_slots_cons ha inferN_slots_nil

/-- An omitted component remains refused, even when its tail would infer. -/
theorem inferN_slots_hole (s : Syn (.list (.opt .expr))) :
    TypedSlots.inferN (n + 1) Γ (.cons .none s) = none := rfl

/-- No fuel admits even the empty component context. -/
theorem inferN_slots_zero (s : Syn (.list (.opt .expr))) :
    TypedSlots.inferN 0 Γ s = none := rfl

/-- There is no expression inference branch for a tuple with no first value. -/
theorem inferN_emptyHead (s : Syn (.list (.opt .expr))) :
    Typed.inferN (n + 1) Γ (.tuple .none s) = none := rfl

/-- A failed child leaves only the actual constant-inference branch. -/
theorem inferN_paren_refused (ha : Typed.inferN n Γ a = none) :
    Typed.inferN (n + 1) Γ (.tuple (.some a) .nil) =
      Source.tryConst Γ (.tuple (.some a) .nil) := by
  change (Source.tryConst Γ _).orElse (fun _ => Typed.inferN n Γ a >>= _) = _
  simp [ha]

/-- A failed component is not silently dropped from its context. -/
theorem inferN_slots_child_refused (s : Syn (.list (.opt .expr)))
    (ha : Typed.inferN n Γ a = none) :
    TypedSlots.inferN (n + 1) Γ (.cons (.some a) s) = none :=
  show (Typed.inferN n Γ a >>= _) = _ from by simp [ha]

variable {T : Tables} {R : Registry}

/-- The canonical empty component spelling works for every registry and table. -/
theorem components_nil :
    ComponentsX T R [] .nil ∧ Calls.components T R [] = some .nil :=
  ⟨.nil, rfl⟩

/-- Canonical component spelling is built from child spelling, not decoding. -/
theorem components_cons {e : RawExpr} {es : List RawExpr}
    {s : Syn (.list (.opt .expr))}
    (ha : ExprX T R e a) (hs : ComponentsX T R es s) :
    ComponentsX T R (e :: es) (.cons (.some a) s) ∧
      Calls.components T R (e :: es) = some (.cons (.some a) s) :=
  ⟨.cons ha hs, Calls.of_components (.cons ha hs)⟩

/-- A singleton component retains registered child spellings, including bytes. -/
theorem components_singleton {e : RawExpr} (ha : ExprX T R e a) :
    ComponentsX T R [e] (.cons (.some a) .nil) ∧
      Calls.components T R [e] = some (.cons (.some a) .nil) :=
  components_cons ha .nil

/-- Every child spelling supplies a canonical component list without a decoder
success premise. This includes the empty and singleton contexts. -/
theorem components_of_each (es : List RawExpr)
    (h : ∀ e ∈ es, ∃ t, ExprX T R e t) :
    ∃ s, ComponentsX T R es s ∧ Calls.components T R es = some s := by
  induction es with
  | nil => exact ⟨_, components_nil⟩
  | cons e es ih =>
    obtain ⟨a, ha⟩ := h e (by simp)
    obtain ⟨s, hs, _⟩ := ih (fun e he => h e (by simp [he]))
    exact ⟨_, components_cons ha hs⟩

/-- Combine the canonical singleton spelling and actual component inference.
The child inference equation is a local obligation on that spelling. -/
theorem singleton_infers {e : RawExpr} {d : Typed Γ a τ}
    (he : ExprX T R e a)
    (ha : Typed.inferN (n + 1) Γ a = some ⟨τ, d⟩) :
    ComponentsX T R [e] (.cons (.some a) .nil) ∧
      Calls.components T R [e] = some (.cons (.some a) .nil) ∧
      TypedSlots.inferN (n + 2) Γ (.cons (.some a) .nil) =
        some ⟨[τ], .cons d .nil⟩ :=
  ⟨(components_singleton he).1, (components_singleton he).2,
    inferN_slots_singleton ha⟩

/-- Empty raw tuples are not a positive expression spelling. -/
theorem decode_empty_refused : Calls.expr T R (.tuple []) = none := rfl

/-- Singleton raw tuples are not a positive expression spelling either. -/
theorem decode_singleton_refused (e : RawExpr) :
    Calls.expr T R (.tuple [e]) = none := rfl

variable (C : Contract) [FreshNames]

/-- Successful argument preparation supplies tuple components from actual
callback runs, including the zero and singleton cases. Captures are spelled as
locals; no inference-completeness or faithfulness premise is used. -/
theorem hoistArgs_components (H : RawExpr → ElabM (SProg C × RawExpr))
    (args : List RawExpr)
    (hh : ∀ a ∈ args, ElabControlProof.Obs (H a)
      (fun out => ∃ t, ExprX T R out.2 t)) :
    ElabControlProof.Obs (hoistArgsWith C H args)
      (fun out => ∃ s, ComponentsX T R out.2 s ∧
        Calls.components T R out.2 = some s) :=
  fun sc st m out st' m' h => components_of_each _
    (ElabCallArgsGood.ordinary_good C _ (fun x => ⟨_, .name x⟩)
      H args hh sc st m out st' m' h)

/-- Zero tuple targets and values generate exactly the empty statement request. -/
theorem elabTuple_empty (rc : ElabRec C) (pr : PanicProducerRec C) (direct : Bool) :
    elabTupleWith C rc pr [] (.tuple []) direct = pr.elabStmtsP [] := by
  funext sc st m
  simp [elabTupleWith, bind, pure, ReaderT.bind, StateT.bind,
    ReaderT.pure, StateT.pure, Except.bind, Except.pure]

/-- An ignored singleton component is omitted only when it is pure. -/
theorem elabTuple_ignored (rc : ElabRec C) (pr : PanicProducerRec C)
    (e : RawExpr) (direct : Bool) :
    elabTupleWith C rc pr [none] (.tuple [e]) direct =
      pr.elabStmtsP (if e.isPure then [] else [.eval [e]]) := by
  funext sc st m
  cases hp : e.isPure <;>
    simp [elabTupleWith, hp, bind, pure, ReaderT.bind, StateT.bind,
      ReaderT.pure, StateT.pure, Except.bind, Except.pure]

/-- With no later argument there is no capture, irrespective of overflow scope. -/
theorem captureBefore_nil (e : RawExpr) :
    captureBefore C e [] = pure ([], e) := by
  funext sc st m
  simp [captureBefore, ctx, bind, pure, read, get, getThe,
    MonadReader.read, readThe, MonadReaderOf.read, MonadStateOf.get, ReaderT.bind, StateT.bind,
    ReaderT.read, StateT.get, ReaderT.pure, StateT.pure, liftM,
    monadLift, MonadLift.monadLift, Except.pure, Except.bind]

/-- Singleton preparation runs its child once, without a later-argument capture. -/
theorem hoistArgs_singleton (H : RawExpr → ElabM (SProg C × RawExpr)) (e : RawExpr) :
    hoistArgsWith C H [e] = (do let (P, a) ← H e; pure (P, [a])) := by
  simp [hoistArgsWith, captureBefore_nil]

/-- A successful singleton callback and its local inference equation suffice
for inference of the actual producer's component output. -/
theorem hoistArgs_singleton_infers
    (H : RawExpr → ElabM (SProg C × RawExpr)) (e out : RawExpr)
    (P : SProg C) (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo)
    (h : H e sc st m = .ok (((P, out), st'), m'))
    (he : ExprX T R out a) {d : Typed Γ a τ}
    (ha : Typed.inferN (n + 1) Γ a = some ⟨τ, d⟩) :
    hoistArgsWith C H [e] sc st m = .ok (((P, [out]), st'), m') ∧
    ComponentsX T R [out] (.cons (.some a) .nil) ∧
    Calls.components T R [out] = some (.cons (.some a) .nil) ∧
    TypedSlots.inferN (n + 2) Γ (.cons (.some a) .nil) =
      some ⟨[τ], .cons d .nil⟩ := by
  refine ⟨?_, singleton_infers he ha⟩
  rw [hoistArgs_singleton]
  simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure,
    StateT.pure, Except.bind, Except.pure, h]

/-- Empty producer input needs neither a child callback nor an inference premise. -/
theorem hoistArgs_empty_infers (H : RawExpr → ElabM (SProg C × RawExpr)) :
    hoistArgsWith C H [] = pure ([], []) ∧
    ComponentsX T R [] .nil ∧ Calls.components T R [] = some .nil ∧
    TypedSlots.inferN (n + 1) Γ .nil = some ⟨[], .nil⟩ :=
  ⟨rfl, components_nil.1, components_nil.2, inferN_slots_nil⟩

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Tuple
