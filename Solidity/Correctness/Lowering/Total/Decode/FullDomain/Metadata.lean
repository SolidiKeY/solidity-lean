import Solidity.Correctness.Lowering.Total.ReferenceStatePlacement
import Solidity.Correctness.Lowering.Total.Decode.Tables

/-!
# Full-domain decoding: metadata-dependent roots and calls (additive)

The component of the full-domain decoder that reads a request's recorded
metadata into the Source program. The frozen decoder is unchanged and is
recovered on every request it decodes (`decode_frozen`).

* **Roots** (`unit`): the landed `ReferenceStatePlacement.assemble` at the
  request's contract: every root of `Contract.vars` in order, `transient` exactly
  when `transientRoots` names it, a reference root in storage at its own rows,
  with its initializer; the constructor; one declaration per `Contract.funs`
  entry under its retained source name, parameters and return slots.
* **Calls** (`registry`): a raw call of a model alias (a key of `Contract.funs`,
  first match) is the Source call of the entry's retained source name. Aliases
  nested in its arguments are renamed first (`rename`). The same registry spells
  the request body, every callee body, modifier argument and initializer. The
  overload is then chosen by Source inference among the assembled declarations
  of that name; that it is the alias's entry is `CalleeSelection.entry_selected`'s
  obligation, not shown here.
* **Return slots** (`Slots.read`): none for a plain request; the caller's named
  slot locals; for a callee request the frame of its own translated declaration
  (return types by its width table, `msg.value` by its retained header).

Refused, not guessed (`none` is a gap, never an admission condition): an entry
with no retained identity, a slot that is no local, every refusal of the landed
components. `decode` keeps the frozen checked-scope guard; the parent composes
`finish` with the checkedness, lexical-scope and address components (a callee
body is read unrenamed here, so a renamed callee local fails inference).

**Obstruction (H3765).** `Contract` records no constness. The front end folds a
`constant` (and a literal-valued immutable) into its uses and keeps any other
`immutable` as an ordinary root, so `vars`, `widths`, `transientRoots` and
`inits` are the same for `uint immutable x` and `uint x`: `constness_unrecorded`.
Every root is therefore written without constness (`unit_roots`), which is wrong
Source for an immutable root assigned in the constructor only in that the
declaration differs, and no request data can repair it. Proposed input delta:
`Contract.constness : List (Name × Source.Constness)` for retained roots, plus
the folded constants' declarations, recorded by the importer.

That a `some` means what the model gives the same request is not shown here.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.Metadata

open Source (Syn STy)
open Semantics (lookupBy)
open CallSpellExt (Registry CallSpelling)
open ReferenceStatePlacement (assemble)

/-- The retained source name a raw callee name is written by: the first entry
with that alias; a name that is no alias is kept (a builtin or internal
spelling). An entry with no retained identity is a gap. -/
def callee (C : Contract) (f : String) : Option String :=
  match lookupBy f C.funs with
  | none => some f
  | some d => d.sourceDecl.map (·.name)

mutual
/-- A raw expression with every callee alias replaced by its retained name. -/
def rename (C : Contract) : RawExpr → Option RawExpr
  | .call f args => do pure (.call (← callee C f) (← renames C args))
  | .named f ns args => do pure (.named (← callee C f) ns (← renames C args))
  | .binop op a b => do pure (.binop op (← rename C a) (← rename C b))
  | .opAssign op l r => do pure (.opAssign op (← rename C l) (← rename C r))
  | .assign l r => do pure (.assign (← rename C l) (← rename C r))
  | .index e k => do pure (.index (← rename C e) (← rename C k))
  | .incDec op e => (rename C e).map (.incDec op)
  | .unop op a => (rename C a).map (.unop op)
  | .field e f => (rename C e).map (.field · f)
  | .newArr U n => (rename C n).map (.newArr U)
  | .ternary c a b => do pure (.ternary (← rename C c) (← rename C a) (← rename C b))
  | .modular op a b k => do pure (.modular op (← rename C a) (← rename C b) (← rename C k))
  | .tuple es => (renames C es).map .tuple
  | e => some e
/-- `rename` on a list, in order. -/
def renames (C : Contract) : List RawExpr → Option (List RawExpr)
  | [] => some []
  | e :: es => do pure ((← rename C e) :: (← renames C es))
end

variable (T : Tables) (R : Registry)

/-- The call spelling of one function entry: the Source call of its retained
name on the renamed arguments, spelled by the base registry. -/
def entry (C : Contract) (alias : Name) (d : FunDecl) : CallSpelling :=
  ⟨alias, fun args => (d.sourceDecl.map (·.name)).bind fun x =>
    ((renames C args).bind (Calls.exprs T R)).map fun as => .call (.ident x) (.positional as)⟩

/-- **The metadata call registry**: the base registry (internal spellings keep
their landed reading), then one spelling per function entry, in order. -/
def registry (C : Contract) : Registry := R ++ C.funs.map fun e => entry T R C e.1 e.2

/-- **The expression spelling of a request's contract.** -/
abbrev spell (C : Contract) : RawExpr → Option (Syn .expr) := Calls.expr T (registry T R C)

/-- **The metadata unit**: roots, constructor and function entries of the
contract, each spelled with the metadata registry. -/
def unit (C : Contract) : Except ReferenceStatePlacement.Error (Syn .unit) :=
  assemble T (registry T R C) C contractName C.funs

/-- The Source declaration a callee request's body belongs to, by the
declaration's own retained metadata. -/
def calleeDecl (C : Contract) (c : CalleeRequest) : Option Source.Decl :=
  if c.constructor then
    (Constructor.constructorPart T (registry T R C) c.declaration).map
      (Constructor.ctorDecl contractName)
  else Callee.fromMetadata T (registry T R C) contractName c.declaration

/-- The frame data of a request body the metadata fixes. -/
structure Slots where
  rets : List STy
  msgValue : Bool

/-- **Return slots.** A callee request: the Source frame of its declaration.
A caller request: the types of its named slot locals, none without slots. -/
def Slots.read (r : Request) (E : Source.Env) (L : List (String × STy)) : Option Slots :=
  match r.callee, r.input.returnSlots with
  | some c, _ => ((calleeDecl T R r.contract c).bind (·.frame? E)).map fun f =>
      ⟨f.rs, f.msgValue⟩
  | none, none => some ⟨[], true⟩
  | none, some xs => (xs.mapM fun x => L.lookup x).map (⟨·, true⟩)

/-- The model locals of the request body (`Request.context`). -/
def ctxLocals (r : Request) : ECtx := (r.callee.map (·.locals)).getD r.input.before.locals.1

/-- The metadata unit, slots, locals and Source inference over a supplied body. -/
def finish (r : Request) (b : Option (Syn (.list (.item .body)))) : Option SourceProgram := do
  let u ← (unit T R r.contract).toOption
  let L ← T.locals (ctxLocals r)
  let s ← Slots.read T R r u.env L
  let b ← b
  let C : Source.Ctx :=
    { env := u.env, scope := some contractName, locals := [], rets := s.rets, msgValue := s.msgValue }
  let ⟨L', d⟩ ← Source.ItemsD.infer C L b
  pure ⟨C.env, C.rets, C.inModifier, .body, Source.tysOf L, Source.tysOf L', d.toR⟩

/-- The frozen guard's two checkedness conjuncts, kept for the parent to replace. -/
def checkedScope (r : Request) : Bool :=
  !r.input.scope.unchecked && r.input.scope.overflow.isNone

/-- **The metadata component**: the frozen decoder with the contract's
metadata, callee context and return slots read instead of refused. -/
def decode (r : Request) : Option SourceProgram :=
  if checkedScope r then
    finish T R r (Tables.WithExpr.items T (spell T R r.contract) .body r.input.raw)
  else none

/-! ## Definitional laws -/

theorem lookup_entries (C : Contract) (f : String) : ∀ fs : List (Name × FunDecl),
    Registry.lookup (fs.map fun e => entry T R C e.1 e.2) f =
      (lookupBy f fs).map (entry T R C f)
  | [] => rfl
  | (a, d) :: fs => by
      by_cases h : f = a
      · subst h; simp [Registry.lookup, lookupBy, entry]
      · have h' : (a == f) = false := by simpa using fun e => h e.symm
        simpa [Registry.lookup, lookupBy, h, entry, h'] using lookup_entries C f fs

/-- An alias the base registry does not claim is spelled by its entry. -/
theorem lookup_registry {C : Contract} {f : String} (hR : R.lookup f = none) :
    (registry T R C).lookup f = (lookupBy f C.funs).map (entry T R C f) := by
  rw [← lookup_entries]
  unfold Registry.lookup at hR ⊢
  rw [registry, List.find?_append, hR, Option.none_or]

/-- **A metadata-selected call**: the Source call of the retained name. -/
theorem spell_alias {C : Contract} {f : String} {d : FunDecl} {s : SourceFunction}
    (hR : R.lookup f = none) (hf : lookupBy f C.funs = some d) (hs : d.sourceDecl = some s)
    (args : List RawExpr) :
    spell T R C (.call f args) = ((renames C args).bind (Calls.exprs T R)).map fun as =>
      .call (.ident s.name) (.positional as) := by
  rw [spell, Calls.expr, lookup_registry T R hR, hf]
  simp only [Option.map_some, entry, hs, Option.bind_some]

/-- An entry with no retained identity is refused, not spelled by its alias. -/
theorem spell_unretained {C : Contract} {f : String} {d : FunDecl}
    (hR : R.lookup f = none) (hf : lookupBy f C.funs = some d) (hs : d.sourceDecl = none)
    (args : List RawExpr) : spell T R C (.call f args) = none := by
  rw [spell, Calls.expr, lookup_registry T R hR, hf]
  simp [entry, hs]

/-- A name that is no alias is spelled as written. -/
theorem spell_other {C : Contract} {f : String}
    (hR : R.lookup f = none) (hf : lookupBy f C.funs = none) (args : List RawExpr) :
    spell T R C (.call f args) = (Calls.exprs T (registry T R C) args).map fun as =>
      .call (.ident f) (.positional as) := by
  rw [spell, Calls.expr, lookup_registry T R hR, hf]
  rfl

theorem rename_call (C : Contract) (f : String) (args : List RawExpr) :
    rename C (.call f args) =
      (callee C f).bind fun g => (renames C args).map fun as => .call g as := by
  rw [rename]; cases callee C f <;> cases renames C args <;> rfl

/-- **Roots of the unit**: one state variable per root, in order, transient as
`transientRoots` marks it, at `rootType`'s type (a reference in storage), no
constness written; the initializers are the model's, on their roots. -/
theorem unit_roots {C : Contract} {u : Syn .unit} (h : unit T R C = .ok u) :
    Constructor.Ordered (ReferenceStateDecode.RootSlot (ReferenceStatePlacement.rootTyOf C)
        (ReferenceStatePlacement.trOf C) contractName) C.vars (u.env.stateVarsOf contractName) ∧
    Constructor.Ordered (ReferenceStateDecode.InitSlot (spell T R C) contractName) C.inits
      ((u.env.stateVarsOf contractName).filter fun d => d.init?.isSome) :=
  ReferenceStatePlacement.assemble_roots h

/-- **Callees of the unit**: after the contract and its constructor/state
prefix, exactly the translations of the function entries, in order. -/
theorem unit_callees {C : Contract} {u : Syn .unit} (h : unit T R C = .ok u) :
    ∃ parts, ReferenceStatePlacement.prefixParts T (registry T R C) C = .ok parts ∧
      (u.decls.drop (1 + (parts.collect (some contractName)).length)).map some =
        C.funs.map fun f => Callee.fromMetadata T (registry T R C) contractName f.2 := by
  obtain ⟨parts, hp, hu⟩ := ReferenceStatePlacement.assemble_ok h
  exact ⟨parts, hp, Callee.withFunctions_tail hu⟩

theorem slots_plain {r : Request} (hc : r.callee = none) (hs : r.input.returnSlots = none)
    (E : Source.Env) (L : List (String × STy)) : Slots.read T R r E L = some ⟨[], true⟩ := by
  simp [Slots.read, hc, hs]

theorem slots_caller {r : Request} {xs : List String} (hc : r.callee = none)
    (hs : r.input.returnSlots = some xs) (E : Source.Env) (L : List (String × STy)) :
    Slots.read T R r E L = (xs.mapM fun x => L.lookup x).map (⟨·, true⟩) := by
  simp [Slots.read, hc, hs]

/-- A callee's return slots are its declaration's, whatever slots the input names. -/
theorem slots_callee {r : Request} {c : CalleeRequest} (hc : r.callee = some c)
    (E : Source.Env) (L : List (String × STy)) :
    Slots.read T R r E L = ((calleeDecl T R r.contract c).bind (·.frame? E)).map fun f =>
      ⟨f.rs, f.msgValue⟩ := by
  simp only [Slots.read, hc]

theorem decode_checked {r : Request} {s : SourceProgram} (h : decode T R r = some s) :
    checkedScope r = true := by
  unfold decode at h
  split at h
  · assumption
  · cases h

/-- **Obstruction**: the three constness spellings of a root are distinct
Source declarations with one view (name, type, transient flag), which is all a
request retains of a root. -/
theorem constness_unrecorded (t : Syn .typeName) (tr : Bool) (x : Name) (init : Syn (.opt .expr)) :
    (∀ c, TransientDecode.stateView (.stateVar t none c none tr x init) = some (x, t, tr)) ∧
    ∀ c c', Syn.stateVar t none c none tr x init = .stateVar t none c' none tr x init → c = c' :=
  ⟨fun _ => rfl, fun _ _ h => by injection h⟩

/-! ## The frozen decoder is recovered -/

private theorem appendParts_nil : ∀ xs : Syn (.list (.part false)), Callee.appendParts xs .nil = xs
  | .nil => by rw [Callee.appendParts]
  | .cons x xs => by rw [Callee.appendParts, appendParts_nil xs]

private theorem state_frozen {C : Contract} (hw : C.widths = []) (ht : C.transientRoots = [])
    (sp : RawExpr → Option (Syn .expr)) : ∀ vars parts, stateVars vars = some parts →
      ReferenceStateDecode.partsOf (ReferenceStatePlacement.rootTyOf C)
        (ReferenceStatePlacement.trOf C) sp vars [] = .ok parts
  | [], _, h => by cases h; rfl
  | (x, .ref _) :: _, _, h => by simp [stateVars, stateTy] at h
  | (x, .prim p) :: vars, parts, h => by
      simp only [stateVars, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨t, ht', rest, hr, rfl⟩ := h
      have hel : ReferenceStatePlacement.rootTyOf C x (.prim p) = .ok t := by
        cases p <;> cases ht' <;>
          simp [ReferenceStateDecode.rootType, TransientDecode.elemOf, TransientDecode.unreadMarker,
            elemB, elemA, isAddress, primElem, stateBits, hw, lookupBy, uintElem, intElem]
      simp [ReferenceStateDecode.partsOf, hel, ht, Constructor.takeInit,
        ReferenceStateDecode.initOf, state_frozen hw ht sp vars rest hr]
      rfl

/-- Where the frozen unit exists the contract has no function entry and the
metadata unit is the frozen one. -/
theorem unit_frozen {C : Contract} {u : Syn .unit} (h : Decode.unit C = some u) :
    C.funs = [] ∧ unit T R C = .ok u := by
  unfold Decode.unit at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨⟨⟨⟨ht, hf⟩, _⟩, hct⟩, hw⟩, hi⟩ := hc
    obtain ⟨parts, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    have hs : ReferenceStateDecode.state T (registry T R C) C = .ok parts := by
      rw [ReferenceStateDecode.state, hi]
      exact state_frozen hw ht _ _ _ hp
    refine ⟨hf, ?_⟩
    simp [unit, assemble, ReferenceStatePlacement.prefixParts, hs, hct, hf, Callee.withFunctions,
      Callee.functionParts, appendParts_nil]
  · cases h

/-- **Conservativity.** Every request the landed `Decode.decode` decodes is
decoded to the same program, at the landed tables with no registered spelling. -/
theorem decode_frozen {r : Request} {s : SourceProgram} (h : Decode.decode r = some s) :
    decode tables1 [] r = some s := by
  have hp : plain r = true := by
    unfold Decode.decode at h
    split at h
    · assumption
    · cases h
  rw [Decode.decode, if_pos hp] at h
  simp only [plain, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Option.isNone_iff_eq_none] at hp
  obtain ⟨⟨⟨hc, hr⟩, hu⟩, ho⟩ := hp
  cases hU : Decode.unit r.contract with
  | none => simp [context, hU] at h
  | some u =>
      obtain ⟨hf, hu'⟩ := unit_frozen tables1 [] hU
      have same : spell tables1 [] r.contract = tables1.expr := by
        funext e
        rw [spell, show registry tables1 [] r.contract = [] by simp [registry, hf]]
        refine Option.ext fun t => ?_
        exact (Calls.conformsX e t).trans ((Calls.empty_spelling tables1 e t).trans
          ⟨Spells.ExprT.decode, Spells.expr_spellsT e t⟩)
      rw [decode, if_pos (by simp [checkedScope, hu, ho]), same,
        show Tables.WithExpr.items tables1 tables1.expr .body r.input.raw = items .body r.input.raw
          from items_tables1 _ _]
      simp only [finish, hu', Except.toOption, ctxLocals, hc, Option.map_none, Option.getD_none,
        locals_tables1, slots_plain tables1 [] hc hr]
      simpa [context, hU] using h

theorem decode_eq_frozen {r : Request} (h : (Decode.decode r).isSome = true) :
    decode tables1 [] r = Decode.decode r := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
  rw [hs, decode_frozen hs]

end Solidity.Correctness.Lowering.Total.Decode.Metadata
