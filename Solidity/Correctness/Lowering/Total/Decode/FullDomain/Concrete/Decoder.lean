import Solidity.Correctness.Lowering.Total.Decode.FullDomain

/-! # The fixed concrete full-domain loop decoder (H2010/H3765 increment)

One fixed `Recursive.Contextual.Contexts` value and the decoder over it.
Both readers take the entry of a declaration body from the landed declaration
(`Metadata.unit`), parameter and return-slot (`Callee.signature`, `Frame.mk?`)
decoders and the declaration's own retained header. The entry is `.body`:
`Request.elabScope` enters every callee body with `unchecked := false`, and
`Arms` enters recorded frames the same way; checkedness inside the body is
read by the traversal. No entry mode (constructor, self frame, modifiers,
overflow scope), metadata or input is guarded, filtered or replaced.
Refusals of the landed components (a constructor or unretained header, an
unreadable signature or unit) remain coverage gaps, not admission conditions.
Not claimed: `Request.Succeeds` coverage, the annotated-Source/erasure
association, carrier coherence, recorded-thunk correspondence or Binding. -/
namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.Concrete

open Recursive.Contextual (Entry Contexts)

/-- The fixed registry: the empty one of `Contextual.decode_frozen`; function
calls are spelled as written by the landed `Calls` reader. -/
abbrev R0 : CallSpellExt.Registry := []

/-- Entry of a declaration body: the contract's metadata unit environment, the
declaration's retained visibility and mutability, and its signature frame. -/
def declEntry (C : Contract) (d : FunDecl) : Option Entry := do
  let u ← (Metadata.unit tables1 R0 C).toOption
  let source ← d.sourceDecl
  let vis ← Callee.ordinaryVisibility source.callable
  let (ps, rs) ← Callee.signature d
  let f ← Source.Frame.mk? u.env (some contractName) ps rs .nil
    (Source.readsValue (some vis) (Callee.sourceMutability source.mutability)) false
  pure (f.ctx u.env (some contractName), .body, f.locals)

/-- **The fixed contexts.** An entered callee reads its own declaration; a
recorded frame reads the declaration `Contextual.recorded` selected for it. -/
def contexts : Contexts :=
  ⟨fun r c => declEntry r.contract c.declaration, fun r _ d => declEntry r.contract d⟩

/-- **The fixed concrete decoder.** -/
def decode (r : Request) : Option SourceProgram × List (RecFrame × Option SourceProgram) :=
  Recursive.Contextual.decode tables1 R0 contexts r

/-- The program reading of the request body. -/
def program (r : Request) : Option SourceProgram := (decode r).1

/-! ## Definitional laws -/

/-- Exact frame data: signature names and slots, retained header flags. -/
theorem declEntry_faithful {C : Contract} {d : FunDecl} {e : Entry}
    (h : declEntry C d = some e) :
    ∃ (u : Source.Syn .unit) (source : SourceFunction) (vis : Source.Visibility)
      (ps rs : Source.Syn (.list .param)) (f : Source.Frame), Metadata.unit tables1 R0 C = .ok u ∧
      d.sourceDecl = some source ∧ Callee.ordinaryVisibility source.callable = some vis ∧
      Callee.signature d = some (ps, rs) ∧
      f.names = d.params.map (fun p => some p.1) ∧ f.rnames = d.rets.map (fun p => some p.1) ∧
      Callee.Slots d.widths d.params f.ps ∧ Callee.Slots d.widths d.rets f.rs ∧
      f.msgValue = Source.readsValue (some vis) (Callee.sourceMutability source.mutability) ∧
      f.inModifier = false ∧ e = (f.ctx u.env (some contractName), .body, f.locals) := by
  simp only [declEntry, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨u, hu, source, hs, vis, hv, ⟨ps, rs⟩, hsig, f, hf, rfl⟩ := h
  obtain ⟨g, hg, pn, rn, pts, rts, _, gm, gi⟩ := Callee.signature_frame hsig u.env
    (some contractName) .nil
    (Source.readsValue (some vis) (Callee.sourceMutability source.mutability)) false
  obtain rfl : f = g := Option.some.inj (hf.symm.trans hg)
  refine ⟨u, source, vis, ps, rs, f, ?_, hs, hv, hsig, pn, rn, pts, rts, gm, gi, rfl⟩
  cases hU : Metadata.unit tables1 R0 C <;> simp_all [Except.toOption]

/-- Every entry is the checked body context. -/
theorem declEntry_body {C : Contract} {d : FunDecl} {Γ : Source.Ctx} {k : Source.SCtx}
    {L : List (String × Source.STy)} (h : declEntry C d = some (Γ, k, L)) : k = .body := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he⟩ := declEntry_faithful h
  cases he; rfl

/-- **Caller branch.** -/
theorem program_caller {r : Request} (h : r.callee = none) :
    program r = Recursive.caller tables1 (Calls.expr tables1 R0) r := by
  simp only [program, decode, Recursive.Contextual.decode, h]

/-- **Entered branch**: the actual body at the read entry, with no mode guard. -/
theorem program_entered {r : Request} {c : CalleeRequest} (h : r.callee = some c) :
    program r = (declEntry r.contract c.declaration).bind
      (fun e => Recursive.Contextual.body tables1 R0 e r.input.raw) := by
  simp only [program, decode, Recursive.Contextual.decode, h]; rfl

/-- Nested loop bodies and `unchecked` items reach `Source` unchanged by the
lexical pass: inserting it changes neither successes nor refusals. -/
theorem program_entered_lexical {r : Request} {c : CalleeRequest} (h : r.callee = some c) :
    program r = Recursive.Contextual.enteredWithLexicalScopes tables1 R0 contexts r c := by
  rw [Recursive.Contextual.enteredWithLexicalScopes_eq, program_entered h]; rfl

/-- An entered success is typed at the checked body context of its declaration. -/
theorem program_entered_control {r : Request} {c : CalleeRequest} {p : SourceProgram}
    (h : r.callee = some c) (hp : program r = some p) : p.control = .body := by
  rw [program_entered h] at hp
  obtain ⟨⟨Γ, k, L⟩, he, hb⟩ := Option.bind_eq_some_iff.mp hp
  rw [declEntry_body he] at hb
  simp only [Recursive.Contextual.body, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at hb
  obtain ⟨_, _, _, _, rfl⟩ := hb
  rfl

/-- **Recorded frames**: each original frame, in order, with its reading. -/
theorem frames_eq (r : Request) : (decode r).2 =
    Recursive.Contextual.frames tables1 R0 contexts r r.input.scope.recs := rfl

theorem frames_original (r : Request) : (decode r).2.map Prod.fst = r.input.scope.recs :=
  Recursive.Contextual.frames_original _ _ _ _ _

/-- A recorded frame reads the selected declaration's body at its own entry. -/
theorem recorded_eq (r : Request) (rf : RecFrame) :
    Recursive.Contextual.recorded tables1 R0 contexts r rf =
      (Semantics.lookupBy rf.name (r.callee.map (·.scope) |>.getD r.input.scope.funs)).bind
        (fun d => (declEntry r.contract d).bind
          (fun e => Recursive.Contextual.body tables1 R0 e d.body)) := rfl

/-- **Frozen successes** are preserved exactly. -/
theorem program_frozen {r : Request} {s : SourceProgram} (h : Decode.decode r = some s) :
    program r = some s := Recursive.Contextual.decode_frozen contexts h

/-- **Agreement with `decodeV2`** on the caller branch. -/
theorem program_decodeV2 {r : Request} (h : r.callee = none) :
    program r = (Recursive.decodeV2 tables1 R0 r).1 := by
  rw [program_caller h, Recursive.decodeV2_program, Recursive.decode_caller h]

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.Concrete
