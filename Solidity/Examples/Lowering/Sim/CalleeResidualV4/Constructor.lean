import Solidity.Correctness.Lowering.Sim.Smoke
import Solidity.Lowering.G19.ReturnTail
import Solidity.Examples.Lowering.Sim.CalleeResidualV4

/-! Exact fixture correspondence and inhabited actual-production controls.
Kernel theorems below do not assume hk for inhabitation; the public conditional
receipts retain hk verbatim. No constructor association is manufactured. -/
namespace Solidity.Examples.Lowering.Sim.CalleeResidualV4.Constructor
open Solidity.Correctness.Lowering.Sim
open Solidity.Goals.Shrink.Lowering
open CoverageV3.Callee

example : metadataFreeConstructorDeclaration =
    { constructorDeclaration with sourceDecl := none } := rfl
example : unusedParameterConstructorDeclaration =
    { constructorDeclaration with params := [("unused", .prim .bool)] } := rfl
example : metadataFreeConstructorBody =
    { constructorBody with
      site := .callee metadataFreeConstructorDeclaration [] true false [] [] 0 } := rfl
example : unusedParameterConstructorBody =
    { constructorBody with
      site := .callee unusedParameterConstructorDeclaration [] true false [] [] 0 } := rfl
example : metadataFreeConstructorBody.input = constructorBody.input := rfl
example : unusedParameterConstructorBody.input = constructorBody.input := rfl
example : constructorEmitted.Γ = [] ∧ constructorEmitted.output.names = [] := ⟨rfl, rfl⟩
example : constructorEmitted.output.program = ⟨[], .nil⟩ := rfl

/-- The published production premise is neither replaced nor strengthened. -/
example (hk : Solidity.Goals.elabKernelTotal) :
    @ProductionV2 productionNames metadataFreeConstructorBody constructorEmitted ∧
    @ProductionV2 productionNames unusedParameterConstructorBody constructorEmitted ∧
    Accepted constructorEmitted :=
  Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.residual_receipts hk

/-- Inhabited actual run of the published metadataFree constructor, without a kernel-totality assumption. -/
theorem metadataFree_run :
    @ProductionV2 productionNames metadataFreeConstructorBody constructorEmitted := by
  letI : FreshNames := productionNames
  have produced := Solidity.Examples.Lowering.Sim.CalleeResidualV4.constructor_receipt.1
  have sameLowering :
      calleeBody constructorEmitted.C metadataFreeConstructorDeclaration [] true false [] =
        calleeBody constructorEmitted.C constructorDeclaration [] true false [] := by
    simp only [calleeBody, metadataFreeConstructorDeclaration, constructorDeclaration,
      List.map_nil, pure_bind, wrapMods_nil]
  refine ⟨⟨rfl, rfl, ?_⟩, produced.2⟩
  change (((calleeBody constructorEmitted.C metadataFreeConstructorDeclaration
    [] true false []).run _).run _).run _ = _
  rw [sameLowering]
  exact produced.1.2.2

/-- Inhabited actual run of the published unusedParameter constructor, without a kernel-totality assumption. -/
theorem unusedParameter_run :
    @ProductionV2 productionNames unusedParameterConstructorBody constructorEmitted := by
  letI : FreshNames := productionNames
  have produced := Solidity.Examples.Lowering.Sim.CalleeResidualV4.constructor_receipt.1
  have sameLowering :
      calleeBody constructorEmitted.C unusedParameterConstructorDeclaration [] true false [] =
        calleeBody constructorEmitted.C constructorDeclaration [] true false [] := by
    simp only [calleeBody, unusedParameterConstructorDeclaration, constructorDeclaration,
      List.map_nil, pure_bind, wrapMods_nil]
  refine ⟨⟨rfl, rfl, ?_⟩, produced.2⟩
  change (((calleeBody constructorEmitted.C unusedParameterConstructorDeclaration
    [] true false []).run _).run _).run _ = _
  rw [sameLowering]
  exact produced.1.2.2

/-- Both obstruction inputs inhabit production and the unchanged accepted fragment. -/
theorem inhabited_controls :
    (@ProductionV2 productionNames metadataFreeConstructorBody constructorEmitted ∧
      Accepted constructorEmitted) ∧
    (@ProductionV2 productionNames unusedParameterConstructorBody constructorEmitted ∧
      Accepted constructorEmitted) :=
  ⟨⟨metadataFree_run, constructor_accepted⟩, ⟨unusedParameter_run, constructor_accepted⟩⟩

-- Executable reconstruction controls are separate from the kernel production proofs.
#guard !(Solidity.Correctness.Lowering.Sim.ConstructorV4.produce
  Solidity.Examples.Lowering.Sim.ConstructorV4.bindingSite constructorEmitted.C
  metadataFreeConstructorDeclaration).isSome
#guard (Solidity.Correctness.Lowering.Sim.ConstructorV4.produce
  Solidity.Examples.Lowering.Sim.ConstructorV4.bindingSite constructorEmitted.C
  unusedParameterConstructorDeclaration).isSome

#print axioms metadataFree_run
#print axioms unusedParameter_run
#print axioms inhabited_controls
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.residual_receipts
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.metadataFree_refused
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.unusedParameter_nonempty
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.unusedParameter_no_binding_map
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.metadataFree_no_witness
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.unusedParameter_no_witness
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.constructor_no_association
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.metadataFree_no_association
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.unusedParameter_no_association
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.metadataFree_not_totalV2
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.unusedParameter_not_totalV2

/-- Empty bodies without returns, modifiers or initializers lower identically
for ordinary and constructor calls, at every caller-local context. -/
private theorem empty_callee_body [FreshNames] (C : Contract) (d : FunDecl)
    (Γf : ECtx) (ctor : Bool) (body : d.body = []) (rets : d.rets = [])
    (mods : d.mods = []) (inits : C.inits = []) :
    calleeBody C d [] ctor false Γf = pure [] := by
  have loops : lowerLoops (some []) [] = pure [] := by
    unfold lowerLoops
    rw [lowerList]
    rfl
  have liftNil : ElabM.lift (pure ([] : List RawStmt)) = pure [] := rfl
  have fresh (avoid live : List String) :
      ElabM.lift (freshenBlocks avoid live []) = pure [] := by
    rw [freshenBlocks_nil]
    rfl
  cases ctor <;>
    simp only [calleeBody, body, rets, mods, inits, renameStmts_nil,
      List.map_nil, pure_bind, loops, lowerReturns_nil, liftNil, wrapMods_nil,
      Bool.false_eq_true, ↓reduceIte, List.nil_append, fresh] <;> rfl

namespace Diagnostics
/-! Caller-slot diagnostics vary the actual caller context, preserving the published genuine
constructor declaration. These are new production inputs, not SameInput
rebindings of the original empty-caller fixture. No source reconstruction or
semantic interface is adopted. -/
def callerBody (Γf : ECtx) : Body :=
  { constructorBody with site := .callee constructorDeclaration [] true false Γf [] 0 }

def callerEmitted (Γf : ECtx) : Emitted where
  C := { vars := [] }
  Γ := (@ECtx.toNCtx productionNames Γf).ctx
  output :=
    { raw := [], afterLower := ⟨([], 0), {}⟩,
      elabScope := calleeScope { funs := [] } [] false 0 0,
      beforeElab := ⟨(Γf, 0), {}⟩, afterElab := ⟨(Γf, 0), {}⟩,
      elaborated := [], names := (@ECtx.toNCtx productionNames Γf).names,
      program := ⟨(@ECtx.toNCtx productionNames Γf).ctx, .nil⟩ }

theorem caller_production (Γf : ECtx) :
    @ProductionV2 productionNames (callerBody Γf) (callerEmitted Γf) := by
  letI : FreshNames := productionNames
  have lowered := empty_callee_body (callerEmitted Γf).C constructorDeclaration
    Γf true rfl rfl rfl rfl
  refine ⟨⟨rfl, rfl, ?_⟩, ⟨?_, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · change (((calleeBody (callerEmitted Γf).C constructorDeclaration
      [] true false Γf).run _).run _).run _ = _
    rw [lowered]; rfl
  · change (((elabStmtsP (callerEmitted Γf).C []).run _).run _).run _ = _
    rw [elabStmtsP_nil]; rfl

theorem caller_accepted (Γf : ECtx) : Accepted (callerEmitted Γf) := .nil

/-- Separate inhabited controls for all four unsupported slot families. -/
theorem unsupported_controls (R : RefTy) (shape : List (String × Nat)) :
    (@ProductionV2 productionNames (callerBody [("ghost", .store)])
      (callerEmitted [("ghost", .store)]) ∧ Accepted (callerEmitted [("ghost", .store)])) ∧
    (@ProductionV2 productionNames (callerBody [("ghost", .kint)])
      (callerEmitted [("ghost", .kint)]) ∧ Accepted (callerEmitted [("ghost", .kint)])) ∧
    (@ProductionV2 productionNames (callerBody [("ghost", .alias R shape)])
      (callerEmitted [("ghost", .alias R shape)]) ∧
      Accepted (callerEmitted [("ghost", .alias R shape)])) ∧
    (@ProductionV2 productionNames (callerBody [("ghost", .mem R shape)])
      (callerEmitted [("ghost", .mem R shape)]) ∧
      Accepted (callerEmitted [("ghost", .mem R shape)])) :=
  ⟨⟨caller_production _, caller_accepted _⟩,
   ⟨caller_production _, caller_accepted _⟩,
   ⟨caller_production _, caller_accepted _⟩,
   ⟨caller_production _, caller_accepted _⟩⟩

/-- The actual singleton caller outputs preserve these four target types. -/
theorem unsupported_contexts (R : RefTy) (shape : List (String × Nat)) :
    (callerEmitted [("ghost", .store)]).Γ = [.old] ∧
    (callerEmitted [("ghost", .kint)]).Γ = [.kint] ∧
    (callerEmitted [("ghost", .alias R shape)]).Γ = [.alias R] ∧
    (callerEmitted [("ghost", .mem R shape)]).Γ = [.mem R] := ⟨rfl, rfl, rfl, rfl⟩

/-- Refusal at the actual emitted context, with complete runtime states supplied.
The diagnostic type condition is not an exclusion from accepted production.
Empty Source contexts remain outside this nonempty-domain obstruction. -/
theorem caller_no_related (t : LocalTy)
    (unsupported : t.toLTy = .old ∨ t.toLTy = .kint ∨
      (∃ R, t.toLTy = .alias R) ∨ (∃ R, t.toLTy = .mem R))
    {E : Source.Env} {srcΓ : Source.RCtx} {τ : Source.STy}
    (m : Solidity.Lowering.V07.ContextMap (τ :: srcΓ) (callerEmitted [("ghost", t)]).Γ)
    (source : Source.EMState E (τ :: srcΓ))
    (target : State (callerEmitted [("ghost", t)]).C (callerEmitted [("ghost", t)]).Γ) :
    ¬ m.Related valRel source.1 target.env :=
  Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.unsupported_no_related
    t.toLTy unsupported m source.1 target.env

theorem store_no_related
    {E : Source.Env} {srcΓ : Source.RCtx} {τ : Source.STy}
    (m : Solidity.Lowering.V07.ContextMap (τ :: srcΓ) (callerEmitted [("ghost", .store)]).Γ)
    (source : Source.EMState E (τ :: srcΓ))
    (target : State (callerEmitted [("ghost", .store)]).C (callerEmitted [("ghost", .store)]).Γ) :
    ¬ m.Related valRel source.1 target.env :=
  caller_no_related (.store) (Or.inl rfl) m source target

theorem kint_no_related
    {E : Source.Env} {srcΓ : Source.RCtx} {τ : Source.STy}
    (m : Solidity.Lowering.V07.ContextMap (τ :: srcΓ) (callerEmitted [("ghost", .kint)]).Γ)
    (source : Source.EMState E (τ :: srcΓ))
    (target : State (callerEmitted [("ghost", .kint)]).C (callerEmitted [("ghost", .kint)]).Γ) :
    ¬ m.Related valRel source.1 target.env :=
  caller_no_related (.kint) (Or.inr (Or.inl rfl)) m source target

theorem alias_no_related (R : RefTy) (shape : List (String × Nat))
    {E : Source.Env} {srcΓ : Source.RCtx} {τ : Source.STy}
    (m : Solidity.Lowering.V07.ContextMap (τ :: srcΓ) (callerEmitted [("ghost", .alias R shape)]).Γ)
    (source : Source.EMState E (τ :: srcΓ))
    (target : State (callerEmitted [("ghost", .alias R shape)]).C (callerEmitted [("ghost", .alias R shape)]).Γ) :
    ¬ m.Related valRel source.1 target.env :=
  caller_no_related (.alias R shape) (Or.inr (Or.inr (Or.inl ⟨R, rfl⟩))) m source target

theorem mem_no_related (R : RefTy) (shape : List (String × Nat))
    {E : Source.Env} {srcΓ : Source.RCtx} {τ : Source.STy}
    (m : Solidity.Lowering.V07.ContextMap (τ :: srcΓ) (callerEmitted [("ghost", .mem R shape)]).Γ)
    (source : Source.EMState E (τ :: srcΓ))
    (target : State (callerEmitted [("ghost", .mem R shape)]).C (callerEmitted [("ghost", .mem R shape)]).Γ) :
    ¬ m.Related valRel source.1 target.env :=
  caller_no_related (.mem R shape) (Or.inr (Or.inr (Or.inr ⟨R, rfl⟩))) m source target

#print axioms store_no_related
#print axioms kint_no_related
#print axioms alias_no_related
#print axioms mem_no_related

#print axioms caller_production
#print axioms caller_accepted
#print axioms unsupported_controls
#print axioms unsupported_contexts
#print axioms caller_no_related
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.unsupported_no_related
namespace ParsedNames
local instance : FreshNames := productionNames

/-- The parsed-name diagnostic’s actual caller context retains both raw spellings and their types. -/
def locals : ECtx := [("se01", .val .uint 256 []), ("se1", .val .bool 256 [])]

/-- The genuine empty constructor remains produced and accepted at this placement.
No alias-free or source-inference premise is added to production. -/
theorem receipt :
    ProductionV2 (callerBody locals) (callerEmitted locals) ∧ Accepted (callerEmitted locals) :=
  ⟨caller_production locals, caller_accepted locals⟩

/-- Both actual target slots remain present despite their parsed-name collision. -/
theorem placement :
    (callerEmitted locals).Γ = [.val .uint, .val .bool] ∧
    (callerEmitted locals).output.names = [.fresh "se" 1, .fresh "se" 1] := ⟨rfl, rfl⟩

/-- Intrinsic lookup selects the first parsed name; raw metadata lookup differs. -/
theorem first_match :
    Var.ofName "se01" = Var.ofName "se1" ∧
    NCtx.lookupTy (Var.ofName "se1") locals.toNCtx = some (.val .uint) ∧
    (NCtx.idx locals.toNCtx (Var.ofName "se1") (.val .uint)).map Idx.toNat = .ok 0 ∧
    Semantics.lookupBy "se1" locals = some (.val .bool 256 []) := ⟨rfl, rfl, rfl, rfl⟩

/-- Synthesis succeeds as uint at the first slot; it does not skip to bool. -/
theorem synthesized :
    synth (callerEmitted locals).C locals.toNCtx (.name "se1") =
      .ok (.val .uint (.simple (.local .here))) := by
  rw [synth]
  rfl

/-- Requesting a Boolean index fails at that first match, with the actual error.
This lookup refusal is not a full elaboration refusal or a coverage theorem. -/
theorem bool_index_refused :
    NCtx.idx locals.toNCtx (Var.ofName "se1") (.val .bool) =
      .error "se1 is declared as uint, used as bool" := rfl

#print axioms receipt
#print axioms placement
#print axioms first_match
#print axioms synthesized
#print axioms bool_index_refused
end ParsedNames

namespace Suppressed
/-! Suppressed-body controls are raw-model diagnostics. The empty no-placeholder modifier is
admitted by the raw model but rejected by the frontend placeholder check
(`Syntax/Contract.lean`, `expandModifier`); no frontend provenance is claimed.
The original production Body retains the existing fixture's empty Source
fields and resolved nil block. This does not claim that its changed raw
assignment resolves to nil. Source inference below is a separate computation.
No semantic reconstruction interface or constructive association is adopted. -/
local instance : FreshNames := productionNames

def raw : List RawStmt := [.assign (.name "x") (.bool true)]
def stop : ModApp := { name := "stop", params := [], args := [], body := [] }
def declaration : FunDecl := { constructorDeclaration with body := raw, mods := [stop] }
def body (Γf : ECtx) : Body :=
  { callerBody Γf with
    input := { (callerBody Γf).input with raw := raw }
    site := .callee declaration [] true false Γf [] 0 }

/-- Actual declaration metadata and original raw body are preserved. -/
theorem original_fields (Γf : ECtx) :
    declaration.sourceDecl = constructorDeclaration.sourceDecl ∧
    (body Γf).input.raw = raw ∧ (body Γf).input.resolved = .block .nil ∧
    stop.body = [] := ⟨rfl, rfl, rfl, rfl⟩

theorem renamed : renameStmts [] raw = pure raw := by
  rw [raw, renameStmts_leaf [] [] (.assign (.name "x") (.bool true)) (by rfl), renameStmts_nil]
  rfl

theorem loops : lowerLoops (some []) raw = pure raw := by
  unfold lowerLoops raw
  rw [lowerList, lowerStmt.eq_def]
  rw [show lowerList (some []) [] = pure ([], []) from by rw [lowerList]]
  rfl

theorem returns : lowerReturns [] raw = .ok raw := by
  rw [raw, lowerReturns_leaf _ _ _ (by rfl), lowerReturns_nil]
  rfl

theorem wrapped (C : Contract) (inner : List RawStmt) :
    wrapMod C none stop inner = pure [] := by
  unfold wrapMod stop
  simp only [renameStmts_nil, pure_bind]
  rfl

theorem lowered (Γf : ECtx) :
    calleeBody (callerEmitted Γf).C declaration [] true false Γf = pure [] := by
  have liftRaw : ElabM.lift (Except.ok raw) = pure raw := rfl
  have fresh (avoid live : List String) :
      ElabM.lift (freshenBlocks avoid live []) = pure [] := by
    rw [freshenBlocks_nil]
    rfl
  simp only [calleeBody, declaration, constructorDeclaration, renamed, pure_bind,
    List.map_nil, List.map_cons, loops, returns, liftRaw, callerEmitted,
    Bool.false_eq_true, ↓reduceIte, wrapMods_cons, wrapMods_nil]
  rw [show wrapMod ({vars := []} : Contract) none
    { stop with args := stop.args.map (RawExpr.rename []) } raw = pure [] from wrapped _ raw]
  simp only [pure_bind, List.nil_append, fresh]
  rfl

theorem production (Γf : ECtx) : ProductionV2 (body Γf) (callerEmitted Γf) := by
  refine ⟨⟨rfl, rfl, ?_⟩, ⟨?_, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · change (((calleeBody (callerEmitted Γf).C declaration
      [] true false Γf).run _).run _).run _ = _
    rw [lowered]; rfl
  · change (((elabStmtsP (callerEmitted Γf).C []).run _).run _).run _ = _
    rw [elabStmtsP_nil]; rfl

/-- Both empty and Boolean caller contexts inhabit exact accepted production. -/
theorem receipt (Γf : ECtx) :
    ProductionV2 (body Γf) (callerEmitted Γf) ∧ Accepted (callerEmitted Γf) :=
  ⟨production Γf, caller_accepted Γf⟩

open Solidity.Correctness.Lowering.Total.Decode

def spelled : Source.Syn (.list (.item Source.SCtx.body)) :=
  .cons (.stmtItem (.simpleStmt (.exprStmt
    (.assign .assign (.ident "x") (.lit (.bool true)))))) .nil

theorem spelling : tablesS.items .body raw = some spelled := rfl

/-- The actual existing decoder context, not a fabricated empty environment. -/
def context : Source.Ctx :=
  (tablesS.context (request (body []) (callerEmitted []))).get (by rfl)

theorem context_present :
    tablesS.context (request (body []) (callerEmitted [])) = some context := rfl

theorem inference_refused : Source.ItemsD.infer context [] spelled = none := rfl

/-- With empty caller locals, production and spelling succeed, but inference of the unchanged raw
assignment fails in the actual existing decoder context. This is not a
refusal theorem for every future faithful reconstruction. -/
theorem inference_boundary :
    ProductionV2 (body []) (callerEmitted []) ∧ Accepted (callerEmitted []) ∧
    tablesS.items .body (body []).input.raw = some spelled ∧
    tablesS.context (request (body []) (callerEmitted [])) = some context ∧
    Source.ItemsD.infer context [] spelled = none :=
  ⟨production [], caller_accepted [], spelling, context_present, inference_refused⟩

def caller : ECtx := [("x", .val .bool)]
def names : List (String × Source.STy) := (tablesS.locals caller).get (by rfl)
theorem locals_decoded : tablesS.locals caller = some names := rfl

theorem caller_context :
    tablesS.context (request (body caller) (callerEmitted caller)) = some context := rfl

def inferred := (Source.ItemsD.infer context names spelled).get (by rfl)
theorem inference_present : Source.ItemsD.infer context names spelled = some inferred := rfl

def resolved : Source.RStmt context.env [] false .body [.bool] [.bool] :=
  .block inferred.2.toR

/-- The Boolean-caller fixture-only candidate uses the actual inference result (including
its conversions), decoded caller locals and decoder environment. The execution
laws below diagnose its inadequacy; it is not an approved reconstruction. -/
def candidate : Body where
  E := context.env
  returns := context.rets
  modifier := context.inModifier
  control := .body
  ctx := Source.tysOf names
  input :=
    { raw := (body caller).input.raw, resolved := resolved,
      returnSlots := (body caller).input.returnSlots,
      scope := (body caller).input.scope, before := (body caller).input.before }
  site := (body caller).site

theorem candidate_sameInput : candidate.SameInput (body caller) := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem candidate_production : ProductionV2 candidate (callerEmitted caller) := by
  change ProductionV2 (body caller) (callerEmitted caller)
  exact production caller

theorem candidate_accepted : Accepted (callerEmitted caller) := caller_accepted caller

/-- The complete Source outcome, retaining all global state and frame inputs. -/
theorem source_assignment (G : Source.Glob context.env) (F : Source.Fr)
    (nps : Nat) (ph : Option (Source.Ph context.env)) (s : Source.St context.env) :
    sourceRun candidate G F 8 nps ph (⟨.cons (.bool false) .nil, s⟩) =
      (.ok (.normal (.cons (.bool true) .nil)), (.nil, s)) := by
  rfl

/-- The exact emitted program preserves the entire target state at every fuel. -/
theorem target_nil (n : Nat)
    (t : State (callerEmitted caller).C (callerEmitted caller).Γ) :
    (callerEmitted caller).output.program.2.runF n t = .ok ⟨t, List.prefix_refl _⟩ := by
  rfl

/-- Given a map and an initially false target local, initial locals relate but
the computed final locals do not. No map, global/frame matching witness,
unconditional simulation failure or parent counterexample is constructed. -/
theorem local_mismatch
    (m : Solidity.Lowering.V07.ContextMap [.bool] (callerEmitted caller).Γ)
    (t : State (callerEmitted caller).C (callerEmitted caller).Γ)
    (initialFalse : TEnv.get (.here : Idx (callerEmitted caller).Γ (.val .bool)) t.env = false) :
    m.Related valRel (show Source.Locals context.env.layout [.bool] from .cons (.bool false) .nil) t.env ∧
    ¬ m.Related valRel (show Source.Locals context.env.layout [.bool] from .cons (.bool true) .nil) t.env := by
  have selected : m.slot (Source.Idx.here : Source.Idx [.bool] .bool) =
      ⟨.val .bool, .here⟩ := by
    rcases h : m.slot (Source.Idx.here : Source.Idx [.bool] .bool) with ⟨u, i⟩
    cases i with
    | here => rfl
    | there i => cases i
  constructor
  · intro τ i
    cases i with
    | here =>
      rw [selected]
      change Source.Val.bool false = Source.Val.bool (TEnv.get .here t.env)
      rw [initialFalse]
    | there i => cases i
  · intro related
    have h := related (Source.Idx.here : Source.Idx [.bool] .bool)
    rw [selected] at h
    change Source.Val.bool true = Source.Val.bool (TEnv.get .here t.env) at h
    rw [initialFalse] at h
    cases h

#print axioms original_fields
#print axioms receipt
#print axioms inference_boundary
#print axioms candidate_accepted
#print axioms lowered
#print axioms candidate_sameInput
#print axioms candidate_production
#print axioms local_mismatch
#print axioms locals_decoded
#print axioms caller_context
#print axioms inference_present
#print axioms source_assignment
#print axioms target_nil
#print axioms spelling
#print axioms context_present
#print axioms inference_refused
#print axioms production
end Suppressed

/-! Recursive endpoint control for the existing Site.recursive domain. Supplied outer
scope/frame are retained exactly; this proves no dispatch reachability, recursive
unrolling, Source reconstruction, SessionLift or unsafe-cache refinement. -/
namespace RecursiveEndpoint
open Solidity.Correctness.Lowering.Checker (Snapshot)
local instance : FreshNames := productionNames

/-- Existing Source fixture fields are retained, not newly reconstructed. -/
def body (Γf : ECtx) (sc outer : ElabScope) (rf : RecFrame) (before : Snapshot) (k₀ : Nat) : Body :=
  { constructorBody with
    input := { constructorBody.input with scope := sc, before := before }
    site := .recursive AssociationV2.emptyDeclaration [] false false Γf [] k₀ outer rf }

def emitted (Γf : ECtx) (outer : ElabScope) (rf : RecFrame) (before : Snapshot) (k₀ : Nat) : Emitted where
  C := { vars := [] }
  Γ := (ECtx.toNCtx Γf).ctx
  output :=
    { raw := [], afterLower := before,
      elabScope := { calleeScope outer [] false k₀ before.locals.2 with recs := rf :: outer.recs },
      beforeElab := ⟨(Γf, before.locals.2), {}⟩, afterElab := ⟨(Γf, before.locals.2), {}⟩,
      elaborated := [], names := (ECtx.toNCtx Γf).names,
      program := ⟨(ECtx.toNCtx Γf).ctx, .nil⟩ }

theorem receipt (Γf : ECtx) (sc outer : ElabScope) (rf : RecFrame) (before : Snapshot) (k₀ : Nat) :
    ProductionV2 (body Γf sc outer rf before k₀) (emitted Γf outer rf before k₀) ∧
      Accepted (emitted Γf outer rf before k₀) := by
  have lowered := empty_callee_body (emitted Γf outer rf before k₀).C
    AssociationV2.emptyDeclaration Γf false rfl rfl rfl rfl
  refine ⟨⟨⟨rfl, rfl, ?_⟩, ⟨?_, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, .nil⟩
  · change (((calleeBody (emitted Γf outer rf before k₀).C AssociationV2.emptyDeclaration
      [] false false Γf).run _).run _).run _ = _
    rw [lowered]; rfl
  · change (((elabStmtsP (emitted Γf outer rf before k₀).C []).run _).run _).run _ = _
    rw [elabStmtsP_nil]; rfl

theorem memo_boundary (Γf : ECtx) (outer : ElabScope) (rf : RecFrame) (before : Snapshot) (k₀ : Nat) :
    (emitted Γf outer rf before k₀).output.afterLower.memo = before.memo ∧
    (emitted Γf outer rf before k₀).output.beforeElab.memo = {} ∧
    (emitted Γf outer rf before k₀).output.afterElab.memo = {} := ⟨rfl, rfl, rfl⟩

/-- Kernel semantics only: implemented_by cache behavior is a separate obligation. -/
theorem logical_cache (C : Contract) (key : String) (k₀ kEnd : Nat) (P : SProg C)
    (sc : ElabScope) (before : Snapshot) :
    (((CallMemo.body? C key k₀).run sc).run before.locals).run before.memo =
      .ok ((none, before.locals), before.memo) ∧
    (((CallMemo.setBody C key k₀ P kEnd).run sc).run before.locals).run before.memo =
      .ok (((), before.locals), before.memo) := ⟨rfl, rfl⟩
#print axioms receipt
#print axioms memo_boundary
#print axioms logical_cache
end RecursiveEndpoint

end Diagnostics

/-- Reuse both published receipts with their exact hk, retaining the same output. -/
example (hk : Solidity.Goals.elabKernelTotal) :
    constructorEmitted.output.program = ⟨constructorEmitted.Γ, .nil⟩ ∧
    constructorEmitted.output.program = ⟨constructorEmitted.Γ, .nil⟩ := by
  letI : FreshNames := productionNames
  obtain ⟨metadataFree, unused, _⟩ := CalleeResidualV4.Constructor.residual_receipts hk
  exact ⟨CalleeResidualV4.Constructor.nil_program_of_productionV2 metadataFree rfl,
    CalleeResidualV4.Constructor.nil_program_of_productionV2 unused rfl⟩

#print axioms CalleeResidualV4.Constructor.nil_program_of_production
#print axioms CalleeResidualV4.Constructor.nil_program_of_productionV2

#print axioms CalleeResidualV4.Constructor.production_iff
#print axioms CalleeResidualV4.Constructor.productionV2_iff

end Solidity.Examples.Lowering.Sim.CalleeResidualV4.Constructor

#print axioms Solidity.Correctness.Lowering.Sim.ConstructorModifierCounter.rename_preserves
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorModifierCounter.callee_preserves
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorModifierCounter.lower_fresh
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorStorageAssembly.unitOf_storageTyped
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorContextProvenance.unitOf_scope
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorContextProvenance.context_fields
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorContextProvenance.infer_nil
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorContextProvenance.primitive_canonical
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorContextProvenance.primitive_unit_storageTyped
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorEmptyPlacement.callee_placement
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorEmptyPlacement.recursive_placement
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorEmptyPlacement.decoded_locals
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorEmptyPlacement.aligned_empty
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorEmptyPlacement.inferred_nil_block
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorEmptySpelling.spelled_nil
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorEmptySpelling.infer_spelled_nil
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorEmptySpelling.inferred_spelled_nil

#print axioms Solidity.Correctness.Lowering.Sim.ConstructorNilRuntime.source_run_cases
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorNilRuntime.source_stable
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorNilRuntime.target_nil
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorNilRuntime.final_at
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorNilRuntime.runtime
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorPrototype.attempt
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorPrototype.Data.same_input
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorPrototype.Attached.receipt
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorPrototype.Data.settings
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorPrototype.Data.scope_exists
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorPrototype.Data.storage_typed
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorPrototype.Data.resolved_nil
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorPrototype.Attached.placement
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorPrototype.Attached.map_eq
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorPrototype.Attached.aligned
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorPrototype.Attached.program_nil
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorPrototype.Attached.lower_fresh
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorPrototype.Attached.initial_matching
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorPrototype.Attached.frame_matching
#print axioms Solidity.Correctness.Lowering.Sim.ConstructorPrototype.Attached.runtime
