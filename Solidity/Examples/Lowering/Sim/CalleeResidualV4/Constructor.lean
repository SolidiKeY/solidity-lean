import Solidity.Correctness.Lowering.Sim.Match.CalleeResidualV4.Constructor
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

namespace Diagnostics
/-! F1/F2 vary the actual caller context, preserving the published genuine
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
  have lowered : calleeBody (callerEmitted Γf).C constructorDeclaration
      [] true false Γf = pure [] := by
    have loops : lowerLoops (some []) [] = pure [] := by
      unfold lowerLoops
      rw [lowerList]
      rfl
    have liftNil : ElabM.lift (pure ([] : List RawStmt)) = pure [] := rfl
    have fresh (avoid live : List String) :
        ElabM.lift (freshenBlocks avoid live []) = pure [] := by
      rw [freshenBlocks_nil]
      rfl
    simp only [calleeBody, constructorDeclaration, renameStmts_nil,
      List.map_nil, pure_bind, loops, lowerReturns_nil, liftNil, wrapMods_nil,
      Bool.false_eq_true, ↓reduceIte, callerEmitted, List.nil_append, fresh]
    rfl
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

/-- F4's actual caller context retains both raw spellings and their types. -/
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

end Diagnostics

end Solidity.Examples.Lowering.Sim.CalleeResidualV4.Constructor
