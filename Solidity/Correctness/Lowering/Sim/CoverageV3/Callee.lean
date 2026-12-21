import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Goals.LoweringDiagramV3

/-!
# Constructor obstruction to V3 callee coverage

The universal callee case of `Solidity.Goals.loweringBySimulationV3` cannot
hold for the specified `diagramV3`: its callee-binding branch requires an
ordinary entry, whereas production includes constructors. No input is excluded
and no association or producer equation is assumed by the counterexample.
-/
namespace Solidity.Correctness.Lowering.Sim.CoverageV3.Callee

open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)

/-- Every branch of the specified diagram rejects constructor sites. -/
theorem constructor_unassociated (b : Body) (u : Emitted)
    (d : FunDecl) (ρ : List (String × String)) (selfFrame : Bool)
    (Γf : ECtx) (funs : List (Name × FunDecl)) (k₀ : Nat)
    (site : b.site = .callee d ρ true selfFrame Γf funs k₀)
    (m : ContextMap b.ctx u.Γ) : ¬ diagramV3.Assoc b u m := by
  intro assoc
  rcases assoc with old | unchecked
  · rcases old.2.2.2 with ⟨s, spells, _⟩ | ⟨alias, binding, c, s, _, bound, _⟩
    · have plain := spells.1
      simp only [Total.Decode.plain, request, site, siteCallee,
        Option.isNone, Bool.false_and] at plain
      cases plain
    · have callee := bound.toBound.callee
      simp only [request, site, siteCallee, Option.some.injEq] at callee
      subst c
      cases bound.toBound.ordinaryEntry
  · rcases unchecked.2.2.2.2.2 with ⟨raw, s, _, spells, _⟩ | empty
    · have plain := spells.1
      simp only [Total.Decode.plain, UncheckedV2.wrapped, request, site,
        siteCallee, Option.isNone, Bool.false_and] at plain
      cases plain
    · have callee := empty.1
      simp only [request, site, siteCallee] at callee
      cases callee

/-- A declaration retaining genuine constructor metadata. -/
def constructorDeclaration : FunDecl :=
  { sourceDecl := some { callable := .constructor }, params := [], body := [] }

/-- An empty constructor has the same genuine lowering input as any callee,
including return slots and a complete scope/state snapshot. -/
def constructorBody : Body :=
  { Coverage.body with
    input := { Coverage.body.input with returnSlots := some [] }
    site := .callee constructorDeclaration [] true false [] [] 0 }

/-- The caller-placed empty program after lowering and elaborating the constructor. -/
def constructorEmitted : Emitted where
  C := { vars := [] }
  Γ := []
  output :=
    { raw := [], afterLower := ⟨([], 0), {}⟩,
      elabScope := calleeScope { funs := [] } [] false 0 0,
      beforeElab := ⟨([], 0), {}⟩, afterElab := ⟨([], 0), {}⟩,
      elaborated := [], names := [], program := ⟨[], .nil⟩ }

/-- This constructor executes the actual producer and public elaborator.
The latter equation is derived from the exact existing kernel-totality clauses. -/
theorem constructor_production (hk : Solidity.Goals.elabKernelTotal) :
    @ProductionV2 productionNames constructorBody constructorEmitted := by
  letI : FreshNames := productionNames
  have hn := (hk.1 constructorEmitted.C).2.1
  rcases hn with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn, _⟩
  have he : elabStmtsP constructorEmitted.C [] = pure [] := by
    rw [← hn]
    exact (hk.1 constructorEmitted.C).1.1
  have lowered : calleeBody constructorEmitted.C constructorDeclaration
      [] true false [] = pure [] := by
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
      Bool.false_eq_true, ↓reduceIte,
      constructorEmitted, List.nil_append, fresh]
    rfl
  refine ⟨⟨rfl, rfl, ?_⟩, ⟨?_, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · change (((calleeBody constructorEmitted.C constructorDeclaration
      [] true false []).run _).run _).run _ = _
    rw [lowered]
    rfl
  · change (((elabStmtsP constructorEmitted.C []).run _).run _).run _ = _
    rw [he]
    rfl

/-- Empty constructor production lies in the unchanged accepted fragment. -/
theorem constructor_accepted : Accepted constructorEmitted := .nil

/-- Changing only the resolved source cannot change the constructor flag. -/
theorem constructor_no_sameInput (b' : Body) (same : b'.SameInput constructorBody)
    (m : ContextMap b'.ctx constructorEmitted.Γ) :
    ¬ diagramV3.Assoc b' constructorEmitted m :=
  constructor_unassociated b' constructorEmitted _ _ _ _ _ _ same.1 m

/-- The requested fixed diagram fails goal-side V3 total coverage, even under
kernel totality. This is a counterexample, not a proof of the requested goal. -/
theorem not_totalV2 (hk : Solidity.Goals.elabKernelTotal) :
    ¬ @Diagram.TotalV2 productionNames diagramV3 := by
  intro total
  obtain ⟨b', same, m, assoc⟩ := total constructorBody constructorEmitted
    (constructor_production hk) constructor_accepted
  exact constructor_no_sameInput b' same m assoc

/-- The frozen binding branch additionally requires membership in the emitted
contract's function table, even though production runs the explicit site declaration. -/
theorem empty_functions_unassociated (b : Body) (u : Emitted)
    (d : FunDecl) (ρ : List (String × String)) (ctor selfFrame : Bool)
    (Γf : ECtx) (funs : List (Name × FunDecl)) (k₀ : Nat)
    (site : b.site = .callee d ρ ctor selfFrame Γf funs k₀)
    (empty : u.C.funs = []) (m : ContextMap b.ctx u.Γ) :
    ¬ diagramV3.Assoc b u m := by
  intro assoc
  rcases assoc with old | unchecked
  · rcases old.2.2.2 with ⟨s, spells, _⟩ | ⟨alias, binding, c, s, _, bound, _⟩
    · have plain := spells.1
      simp only [Total.Decode.plain, request, site, siteCallee,
        Option.isNone, Bool.false_and] at plain
      cases plain
    · obtain ⟨name, entry⟩ := bound.toBound.entry
      change u.C.funs[binding.index]? = some (name, c.declaration) at entry
      rw [empty] at entry
      cases binding.index <;> cases entry
  · rcases unchecked.2.2.2.2.2 with ⟨raw, s, _, spells, _⟩ | nil
    · have plain := spells.1
      simp only [Total.Decode.plain, UncheckedV2.wrapped, request, site,
        siteCallee, Option.isNone, Bool.false_and] at plain
      cases plain
    · have callee := nil.1
      simp only [request, site, siteCallee] at callee
      cases callee

/-- An ordinary explicit callee with genuine function metadata. Its declaration
is not in the emitted contract's empty function table. -/
def ordinaryBody : Body :=
  { constructorBody with
    site := .callee AssociationV2.emptyDeclaration [] false false [] [] 0 }

/-- Ordinary callee production does not imply function-table membership.
The constructor checkpoint supplies the already-derived public elaboration receipt;
the actual empty lowering actions agree because there are no initializers or modifiers. -/
theorem ordinary_production (hk : Solidity.Goals.elabKernelTotal) :
    @ProductionV2 productionNames ordinaryBody constructorEmitted := by
  letI : FreshNames := productionNames
  have produced := constructor_production hk
  have sameLowering :
      calleeBody constructorEmitted.C AssociationV2.emptyDeclaration [] false false [] =
        calleeBody constructorEmitted.C constructorDeclaration [] true false [] := by
    simp only [calleeBody, AssociationV2.emptyDeclaration, constructorDeclaration,
      constructorEmitted, List.map_nil, wrapMods_nil, pure_bind,
      Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨rfl, rfl, ?_⟩, produced.2⟩
  change (((calleeBody constructorEmitted.C AssociationV2.emptyDeclaration
    [] false false []).run _).run _).run _ = _
  rw [sameLowering]
  exact produced.1.2.2

/-- SameInput preserves the ordinary site too: the old association cannot
repair the missing table entry by choosing a different resolved source. -/
theorem ordinary_no_sameInput (b' : Body) (same : b'.SameInput ordinaryBody)
    (m : ContextMap b'.ctx constructorEmitted.Γ) :
    ¬ diagramV3.Assoc b' constructorEmitted m :=
  empty_functions_unassociated b' constructorEmitted _ _ _ _ _ _ _ same.1 rfl m

/-- Retained metadata is not needed to run an empty ordinary callee. -/
def metadataFreeDeclaration : FunDecl :=
  { AssociationV2.emptyDeclaration with sourceDecl := none }

/-- The metadata-free input keeps the ordinary flag and empty caller placement. -/
def metadataFreeBody : Body :=
  { ordinaryBody with site := .callee metadataFreeDeclaration [] false false [] [] 0 }

/-- The actual public production receipt survives removal of retained metadata. -/
theorem metadataFree_production (hk : Solidity.Goals.elabKernelTotal) :
    @ProductionV2 productionNames metadataFreeBody constructorEmitted := by
  letI : FreshNames := productionNames
  have produced := ordinary_production hk
  have sameLowering :
      calleeBody constructorEmitted.C metadataFreeDeclaration [] false false [] =
        calleeBody constructorEmitted.C AssociationV2.emptyDeclaration [] false false [] := by
    simp only [calleeBody, metadataFreeDeclaration, AssociationV2.emptyDeclaration,
      List.map_nil, pure_bind, wrapMods_nil]
  refine ⟨⟨rfl, rfl, ?_⟩, produced.2⟩
  change (((calleeBody constructorEmitted.C metadataFreeDeclaration
    [] false false []).run _).run _).run _ = _
  rw [sameLowering]
  exact produced.1.2.2

/-- A genuine ordinary declaration may have an unused Boolean parameter. -/
def unusedParameterDeclaration : FunDecl :=
  { AssociationV2.emptyDeclaration with params := [("unused", .prim .bool)] }

/-- The universal site domain does not require the unused parameter in caller locals. -/
def unusedParameterBody : Body :=
  { ordinaryBody with site := .callee unusedParameterDeclaration [] false false [] [] 0 }

/-- Empty actual production does not establish a target slot for an unused header. -/
theorem unusedParameter_production (hk : Solidity.Goals.elabKernelTotal) :
    @ProductionV2 productionNames unusedParameterBody constructorEmitted := by
  letI : FreshNames := productionNames
  have produced := ordinary_production hk
  have sameLowering :
      calleeBody constructorEmitted.C unusedParameterDeclaration [] false false [] =
        calleeBody constructorEmitted.C AssociationV2.emptyDeclaration [] false false [] := by
    simp only [calleeBody, unusedParameterDeclaration, AssociationV2.emptyDeclaration,
      List.map_nil, pure_bind, wrapMods_nil]
  refine ⟨⟨rfl, rfl, ?_⟩, produced.2⟩
  change (((calleeBody constructorEmitted.C unusedParameterDeclaration
    [] false false []).run _).run _).run _ = _
  rw [sameLowering]
  exact produced.1.2.2

/-- Target-only captures cannot supply a missing target slot: even an arbitrary
context map from a nonempty Source context into an empty target is impossible. -/
theorem nonempty_context_no_empty_map (τ : Source.STy) (Γ : Source.RCtx)
    (m : ContextMap (τ :: Γ) []) : False := by
  cases (m.slot (.here : Source.Idx (τ :: Γ) τ)).2

/-- A constructor may reach actual lowering without retained Source metadata. -/
def metadataFreeConstructorDeclaration : FunDecl :=
  { constructorDeclaration with sourceDecl := none }

/-- The metadata-free constructor keeps the true constructor flag and caller placement. -/
def metadataFreeConstructorBody : Body :=
  { constructorBody with
    site := .callee metadataFreeConstructorDeclaration [] true false [] [] 0 }

/-- Removing retained metadata does not change this constructor's actual run. -/
theorem metadataFreeConstructor_production (hk : Solidity.Goals.elabKernelTotal) :
    @ProductionV2 productionNames metadataFreeConstructorBody constructorEmitted := by
  letI : FreshNames := productionNames
  have produced := constructor_production hk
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

/-- Retain genuine constructor metadata and an unused Boolean header parameter. -/
def unusedParameterConstructorDeclaration : FunDecl :=
  { constructorDeclaration with params := [("unused", .prim .bool)] }

/-- The actual constructor caller still has no locals for the unused header. -/
def unusedParameterConstructorBody : Body :=
  { constructorBody with
    site := .callee unusedParameterConstructorDeclaration [] true false [] [] 0 }

/-- An empty accepted constructor run does not establish a target header slot. -/
theorem unusedParameterConstructor_production (hk : Solidity.Goals.elabKernelTotal) :
    @ProductionV2 productionNames unusedParameterConstructorBody constructorEmitted := by
  letI : FreshNames := productionNames
  have produced := constructor_production hk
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

end Solidity.Correctness.Lowering.Sim.CoverageV3.Callee
