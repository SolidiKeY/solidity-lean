import Solidity.Interfaces.FrontendValidation

/-!
# The `CallChecks` conjunct of frontend validation

The solc call-metadata reader (`Frontend/SolcJson/CallMetadata.lean`,
`CallMetadataPath.lean`) returns only what `Interfaces.FrontendValidation.CallChecks`
says: an accepted profile keeps its fixture, its `ast` field and its provenance;
an inspected call is the input call, its declaration is from the supplied table,
and a static call needs a static target and a `pure` or `view` declaration; an
attachment's call and declarations sit at exactly the supplied paths.
-/
namespace Solidity.Frontend.ValidatorsExercised
open Lean Solidity.Frontend Solidity.Frontend.CallMetadata Solidity.Interfaces.FrontendValidation

private theorem readProfile_spec {fixture : Json} {p : Profile}
    (h : readProfile fixture = .ok p) : p.fixture = fixture ∧
    fixture.getObjVal? "ast" = .ok p.ast ∧ Source.read fixture p.ast = .ok p.provenance := by
  unfold readProfile at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, by assumption, by assumption⟩

private theorem locate_path {root : Json} {path : CallMetadata.Path} {node : Located root}
    (h : locate root path = some node) : node.path = path := by
  unfold locate at h
  split at h
  · cases h
  · cases h; rfl

private theorem locateDeclarations_paths {root : Json} :
    ∀ (paths : List CallMetadata.Path) (ds : List (Located root)),
      locateDeclarations root paths = .ok ds → ds.map Located.path = paths
  | [], ds, h => by cases h; rfl
  | path :: rest, ds, h => by
    cases hl : locate root path with
    | none => simp only [locateDeclarations, hl] at h; cases h
    | some node =>
      cases ht : locateDeclarations root rest with
      | error e => simp only [locateDeclarations, hl, ht] at h; cases h
      | ok tail =>
        simp only [locateDeclarations, hl, ht] at h; cases h
        simp only [List.map_cons, locate_path hl, locateDeclarations_paths rest tail ht]

private theorem attachPaths_spec {profile : Profile} {declarations : List CallMetadata.Path}
    {call : CallMetadata.Path} {result : Attached profile}
    (h : attachPaths profile declarations call = .ok result) :
    walk profile.ast call = some result.checked.info.call ∧
    result.declarations.map Located.path = declarations := by
  cases hd : locateDeclarations profile.ast declarations with
  | error e => simp only [attachPaths, hd] at h; cases h
  | ok ds =>
    cases hl : locate profile.ast call with
    | none => simp only [attachPaths, hd, hl] at h; cases h
    | some node =>
      cases hc : check (some profile) (ds.map Located.node) node.node with
      | error r => simp only [attachPaths, attach, hd, hl, hc, bind, Except.bind] at h; cases h
      | ok checked =>
        simp only [attachPaths, attach, hd, hl, hc, bind, Except.bind, pure] at h; cases h
        exact ⟨locate_path hl ▸ Attached.call_at ⟨ds, node, checked⟩, locateDeclarations_paths _ _ hd⟩

theorem callChecks : CallChecks :=
  ⟨fun _ _ h => readProfile_spec h,
   fun _ _ _ _ h => ⟨inspect_call_exact h, inspect_declaration_member h,
     fun s => ⟨Info.static_target _ s, Info.static_declaration _ s⟩⟩,
   fun _ _ _ _ h => attachPaths_spec h⟩

end Solidity.Frontend.ValidatorsExercised
