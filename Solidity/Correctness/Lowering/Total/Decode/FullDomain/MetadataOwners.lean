import Solidity.Correctness.Lowering.Total.Decode.FullDomain

/-!
Finite positional views of the retained metadata accessors. Membership keeps
both the owner and the exact returned value: repeated values at distinct
positions are not collapsed. These views assert no semantic association,
lookup-key coverage, or correspondence for opaque frame/memo payloads.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.Metadata

/-- Root first, then recorded contracts in retained frame order. -/
def contracts (r : Request) : List (ContractOwner × Contract) :=
  [(.root, r.contract)] ++ r.input.scope.recs.zipIdx.map
    (fun (c, i) => (.recorded i, c.below.ctr))

/-- Contract functions, optional constructor and errors; then caller scope,
entered declaration and callee scope. Aliases do not determine owner identity. -/
def declarations (r : Request) : List (DeclarationOwner × FunDecl) :=
  (contracts r).flatMap (fun (o, c) =>
    c.funs.zipIdx.map (fun (d, i) => (.function o i, d.2)) ++
    c.ctor.toList.map (fun d => (.ctor o, d)) ++
    c.errors.zipIdx.map (fun (d, i) => (.error o i, d.2))) ++
  r.input.scope.funs.zipIdx.map (fun (d, i) => (.callerScope i, d.2)) ++
  r.callee.toList.flatMap (fun c =>
    [(.entered, c.declaration)] ++
    c.scope.zipIdx.map (fun (d, i) => (.calleeScope i, d.2)))

/-- Positional modifier applications, including repeated applications. -/
def modifiers (r : Request) : List ((DeclarationOwner × Nat) × ModApp) :=
  (declarations r).flatMap fun (o, d) =>
    d.mods.zipIdx.map fun (m, i) => ((o, i), m)

/-- Every retained width container, including empty containers. -/
def widthTables (r : Request) : List (WidthsOwner × List (String × Nat)) :=
  (contracts r).flatMap (fun (o, c) =>
    [(.contract o, c.widths)] ++
    c.structs.zipIdx.map (fun (s, i) => (.structFields o i, Semantics.structWidths s.2))) ++
  (declarations r).map (fun (o, d) => (.declaration o, d.widths)) ++
  (modifiers r).map (fun ((o, i), m) => (.modifier o i, m.widths))

/-- Declaration and modifier bodies, preserving the owner of empty bodies. -/
def bodies (r : Request) : List (BodyOwner × List RawStmt) :=
  (declarations r).map (fun (o, d) => (.declaration o, d.body)) ++
  (modifiers r).map (fun ((o, i), m) => (.modifier o i, m.body))

/-- Direct retained expressions only; nested syntax paths are separate work. -/
def expressions (r : Request) : List (ExpressionOwner × RawExpr) :=
  [(.selfValue, r.input.scope.selfValue)] ++
  (contracts r).flatMap (fun (o, c) =>
    c.inits.zipIdx.map (fun (e, i) => (.initializer o i, e.2))) ++
  (modifiers r).flatMap (fun ((o, m), d) =>
    d.args.zipIdx.map (fun (e, i) => (.modifierArgument o m i, e)))

/-- Exact contract lookup, including failure beyond the retained frame list. -/
@[simp] theorem mem_contracts_iff (r : Request) (o : ContractOwner) (v : Contract) :
    (o, v) ∈ contracts r ↔ contract r o = some v := by
  cases o <;> simp [contracts, contract, List.mem_map, Prod.exists,
    List.mem_zipIdx_iff_getElem?, Option.map_eq_some_iff] <;> grind

/-- Exact declaration lookup, without an association premise on an entered callee. -/
@[simp] theorem mem_declarations_iff (r : Request) (o : DeclarationOwner) (v : FunDecl) :
    (o, v) ∈ declarations r ↔ declaration r o = some v := by
  cases o <;> simp [declarations, declaration, List.mem_flatMap, List.mem_map,
    Prod.exists, List.mem_zipIdx_iff_getElem?, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, and_assoc] <;> grind

/-- Exact modifier application lookup. -/
@[simp] theorem mem_modifiers_iff (r : Request) (o : DeclarationOwner) (i : Nat) (v : ModApp) :
    ((o, i), v) ∈ modifiers r ↔ modifier r o i = some v := by
  simp [modifiers, modifier, List.mem_flatMap, List.mem_map, Prod.exists,
    List.mem_zipIdx_iff_getElem?, Option.bind_eq_some_iff, and_assoc] <;> grind

/-- Exact widths lookup for all four owner families. -/
@[simp] theorem mem_widthTables_iff (r : Request) (o : WidthsOwner) (v : List (String × Nat)) :
    (o, v) ∈ widthTables r ↔ widths r o = some v := by
  cases o <;> simp [widthTables, widths, List.mem_flatMap, List.mem_map,
    Prod.exists, List.mem_zipIdx_iff_getElem?, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, and_assoc] <;> grind

/-- Exact body lookup, with no omission of empty or repeated bodies. -/
@[simp] theorem mem_bodies_iff (r : Request) (o : BodyOwner) (v : List RawStmt) :
    (o, v) ∈ bodies r ↔ body r o = some v := by
  cases o <;> simp [bodies, body, List.mem_map, Prod.exists, Option.map_eq_some_iff] <;> grind

/-- Exact expression lookup, including absent parents and out-of-range arguments. -/
@[simp] theorem mem_expressions_iff (r : Request) (o : ExpressionOwner) (v : RawExpr) :
    (o, v) ∈ expressions r ↔ expression r o = some v := by
  cases o <;> simp [expressions, expression, List.mem_flatMap, List.mem_map,
    Prod.exists, List.mem_zipIdx_iff_getElem?, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, and_assoc] <;> grind

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.Metadata
