import Lean
import Solidity.Correctness.Elab.KnotStable.RankPotential.Conflicts
import Solidity.Correctness.Elab.KnotStable.RankPotential.Weight
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Layer
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Congr
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.NarrowNode
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.NarrowPass
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Named
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Names
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Fn
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.FnCall
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Bytes
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.BytesCall
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Prepared
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Codec
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Rank

/-! `RankPotential.weight` and `RankPotential.potential` evaluated at one contract, by
`decide` in the kernel, and the axioms of the landed bounds and conflicts. No program is
elaborated here. -/
namespace Solidity.Examples.ElabTotal.RankPotential
open Semantics ElabKnotLaws.RankPotential

private def C : Contract where
  vars := []
  funs := [("f", { params := [], body := [] }), ("g", { params := [], body := [] })]

private def x : RawExpr := .name "x"
private def y : RawExpr := .name "y"

/-- The weights of `x ** y`, `Person({age: x, account: y})`, `Person(y, x)` and `f(g(x))`:
a named construction is above its positional call. -/
example : [weight C (.binop .pow x y), weight C (.named "Person" ["age", "account"] [x, y]),
    weight C (.call "Person" [y, x]), weight C (.call "f" [.call "g" [x]])] =
    [65, 23, 21, 41] := by decide +kernel

private def hoist (e : RawExpr) : Nat := potential C (.hoist e) { funs := [] }

/-- Decreases of `potential` at `x ** y`, `Person({age: x, account: y})` and `f(g(x))`: the
power loop, the positional call and the argument cost less. -/
example : hoist (.call "Person" [y, x]) < hoist (.named "Person" ["age", "account"] [x, y]) ∧
    hoist (.call "g" [x]) < hoist (.call "f" [.call "g" [x]]) ∧
    potential C (.stmt (.whileLoop {} (.binop .lt (.name "i") y)
      [.assign (.name "r") (.binop .mul (.name "r") x),
       .assign (.name "i") (.binop .add (.name "i") (.num 1))])) { funs := [] } <
      hoist (.binop .pow x y) := by
  decide +kernel

/-- `unchecked { r = x + y; }` is above `r = x +% y;`. -/
example : potential C (.stmt (.assign (.name "r") (.binop .addW x y))) { funs := [] } <
    potential C (.stmt (.unchecked [.assign (.name "r") (.binop .add x y)])) { funs := [] } := by
  decide +kernel

/-- `while (y) {}` costs as much as the loop it is lowered to: `StmtBounds.loop` fails there. -/
example : potential C (.stmt (.whileLoop {} y [])) { funs := [] } =
    potential C (.stmt (.loop {} y [])) { funs := [] } := by decide +kernel

/-- `require(y, "a");` costs as much as the `revert("a");` it generates from a literal reason:
`StmtBounds.reason` fails there. -/
example : potential C (.stmt (.requireReason y (.bytesLit [97]))) { funs := [] } =
    potential C (.stmt (.revertReason (.bytesLit [97]))) { funs := [] } := by decide +kernel

/-- `require(x[y] == b)`, with `x` a `bytes32`, hoists `uint8(#bytesIndex(x, y, 32))`, which costs
more: `potential` does not decrease there (`own_conflict`). -/
example : ¬ hoist (.call "uint8" [.call bytesIndexName [x, y, .num 32]]) <
    potential C (.stmt (.require (.binop .eqB (.index x y) (.name "b")))) { funs := [] } := by
  decide +kernel

/-- `codec` counts the codec calls nested in `#sliceDecode(ecrecover(x))` and `abi.encode(x, abi.encode(y))`,
and two for each `**` in `x ** (y ** x)`. -/
example : [@codec codecRanks (.call "#sliceDecode" [.call "ecrecover" [x]]),
    @codec codecRanks (.call "abi.encode" [x, .call "abi.encode" [y]]),
    @codec powerRanks (.binop .pow x (.binop .pow y x))] = [5, 2, 4] := by decide +kernel

/-! The index of `own_conflict` and the call that `own_conflict` hoists for it nest equally deep, and
`layer` at that cutoff grows from 8 to 9: the index is charged and its operands are not. `decide` does not evaluate the callee names, so these
are run. -/
#guard nest (.index x y) = 1 ∧ nest (.call "uint8" [.call bytesIndexName [x, y, .num 32]]) = 1
#guard layer C 1 (.index x y) = 8 ∧ layer C 1 (.call "uint8" [.call bytesIndexName [x, y, .num 32]]) = 9

private def sc : ElabScope := { funs := C.funs }

/-- The dispatch of `h(x)`, for a function value `h`, over the candidates `f` and `g`. -/
private def dispatch : RawStmt := .ite (.binop .eqB (.name "h") (.num 1))
  [.assign (.name "m") (.call "f" [x])]
  [.ite (.binop .eqB (.name "h") (.num 2)) [.assign (.name "m") (.call "g" [x])] [.revert]]

/-- The memory dispatch of `#callValue(h, x)`: hoisting the call and running it cost more than the
test chain, which costs more than `m = f(x);`, and that more than running `f(x)`. -/
example : potential C (.callRet callValueName [.name "h", x] none 256 false false false false) sc <
      potential C (.hoist (.call callValueName [.name "h", x])) sc ∧
    potential C (.stmt dispatch) sc <
      potential C (.callRet callValueName [.name "h", x] none 256 false false false false) sc ∧
    potential C (.stmt (.assign (.name "m") (.call "f" [x]))) sc < potential C (.stmt dispatch) sc ∧
    potential C (.callRet "f" [x] none 256 false false false false) sc <
      potential C (.stmt (.assign (.name "m") (.call "f" [x]))) sc := by
  decide +kernel

private def rank (i : ElabV2.Call) : Rank := layered C i sc

private def below (a b : Rank) : Bool := decide (WellFoundedRelation.rel a b)

/-- The power and loop coordinate places the lowered loop below `x ** y`. -/
example : below (rank (.stmt (.whileLoop {} (.binop .lt (.name "i") y)
      [.assign (.name "r") (.binop .mul (.name "r") x),
       .assign (.name "i") (.binop .add (.name "i") (.num 1))])))
    (rank (.hoist (.binop .pow x y))) = true := by decide +kernel

/-- Fixed-bytes and prefix names select the hash category, and the ABI marker selects the cast category. -/
example (h : bytesTy? "bytes24" = some 24) : hashName "bytes24" = true ∧ castName "bytes24" = false ∧
    hashName ("#bytesPrefix" ++ toString 24) = true ∧ castName (abiBytesMark 24) = true :=
  ⟨bytes24, bytes_plain h, prefix_hash 24, mark_cast 24⟩

example {f : String} (h : encodeBuiltin f = true) : codecRank f = 1 ∧ bytesTy? f = none ∧ castTy? f = none := by
  obtain ⟨hb, hc, _, _⟩ := codec_untyped (f := f) (by rw [encoder_rank h]; decide)
  exact ⟨encoder_rank h, hb, hc⟩

example : (castName "keccak256" = false ∧ hashName "keccak256" = true) ∧
    (castName bytesIndexName = false ∧ hashName bytesIndexName = false) := ⟨keccak_hash, index_plain⟩

/-- Two block descents remain strict when the outer request uses an equal function table. -/
example (sc' : ElabScope) (same : sc'.funs = sc.funs) :
    WellFoundedRelation.rel (rank (.stmt .revert))
      (layered C (.stmt (.block [.block [.revert]])) sc') := by
  rw [layered_scope C _ same]
  apply rank_trans (b := rank (.stmt (.block [.revert])))
  · exact layered_child C (b := [.revert]) (by simp [RawStmt.blocks]) (by simp)
  · exact layered_child C (b := [.block [.revert]]) (by simp [RawStmt.blocks]) (by simp)

/-- The layer bound of a block bounds the charge of the block itself. -/
example (N : Nat) :
    factor (.block [.revert]) * layers C N (reads sc (.block [.revert])) ≤
      heavy C sc N (.block [.revert]) :=
  most_own (k := 0) (f := fun s => factor s * layers C N (reads sc s)) _

example : @codec codecRanks (.call "abi.encode" [x]) < @codec codecRanks (.call "ecrecover" [x]) :=
  (codec_hash_drops [x] x).1

open Lean Elab Command

private def axiomEdges (info : ConstantInfo) : Array Lean.Name × Array Lean.Name :=
  match info with
  | .axiomInfo v => (v.type.getUsedConstants, #[v.name])
  | .inductInfo v => (v.type.getUsedConstants ++ v.ctors.toArray, #[])
  | .quotInfo _ => (#[], #[])
  | _ => (info.type.getUsedConstants ++ ((info.value? true).map Expr.getUsedConstants).getD #[], #[])

private structure AxiomGraph where
  parents : Std.HashMap Lean.Name (List Lean.Name) := {}
  visited : Std.HashSet Lean.Name := {}
  axioms : Array Lean.Name := #[]

/-- Collect the reachable kernel graph once and record the reverse dependencies. -/
private partial def axiomGraph (env : Environment) : List Lean.Name → AxiomGraph → Except Lean.Name AxiomGraph
  | [], g => .ok g
  | n :: rest, g => do
    if g.visited.contains n then return ← axiomGraph env rest g
    let some info := env.checked.get.find? n | throw n
    let (deps, axioms) := axiomEdges info
    let parents := deps.foldl (fun map dep => map.insert dep (n :: map[dep]?.getD [])) g.parents
    axiomGraph env (deps.foldr List.cons rest) ⟨parents, g.visited.insert n, g.axioms ++ axioms⟩

/-- A declaration depends on an axiom exactly when this reverse walk reaches it. -/
private partial def reaches (g : AxiomGraph) : List Lean.Name → Std.HashSet Lean.Name → Std.HashSet Lean.Name
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then reaches g rest seen else
      reaches g ((g.parents[n]?.getD []).foldr List.cons rest) (seen.insert n)

declare_syntax_cat rankPotentialAxiomPin
local syntax ident " : " "[" ident,* "]" : rankPotentialAxiomPin
local elab "#rank_potential_axioms" canonical:("compare_canonical")? "{" pins:rankPotentialAxiomPin+ "}" : command => do
  let env ← getEnv
  let graph ← match axiomGraph env (pins.toList.map (·.raw[0].getId)) {} with
    | .error missing => throwError "missing kernel declaration {missing}"
    | .ok graph => pure graph
  unless graph.axioms.all (fun ax => #[`propext, `Classical.choice, `Quot.sound].contains ax) do
    throwError "non-standard axioms in RankPotential pins: {graph.axioms}"
  let dependencies := graph.axioms.map (fun ax => (ax, reaches graph [ax] {}))
  let mut targets : NameSet := {}
  for pin in pins do
    let `(rankPotentialAxiomPin| $target:ident : [$expected:ident,*]) := pin
      | throwErrorAt pin "invalid RankPotential pin"
    if !graph.visited.contains target.getId || targets.contains target.getId then
      throwErrorAt target "unchecked or duplicate RankPotential pin {target.getId}"
    targets := targets.insert target.getId
    let actual := (dependencies.filterMap fun (ax, seen) =>
      if seen.contains target.getId then some ax else none).qsort Lean.Name.lt
    if canonical.isSome then
      let original ← Lean.collectAxioms target.getId
      unless actual == original.qsort Lean.Name.lt do
        throwErrorAt target "cached and canonical sets disagree for {target.getId}"
    unless actual == (expected.getElems.map (·.getId)).qsort Lean.Name.lt do
      throwErrorAt target "incorrect pin for {target.getId}: expected {expected.getElems.map (·.getId)}, got {actual}"
  if canonical.isSome then
    logInfo m!"Compared {pins.size} RankPotential pins with Lean's canonical collector"

#rank_potential_axioms {
  Solidity.ElabKnotLaws.RankPotential.named_redirect_conflict : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.dispatch_literal_conflict : [propext]
  Solidity.ElabKnotLaws.RankPotential.prepared_length_conflict : [propext]
  Solidity.ElabKnotLaws.RankPotential.memberCount_named : [propext]
  Solidity.ElabKnotLaws.RankPotential.uncheck_weight : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.potential_memberBounds : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.potential_structuralBounds : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.MemberBounds.version2 : [propext, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.potential_scopeBounds : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.potential_ownBounds : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.own_conflict : [propext, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.no_narrow_measure : [propext, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.narrow_conflict : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.potential_tailBounds : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.undeclared_conflict : [propext]
  Solidity.ElabKnotLaws.RankPotential.receiver_conflict : [propext, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.potential_message : [propext, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.potential_clauseBounds : [propext, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.potential_callStatement : [propext, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.key_hashed : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.Pass.trans : [propext]
  Solidity.ElabKnotLaws.RankPotential.Args.call : [propext, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.narrowPure_pass : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.orderNamed_pass : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.field_pass : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.fnPure_pass : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.index_pass : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.near_binop : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.near_assign : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.near_opAssign : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.near_ternary : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.loopPrepared_origin : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.mosts_le : [propext, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.most_le : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.bytesPure_pass : [propext, Classical.choice, Quot.sound]
  Solidity.ElabKnotLaws.RankPotential.codec_decode_chain : [Classical.choice, Quot.sound, propext]
  Solidity.ElabKnotLaws.RankPotential.codec_drops : [Quot.sound, propext]
  Solidity.ElabKnotLaws.RankPotential.decoder_nest_same : [Quot.sound, propext]
  Solidity.ElabKnotLaws.RankPotential.encoder_nest_rises : [Quot.sound, propext]
  Solidity.ElabKnotLaws.RankPotential.prepared_origin : [Classical.choice, Quot.sound, propext]
}


end Solidity.Examples.ElabTotal.RankPotential
