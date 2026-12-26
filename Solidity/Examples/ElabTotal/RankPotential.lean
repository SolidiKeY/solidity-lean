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
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Member
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Wrapping
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Statement
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Unchecked
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Looping
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Dispatch
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Tail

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

/-- The order of `Rank`, computed. -/
private def below : Rank → Rank → Bool
  | (a, b, n, w, z), (a', b', n', w', z') => a < a' || a == a' && (b < b' || b == b' &&
      (n < n' || n == n' && (w < w' || w == w' && z < z')))

/-- `x ** y` is above its loop, which its count of loops decides. -/
example : below (rank (.stmt (.whileLoop {} (.binop .lt (.name "i") y)
      [.assign (.name "r") (.binop .mul (.name "r") x),
       .assign (.name "i") (.binop .add (.name "i") (.num 1))])))
    (rank (.hoist (.binop .pow x y))) = true := by decide +kernel

/-! The decreases that `potential` fails, in `require(x[y] == b)` and at a literal reason. `decide` does
not evaluate the callee names, so these are run. -/
#guard below (rank (.hoist (.call "uint8" [.call bytesIndexName [x, y, .num 32]])))
  (rank (.stmt (.require (.binop .eqB (.index x y) (.name "b")))))
#guard below (rank (.stmt (.revertReason (.bytesLit [97]))))
  (rank (.stmt (.requireReason y (.bytesLit [97]))))

/-- `while (y) {}` is above the loop it is lowered to. -/
example : below (rank (.stmt (.loop {} y []))) (rank (.stmt (.whileLoop {} y []))) = true := by
  decide +kernel

/-! `named` of `CallBoundsV2` fails at `h(h)` for an undeclared `h`: the call by the argument's name is
no lower. -/
#guard ¬ below (rank (.callRet "h" [] none 256 false false false false))
  (rank (.callRet "h" [.name "h"] none 256 false false false false))

/-! Two conditions of `NamedTailBounds` that `layered` needs. Hoisting a declared `ecrecover(x)` costs more
than `#callValue(ecrecover, x)`, and the late copy of a declared `address(x)` more than the call. -/
#guard ¬ below (rank (.hoist (.call "ecrecover" [x])))
  (rank (.hoist (.call callValueName [.name "ecrecover", x])))
#guard ¬ below (rank (.stmt (.declMemory (.named "T") "m" (some (.name "t")))))
  (rank (.hoist (.call "address" [x])))

/-- info: 'Solidity.ElabKnotLaws.RankPotential.named_redirect_conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms named_redirect_conflict
/-- info: 'Solidity.ElabKnotLaws.RankPotential.dispatch_literal_conflict' depends on axioms: [propext] -/
#guard_msgs in #print axioms dispatch_literal_conflict
/-- info: 'Solidity.ElabKnotLaws.RankPotential.prepared_length_conflict' depends on axioms: [propext] -/
#guard_msgs in #print axioms prepared_length_conflict
/-- info: 'Solidity.ElabKnotLaws.RankPotential.memberCount_named' depends on axioms: [propext] -/
#guard_msgs in #print axioms memberCount_named
/-- info: 'Solidity.ElabKnotLaws.RankPotential.uncheck_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uncheck_weight
/-- info: 'Solidity.ElabKnotLaws.RankPotential.potential_memberBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms potential_memberBounds
/-- info: 'Solidity.ElabKnotLaws.RankPotential.potential_structuralBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms potential_structuralBounds
/-- info: 'Solidity.ElabKnotLaws.RankPotential.MemberBounds.version2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MemberBounds.version2
/-- info: 'Solidity.ElabKnotLaws.RankPotential.potential_scopeBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms potential_scopeBounds
/-- info: 'Solidity.ElabKnotLaws.RankPotential.potential_ownBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms potential_ownBounds
/-- info: 'Solidity.ElabKnotLaws.RankPotential.own_conflict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms own_conflict
/-- info: 'Solidity.ElabKnotLaws.RankPotential.no_narrow_measure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_narrow_measure
/-- info: 'Solidity.ElabKnotLaws.RankPotential.narrow_conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms narrow_conflict
/-- info: 'Solidity.ElabKnotLaws.RankPotential.potential_tailBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms potential_tailBounds
/-- info: 'Solidity.ElabKnotLaws.RankPotential.undeclared_conflict' depends on axioms: [propext] -/
#guard_msgs in #print axioms undeclared_conflict
/-- info: 'Solidity.ElabKnotLaws.RankPotential.receiver_conflict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms receiver_conflict
/-- info: 'Solidity.ElabKnotLaws.RankPotential.potential_message' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms potential_message
/-- info: 'Solidity.ElabKnotLaws.RankPotential.potential_clauseBounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms potential_clauseBounds
/-- info: 'Solidity.ElabKnotLaws.RankPotential.potential_callStatement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms potential_callStatement
/-- info: 'Solidity.ElabKnotLaws.RankPotential.key_hashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms key_hashed
/-- info: 'Solidity.ElabKnotLaws.RankPotential.Pass.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms Pass.trans
/-- info: 'Solidity.ElabKnotLaws.RankPotential.Args.call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Args.call
/-- info: 'Solidity.ElabKnotLaws.RankPotential.narrowPure_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms narrowPure_pass
/-- info: 'Solidity.ElabKnotLaws.RankPotential.orderNamed_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms orderNamed_pass
/-- info: 'Solidity.ElabKnotLaws.RankPotential.field_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms field_pass
/-- info: 'Solidity.ElabKnotLaws.RankPotential.fnPure_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fnPure_pass
/-- info: 'Solidity.ElabKnotLaws.RankPotential.index_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms index_pass
/-- info: 'Solidity.ElabKnotLaws.RankPotential.bytesPure_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bytesPure_pass
/-- info: 'Solidity.ElabKnotLaws.RankPotential.prepared_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prepared_origin
/-- info: 'Solidity.ElabKnotLaws.RankPotential.codec_drops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms codec_drops
/-- info: 'Solidity.ElabKnotLaws.RankPotential.codec_decode_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms codec_decode_chain
/-- info: 'Solidity.ElabKnotLaws.RankPotential.decoder_nest_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms decoder_nest_same
/-- info: 'Solidity.ElabKnotLaws.RankPotential.encoder_nest_rises' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms encoder_nest_rises
/-- info: 'Solidity.ElabKnotLaws.RankPotential.layered_memberBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layered_memberBounds
/-- info: 'Solidity.ElabKnotLaws.RankPotential.layered_structuralBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms layered_structuralBounds
/-- info: 'Solidity.ElabKnotLaws.RankPotential.uncheck_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms uncheck_drop
/-- info: 'Solidity.ElabKnotLaws.RankPotential.layered_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layered_own
/-- info: 'Solidity.ElabKnotLaws.RankPotential.layered_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layered_clause
/-- info: 'Solidity.ElabKnotLaws.RankPotential.layered_reason' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layered_reason
/-- info: 'Solidity.ElabKnotLaws.RankPotential.layered_message' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layered_message
/-- info: 'Solidity.ElabKnotLaws.RankPotential.layered_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layered_nested
/-- info: 'Solidity.ElabKnotLaws.RankPotential.layered_unchecked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layered_unchecked
/-- info: 'Solidity.ElabKnotLaws.RankPotential.layered_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layered_call
/-- info: 'Solidity.ElabKnotLaws.RankPotential.layered_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layered_loop
/-- info: 'Solidity.ElabKnotLaws.RankPotential.layered_stmtBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layered_stmtBounds
/-- info: 'Solidity.ElabKnotLaws.RankPotential.layered_callBounds_callValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms layered_callBounds_callValue
/-- info: 'Solidity.ElabKnotLaws.RankPotential.layered_callBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layered_callBounds
/-- info: 'Solidity.ElabKnotLaws.RankPotential.fresh_layered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fresh_layered
/-- info: 'Solidity.ElabKnotLaws.RankPotential.layered_tailBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layered_tailBounds

end Solidity.Examples.ElabTotal.RankPotential
