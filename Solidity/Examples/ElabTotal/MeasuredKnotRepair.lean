import Solidity.Examples.ElabTotal.MeasuredKnotCompare

/-!
# Reserves that repair the measured knot's known failures

An execution experiment that continues `MeasuredKnotCompare`, whose last candidate
`final` fails every entry of `known`. The candidate `repaired` passes those ten
entries, the old corpus, `single` and the inputs added here: the measured knot gives
production's result and no callback observed fails to decrease.

**Nothing here is a proof.** Agreement on these inputs is evidence only. This module
proves no `RankDecreases`, no landed bound structure and no part of
`Goals.elabKernelTotal`, and `repaired` is a test candidate, not the final rank.

The potential is `(phase, weight, nodes)` in lexicographic order; the last two components
are `final`'s with changed reserves. By group, with `p` the weight and `U = 64 + 32 * |C.funs|`:

* (a) `require(c, r)`: `p (revertReason m) < p (requireReason c r)`, credits 16 and 17;
  the same for `revertErr` below `requireErr`. Arms: `requireReason` of `elabStmt1With`,
  `requireErr` of `elabStmtPWith`. Not in a landed structure (`StmtBounds` has blocks,
  branches, `unchecked`, `checked` and own expressions). Fits `Nat`.
* (a) `require(c, g(a))` with `g` no declared error: `p (hoist g(a)) < p (requireErr c g a)`,
  so the statement is charged for the call. Arm: `requireErr` of `elabStmtPWith`. Not in a
  landed structure. Fits `Nat`. Found here, not in `known`.
* (a) `b.push()++` in `unchecked`: `p (b.push(v);) < p (b.push()++;)`, charged for `b.push`
  with credits 2 and 3. Arm: push arithmetic of `elabStmtPWith`. Not in a landed
  structure. Fits `Nat`.
* (a) `(t, u) = e`: `p (t = x;) < p ((t, u) = e;)`, credits 2 and 3; a conditional `e` needs
  3 more than its branches together, and a function value 5 per function of `C`
  (`tupleCredit`). Arms: `elabTupleWith`, `fnTupleDispatchWith`. Not in a landed
  structure. Fits `Nat`.
* (b) `r.call{value: a}("")`: `p (callRet receive [a]) < p (send … a)`, charged for that call
  where the scope has a `receive`. Arm: `elabValueCallWith` through `receiveSelfBodyWith`.
  Not in a landed structure (`CallBounds` bounds what a `callRet` generates). Fits `Nat`.
* (c) ABI coding: `(phase, p) s < (phase, p) (hoist e)` for every statement `s` that coding
  `e` writes, because `phase s = 0 < phase (hoist e)`. Arms: `abiEncodeWith`,
  `abiEncodeNested?`, `abiDecodeWith`, `abiDecodeBytesWith`, and `revertErr` of
  `elabStmt1With` where failure data is kept. `BuiltinBoundsV2` can state it, in any
  well-founded order, but no landed relation lists these statements. Values, `bytes` and
  arrays or structs with one level of loops fit `Nat`: the loops that first fail in `known`
  weigh at most 4498, and `constant 8192` passes every such input here. Arrays of arrays
  need a larger constant, and no constant tried pays at every depth; the phase, so
  `Nat × Nat`, pays for `decodeArrays` and `encodeArrays` and does not read the depth.
* (d) Built-ins, all in `Nat`. `bytes4(b)` is a free cast until `bytesPure` rewrites it to
  `#bytesPrefix4(bytes(b))`: `3 * U`; `StmtBounds.own` compares rewritten expressions, but
  not for the declarations and assignments run here. `erc7201(s)` hoists three nested
  calls: `8 * U` (`BuiltinBoundsV2` at `EarlyRequest` states it). The byte literal of a kept `Panic`
  sits below the dispatch of a memory function value: 8, less than `U`
  (`CallTailBounds.dispatchTree` states that dispatch).

**The reserve of an encoding is not a function of the call, the scope and the
contract.** `typed` runs the one call `abi.encode(y)` in one scope and contract, with `y`
declared `uint[]`, `uint[][]` and `uint[][][]`: 8192 pays for the first type and not for the
second, 2 ^ 20 for the second and not for the third. (`encoding_unbounded` proves that no
cutoff bounds the writer at every type, for potentials that descend into loop bodies.) A
decoded type is an argument of the call, so a rank could read it there; that is not tried.
`phase` needs no type. `BuiltinBounds`, `CallTailBounds`, `StmtBounds` and `CallBounds` take potentials in
`Nat`, so a potential with a phase needs them in another order.

Still not run: `_;` and `return` outside a callee's body, which production refuses, and
external calls with an array argument, refused too. The encodings of `encoded` are run
from an inner scope only.
-/
namespace Solidity.Examples.ElabTotal.MeasuredKnotRepair

open Semantics ElabV2 ElabV3 MeasuredKnotCompare

/-! ## The candidate -/

/-- Which groups of failures are repaired, over `MeasuredKnotCompare.final`. -/
structure Repair where
  /-- (a) A statement's credit covers the statements it is rewritten to. -/
  rewrites : Bool := true
  /-- (b) A value call is charged as the call of `receive` it may run. -/
  receive : Bool := true
  /-- (c) by a constant: added to the reserve of an ABI coding. -/
  coding : Nat := 0
  /-- (c) by a component before the potential, `phase`. -/
  phase : Bool := true
  /-- (d) Built-ins that only the new inputs reach. -/
  builtins : Bool := true

/-- **The test candidate**: every group, ABI coding by `phase`. -/
def repaired : Repair := {}
/-- ABI coding by the constant `n`, in `Nat`. -/
def constant (n : Nat) : Repair := { coding := n, phase := false }

/-- The built-ins that write ABI coding statements, or are rewritten to one that does. -/
def codes (f : String) : Bool :=
  ["abi.encode", "abi.encodePacked", "abi.encodeWithSelector", "abi.encodeWithSignature",
    "abi.encodeCall", "string.concat", "bytes.concat", "ecrecover", "erc7201", "abi.decode",
    abiDecodeName, "#sliceDecode"].contains f

/-- What one built-in reserves: `final`'s reserve at cost one. -/
def unit (C : Contract) : Nat := 64 + 32 * C.funs.length

/-- The weights of `final`, changed at built-ins only. -/
def reserve (r : Repair) (C : Contract) (sc : ElabScope) : ExprWeights :=
  let w := weights final C sc
  let call (f : String) : Nat :=
    if !r.builtins then w.call f
    else if f == bytesLitName then 8
    else if (bytesTy? f).isSome then 3 * unit C
    else if ElabCallHeight.cost f == 1 then w.call f
    else unit C * ElabCallHeight.cost f
  { w with call := fun f =>
      if sc.funs.any (·.1 == f) then w.call f else call f + if codes f then r.coding else 0 }

/-- The credit of a tuple assignment: two assignments and a test per conditional,
a dispatch over the functions for a callee not declared, or the captures' writes. -/
def tupleCredit (C : Contract) (sc : ElabScope) : RawExpr → Nat
  | .ternary _ a b => 3 + tupleCredit C sc a + tupleCredit C sc b
  | .call f _ => if sc.funs.any (·.1 == f) then 3 else 3 + 5 * C.funs.length
  | _ => 3

/-- A statement's own share; `final`'s where no repair changes it. -/
def share (r : Repair) (C : Contract) (sc : ElabScope) (w : ExprWeights) (s : RawStmt) : Nat :=
  if !r.rewrites then credit final w s else match s with
  | .requireErr .. => 17 + r.coding
  | .revertErr .. => 16 + r.coding
  | .requireReason .. => 17
  | .pushIncDec .. => 3
  | .tupleAssign _ rhs | .tupleDecl _ rhs => tupleCredit C sc rhs
  | s => credit final w s

/-- The expressions a statement is charged for. -/
def charged (r : Repair) (C : Contract) (sc : ElabScope) : RawStmt → List RawExpr
  | .tryCall h g xs .. => .call g xs :: h :: xs
  | .pushIncDec _ b => if r.rewrites then [.field b "push"] else [b]
  | .requireErr c e xs =>
    (if r.rewrites && (lookupBy e C.errors).isNone then [.call e xs] else []) ++ c :: xs
  | s@(.send _ _ _ a g) =>
    (if r.receive && g && sc.funs.any (·.1 == "receive") then [.call "receive" [a]] else []) ++ s.exprs
  | s => statementCallExprs s

/-- `stmtPotential` at the changed weights, credits and charges. -/
def statement (r : Repair) (C : Contract) (sc : ElabScope) (s : RawStmt) : Nat :=
  let w := reserve r C sc
  exprPotentials w (s.flatMapDeep (charged r C sc)) +
    loopBase ^ ElabLoopMeasure.stmtCount s * (s.flatMapDeep fun t => [share r C sc w t]).sum

/-- Weights that count nested ABI codings and nothing else. -/
def codings (sc : ElabScope) : ExprWeights where
  atom := 0
  unary := 0
  binary _ := 0
  ternary := 0
  assignment := 0
  compound _ := 0
  call f := if codes f && sc.funs.all (·.1 != f) then 1 else 0
  named := 0
  tuple := 0

/-- The nesting of ABI codings still to be written. The statements a coding
writes hold none, so they are below it whatever their loops. A custom error's
data is a coding too. -/
def phase (sc : ElabScope) : Call → Nat
  | .hoist e => exprPotential (codings sc) e
  | .callRet _ args .. => exprPotentials (codings sc) args
  | .stmt s => (s.flatMapDeep fun
    | .requireErr c _ xs => [exprPotential (codings sc) c, 1 + exprPotentials (codings sc) xs]
    | .revertErr _ xs => [1 + exprPotentials (codings sc) xs]
    | t => [exprPotentials (codings sc) t.exprs]).foldl max 0

/-- The potential of the candidate: codings, then `final`'s two components. -/
def potential (r : Repair) (C : Contract) (i : Call) (sc : ElabScope) : Nat × Nat × Nat :=
  (if r.phase then phase sc i else 0, match i with
    | .hoist e => (exprPotential (reserve r C sc) e, e.nodes)
    | .stmt s => (statement r C sc s, 0)
    | .callRet f args .. => (exprPotential (reserve r C sc) (.call f args) - 1, 0))

/-- The rank under test. -/
abbrev rank (r : Repair) (C : Contract) := weightedRank C (potential r C)

/-! ## Observing any rank

`MeasuredKnotCompare.observe` fixes the rank to its own variants, so the knot is
iterated again here at a rank `μ`; runs, results and texts are its own. -/

variable [FreshNames]

section
variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  [ToString α] (μ : (C : Contract) → Call → ElabScope → α)

/-- `ascent`, its two ranks replaced by those of `μ`. -/
def ascentAt (C : Contract) (i j : Call) (sc sc' : ElabScope) : String :=
  let old := toString (rankAt final C j sc')
  ((ascent final C i j sc sc').dropRight old.length).replace
    s!" at {rankAt final C i sc} calls " s!" at {μ C i sc} calls " ++ toString (μ C j sc')

/-- `observe` at the rank `μ`. -/
def watch (C : Contract) (stop : Bool) : Nat → Knot Call (Call.Res C)
  | 0, _ => throw "observer out of fuel"
  | n + 1, i => do
    let sc ← read
    knotF C (fun j => do
      let sc' ← read
      unless WellFoundedRelation.rel (μ C j sc') (μ C i sc) do
        let text := ascentAt μ C i j sc sc'
        if stop then throw text
        modifyThe CallMemo fun m => { m with starts := ("!" ++ text, 0) :: m.starts }
      watch C stop n j) i

/-- An input: its name, the contract, whether failure data is kept outside `try`,
and the block. -/
abbrev Input := String × Contract × Bool × List RawStmt

/-- A block run from one scope of an input. -/
def runAt (top keep : Bool) (C : Contract) (block : List RawStmt → ElabM (SProg C))
    (ss : List RawStmt) : Result C :=
  run C top (fun ss => withReader (fun sc : ElabScope => { sc with retainFailureData := keep }) (block ss)) ss

/-- An input elaborated by production and by the observer. -/
def old (top : Bool) : (i : Input) → Result i.2.1 := fun (_, C, keep, ss) =>
  runAt top keep C (elabStmtsP C) ss
@[inherit_doc old]
def seen (stop top : Bool) : (i : Input) → Result i.2.1 := fun (_, C, keep, ss) =>
  runAt top keep C (elabStmtsPWith C fun s => watch μ C stop 10000 (.stmt s)) ss

/-- The first callback that does not decrease, from an inner scope; one below a
caught self call is not seen. -/
def first (i : Input) : String :=
  match seen μ true false i with
  | .error e => e
  | .ok _ => "none"

/-- Everything wrong with an input at `μ` from one scope: an unexpected outcome,
a difference of the knots or of the observer, the callbacks that do not decrease.
A stopping run printed as production's met none: one that is caught drops a body,
which the counter and the callees show. -/
def wrong (top : Bool) (i : Input) : List String :=
  let (n, C, keep, ss) := i
  let text := printed (old top i)
  let stopped := seen μ true top i
  (if (old top i).isOk == !n.startsWith "err" then [] else [s!"unexpected {text}"]) ++
  (if text == printed (runAt top keep C (elabStmtsPV2 (μ C) C) ss) then [] else ["the knots differ"]) ++
  if text == printed stopped then [] else "the stopping run differs" ::
    let all := seen μ false top i
    let records := match all with
      | .ok (_, m) => (m.starts.filterMap fun (k, _) =>
          if k.startsWith "!" then some (k.drop 1) else none).reverse
      | .error _ => []
    (if text == printed all then [] else ["the observer differs"]) ++
      (records ++ match stopped with | .error e => [e] | .ok _ => []).eraseDups

/-- The inputs with anything wrong, by name, from the scopes `tops`. -/
def failing (inputs : List Input) (tops : List Bool := [true, false]) : List String :=
  inputs.filterMap fun i => if tops.all fun top => (wrong μ top i).isEmpty then none else some i.1

/-- The inputs whose stopping run is not production's, by name, from an inner scope. -/
def stopping (inputs : List Input) : List String :=
  inputs.filterMap fun i => if printed (seen μ true false i) == printed (old false i) then none else some i.1
end

/-! ## The inputs -/

/-- The entries of `MeasuredKnotCompare`, none left out. -/
def oldCorpus : List Input := corpus.map fun (n, ss) => (n, sample, false, ss)
@[inherit_doc oldCorpus]
def oldKnown : List Input := known.map fun (n, C, ss) => (n, C, false, ss)

/-- The callees of the new inputs. -/
def coder : Contract := contract!{
  struct Q { uint a; uint[] ys; }
  struct S { bytes b; }
  uint x; bool ok; uint[] xs; uint[][] rows; bytes data; string str;
  error Badb(bytes c);
  function two(uint a, uint b) internal returns (uint r, uint t) { r = a; t = b; }
  function row(uint[][] calldata a) internal returns (uint r) { r = a[0][1:3].length + a[0][1:3][0]; }
  function len(uint[] calldata a, uint i, uint j) internal returns (uint r) { r = a[i:j].length; }
  function pick(uint[] calldata a) internal returns (uint r) {
    uint[] calldata t = a[1:3]; r = t[1:][0] + a[1:][0]; }
  function dec(bytes calldata d) internal returns (uint r) { r = abi.decode(d[4:36], (uint)); }
  function decs(bytes calldata d) internal returns (uint r) {
    (uint a, uint b) = abi.decode(d[4:], (uint, uint)); r = a + b; }
  function copy(uint[] calldata a) internal { uint[] memory m = a[1:3]; xs = m; }
  function rowsCopy(uint[2][] calldata a) internal { uint[2][] memory m = a[1:3]; x = m[0][1]; }
  function sel(bytes calldata d) internal returns (bytes4 r) { r = bytes4(d[1:]); }
  function pw(uint a) external returns (uint) { return a ** a; }
}
/-- Inputs `MeasuredKnotCompare` lists as not run, and those that reach a reserve it
lacks. `Kept` marks failure data kept outside `try`. -/
def added : List Input := [
  ("sliceLength", coder, false, sol_raw!{ uint[] memory m = new uint[](4); x = len(m, 1, 2); }),
  ("sliceIndex", coder, false, sol_raw!{ uint[] memory m = new uint[](4); x = pick(m); }),
  ("sliceDecode", coder, false, sol_raw!{ bytes memory b = "abc"; x = dec(b); x = decs(b); }),
  ("sliceCopy", coder, false, sol_raw!{ uint[] memory m = new uint[](4); copy(m); }),
  ("sliceBase", coder, false, sol_raw!{ uint[][] memory y = new uint[][](1); x = row(y); }),
  ("sliceRows", coder, false, sol_raw!{ uint[2][] memory m = new uint[2][](4); rowsCopy(m); }),
  ("slicePrefix", coder, false, sol_raw!{ bytes memory b = "abcdef"; bytes4 c = sel(b); }),
  ("prefix", coder, false, sol_raw!{ bytes memory b = "abcdef"; bytes4 c = bytes4(b); c = bytes4(data); }),
  ("erc7201", coder, false, sol_raw!{ x = erc7201(str); }),
  ("signature", coder, false, sol_raw!{ uint a = 1; bytes memory b = abi.encodeWithSignature(str, a); }),
  ("reasonCall", coder, false, sol_raw!{ string memory r = "m"; require(ok, string.concat("a", r)); }),
  ("tupleTernary", coder, false, sol_raw!{ uint y; uint z; (rows[z ** 2][1], y) = ok ? two(1, 2) : ok ? two(3, 4) : two(4, 5); }),
  ("tupleOfTernary", coder, false, sol_raw!{ uint y; uint z; (rows[z ** 2][1], y) = ok ? (1, 2) : ok ? (3, 4) : (4, 5); }),
  ("tupleValue", coder, false, sol_raw!{ function(uint, uint) returns (uint, uint) f = two; uint y; uint z;
    (rows[z ** 2][1], y) = f(1, 2); (y, rows[z ** 2][1]) = (ok ? two : f)(1, 2); }),
  ("tupleDecl", coder, false, sol_raw!{ (uint a, uint b) = ok ? two(1,2) : x > 1 ? two(2,2) : two(3,1); }),
  ("pushOps", sample, false, sol_raw!{ unchecked { xs.push() += x * 2; xs.push() -= inc(1); xs.push() -= 1; xs.push() *= x; xs.push()−−; } }),
  ("receiveValue", payee, false, sol_raw!{ bool a; (a, ) = who.call{value: x}(""); }),
  ("receiveKept", payee, true, sol_raw!{ bool a; (a, ) = who.call{value: inc(x) ** 2}(""); }),
  ("powerTry", coder, false, sol_raw!{ try this.pw(1) { } catch { } }),
  ("powerKept", sample, true, sol_raw!{ x = x ** 3; x = 2 ** x; x = inc(x) ** inc(2); n = n ** 2; }),
  ("powerKeptPlaces", sample, true, sol_raw!{ xs[x ** 2] = ok ? x ** 2 : 1; ok = ok && x ** 2 > 1; require(ok, Bad(x ** x)); }),
  ("memoryKept", sample, true, sol_raw!{ function(uint) returns (P memory) g = mk; P memory q = g(2); }),
  ("decodeArrays", coder, false, sol_raw!{ bytes memory b = "a"; uint[][] memory y = abi.decode(b, (uint[][])); }),
  ("decodeStruct", coder, false, sol_raw!{ bytes memory b = "a"; Q memory y = abi.decode(b, (Q)); })]
/-- Encodings of nested types and of a custom error, slow to elaborate: run from
an inner scope only. -/
def encoded : List Input := [
  ("encodeArrays", coder, false, sol_raw!{ uint[][] memory y; bytes memory b = abi.encode(y); }),
  ("encodeStruct", coder, false, sol_raw!{ S memory y; bytes memory b = abi.encode(y); }),
  ("customKept", coder, true, sol_raw!{ revert Badb(data); })]

/-! ## The checks -/

-- The observer here, at the old rank, records what the old one records. The first
-- three entries, which are slow at this rank, are left out.
#guard (oldKnown.drop 3).all fun i => let (_, C, _, ss) := i
  (wrong (rankAt final) false i).filter (!["the knots differ", "the stopping run differs"].contains ·) == ascents final C false ss

-- **`repaired` passes every input**, old and new.
#guard failing (rank repaired) oldCorpus == []
#guard failing (rank repaired) oldKnown == []
#guard single.all fun (C, top, ss) => (wrong (rank repaired) top ("single", C, false, ss)).isEmpty
#guard failing (rank repaired) added == []
#guard failing (rank repaired) encoded [false] == []

/-! ### Each repair is needed

The lists name the failures among the inputs run here, from an inner scope: not among the
four ABI entries of `known`, the old corpus, `single` or `encoded`. -/

#guard stopping (rank { repaired with rewrites := false }) (oldKnown.drop 4 ++ added) ==
  ["requireReason", "selfRequireErr", "uncheckedPush", "tuplePlace", "tupleMember", "reasonCall",
    "tupleTernary", "tupleOfTernary", "tupleValue", "pushOps", "powerKeptPlaces"]
#guard stopping (rank { repaired with receive := false }) (oldKnown.drop 4 ++ added) ==
  ["receive", "receiveValue"]
#guard stopping (rank { repaired with builtins := false }) (oldKnown.drop 4 ++ added) ==
  ["slicePrefix", "prefix", "erc7201", "memoryKept"]

/-! ### ABI coding by a constant

From an inner scope, the constant 8192 pays for every input but the arrays of arrays. The report gives the
first callback that fails: for `known` without a reserve, for those two with it. -/

#guard stopping (rank (constant 8192)) (oldCorpus ++ oldKnown ++
    single.map (fun (C, _, ss) => ("single", C, false, ss)) ++ added ++ encoded) ==
  ["decodeArrays", "encodeArrays"]
/-- info:
encodeArray: hoist abi.encode(y) at ((0, (14, 14)), (0, (513, 2))) calls stmt RawStmt.whileLoop { inv := [], dec := none, unwind := none, brk := false, qinv := [] } (binop (BinOp.lt) (name "se5") (name "se1")) [RawStmt.decl (RawTy.named "… at ((0, (14, 14)), (0, (4494, 0)))
decodeArray: hoist #abiDecode(b, uint[], 0, 1) at ((0, (14, 14)), (0, (513, 5))) calls stmt RawStmt.whileLoop { inv := [], dec := none, unwind := none, brk := false, qinv := [] } (binop (BinOp.lt) (name "se5") (name "se4")) [RawStmt.decl (RawTy.named "… at ((0, (14, 14)), (0, (4498, 0)))
encodeBytes: hoist abi.encode(b) at ((0, (0, 0)), (0, (65, 2))) calls stmt RawStmt.whileLoop { inv := [], dec := none, unwind := none, brk := false, qinv := [] } (binop (BinOp.lt) (name "se6") (name "se2")) [RawStmt.assign (index (name… at ((0, (0, 0)), (0, (394, 0)))
decodeString: hoist #abiDecode(b, string, 0, 1) at ((0, (0, 0)), (0, (65, 5))) calls stmt RawStmt.whileLoop { inv := [], dec := none, unwind := none, brk := false, qinv := [] } (binop (BinOp.lt) (name "se5") (name "se3")) [RawStmt.assign (index (name… at ((0, (0, 0)), (0, (394, 0)))
decodeArrays: hoist #abiDecode(b, uint[][], 0, 1) at ((0, (10, 10)), (0, (8577, 5))) calls stmt RawStmt.whileLoop { inv := [], dec := none, unwind := none, brk := false, qinv := [] } (binop (BinOp.lt) (name "se8") (name "se6")) [RawStmt.decl (RawTy.named "… at ((0, (10, 10)), (0, (991249, 0)))
encodeArrays: hoist abi.encode(y) at ((0, (10, 10)), (0, (8577, 2))) calls stmt RawStmt.whileLoop { inv := [], dec := none, unwind := none, brk := false, qinv := [] } (binop (BinOp.lt) (name "se13") (name "se11")) [RawStmt.decl (RawTy.named… at ((0, (10, 10)), (0, (884751, 0)))
-/
#guard_msgs (whitespace := lax) in #eval show IO Unit from do
  for i in oldKnown.take 4 do IO.println s!"{i.1}: {first (rank (constant 0)) i}"
  for i in added ++ encoded do if ["decodeArrays", "encodeArrays"].contains i.1 then
    IO.println s!"{i.1}: {first (rank (constant 8192)) i}"

/-- One call, `abi.encode(y)`, in one contract and one scope; only the declared
type of `y`, which no rank sees, differs. -/
def typed : List Input := [
  ("depth1", bare, false, sol_raw!{ uint[] memory y; bytes memory b = abi.encode(y); }),
  ("depth2", bare, false, sol_raw!{ uint[][] memory y; bytes memory b = abi.encode(y); }),
  ("depth3", bare, false, sol_raw!{ uint[][][] memory y; bytes memory b = abi.encode(y); })]
/-- info:
8192 depth1: none
8192 depth2: hoist abi.encode(y) at ((0, (0, 0)), (0, (8257, 2))) calls stmt RawStmt.whileLoop { inv := [], dec := none, unwind := none, brk := false, qinv := [] } (binop (BinOp.lt) (name "se13") (name "se11")) [RawStmt.decl (RawTy.named… at ((0, (0, 0)), (0, (884751, 0)))
1048576 depth2: none
1048576 depth3: hoist abi.encode(y) at ((0, (0, 0)), (0, (1048641, 2))) calls stmt RawStmt.whileLoop { inv := [], dec := none, unwind := none, brk := false, qinv := [] } (binop (BinOp.lt) (name "se17") (name "se15")) [RawStmt.decl (RawTy.named… at ((0, (0, 0)), (0, (6241124368, 0)))
-/
#guard_msgs (whitespace := lax) in #eval show IO Unit from do
  for (n, i) in [2 ^ 13, 2 ^ 13, 2 ^ 20, 2 ^ 20].zip (typed.take 2 ++ typed.drop 1) do
    IO.println s!"{n} {i.1}: {first (rank (constant n)) i}"

end Solidity.Examples.ElabTotal.MeasuredKnotRepair
