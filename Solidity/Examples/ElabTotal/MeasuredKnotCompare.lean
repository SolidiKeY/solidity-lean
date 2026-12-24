import Solidity.Syntax.Elab.KnotV2
import Solidity.Syntax.Elab.MeasureV3
import Solidity.Syntax.Splice
import Solidity.Syntax.Contract

/-!
# The measured knot run beside the production knot

An execution experiment. It evaluates `elabStmtsP` (production) and
`elabStmtsPV2` (measured) at the rank `ElabV3.weightedRank C (candidate v C)` on
the `corpus` below, and compares success, the error, the printed program, the
final locals, the final counter and the callees elaborated.

**Nothing here is a proof.** Agreement on a corpus is evidence only: this module
proves no `RankDecreases`, no landed bound structure and no part of
`Goals.elabKernelTotal`, and `candidate` is a test candidate, not the final rank.

`candidate` starts from the landed `ElabV3.exprPotential`. Its reserves are
*meant* to meet the inequalities of `BuiltinBounds`, `CallTailBounds`,
`StmtBounds` and `CallBounds`; `reserves` evaluates at `sample` five premises
shaped like the landed ones, the loop costs adapted to this potential. Those structures take a potential in `Nat`, while the
variant that passes the corpus is a pair in `Nat × Nat`.

`initial`, `cheapCasts`, `freeCasts` and `final` are the four candidates tried:
three improvements after the first. The first three, and `final` without its
tie-break, stay as controls with the corpus entries they fail pinned.

**One failure of `final` remains** (`remaining`): a value call with all the gas,
`(bool b, ) = a.call{value: v}("")`, in a contract that declares `receive`. The
statement is not charged for the inlined `receive(v)` nor for the assignments of
`b` written after it. It is outside `corpus`, which `final` passes.
-/
namespace Solidity.Examples.ElabTotal.MeasuredKnotCompare

open Semantics ElabV2 ElabV3

/-! ## The candidate -/

/-- What distinguishes the candidates tried. -/
structure Variant where
  /-- The reserve of a cast to an integer type; `none` charges it as any other built-in. -/
  cast : Option Nat
  /-- Charge the self call of a `try` as the call it may inline. -/
  tryCall : Bool
  /-- Break ties between expressions by their nodes. -/
  nodes : Bool
  /-- Charge a statement rewritten to other statements for them, and an external
  call by raw selector, which inlines nothing, no more than a declared call. -/
  rewrites : Bool

/-- Statements pay constants only, and a cast costs as much as any built-in. -/
def initial : Variant := ⟨none, false, false, false⟩
/-- First improvement: a cast costs one, and a `try` pays for its call. -/
def cheapCasts : Variant := ⟨some 1, true, false, false⟩
/-- Second improvement: a cast is free, so that wrapping a signed operation at
any depth adds nothing, and nodes order a cast above its operand. -/
def freeCasts : Variant := ⟨some 0, true, true, false⟩
/-- Third and last improvement: the rewritten statements and the last arm of an
external dispatch, which only a run from an inner scope exposes. -/
def final : Variant := ⟨some 0, true, true, true⟩

/-- Reserves of the expression constructors. A declared function is cheaper than
any other callee, because a function value dispatches to declared functions; the
other callees and a power also pay for a dispatch chain over all of `C.funs`. -/
def weights (v : Variant) (C : Contract) (sc : ElabScope) : ExprWeights where
  atom := 1
  unary := 1
  binary
    | .and | .or => 64
    | .pow => 4096 + 64 * C.funs.length
    | _ => 4
  ternary := 64
  assignment := 16
  compound := fun _ => 256
  call f :=
    if sc.funs.any (·.1 == f) || (v.rewrites && f == "#selector") then 32
    else if f == "#sliceCopy" then 100000
    else match v.cast, castTy? f with
      | some n, some _ => n
      | _, _ => 64 * ElabCallHeight.cost f + 32 * C.funs.length
  named := 2
  tuple := 1

/-- A statement's own share. A compound assignment pays for the signed wrapper
of the assignment it is rewritten to. -/
def credit (v : Variant) (w : ExprWeights) : RawStmt → Nat
  | .opAssign op .. | .pushOpAssign op .. => w.compound op / 2
  | .requireErr .. | .requireMsg .. | .requireReason .. | .revertErr .. | .revertReason .. =>
    if v.rewrites then 16 else 2
  | _ => 2

/-- Growth allowed to a loop's body when the loop is lowered. -/
def loopBase : Nat := 64

/-- The largest expression of a statement plus the credits of its nested
statements, scaled per source loop: lowering a loop grows its body in
proportion, which no constant loop reserve covers. -/
def stmtPotential (v : Variant) (w : ExprWeights) (s : RawStmt) : Nat :=
  let roots : RawStmt → List RawExpr
    | .tryCall r g xs .. => (if v.tryCall then [.call g xs] else []) ++ r :: xs
    | t => statementCallExprs t
  exprPotentials w (s.flatMapDeep roots) +
    loopBase ^ ElabLoopMeasure.stmtCount s * (s.flatMapDeep fun t => [credit v w t]).sum

/-- **The test candidate**: the potential of `ElabV3.weightedRank`. -/
def candidate (v : Variant) (C : Contract) : Call → ElabScope → Nat × Nat
  | .hoist e, sc => (exprPotential (weights v C sc) e, if v.nodes then e.nodes else 0)
  | .stmt s, sc => (stmtPotential v (weights v C sc) s, 0)
  | .callRet f args .., sc => (exprPotential (weights v C sc) (.call f args) - 1, 0)

/-- The rank both the measured knot and the observer use. -/
abbrev rankAt (v : Variant) (C : Contract) := weightedRank C (candidate v C)

/-! ## Observing the callbacks -/

/-- A callback that does not decrease: the parent, the callback, both ranks. -/
def ascent (v : Variant) (C : Contract) (i j : Call) (sc sc' : ElabScope) : String :=
  let text : Call → String
    | .hoist e => s!"hoist {e.toStr}"
    | .stmt s => s!"stmt {((repr s).pretty 100000).replace "Solidity." ""}"
    | .callRet f xs .. => s!"callRet {f}({", ".intercalate (xs.map RawExpr.toStr)})"
  s!"{text i} at {rankAt v C i sc} calls {text j} at {rankAt v C j sc'}"

variable [FreshNames]

/-- The bodies `knotF` iterated without a cut. Every callback that does not
decrease is recorded in the memo under a key no callee has, or, with `stop`,
raised as the error. Fuel replaces the rank, which is what is under test. -/
def observe (v : Variant) (C : Contract) (stop : Bool) : Nat → Knot Call (Call.Res C)
  | 0, _ => throw "observer out of fuel"
  | n + 1, i => do
    let sc ← read
    knotF C (fun j => do
      let sc' ← read
      unless WellFoundedRelation.rel (rankAt v C j sc') (rankAt v C i sc) do
        if stop then throw (ascent v C i j sc sc')
        modifyThe CallMemo fun m => { m with starts := ("!" ++ ascent v C i j sc sc', 0) :: m.starts }
      observe v C stop n j) i

/-- An unprinted result, with the memo that holds the observer's records. -/
abbrev Result (C : Contract) := Except String ((SProg C × (ECtx × Nat)) × CallMemo)

/-- Run a block as `elabProgS` does, from an outermost or an inner scope. -/
def run (C : Contract) (top : Bool) (block : List RawStmt → ElabM (SProg C)) (ss : List RawStmt) :
    Result C := do
  let ss' ← freshenBlocks (C.vars.map (·.1)) [] ss
  (((block ss').run { funs := C.funs, top }).run ([], RawStmt.maxIdxs ss + 1)).run {}

def production (C : Contract) (top : Bool) := run C top (elabStmtsP C)
def measured (v : Variant) (C : Contract) (top : Bool) := run C top (elabStmtsPV2 (rankAt v C) C)
def observed (v : Variant) (C : Contract) (top stop : Bool) :=
  run C top (elabStmtsPWith C fun s => observe v C stop 10000 (.stmt s))

/-- What is compared: the error, or the program, the locals, the counter and the
callees elaborated. The keys matter: `trySelfBodyWith` and `receiveSelfBodyWith`
catch an error of the body they inline, and the printer does not show that body. -/
def printed {C : Contract} (r : Result C) : String :=
  match r with
  | .error e => s!"error: {e}"
  | .ok ((P, Γ, k), m) =>
    let callees := m.starts.filter (!·.1.startsWith "!")
    s!"{P.map fun s => s.s.toStr s.Γ.names} {Γ.map fun (x, t) => (x, reprStr t)} {k} {callees}"

/-- The callbacks that do not decrease in a run production accepts, or the first
one where it refuses. A callback under a body whose own error is caught leaves no
record; that body is dropped with or without the cut. -/
def ascents (v : Variant) (C : Contract) (top : Bool) (ss : List RawStmt) : List String :=
  match observed v C top false ss with
  | .ok (_, m) => (m.starts.filterMap fun (k, _) =>
      if k.startsWith "!" then some (k.drop 1) else none).reverse.eraseDups
  | .error e => match observed v C top true ss with
    | .error e' => if e' == e then [] else [e']
    | .ok _ => ["the stopping observer succeeds"]

/-! ## The corpus -/

/-- One contract with every callee shape the corpus calls. -/
def sample : Contract := contract!{
  struct P { uint a; bool b; }
  uint x; int s; uint8 n; int8 m; bool ok; address who;
  uint[] xs; mapping(uint => uint) mp; P p; P[] ps;
  error Bad(uint c);
  event Ev(uint c);
  function inc(uint a) internal returns (uint r) { r = a + 1; }
  function dbl(uint a) internal returns (uint) { return inc(inc(a)); }
  function two(uint a, uint b) internal returns (uint q, uint t) { q = a; t = b; }
  function sub2(uint a, uint b) internal returns (uint) { return a - b; }
  function fact(uint a) internal returns (uint) { if (a == 0) { return 1; } return a * fact(a - 1); }
  function mk(uint a) internal returns (P memory q) { q.a = a; }
  function find(uint a) internal returns (uint) {
    for (uint i = 0; i < 9; i++) { if (i == a) { return i; } if (i == 7) { continue; } x += 1; }
    return 0; }
  function ext(uint a) external returns (uint) { require(a > 0, "z"); x = a; return a; }
  function idm(int8 a) internal returns (int8) { return a; }
  modifier only(uint a) { require(a > 1); _; x = a; }
  function guarded(uint a) internal only(a) { x = 2; if (a > 3) { return; } x = 4; }
  function note(uint a) internal { x = a; }
}
/-- Named statement lists. Exactly the names starting with `err` are refused by
production (checked by `failures`), so a case cannot silently stop early. -/
def corpus : List (String × List RawStmt) := [
  ("assign", sol_raw!{ x = 1; x = x + 2 * x; s = -3; }),
  ("decl", sol_raw!{ uint a; uint b = 2; bool c = b > 1; a = b; }),
  ("storage", sol_raw!{ P storage q = p; q.a = 4; xs.push(3); xs.push(); xs[0] = 5; mp[x] = xs[0]; delete p; xs.pop(); }),
  ("memory", sol_raw!{ P memory q = P(1, true); uint[] memory ys = new uint[](3); ys[1] = q.a; ps.push(P(2, false)); }),
  ("pushref", sol_raw!{ P storage q = ps.push(); q.a = 1; uint y = xs.push(); xs.push() += 2; }),
  ("compound", sol_raw!{ x += 1; x -= 2; x *= 3; x /= 4; x %= 5; x &= 1; x |= 2; x ^= 3; x <<= 1; x >>= 1; }),
  ("narrow", sol_raw!{ n = n + 1; n += 2; m = m - 3 * m; uint8 z = n; z -= n; }),
  ("signed", sol_raw!{ s += 1; s = s * -2; m += 1; m -= 2; m = -m; m = m + m * m; }),
  ("unchecked", sol_raw!{ unchecked { x = x + 1; m += 1; m -= -1; s = s - 1; m = m * m + m; n -= 1; } }),
  ("checked", sol_raw!{ checked { x = x + 1; n = n * n; } ignoringOverflow { x += 1; } }),
  ("incdec", sol_raw!{ x++; ++x; xs[x++] = x++ + 1; uint a = x−−; }),
  ("ite", sol_raw!{ if (x > 1) { x = 2; } else if (x == 0) { x = 3; } else { x = 4; } { uint z = 1; x = z; } }),
  ("lazy", sol_raw!{ ok = ok || inc(1) > 2 && ok; if (ok && xs[inc(0)] > 1) { x = 1; } }),
  ("ternary", sol_raw!{ x = ok ? inc(1) : dbl(2); x = x > 1 ? x++ : 3; }),
  ("power", sol_raw!{ x = x ** 3; x = 2 ** x; x = inc(x) ** inc(2); }),
  ("nestedAssign", sol_raw!{ uint a; x = (a = 3) + (a += 2); }),
  ("fail", sol_raw!{ require(x > 1); require(ok, "no"); assert(inc(x) > 1); require(ok, Bad(x + 1)); if (ok) { revert Bad(1); } emit Ev(inc(1)); revert("m"); }),
  ("while", sol_raw!{ while (x < 3) { x++; if (x == 2) { continue; } if (x == 9) { break; } x += 1; } while (x++ < 3) { x = 1; } }),
  ("for", sol_raw!{ for (uint i = 0; i < 3; i++) { for (uint j = 0; j < i; j++) { if (j == 1) { break; } if (j == 2) { continue; } x += j; } } }),
  ("do", sol_raw!{ do { x += 1; if (x > 3) { break; } x += 2; } while (x < 9); }),
  ("internal", sol_raw!{ uint a = inc(1); x = dbl(a) + inc(a); note(a); x = fact(3); x = find(4); inc(2); }),
  ("memcall", sol_raw!{ P memory q = mk(3); x = mk(1).a; q = mk(2); }),
  ("tuple", sol_raw!{ (uint a, uint b) = two(1, 2); (a, b) = (b, a); (x, ) = two(a, inc(b)); (a, b) = (inc(1), 3); }),
  ("named", sol_raw!{ x = sub2({b: 1, a: x}); P memory q = P({b: true, a: 1}); }),
  ("fnvalue", sol_raw!{ function(uint) returns (uint) f = inc; x = f(3); f = ok ? inc : dbl; uint y = f(f(1)); }),
  ("fnexternal", sol_raw!{ function(uint) external returns (uint) f = this.ext; x = f(3); }),
  ("external", sol_raw!{ x = this.ext(2); uint y = this.ext(inc(2)); }),
  ("send", sol_raw!{ who.transfer(1); bool a = who.send(2); (bool b, ) = who.call{value: 1}(""); }),
  ("tryOther", sol_raw!{ try I(who).ping(inc(1)) returns (uint v) { x = v; } catch { x = 1; } }),
  ("try", sol_raw!{ try this.ext(inc(1)) returns (uint v) { x = v; } catch Error(string memory r) { x = 1; } catch Panic(uint c) { x = c; } catch (bytes memory d) { x = 2; } }),
  ("hash", sol_raw!{ uint a = 1; bytes32 h = keccak256(abi.encode(a)); h = sha256("ab"); }),
  ("packed", sol_raw!{ uint8 q = 1; bool t = true; bytes32 h = keccak256(abi.encodePacked(q, t)); }),
  ("encSelector", sol_raw!{ uint a = 1; bytes memory b = abi.encodeWithSelector(0x12345678, a); }),
  ("encSignature", sol_raw!{ uint a = 1; bytes memory b = abi.encodeWithSignature("f(uint256)", a); }),
  ("encCall", sol_raw!{ bytes memory b = abi.encodeCall(this.ext, (x)); }),
  ("decode", sol_raw!{ (uint a, bool c) = abi.decode(abi.encode(1, true), (uint, bool)); uint z = abi.decode(abi.encode(2), (uint)); }),
  ("erc7201", sol_raw!{ x = erc7201("a.b"); }),
  ("slice", sol_raw!{ bytes memory b = "abcdef"; bytes memory c = b[1:3]; }),
  ("builtin", sol_raw!{ x = addmod(x, inc(1), 3);  uint8 q = uint8(inc(x)); x = xs.length; }),
  ("array", sol_raw!{ uint[3] memory a = [uint(1), inc(2), 3]; x = a[1]; bytes memory b = "abc"; bytes1 c = b[1]; }),
  ("fnmem", sol_raw!{ function(uint) returns (P memory) f = mk; P memory q = f(2); }),
  ("fntuple", sol_raw!{ function(uint, uint) returns (uint, uint) f = two; (uint a, uint b) = f(2, 3); }),
  ("fnpick", sol_raw!{ x = (ok ? inc : dbl)(2); }),
  ("modifier", sol_raw!{ guarded(2); }),
  ("nestedloops", sol_raw!{ while (x < 3) { for (uint i = 0; i < 2; i++) { do { x = x ** 2; if (x == 1) { break; } if (x == 4) { continue; } x += 1; } while (x < 5); if (i == 1) { break; } x = inc(x); } if (x == 8) { continue; } x += 1; } }),
  ("loopspec", sol_raw!{ /// @custom:key invariant x <= 3
    /// @custom:key decreases 3 - x
    while (x < 3) { x++; } }),
  ("deepSigned", sol_raw!{ unchecked { s = ((((((((s - 1) * s - 1) * s - 1) * s - 1) * s - 1) * s - 1) * s - 1) * s - 1) * s; m += ((((m - 1) * m - 1) * m - 1) * m - 1) * m; } }),
  ("deepCalls", sol_raw!{ unchecked { m = idm(idm(m - 1) - idm(m * idm(m - 2))); uint8 z = uint8(inc(uint8(inc(x)))); } }),
  ("errName", sol_raw!{ x = missing; }),
  ("errType", sol_raw!{ x = true; }),
  ("errArity", sol_raw!{ x = inc(1, 2); }),
  ("errNested", sol_raw!{ if (ok) { x = inc(who.foo); } })]

/-- A larger dispatch: the sample with forty more candidates of one type. -/
def wide : Contract := { sample with funs := sample.funs ++ (List.range 40).map fun i =>
  (s!"pad{i}", { params := [("a", .prim .uint)], rets := [("r", .prim .uint)],
                 body := [.assign (.name "r") (.binop .add (.name "a") (.num i))] }) }

/-! ## The checks -/

/-- Five reserve premises, evaluated: the power body and the slice copy
with their loops, the signed compound rewrite, the array and lazy writes. -/
def reserves (v : Variant) (C : Contract) : List Bool :=
  let w := weights v C { funs := C.funs }
  [loopBase * 10 + powerBodyPotentialBudget w < w.binary .pow,
   loopBase ^ 2 * 10 < w.call "#sliceCopy",
   w.assignment + (w.call (tyName .int 8) + max (w.binary .addW) (w.binary .subW) +
     w.call "uint" + w.atom) < w.compound .addW,
   w.unary + w.atom < w.call "#array",
   w.unary + w.atom < w.binary .and]

#guard (reserves final sample).all id
#guard (reserves final wide).all id
-- The first candidate already breaks the signed compound premise.
#guard reserves initial sample == [true, true, false, true, true]

/-- Entries with a callback that does not decrease. -/
def ascending (v : Variant) (top : Bool) : List String :=
  corpus.filterMap fun (n, ss) => if (ascents v sample top ss).isEmpty then none else some n

/-- Everything wrong at `v`: a difference with its ascending callbacks, an ascent
without a difference, an observer unlike production, an unexpected outcome. -/
def failures (v : Variant) (top : Bool) : List String :=
  corpus.flatMap fun (n, ss) =>
    let p := production sample top ss
    let text := printed p
    (if text == printed (measured v sample top ss) then [] else [s!"{n}: the knots differ"]) ++
    (if text == printed (observed v sample top false ss) then [] else [s!"{n}: the observer differs"]) ++
    (if p.isOk == !n.startsWith "err" then [] else [s!"{n}: unexpected {text}"]) ++
    (ascents v sample top ss).map (s!"{n}: {·}")

/-- **The comparison**: an error unless `failures` is empty; otherwise the time
of each knot, elaboration alone, summed over two runs in either order. -/
def compareKnots (v : Variant) : IO Unit := do
  for top in [true, false] do
    let bad := failures v top
    unless bad.isEmpty do throw <| IO.userError ("\n".intercalate bad)
  let time (f : Unit → Bool) : IO Nat := do
    let start ← IO.monoNanosNow
    let r ← IO.mkRef (f ())
    discard r.get
    pure ((← IO.monoNanosNow) - start)
  let mut total := (0, 0)
  for i in List.range 2 do
    for (n, ss) in corpus do
      let old := time fun _ => (production sample true ss).isOk
      let new := time fun _ => (measured v sample true ss).isOk
      let (a, b) ← if i % 2 == 0 then (do let a ← old; pure (a, ← new)) else
        (do let b ← new; pure (← old, b))
      total := (total.1 + a, total.2 + b)
      if i == 1 then IO.println s!"{n}: production {a / 1000} us, measured {b / 1000} us"
  IO.println s!"two runs: production {total.1 / 1000} us, measured {total.2 / 1000} us"

#eval compareKnots final

/-! ## Controls

What each earlier candidate fails, from an inner scope: from an outermost one a
branch already lowers the scope component and hides the last two of `freeCasts`. -/

#guard ascending initial false == ["unchecked", "fail", "fnexternal", "external", "hash", "packed",
  "encSelector", "encCall", "deepSigned", "deepCalls"]
#guard ascending cheapCasts false == ["unchecked", "fail", "fnexternal", "deepSigned", "deepCalls"]
#guard ascending freeCasts false == ["fail", "fnexternal"]
#guard ascending freeCasts true == []
-- With free casts and no tie-break, a cast of a call ascends to the call.
#guard ascending { final with nodes := false } false ==
  ["unchecked", "builtin", "deepSigned", "deepCalls"]

/-- The measured knot refuses with the cut's empty error exactly there. -/
def cutRefuses (v : Variant) (top : Bool) (ss : List RawStmt) : Bool :=
  (production sample top ss).isOk && printed (measured v sample top ss) == "error: "

/-- info: ["stmt RawStmt.tryCall (RawExpr.env (EnvKey.selfAddress)) \"ext\" [RawExpr.num 1] [] [] [] none [] [] at ((1, (11, 11)), (3, 0)) calls callRet ext(1) at ((1, (11, 11)), (32, 0))"] -/
#guard_msgs (whitespace := lax) in #eval ascents initial sample true (sol_raw!{ try this.ext(1) { } catch { } })
#guard cutRefuses cheapCasts true (sol_raw!{ unchecked { s = s - 1; } })
/-- info: ["stmt RawStmt.assign (RawExpr.name \"s\") (RawExpr.binop (BinOp.subW) (RawExpr.name \"s\") (RawExpr.num 1)) at ((0, (11, 11)), (7, 0)) calls hoist int(uint(s) -% 1) at ((0, (11, 11)), (7, 0))"] -/
#guard_msgs (whitespace := lax) in #eval ascents cheapCasts sample true (sol_raw!{ unchecked { s = s - 1; } })
#guard cutRefuses freeCasts false (sol_raw!{ require(ok, Bad(x + 1)); })
/-- info: ["stmt RawStmt.requireErr (RawExpr.name \"ok\") \"Bad\" [RawExpr.binop (BinOp.add) (RawExpr.name \"x\") (RawExpr.num 1)] at ((0, (11, 11)), (7, 0)) calls stmt RawStmt.eval [RawExpr.binop (BinOp.add) (RawExpr.name \"x\") (RawExpr.num 1)] at ((0, (11, 11)), (7, 0))"] -/
#guard_msgs (whitespace := lax) in #eval ascents freeCasts sample false (sol_raw!{ require(ok, Bad(x + 1)); })

/-- The sample with a `receive`, which a value call may run. -/
def payee : Contract := { sample with funs := sample.funs ++
  [("receive", { params := [], body := [.assign (.name "x") (.num 1)], payable := true })] }

/-- **The remaining failure of `final`.** -/
def remaining : List RawStmt := sol_raw!{ (bool b, ) = who.call{value: 1}(""); }
#guard let p := production payee true remaining
  p.isOk && printed p != printed (measured final payee true remaining) &&
    (ascents final payee true remaining).length == 3
/-- info: ["stmt RawStmt.send (some (RawTy.named \"bool\")) (RawExpr.name \"b\") (RawExpr.name \"who\") (RawExpr.num 1) true at ((1, (12, 12)), (3, 0)) calls callRet receive(1) at ((1, (12, 12)), (32, 0))",
  "stmt RawStmt.send (some (RawTy.named \"bool\")) (RawExpr.name \"b\") (RawExpr.name \"who\") (RawExpr.num 1) true at ((1, (12, 12)), (3, 0)) calls stmt RawStmt.assign (RawExpr.name \"b\") (RawExpr.bool true) at ((1, (12, 12)), (3, 0))",
  "stmt RawStmt.send (some (RawTy.named \"bool\")) (RawExpr.name \"b\") (RawExpr.name \"who\") (RawExpr.num 1) true at ((1, (12, 12)), (3, 0)) calls stmt RawStmt.assign (RawExpr.name \"b\") (RawExpr.bool false) at ((1, (12, 12)), (3, 0))"] -/
#guard_msgs (whitespace := lax) in #eval ascents final payee true remaining

-- Under `try this.f()` the cut does not surface: the measured knot succeeds
-- without the callee's body, so a wrong rank would change a result silently.
#guard let ss := sol_raw!{ try this.ext(1) { } catch { } }
  (measured initial sample true ss).isOk &&
    printed (production sample true ss) != printed (measured initial sample true ss)

/-- Costly entries, run once each: both kinds of function value over the larger
contract, and `ecrecover`, whose encoded input is written word by word. -/
def heavy : List (Contract × List RawStmt) := [
  (wide, sol_raw!{ function(uint) returns (uint) f = inc; x = f(3);
    function(uint) external returns (uint) g = this.ext; x = g(3); }),
  (sample, sol_raw!{ who = ecrecover(bytes32(3), 27, bytes32(1), bytes32(2)); })]
#guard heavy.all fun (C, ss) =>
  let p := production C false ss
  p.isOk && (ascents final C false ss).isEmpty && printed p == printed (measured final C false ss)

end Solidity.Examples.ElabTotal.MeasuredKnotCompare
