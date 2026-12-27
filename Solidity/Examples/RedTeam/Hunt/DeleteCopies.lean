import Solidity.Examples.RedTeam.Source.Run
import Solidity.Frontend.Static.WellFormedCheck
import Solidity.Lowering.P9.InferenceCuts
import Solidity.Semantics.Run
import Solidity.Syntax.Splice

/-!
# Hunt: delete, copies and aliasing

solc is the pinned 0.8.38 (`1835d247`), legacy and via-IR, optimizer off and on, its code run on
`@ethereumjs/evm` (Cancun).  In `TypedRuns` the builds
return the fields as the digits of one number and the `require`s check field by field, except in
`push_value_fresh`, which records a known difference; `SourceRuns` compares the numbers.

## Finding: a memory struct that holds a mapping is "copied" to storage (`MappingCopy`)

**Claim.** The Source elaborator accepts a program only with solc's meaning, or refuses it.

**Culprit.** `Solidity/Source/Infer.lean:254`: an assignment is checked for mappings
(`assignRefused`) on its implicit-conversion branch only; the branch of `STy.copiesTo`, and its rule
`Typed.assignCopy` (`Solidity/Source/ExpressionTyping.lean:727`), have no such premise.  Nor does
`StmtD.declVar` (`Solidity/Source/Typing.lean:127`) refuse `M memory k;`.  `Env.structFields` has no
memory fields for such a struct, so its memory object has none and the copy writes nothing.

**Outside source.** solc refuses the declaration (TypeError 4061): "Type struct T.M memory is only
valid in storage because it contains a (nested) mapping."

**Witness.** For `s.n = 4; M memory k; s = k; return s.n;`: `well_formed` and `accepted` (the unit
passes both checks), `body_eq` (the body the elaborator returns) and `copy_writes_nothing` (`s.n`,
the one member read, is still `4`, although `k` was never written).  With a mapping one struct deeper the copy is partial:
it resets `s.z` and keeps `s.i.n` (`partialCopy`, whole transactions from the text).  solc refuses
every memory variable of such a type, so no program it accepts has this copy; no theorem is refuted.

**Suggested fix.** Require in `Typed.assignCopy` what `Typed.assign` requires (`assignRefused`), and
refuse a memory declaration whose type holds a mapping.  Only local declarations were tried here,
not parameters or returns of such a type.

## The eight attacks

`TypedRuns` runs `sol[D]{ … }` from the fresh storage: `struct_with_mapping` (1), `array_regrown`
(2), `one_element` (3), `memory_alias` (4), `shorter_longer` (5), `onto_itself` (6), `dangling` (7),
`shared_structs` (8).  The `#guard_msgs` are refusals, which solc makes too except for the recursive
struct.  `SourceRuns` runs programs of the same eight kinds as text through the Source semantics,
which has no `push` or `pop`.  These are checks of the programs written here, not laws.

**Limit, already recorded.** `push(v)` over a slot written through a dangling pointer lays `v` on a
fresh slot, and solc copies over the old one (`docs/feature-work/roadmap-decisions-impact.md`, 2.11;
`arrayPush` in `docs/feature-work/roadmap-g03-ledger.md`): `push_value_fresh`.  The empty `push()`
is in `Solidity/Examples/Tactics/StorageDangling.lean`.

**Refused.** A copy whose source lies inside its target needs a recursive struct
(`root = root.kids[0]`, which solc copies in place, member by member).  `contract!{ … }` refuses the
struct.  Source accepts the struct and the copy but refuses `new N[](k)`, the way to fill `kids`
without `push`: no run of an overlapping copy was found, which is not a proof that there is none.
The separate graph-storage model does have such copies and reads the source before it writes
(`copyAt`, `docs/feature-work/recursive-types.md`; `Solidity/Examples/RecursiveCopy.lean`).
-/

namespace Solidity.HuntDeleteCopies

namespace MappingCopy

open Solidity.Source Solidity.Source.Examples Solidity.Source.SemanticsExamples
open Solidity.Lowering.P9 Solidity.Examples.RedTeam.Source

def simple (e : Syn .simple) : Syn (.item .body) := .stmtItem (.simpleStmt e)
def assign (l r : Syn .expr) : Syn (.item .body) := simple (.exprStmt (.assign .assign l r))
def structM : Syn .typeName := .userType ⟨"M", []⟩

/-- `function f() public returns (uint) { s.n = 4; M memory k; s = k; return s.n; }` -/
def function : Syn (.part false) :=
  .function (.ident "f") .nil (some .pub) none .nil false none
    (.cons (.param u256 none none) .nil)
    (.some (.block (.cons (assign (.member (.ident "s") "n") (.lit (.num (.dec 4 0 0))))
      (.cons (simple (.declVar (.varDecl structM (some .memory) "k") .none))
      (.cons (assign (.ident "s") (.ident "k"))
      (.cons (.stmtItem (.returnStmt (.some (.member (.ident "s") "n")))) .nil))))))

/-- `contract T { struct M { uint n; mapping(uint => uint) m; } M s; … }` -/
def unit : Syn .unit := .unit (.cons (.contract false "T" .none .nil
  (.cons (.struct "M" (.structMember u256 "n") (.cons (.structMember
    (.mapping (.elem (.int false 256 (by decide)) (by decide)) none u256 none) "m") .nil))
  (.cons (.stateVar structM none none none false "s" .none) (.cons function .nil)))) .nil)

def res : Resolution := resolveUnit { pipeline := .viaIR } unit
def decl : Decl := ⟨.function, "f", some "T", false, function⟩
def frame : Frame := (decl.frame? res.env).get (by rfl)
def inferred := (ItemsD.infer (frame.ctx res.env decl.scope) frame.locals frame.body).get (by rfl)
def body : RBody res.env := RBody.ofDerivation frame inferred.2 []

theorem frame_eq : decl.frame? res.env = some frame := rfl
theorem inferred_eq :
    ItemsD.infer (frame.ctx res.env decl.scope) frame.locals frame.body = some inferred := rfl
theorem invs_eq : decl.modInvs.invList = [] := by
  rw [show decl.modInvs = .nil from rfl, Syn.invList]

theorem body_some : (elabBody res.env decl).isSome = true :=
  InferenceCuts.body_some res.env decl frame frame_eq (by rw [inferred_eq]; rfl) invs_eq

/-- Actual: the elaborator accepts the unit.  Expected: a refusal, as solc's. -/
theorem accepted : (elaborate res).isSome = true := by
  have hb : (elabBaseArgs res.env "T").isSome = true := InferenceCuts.base_some res.env "T"
    (by rw [show res.env.inheritOf "T" = .nil from rfl, Syn.inheritList]) rfl
  have h : elaborates res.env = true := by
    change (((elabBody res.env decl).isSome && true) && true &&
      ((elabBaseArgs res.env "T").isSome && true)) = true
    rw [body_some, hb]
    rfl
  simp only [elaborate, h, ↓reduceIte, Option.isSome_some]

/-- The body the elaborator returns for `f`. -/
theorem body_eq : (progOf res.env).body decl = some body := by
  have hm : (elabMods res.env decl frame decl.modInvs.invList).map Subtype.val = some [] := by
    rw [invs_eq, elabMods]
    rfl
  simp only [progOf, elabBody, frame_eq, inferred_eq]
  cases he : elabMods res.env decl frame decl.modInvs.invList with
  | none => rw [he] at hm; cases hm
  | some v =>
    obtain ⟨ms, hms⟩ := v
    simp only [he, Option.map_some, Option.some.injEq] at hm
    subst ms
    rfl

def glob : Glob res.env := ⟨progOf res.env, .viaIR, toyFixed, fun _ => w 0, fun _ _ => false,
  fun _ => .answer (.success []), w 0⟩
def fr : Fr := { this := addr 1, sender := addr 7, value := w 0, static := false, contract := "T" }

/-- `f` from the initial state: the value it returns, then what `s.n` holds. -/
def returned : Except Halt (Int × Nat) :=
  (runAt (fun n => do
    match ← runMods glob fr n body [] (.cons (intWrap IntTy.u256 0) .nil) with
    | .cons (.int x _) .nil => pure (x, ← readLen fr ⟨⟨some "T", "s"⟩, [.field 0]⟩)
    | _ => EM.halt (.stuck "result")) (s0 : St res.env) 40).1

/-- Actual: after `s = k` the member `n` is still `4`.  `k` was never written, so a copy of a
default `M` would leave `0`. -/
theorem copy_writes_nothing : returned = .ok (4, 4) := by rfl

/-- The static checker's predicate holds of the unit too. -/
theorem well_formed : WellFormed res :=
  Solidity.Frontend.Static.wellFormed_iff.mp (by decide +kernel)

/-- `s.i.n = 4; s.z = 5; W memory k; s = k;` with the mapping in the member `i`. -/
def partialCopy : String := "contract T {
  struct M { uint n; mapping(uint => uint) m; }
  struct W { M i; uint z; }
  W s;
  function f() public returns (uint) {
    s.i.n = 4; s.z = 5; W memory k; s = k; return s.i.n; }
  function z() public returns (uint) { return s.z; } }"

-- solc: TypeError 4061.  Actual: `i.n` is still `4`, and then `z` is `0`.
#guard run .legacy partialCopy "T" [⟨"f()", 0, []⟩, ⟨"z()", 0, []⟩] ==
  some [.success [], ret 4, ret 0]
#guard run .viaIR partialCopy "T" [⟨"f()", 0, []⟩, ⟨"z()", 0, []⟩] ==
  some [.success [], ret 4, ret 0]

end MappingCopy

namespace TypedRuns

def D : Contract := contract!{
  struct M { uint n; mapping(uint => uint) m; uint[] xs; }
  struct P { uint x; uint y; }
  struct Q { P p; uint[] xs; uint z; }
  M ms; M mt; M[] mss; uint[] a; uint[] b; P[] ps; P[] pe; P s1; P s2; Q q1; Q q2;
  uint[][] aa; uint[][] bb; P[][] pp; mapping(uint => uint)[] ma; uint[3] fx; uint[4] f4;
  mapping(uint => uint) mq; }

/-- How a program ends from the fresh storage: `none` when it completes. -/
def halt {Γ : Ctx} (P : Prog D [] Γ) : Option THalt :=
  (Prog.run (State.ofStorage (Storage.init D)) P).halt?

/-- (1) `delete` of a struct, or of an array of structs, resets every member but a mapping
(for `xs` only the length is read here; `SourceRuns.f1` reads an old element after regrowth). -/
theorem struct_with_mapping :
    halt (sol[D]{ ms.n = 1; ms.m[3] = 7; ms.xs.push(9); delete ms;
      require(ms.n == 0 && ms.m[3] == 7 && ms.xs.length == 0); }) = none ∧
    halt (sol[D]{ mss.push(); mss[0].m[1] = 4; mss[0].n = 3; mss[0].xs.push(8); delete mss;
      mss.push(); require(mss[0].m[1] == 4 && mss[0].n == 0 && mss[0].xs.length == 0); }) = none ∧
    halt (sol[D]{ ms.m[3] = 4; ms.n = 2; mapping(uint => uint) storage m = ms.m; delete ms;
      m[5] = 6; require(m[3] == 4 && ms.m[5] == 6 && ms.n == 0); }) = none := by
  decide +kernel

/-- (2) `delete` of a dynamic array clears its elements, so a later growth reads zeros. -/
theorem array_regrown :
    halt (sol[D]{ a.push(1); a.push(2); a.push(3); delete a; a.push(); a.push(5); a.push();
      require(a.length == 3 && a[0] == 0 && a[1] == 5 && a[2] == 0); }) = none ∧
    halt (sol[D]{ uint[] storage p = a; a = new uint[](3); a[0] = 1; delete a;
      uint l = p.length; a = new uint[](2);
      require(l == 0 && p.length == 2 && a[0] == 0 && a[1] == 0); }) = none := by
  decide +kernel

/-- (3) `delete a[i]` resets one element and keeps the length; past the end it reverts (solc:
`Panic(0x32)`). -/
theorem one_element :
    halt (sol[D]{ a.push(1); a.push(2); a.push(3); delete a[1];
      require(a.length == 3 && a[0] == 1 && a[1] == 0 && a[2] == 3); }) = none ∧
    halt (sol[D]{ aa.push(); aa.push(); aa[0].push(4); aa[1].push(5); delete aa[0]; aa[0].push();
      require(aa.length == 2 && aa[0].length == 1 && aa[0][0] == 0 && aa[1][0] == 5); }) = none ∧
    halt (sol[D]{ a.push(1); delete a[1]; }) = some .revert := by
  decide +kernel

/-- (4) `delete` of a memory reference binds it to a fresh object; an alias keeps the old one.
`delete` of a word member writes the shared object. -/
theorem memory_alias :
    halt (sol[D]{ P memory m = P(1,2); P memory k = m; delete m; m.x = 5;
      require(m.x == 5 && m.y == 0 && k.x == 1 && k.y == 2); }) = none ∧
    halt (sol[D]{ Q memory q; q.p.x = 3; P memory k = q.p; delete q.p; q.p.y = 4;
      require(q.p.x == 0 && q.p.y == 4 && k.x == 3 && k.y == 0); }) = none ∧
    halt (sol[D]{ P[] memory m = new P[](2); m[0].x = 3; P memory k = m[0]; delete m[0];
      m[0].y = 6; P[] memory l = m; delete m;
      require(m.length == 0 && l.length == 2 && l[0].y == 6 && k.x == 3 && k.y == 0); }) = none ∧
    halt (sol[D]{ P memory m = P(1,2); P memory k = m; delete m.x;
      require(m.x == 0 && m.y == 2 && k.x == 0 && k.y == 2); }) = none := by
  decide +kernel

/-- (5) A copy takes the source's length and clears the old elements past it, nested ones too. -/
theorem shorter_longer :
    halt (sol[D]{ a.push(1); a.push(2); a.push(3); b.push(8); b = a; a[0] = 9;
      require(b.length == 3 && b[0] == 1 && b[1] == 2 && b[2] == 3); }) = none ∧
    halt (sol[D]{ a.push(1); b.push(7); b.push(8); b.push(9); b = a; b.push(); b.push();
      require(b.length == 3 && b[0] == 1 && b[1] == 0 && b[2] == 0); }) = none ∧
    halt (sol[D]{ aa.push(); aa[0].push(1); bb.push(); bb.push(); bb[0].push(5); bb[0].push(6);
      bb[1].push(7); bb = aa; bb.push(); bb[0].push(); bb[1].push();
      require(bb.length == 2 && bb[0].length == 2 && bb[0][0] == 1 &&
        bb[0][1] == 0 && bb[1][0] == 0); }) = none ∧
    halt (sol[D]{ fx = [uint(1),2,3]; f4 = [uint(9),9,9,9]; f4 = fx;
      require(f4[0] == 1 && f4[1] == 2 && f4[2] == 3 && f4[3] == 0); }) = none := by
  decide +kernel

/-- (6) A copy onto itself through a pointer changes nothing. -/
theorem onto_itself :
    halt (sol[D]{ a.push(1); a.push(2); uint[] storage p = a; a = p;
      require(a.length == 2 && a[0] == 1 && a[1] == 2); }) = none ∧
    halt (sol[D]{ q1.p.x = 1; q1.xs.push(2); q1.z = 3; Q storage p = q1; q1 = p;
      require(q1.p.x == 1 && q1.xs.length == 1 && q1.xs[0] == 2 && q1.z == 3); }) = none ∧
    halt (sol[D]{ ps.push(P(1,2)); ps.push(P(3,4)); P storage p = ps[1]; ps[0] = p; p.x = 7;
      ps[1] = ps[1];
      require(ps[0].x == 3 && ps[0].y == 4 && ps[1].x == 7 && ps[1].y == 4); }) = none := by
  decide +kernel

/-- (7) `pop` and `delete` clear the slots a pointer still names, except mapping entries; what is
written through the pointer afterwards is there again after `push()`, and a shorter copy does not
clear it. -/
theorem dangling :
    halt (sol[D]{ ps.push(P(1,2)); P storage p = ps[0]; ps.pop(); p.x = 5; ps.push();
      require(ps.length == 1 && ps[0].x == 5 && ps[0].y == 0); }) = none ∧
    halt (sol[D]{ ps.push(P(1,2)); P storage p = ps[0]; delete ps; uint r = p.x; p.y = 6;
      ps.push(); require(r == 0 && ps[0].x == 0 && ps[0].y == 6); }) = none ∧
    halt (sol[D]{ ps.push(P(1,2)); ps.push(P(3,4)); P storage p = ps[1]; delete ps; p.x = 8;
      ps.push(); ps = pe; ps.push(); ps.push(); require(ps[1].x == 8 && ps[0].x == 0); }) = none ∧
    halt (sol[D]{ pp.push(); pp[0].push(P(1,1)); P storage p = pp[0][0]; pp[0].pop(); p.x = 7;
      pp[0] = pe; pp[0].push();
      require(pp[0].length == 1 && pp[0][0].x == 7 && pp[0][0].y == 0); }) = none ∧
    halt (sol[D]{ ma.push(); ma[0][1] = 6; ma.pop(); ma.push(); require(ma[0][1] == 6); })
      = none := by
  decide +kernel

/-- The recorded limit: solc leaves `7` here, the model `0`. -/
theorem push_value_fresh :
    halt (sol[D]{ pp.push(); pp[0].push(P(1,1)); P storage p = pp[0][0]; pp.pop(); p.x = 7;
      pp.push(pe); pp[0].push(); require(pp[0][0].x == 0); }) = none := by
  decide +kernel

/-- (8) Memory structs are shared by assignment and as members; storage copies are separate. -/
theorem shared_structs :
    halt (sol[D]{ P memory m = P(1,2); P memory k = m; s1 = m; k.x = 7; s2 = k;
      require(s1.x == 1 && s1.y == 2 && s2.x == 7 && s2.y == 2); }) = none ∧
    halt (sol[D]{ s1 = P(1,2); P memory m = s1; P memory k = m; s1.x = 9; k.y = 5;
      require(m.x == 1 && m.y == 5 && s1.x == 9 && s1.y == 2); }) = none ∧
    halt (sol[D]{ Q memory m; P memory k = P(1,2); m.p = k; q1 = m; k.x = 6; q2 = m; m = q1;
      require(q1.p.x == 1 && q2.p.x == 6 && m.p.x == 1 && k.x == 6); }) = none ∧
    halt (sol[D]{ P memory k = P(1,2); uint[] memory m = new uint[](1); Q memory q = Q(k, m, 3);
      k.x = 9; m[0] = 8; require(q.p.x == 9 && q.xs[0] == 8 && q.z == 3); }) = none := by
  decide +kernel

/-- error: Solidity elaboration failed: a storage copy of a type that holds a mapping -/
#guard_msgs in example := sol[D]{ ms = mt; }

/-- error: Solidity elaboration failed: a M in memory: it holds a mapping -/
#guard_msgs in example := sol[D]{ M memory m; }

/-- error: Solidity elaboration failed: a mapping cannot be deleted -/
#guard_msgs in example := sol[D]{ delete mq; }

/-- error: Solidity elaboration failed: `delete` on a storage pointer -/
#guard_msgs in example := sol[D]{ uint[] storage p = a; delete p; }

-- solc accepts a recursive struct; `contract!` has none, so this way to a copy whose source lies
-- strictly inside its target is closed.
/-- error: struct N contains itself: no struct of the table does (`structDef_rank_lt`) -/
#guard_msgs in example : Contract := contract!{ struct N { uint v; N[] kids; } N root; }

end TypedRuns

namespace SourceRuns

open Solidity.Examples.RedTeam.Source

def src : String := "contract T {
  struct M { uint n; mapping(uint => uint) m; uint[] xs; }
  struct P { uint x; uint y; }
  M ms; uint[] a; uint[] b; P s1; P s2; mapping(uint => uint[]) mu;
  function f1() public returns (uint) { ms.n = 1; ms.m[3] = 7; ms.xs = new uint[](1);
    ms.xs[0] = 9; delete ms; uint l = ms.xs.length; ms.xs = new uint[](1);
    return ms.n*100 + ms.m[3]*10 + l + ms.xs[0]; }
  function f2() public returns (uint) { a = new uint[](3); a[0] = 1; a[2] = 3; delete a;
    uint l = a.length; a = new uint[](4); return l*1000 + a[0]*100 + a[2]*10 + a[3]; }
  function f3() public returns (uint) { a = new uint[](3); a[0] = 1; a[1] = 2; a[2] = 3;
    delete a[1]; return a.length*1000 + a[0]*100 + a[1]*10 + a[2]; }
  function f4() public returns (uint) { P memory m = P(1,2); P memory k = m; delete m; m.x = 5;
    return m.x*1000 + m.y*100 + k.x*10 + k.y; }
  function f5() public returns (uint) { a = new uint[](3); a[0] = 1; a[1] = 2; a[2] = 3;
    b = new uint[](1); b[0] = 8; b = a; a[0] = 9;
    return b.length*1000 + b[0]*100 + b[1]*10 + b[2]; }
  function g5() public returns (uint) { a = new uint[](1); a[0] = 1; b = new uint[](3); b[0] = 7;
    b[1] = 8; b[2] = 9; b = a; uint l = b.length; b = new uint[](3);
    return l*1000 + b[0]*100 + b[1]*10 + b[2]; }
  function f6() public returns (uint) { a = new uint[](2); a[0] = 1; a[1] = 2;
    uint[] storage p = a; a = p; return a.length*100 + a[0]*10 + a[1]; }
  function f7() public returns (uint) { mu[1] = new uint[](2); uint[] storage p = mu[1];
    p[1] = 5; delete mu[1]; uint l = p.length; mu[1] = new uint[](2);
    return l*100 + p.length*10 + p[1]; }
  function f8() public returns (uint) { P memory m = P(1,2); P memory k = m; s1 = m; k.x = 7;
    s2 = k; return s1.x*1000 + s1.y*100 + s2.x*10 + s2.y; }
}"

/-- Each function in a deployment of its own, with the number all four solc builds of it return
(via-IR and legacy). -/
def solc : List (String × Nat) :=
  [("f1()", 70), ("f2()", 0), ("f3()", 3103), ("f4()", 5012), ("f5()", 3123), ("g5()", 1000),
    ("f6()", 212), ("f7()", 20), ("f8()", 1272)]

#guard solc.all fun (f, n) => run .legacy src "T" [⟨f, 0, []⟩] == some [.success [], ret n]
#guard solc.all fun (f, n) => run .viaIR src "T" [⟨f, 0, []⟩] == some [.success [], ret n]

/-- Whether the text parses, and elaborates. -/
def parsesElaborates (text : String) : Bool × Bool :=
  match Solidity.Frontend.Checked.parse text.toUTF8.toList with
  | .ok u => (true, (Source.elaborate (Source.resolveUnit { pipeline := .viaIR } u)).isSome)
  | .error _ => (false, false)

-- The recursive struct is accepted, the array that would fill `kids` is not.
#guard parsesElaborates "contract T { struct N { uint v; N[] kids; } N root;
  function f() public { root = root.kids[0]; } }" == (true, true)
#guard parsesElaborates "contract T { struct N { uint v; N[] kids; } N root;
  function f() public { root.kids = new N[](1); } }" == (true, false)

end SourceRuns

open Lean Elab Command in
run_elab do
  for target in [``MappingCopy.accepted, ``MappingCopy.body_eq,
      ``MappingCopy.copy_writes_nothing, ``MappingCopy.well_formed,
      ``TypedRuns.struct_with_mapping, ``TypedRuns.array_regrown, ``TypedRuns.one_element,
      ``TypedRuns.memory_alias, ``TypedRuns.shorter_longer, ``TypedRuns.onto_itself,
      ``TypedRuns.dangling, ``TypedRuns.push_value_fresh, ``TypedRuns.shared_structs] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntDeleteCopies
