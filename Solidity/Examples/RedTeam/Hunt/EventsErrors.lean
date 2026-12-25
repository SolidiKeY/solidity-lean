import Solidity.Examples.RedTeam.Source.Run
import Solidity.Tools.Run
import Solidity.Calculus.Surface

/-!
# Events and custom errors hunt

## Finding: a storage `string` or `bytes` argument is copied before the later arguments run

**Claim.** `Solidity/Source/Eval.lean` gives `revert Er(s, f())` and `emit E(s, f())` the data
solc gives them. Here `s` is a storage `string` holding `"old"`, and `f()` sets it to `"new"`.

**Outside source.** solc 0.8.38 (the pinned version; 0.8.30 and 0.8.34 agree), legacy and via-IR,
optimizer off, run on `@ethereumjs/evm` (Cancun): both encode `"new"`. solc leaves a reference to
storage on the stack and encodes it after every argument has been evaluated.

**Culprit.** `evalConvArgs` (`Solidity/Source/Eval.lean:924`) converts each argument to the
parameter's type, `string memory`, as soon as it is evaluated, and `convRV` then loads the text
from storage. `.emit` and `.revertError` (`:1163`, `:1169`) encode that copy.

**Witness.** `revert_old` and `emit_old`: the text is parsed, elaborated and run in the kernel,
and the data holds `"old"` under both pipelines. `control`: with `f()` called in an earlier
statement it holds `"new"`. The calculus, in its default evaluation order, encodes `"new"` for the
same `revert` (the first check of `Calculus`), so the two models disagree. This is a run of the
source semantics, not a refutation of an endpoint theorem. The selector is the toy hash's; the
claim is about the bytes after it.

**Not a documented limit.** `docs/solc-alignment.md` records the implicit copies of internal
calls, via IR only; this one concerns errors and events, under both pipelines. An external call
`this.h(s, f())` has the same cause (`external_call` below; solc passes `"new"`).

**Suggested fix.** For `emit` and `revert`, keep a storage reference until all arguments are
evaluated.

## The eight points

"Source" is the source semantics, "calculus" the `sol[C]{ … }` programs. The calculus drops logs
(`RawStmt.eval`), so points 1 to 5 are checked in Source only.

1. *Topics.* solc: the signature hash, then the indexed arguments in declaration order. Source has
   no topics and puts every argument in the data: the known finding `Source/AnonymousEvent.lean`.
   Evaluation order: known, `Source/IndexedEventOrder.lean` and `Frontend/IndexedEmitLegacy.lean`.
2. *Indexed `string`, `bytes`, struct.* solc: the topic is the Keccak hash of the contents. Source
   has the contents in the data (same known cause). `emit E(S(4, 5))` is accepted, but its run is
   stuck: no log.
3. *Overloads.* solc: the one declaration the arguments convert to. Source agrees on the checked
   text.
4. *Named arguments.* solc: data in declaration order. Source refuses them in `emit` and in
   `revert`. Named errors of the solc JSON import are not checked here.
5. *A reverted inner call.* solc: its logs are dropped. Source agrees.
6. *Dynamic error arguments.* solc: the ABI encoding with offsets. Source agrees when no later
   argument writes the storage read; otherwise the finding above.
7. *`require` with an error.* solc: the condition, then the arguments, both evaluated even when
   the condition holds. The calculus agrees; Source refuses the form.
8. *Errors of another contract or library.* solc: the selector is that of the bare signature.
   Source refuses `L.Er(1)` and, for an inherited or file-level error, hashes the bare signature.
   The calculus' `customSelector` gives solc's four bytes.
-/

namespace Solidity.HuntEventsErrors

open Solidity.Source Solidity.Source.SemanticsExamples
open Solidity.Examples.RedTeam.Source (w)
open Solidity.Roadmap (Pipeline Outcome)

/-! ## Elaboration in a form the kernel evaluates -/

/-- `Syn.invList` with its first step structural: the kernel does not unfold the original. -/
def invs : Syn (.list .modInv) → List (IdPath × Syn (.opt .callArgs))
  | .nil => []
  | .cons (.modInv p a) rest => (p, a) :: rest.invList

theorem invs_eq (s) : Syn.invList s = invs s := by
  cases s with
  | nil => simp [Syn.invList, invs]
  | cons x xs => cases x; simp [Syn.invList, invs]

/-- `Syn.inheritList`, likewise. -/
def inherits : Syn (.list .inherit) → List (IdPath × Syn (.opt .callArgs))
  | .nil => []
  | .cons (.inherit p a) rest => (p, a) :: rest.inheritList

theorem inherits_eq (s) : Syn.inheritList s = inherits s := by
  cases s with
  | nil => simp [Syn.inheritList, inherits]
  | cons x xs => cases x; simp [Syn.inheritList, inherits]

/-- The body `elabBody` returns, in a form the kernel evaluates. -/
def body (E : Env) (d : Source.Decl) : Option (RBody E) :=
  match d.frame? E with
  | none => none
  | some f =>
    match ItemsD.infer (f.ctx E d.scope) f.locals f.body with
    | none => none
    | some ⟨_, D⟩ => (elabMods E d f (invs d.modInvs)).map fun ms =>
        RBody.ofDerivation f D ms.val

theorem body_eq (E : Env) (d : Source.Decl) : (elabBody E d).map Subtype.val = body E d := by
  unfold elabBody body
  rw [← invs_eq]
  split
  · next h => simp [h]
  · next f h =>
    simp only [h]
    split
    · next h' => simp [h']
    · next L' D h' =>
      simp only [h']
      split
      · next h'' => simp [h'']
      · next ms hms h'' => simp [h'']

/-- The base arguments `elabBaseArgs` returns, evaluated for a contract without bases or
constructor. -/
def bases (E : Env) (c : String) : Option (List (RBaseArg E (tysOf (E.ctorFrameLocals c)))) :=
  match inherits (E.inheritOf c), E.ctorDecl c with
  | [], none => some []
  | _, _ => (elabBaseArgs E c).map Subtype.val

theorem inherit_nil (E : Env) (c : String) {l} (h : l = []) :
    ∃ k, elabInherit E c l = some ⟨[], k⟩ := by
  subst h; exact ⟨_, rfl⟩

theorem bases_eq (E : Env) (c : String) : (elabBaseArgs E c).map Subtype.val = bases E c := by
  unfold bases
  split
  · next hi hc =>
    rw [← inherits_eq] at hi
    obtain ⟨_, he⟩ := inherit_nil E c hi
    simp only [elabBaseArgs, he, Option.bind_eq_bind, Option.bind_some]
    split
    · rfl
    · next h => simp [hc] at h
  · rfl

/-- `progOf`, in the same form. -/
def prog (E : Env) : Program E :=
  { progOf E with
    body := body E
    ctor := fun c => (E.ctorDecl c).bind (body E)
    baseArgs := fun c => (bases E c).getD [] }

theorem prog_eq (E : Env) : progOf E = prog E := by
  simp only [progOf, prog, body_eq, bases_eq]

/-- `elaborates`, in the same form. -/
def accepts (E : Env) : Bool :=
  E.decls.all (fun d => !d.hasBody || (body E d).isSome) &&
  E.decls.all (fun d => d.init?.isNone || (elabInit E d).isSome) &&
  E.contracts.all fun c => (bases E c).isSome

theorem accepts_eq (E : Env) : elaborates E = accepts E := by
  simp only [elaborates, accepts, ← body_eq, ← bases_eq, Option.isSome_map]

/-- Deploy `T` and call `t()`: the result, and the data of the logs, oldest first. -/
def runT (p : Pipeline) (E : Env) (P : Program E) : Except Halt Outcome × List (List UInt8) :=
  let G : Glob E := ⟨P, p, toyFixed, fun _ => w 0, fun _ _ => false,
    fun _ => .answer (.success []), w 0⟩
  let (r, s) := runAt (fun n => do
    let _ ← deploy G n "T" (addr 1) (addr 7) (w 0) []
    runTx G n ⟨addr 7, addr 1, w 0, w 0, selOf "t()"⟩) (s0 : St E) 60
  (r, s.logs.reverse.map (·.2))

/-- The outcome and the logs of a run that completes. -/
def completed : Except Halt Outcome × List (List UInt8) → Option (Outcome × List (List UInt8))
  | (.ok o, ls) => some (o, ls)
  | _ => none

/-- `runT` of a source text, by the library's parser, resolver and elaborator; `none` when the text
is refused or the run does not complete. It repeats `RedTeam.Source.runLogs` on a byte list the
kernel can evaluate. -/
def call (p : Pipeline) (src : String) : Option (Outcome × List (List UInt8)) :=
  match Frontend.Checked.parse (asciiBytes src.toList) with
  | .error _ => none
  | .ok u => (elaborate (resolveUnit { pipeline := p } u)).bind fun el =>
      completed (runT p el.res.env el.prog)

/-- `call`, in the form the kernel evaluates. -/
def callK (p : Pipeline) (src : String) : Option (Outcome × List (List UInt8)) :=
  match Frontend.Checked.parse (asciiBytes src.toList) with
  | .error _ => none
  | .ok u => if accepts u.env then completed (runT p u.env (prog u.env)) else none

theorem call_eq (p : Pipeline) (src : String) : call p src = callK p src := by
  unfold call callK
  split
  · rfl
  · simp only [elaborate, resolveUnit, accepts_eq, ← prog_eq]
    split <;> rfl

/-- One kernel evaluation for the two pipelines, which share the parse. -/
theorem call_of {src : String} {r : Option (Outcome × List (List UInt8))}
    (h : [Pipeline.legacy, .viaIR].map (callK · src) = [r, r]) (p : Pipeline) :
    call p src = r := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  rw [call_eq]
  cases p
  · exact h.1
  · exact h.2

/-! ## The finding -/

/-- A contract whose `f()` replaces the storage string `s` by `"new"`. -/
def text (decl body : String) : String :=
  "contract T { " ++ decl ++ " string s;
    function f() internal returns (uint) { s = \"new\"; return 7; }
    function t() public { s = \"old\"; " ++ body ++ " } }"

def word (n : Nat) : List UInt8 := wordBytes (toWord n)

def ascii (m : String) : List UInt8 := asciiBytes m.toList

/-- The ABI encoding of `(m, 7)`. solc's bytes after the selector are `encoded "new"`. -/
def encoded (m : String) : List UInt8 :=
  word 64 ++ word 7 ++ word m.length ++ pad32 (ascii m)

/-- Actual: the custom error carries `"old"`. Expected: `encoded "new"`. -/
theorem revert_old (p : Pipeline) :
    call p (text "error Er(string s, uint n);" "revert Er(s, f());") =
      some (.revert (selOf "Er(string,uint256)" ++ encoded "old"), []) :=
  call_of (by decide +kernel) p

/-- Actual: the event carries `"old"`. Expected: `encoded "new"`. -/
theorem emit_old (p : Pipeline) :
    call p (text "event Ev(string s, uint n);" "emit Ev(s, f());") =
      some (.success [], [selOf "Ev(string,uint256)" ++ encoded "old"]) :=
  call_of (by decide +kernel) p

/-- The two payloads differ. -/
theorem payloads_differ : encoded "old" ≠ encoded "new" := by decide +kernel

/-- Control: with `f()` in an earlier statement the data holds `"new"`. -/
theorem control (p : Pipeline) :
    call p (text "error Er(string s, uint n);" "uint n = f(); revert Er(s, n);") =
      some (.revert (selOf "Er(string,uint256)" ++ encoded "new"), []) :=
  call_of (by decide +kernel) p

/-! ## Checks of the eight points in Source -/

/-- Both pipelines give `r`. -/
def both (src : String) (r : Option (Outcome × List (List UInt8))) : Bool :=
  call .legacy src == r && call .viaIR src == r

/-- `t()` with the body `b`, after the members `ms`. -/
def member (ms b : String) : String :=
  "contract T { " ++ ms ++ " function t() public { " ++ b ++ " } }"

/-- The text parses and is refused by the elaborator. -/
def refused (src : String) : Bool :=
  match Frontend.Checked.parse (asciiBytes src.toList) with
  | .error _ => false
  | .ok u => [Pipeline.legacy, .viaIR].all fun p =>
      (elaborate (resolveUnit { pipeline := p } u)).isNone

/-- The text is elaborated, and its run is stuck. -/
def stuck (src : String) : Bool :=
  match Frontend.Checked.parse (asciiBytes src.toList) with
  | .error _ => false
  | .ok u => [Pipeline.legacy, .viaIR].all fun p =>
      match elaborate (resolveUnit { pipeline := p } u) with
      | none => false
      | some el => match runT p el.res.env el.prog with
        | (.error (.stuck _), _) => true
        | _ => false

def logged (ls : List (List UInt8)) : Option (Outcome × List (List UInt8)) :=
  some (.success [], ls)
def reverted (d : List UInt8) : Option (Outcome × List (List UInt8)) := some (.revert d, [])

-- external_call: `h` receives `"old"` (solc: `"new"`)
#guard both (text "event Ev(string s, uint n);
    function h(string memory x, uint n) external { emit Ev(x, n); }" "this.h(s, f());")
  (logged [selOf "Ev(string,uint256)" ++ encoded "old"])

-- the finding with storage `bytes` (solc: `2`, the new contents, in both)
def bytesText (decl body : String) : String :=
  "contract T { " ++ decl ++ " bytes s;
    function f() internal returns (uint) { s = hex\"02\"; return 7; }
    function t() public { s = hex\"01\"; " ++ body ++ " } }"
#guard both (bytesText "error Er(bytes s, uint n);" "revert Er(s, f());")
  (reverted (selOf "Er(bytes,uint256)" ++ word 64 ++ word 7 ++ word 1 ++ pad32 [1]))
#guard both (bytesText "event Ev(bytes s, uint n);" "emit Ev(s, f());")
  (logged [selOf "Ev(bytes,uint256)" ++ word 64 ++ word 7 ++ word 1 ++ pad32 [1]])

-- 1 (known): solc has topics `1`, `3` and data `2`
#guard both (member "event E(uint indexed a, uint b, uint indexed c);" "emit E(1, 2, 3);")
  (logged [selOf "E(uint256,uint256,uint256)" ++ word 1 ++ word 2 ++ word 3])

-- 2 (known): solc has the hash of `"abc"` as a topic and data `9`; a struct run is stuck
#guard both (member "event E(string indexed s, uint z);" "emit E(\"abc\", 9);")
  (logged [selOf "E(string,uint256)" ++ word 64 ++ word 9 ++ word 3 ++ pad32 (ascii "abc")])
#guard both (member "event E(bytes indexed s, uint z);" "emit E(hex\"0102\", 9);")
  (logged [selOf "E(bytes,uint256)" ++ word 64 ++ word 9 ++ word 2 ++ pad32 [1, 2]])
#guard stuck (member "struct S { uint x; uint y; } event E(S indexed p);" "emit E(S(4, 5));")

-- 3
#guard both (member "event E(uint a); event E(string s); event E(uint a, uint b);"
    "emit E(\"hi\"); emit E(7); emit E(1, 2);")
  (logged [selOf "E(string)" ++ word 32 ++ word 2 ++ pad32 (ascii "hi"),
    selOf "E(uint256)" ++ word 7, selOf "E(uint256,uint256)" ++ word 1 ++ word 2])

-- 4: refused; the positional form is accepted
#guard refused (member "event E(uint a, uint b);" "emit E({b: 2, a: 1});")
#guard refused (member "error E(uint a, uint b);" "revert E({b: 2, a: 1});")
#guard both (member "error E(uint a, uint b);" "revert E(1, 2);")
  (reverted (selOf "E(uint256,uint256)" ++ word 1 ++ word 2))

-- 5: the log of `f`, which reverts, is dropped
#guard both (member "event I(uint a); function f() public { emit I(1); revert(); }
    function g() public { emit I(2); }" "emit I(0); try this.f() {} catch {} this.g();")
  (logged [selOf "I(uint256)" ++ word 0, selOf "I(uint256)" ++ word 2])

-- 6
#guard both (member "error Er(string s, uint n, bytes b);" "revert Er(\"abc\", 5, hex\"01\");")
  (reverted (selOf "Er(string,uint256,bytes)" ++ word 96 ++ word 5 ++ word 160 ++
    word 3 ++ pad32 (ascii "abc") ++ word 1 ++ pad32 [1]))

-- 7: refused; `require` with a string is accepted
#guard refused (member "error Er(uint a);" "require(true, Er(1));")
#guard both (member "error Er(uint a);" "require(true, \"m\");") (logged [])

-- 8: a qualified name is refused; an inherited or file-level error has its bare signature
#guard refused ("library L { error Er(uint a); } " ++ member "" "revert L.Er(1);")
#guard refused ("library L { event Ev(uint a); } " ++ member "" "emit L.Ev(1);")
#guard both ("library L { error Er(uint a); } " ++ member "error Er(uint a);" "revert Er(1);")
  (reverted (selOf "Er(uint256)" ++ word 1))
#guard both "contract B { error Er(uint a); }
    contract T is B { function t() public { revert Er(1); } }"
  (reverted (selOf "Er(uint256)" ++ word 1))
#guard both ("error Er(uint a); " ++ member "" "revert Er(1);")
  (reverted (selOf "Er(uint256)" ++ word 1))

/-! ## Checks in the calculus -/

namespace Calculus

def C : Contract := contract!{
  error Er(string s, uint n);
  error R(uint a);
  string s; uint tr;
  function f() returns (uint r) { s = "new"; r = 7; }
  function e() returns (uint r) { tr = tr * 10 + 1; r = tr; }
  function c(bool b) returns (bool r) { tr = tr * 10 + 2; r = b; }
  function late() { s = "old"; revert Er(s, f()); }
  function fails() { require(c(false), R(e())); }
}

def σ : State C [] := { State.init C with tx := { selfAddress := ⟨7, rfl⟩ } }

-- the finding's `revert`: solc's data, `"new"` (110, 101, 119)
#guard (Prog.run σ (sol[C]{ try this.late() { assert(false); } catch (bytes memory d) {
  assert(d.length == 132 && d[67] == 7 && d[99] == 3 &&
    d[100] == 110 && d[101] == 101 && d[102] == 119); } })).isOk

-- 7: solc's `ReqErrF` payload is `21`: the condition, then the argument
#guard (Prog.run σ (sol[C]{ try this.fails() { assert(false); } catch (bytes memory d) {
  assert(d.length == 36 && d[35] == 21); } })).isOk

-- 7: the argument is evaluated when the condition holds
#guard (Prog.run σ (sol[C]{ require(c(true), R(e())); assert(tr == 21); })).isOk

-- 8, 6: the first four bytes of solc's data for `L.Er(1)`, `Other.Oth(…)`, `Er("abc", 5, …)`
#guard (Semantics.customSelector "Er(uint256)").toNat == 0x2e9067c2
#guard (Semantics.customSelector "Oth(address,uint8)").toNat == 0x77aeb061
#guard (Semantics.customSelector "Er(string,uint256,bytes)").toNat == 0xf9d2ab6c

end Calculus

open Lean Elab Command in
run_elab do
  for target in [``call_of, ``revert_old, ``emit_old, ``payloads_differ, ``control] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntEventsErrors
