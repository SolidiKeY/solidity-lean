import Lean.Elab.Command
import Solidity.Examples.RedTeam.Source.Run
import Solidity.Frontend.OverrideValidation.Memoized

/-!
# Entry-point hunt: receive, fallback and dispatch

## A public variable that overrides a function does not get the call (`wrong_function`)

**Claim.** `Source.dispatch` sends a call to the function solc's dispatcher selects.

**Culprit.** `Solidity/Source/Eval.lean:554` (`Env.exposed`) lists the functions of every contract
of the linearization, and `dispatch` (`:1418`) asks for a getter only when `pickFn` (`:603`) finds
no function with a body. The external function `f` of `A` therefore hides the getter of the public
variable `f` with which `T` overrides it. An overridden function without a body is skipped, so an
interface function causes no difference (`interface_getter`). `Hunt/Getters.lean` (`answers_one`)
and `Hunt/InheritanceOverrides.lean` (`getter_resolves_to_base`) show the same defect.

**Outside source.** Solidity lets a public state variable override an external function. solc 0.8.38
(legacy and via-IR, optimizer off), run on `@ethereumjs/evm` (Osaka), returns `42` from `f()` and
leaves `n` at `0`; the model returns `5` and writes `7`. solc's outcomes below are from the same
setup, with its own selectors; the model uses the examples' toy hash. The sequences
of `wrong_function` and `nonpayable_fallback` were run with solc 0.8.39.

**Witness.** `wrong_function` parses, elaborates, deploys and calls the contract, in the kernel. The
repository's own override validator selects the variable (`expected`). This is a run of the source
semantics; no endpoint theorem is tested here.

**Suggested fix.** Let `Env.exposed` leave out a function when a more derived contract of the
linearization declares a public variable whose getter has the same signature.

## The other attacks

solc's rule, and the theorem in which the model follows it on both pipelines; 7 and 8 also show a
known difference:

1. Empty call data runs `receive`, else `fallback`, else reverts: `receive_and_fallback`,
   `receive_only`, `nonpayable_fallback`, `neither`.
2. Empty call data with value and only a non-payable `fallback` reverts: `nonpayable_fallback`.
3. One to three bytes run `fallback`, never `receive`, else revert: `receive_and_fallback`,
   `receive_only`, `nonpayable_fallback`, `neither`.
4. An unknown selector does the same: the same four theorems.
5. Value sent to a non-payable function reverts, also beside a payable `fallback`:
   `receive_and_fallback`, `nonpayable_fallback`, `neither`.
6. `fallback(bytes calldata) returns (bytes memory)` gets the whole call data and returns its result
   without ABI encoding: `bytes_fallback`. A non-payable one takes no value:
   `nonpayable_bytes_fallback`.
7. `send` and `transfer` forward 2300 gas, too little for a `receive` that writes storage. The model
   lets the payment succeed (`stipend_limit`). This difference is known, not a finding:
   "stipend policy is not a proof of gas adequacy" (`docs/solc-alignment.md`, Payments/callbacks),
   "over-approximated" (`docs/feature-work/roadmap-g03-ledger.md`, `send`/`transfer`). The cost rule
   decided for it (`docs/solidity-scope.md`, EVM Q3) is not applied here yet. A payment that no
   function takes fails (`refused_payment`).
8. The most derived `receive` and `fallback` run: `inherited`, `overridden`. solc rejects a
   non-payable override of a payable `fallback`. `elaborate` does not check overrides, so the
   contract is accepted and runs (`invalid_override`). This gap is known for the relation
   `InheritanceOK` (`docs/coverage-plan.md`, V06: it "accepts programs solc refuses", with
   `fallback`/`receive` overrides). The separate override validator refuses the contract, but
   `elaborate` does not call it.
-/

namespace Solidity.HuntEntryPoints

open Solidity.Source Solidity.Source.SemanticsExamples
open Solidity.Examples.RedTeam.Source (w ret)
open Solidity.Roadmap (Outcome Pipeline)
open Solidity.Frontend.OverrideValidation (fastValidateB nodes choose Node.decl)

/-- Call data and value of a transaction. -/
abbrev Tx := List UInt8 × Nat

/-- Send `txs` in order from state `s` to the contract at address 1. -/
def send {E : Env} (G : Glob E) (s : St E) : List Tx → Option (List Outcome)
  | [] => some []
  | (input, value) :: rest =>
    match runAt (fun n => runTx G n ⟨addr 7, addr 1, w value, w 0, input⟩) s 40 with
    | (.ok o, s') => (send G s' rest).map (o :: ·)
    | _ => none

/-- Deploy `T` at address 1 and send it `txs`. -/
def session {E : Env} (p : Pipeline) (P : Program E) (txs : List Tx) : Option (List Outcome) :=
  let G : Glob E := ⟨P, p, toyFixed, fun _ => w 0, fun _ _ => false,
    fun _ => .answer (.success []), w 0⟩
  match runAt (fun n => deploy G n "T" (addr 1) (addr 7) (w 0) []) (s0 : St E) 40 with
  | (.ok (.success _), s) => send G s txs
  | _ => none

/-- Parse and elaborate `src`, deploy its contract `T`, send it `txs`: the outcomes. -/
def outcomes (p : Pipeline) (src : String) (txs : List Tx) : Option (List Outcome) :=
  match Frontend.Checked.parse (Frontend.Checked.ascii src) with
  | .ok u => (elaborate (resolveUnit { pipeline := p } u)).bind fun el => session p el.prog txs
  | .error _ => none

/-! ## The same program without well-founded recursion, for the kernel -/

def invK : {c : Cat} → Syn c → List (IdPath × Syn (.opt .callArgs))
  | _, .cons x xs => invK x ++ invK xs
  | _, .modInv p a => [(p, a)]
  | _, .inherit p a => [(p, a)]
  | _, _ => []

theorem invList_eq : (s : Syn (.list .modInv)) → s.invList = invK s
  | .nil => by rw [Syn.invList]; rfl
  | .cons (.modInv p a) rest => by rw [Syn.invList, invList_eq rest]; rfl

theorem inheritList_eq : (s : Syn (.list .inherit)) → s.inheritList = invK s
  | .nil => by rw [Syn.inheritList]; rfl
  | .cons (.inherit p a) rest => by rw [Syn.inheritList, inheritList_eq rest]; rfl

def bodyK (E : Env) (d : Decl) : Option (RBody E) :=
  match d.frame? E with
  | none => none
  | some f =>
    match ItemsD.infer (f.ctx E d.scope) f.locals f.body with
    | none => none
    | some ⟨_, D⟩ => (elabMods E d f (invK d.modInvs)).map fun ms => RBody.ofDerivation f D ms.1

theorem body_eq (E : Env) (d : Decl) : (elabBody E d).map Subtype.val = bodyK E d := by
  unfold elabBody bodyK
  rw [← invList_eq]
  split
  · next hf => simp only [hf]; rfl
  · next f hf =>
    simp only [hf]
    cases ItemsD.infer (f.ctx E d.scope) f.locals f.body with
    | none => rfl
    | some x =>
      dsimp only
      cases elabMods E d f d.modInvs.invList <;> rfl

/-- The base arguments `elabBaseArgs` returns, by `invK` where the contract has no constructor. -/
def bases (E : Env) (c : String) : Option (List (RBaseArg E (tysOf (E.ctorFrameLocals c)))) :=
  match E.ctorDecl c with
  | none => (elabInherit E c (invK (E.inheritOf c))).map Subtype.val
  | some _ => (elabBaseArgs E c).map Subtype.val

theorem bases_eq (E : Env) (c : String) : (elabBaseArgs E c).map Subtype.val = bases E c := by
  unfold bases
  split
  · next h =>
    unfold elabBaseArgs
    rw [← inheritList_eq]
    cases elabInherit E c (E.inheritOf c).inheritList with
    | none => rfl
    | some a =>
      dsimp only [bind, Option.bind]
      split
      · rfl
      · next h' => rw [h] at h'; cases h'
  · rfl

/-- `progOf`, in the same form. -/
def prog (E : Env) : Program E :=
  { progOf E with
    body := bodyK E
    ctor := fun c => (E.ctorDecl c).bind (bodyK E)
    baseArgs := fun c => (bases E c).getD [] }

theorem prog_eq (E : Env) : progOf E = prog E := by
  simp only [progOf, prog, body_eq, bases_eq]

/-- `elaborates`, in the same form. -/
def accepts (E : Env) : Bool :=
  E.decls.all (fun d => !d.hasBody || (bodyK E d).isSome) &&
  E.decls.all (fun d => d.init?.isNone || (elabInit E d).isSome) &&
  E.contracts.all fun c => (bases E c).isSome

theorem accepts_eq (E : Env) : elaborates E = accepts E := by
  simp only [elaborates, accepts, ← body_eq, ← bases_eq, Option.isSome_map]

/-- `outcomes` is `some outs` on both pipelines, computed on `prog`. -/
def check (src : String) (txs : List Tx) (outs : List Outcome) : Bool :=
  match Frontend.Checked.parse (Frontend.Checked.ascii src) with
  | .ok u => accepts u.env &&
    decide (session .legacy (prog u.env) txs = some outs) &&
    decide (session .viaIR (prog u.env) txs = some outs)
  | .error _ => false

theorem of_check {src : String} {txs : List Tx} {outs : List Outcome}
    (h : check src txs outs = true) (p : Pipeline) : outcomes p src txs = some outs := by
  unfold check at h
  unfold outcomes
  split at h
  · next u hu =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ok, hl⟩, hv⟩ := h
    rw [← accepts_eq] at ok
    rw [elaborate, if_pos (show elaborates (resolveUnit _ u).env = true from ok)]
    show session p (progOf u.env) txs = some outs
    rw [prog_eq]
    cases p
    · exact hl
    · exact hv
  · cases h

/-! ## The finding -/

/-- A public variable overrides an external function that has a body. -/
def getter : String := "contract A { uint n;
function f() external virtual returns (uint) { n = n + 7; return 5; } }
contract T is A { uint public override f = 42;
function g() external returns (uint) { return n; }
function h() external returns (uint) { return A(address(this)).f(); } }"

/-- Actual: `f()` runs the overridden body, which returns `5` and adds `7` to `n`; so does a call
through the base type. solc: `42`, `0`, `42`, `0`. -/
theorem wrong_function (p : Pipeline) :
    outcomes p getter [(selOf "f()", 0), (selOf "g()", 0), (selOf "h()", 0), (selOf "g()", 0)] =
      some [ret 5, ret 7, ret 5, ret 14] :=
  of_check (by decide +kernel) p

/-- The declarations of `src`. -/
def env (src : String) : Env :=
  match Frontend.Checked.parse (Frontend.Checked.ascii src) with
  | .ok u => u.env
  | .error _ => ⟨[]⟩

/-- For each declaration called `f`, the kind of the declaration that the override validator
selects for it in contract `T`. -/
def selected (E : Env) : List (Option DeclKind) :=
  ((nodes E).filter (·.decl.name == "f")).map fun key =>
    ((nodes E).find? (·.decl.name == "T")).bind fun c => (choose E c key).map (·.decl.kind)

/-- Expected: the function `f` and the variable `f` both resolve to the variable, as in solc. -/
theorem expected : selected (env getter) = [some .stateVar, some .stateVar] := by decide +kernel

-- The validator accepts the override (evaluated, not checked by the kernel).
#guard fastValidateB (env getter)

/-- Agreement: a base function without a body is skipped, and the getter runs. -/
theorem interface_getter (p : Pipeline) :
    outcomes p "interface A { function f() external view returns (uint); }
contract T is A { uint public override f = 42; }" [(selOf "f()", 0)] = some [ret 42] :=
  of_check (by decide +kernel) p

/-! ## The other attacks: agreement, and two known differences -/

def ok : Outcome := .success []
def reverts : Outcome := .revert []
def g : List UInt8 := selOf "g()"
/-- No function of the contracts below has this selector. -/
def unknown : List UInt8 := [255, 255, 255, 255]

/-- `T` with the state variable `x`, its reader `g()` and `members`. -/
def T (members : String) : String :=
  "contract T { uint x; function g() external returns (uint) { return x; } " ++ members ++ "}"

/-- (1), (3), (4), (5): in this sequence `receive` runs for empty call data, the payable `fallback`
for three bytes and for a selector that no function has, and `g()` runs itself: with value it
reverts without reaching the `fallback`. -/
theorem receive_and_fallback (p : Pipeline) :
    outcomes p (T "receive() external payable { x = 11; } fallback() external payable { x = 22; }")
      [([], 1), (g, 0), ([1, 2, 3], 0), (g, 0), ([], 0), (g, 0), (unknown, 3), (g, 0), (g, 1)] =
      some [ok, ret 11, ok, ret 22, ok, ret 11, ok, ret 22, reverts] :=
  of_check (by decide +kernel) p

/-- (1), (3), (4): with `receive` alone, one byte, three bytes and an unknown selector revert. -/
theorem receive_only (p : Pipeline) :
    outcomes p (T "receive() external payable { x = 11; }")
      [([], 1), (g, 0), ([1], 0), ([1, 2, 3], 0), (unknown, 0)] =
      some [ok, ret 11, reverts, reverts, reverts] :=
  of_check (by decide +kernel) p

/-- (1), (3), (4), (5): with neither, only `g()` without value succeeds among these calls. -/
theorem neither (p : Pipeline) :
    outcomes p (T "") [([], 0), ([], 1), ([1], 0), (unknown, 0), (g, 1), (g, 0)] =
      some [reverts, reverts, reverts, reverts, reverts, ret 0] :=
  of_check (by decide +kernel) p

/-- (1), (2), (3), (4): a non-payable `fallback`, which adds 22 to `x`, runs for empty call data, for
two bytes and for an unknown selector; with value each reverts. (5): so does `g()` with value. -/
theorem nonpayable_fallback (p : Pipeline) :
    outcomes p (T "fallback() external { x = x + 22; }")
      [([], 1), (g, 0), ([], 0), (g, 0), ([1, 2], 1), ([1, 2], 0), (g, 0), (unknown, 1),
        (unknown, 0), (g, 0), (g, 1)] =
      some [reverts, ret 0, ok, ret 22, reverts, ok, ret 44, reverts, ok, ret 66, reverts] :=
  of_check (by decide +kernel) p

/-- (6): the input is the whole call data, and the output is returned without ABI encoding. -/
theorem bytes_fallback (p : Pipeline) :
    outcomes p (T "fallback(bytes calldata i) external payable returns (bytes memory) {
x = i.length; return i; }")
      [([], 0), (g, 0), ([1, 2, 3], 0), (g, 0), (unknown ++ [1], 0), (g, 0)] =
      some [ok, ret 0, .success [1, 2, 3], ret 3, .success (unknown ++ [1]), ret 5] :=
  of_check (by decide +kernel) p

/-- (2), (4), (6): a non-payable `fallback` with bytes output takes no value. -/
theorem nonpayable_bytes_fallback (p : Pipeline) :
    outcomes p (T "fallback(bytes calldata) external returns (bytes memory) { return hex'0102'; }")
      [([], 1), ([], 0), (unknown, 1), (unknown, 0)] =
      some [reverts, .success [1, 2], reverts, .success [1, 2]] :=
  of_check (by decide +kernel) p

def payer (special : String) : String := T (special ++
  "function s() external payable returns (bool) { return payable(address(this)).send(1); }
function t() external payable { payable(address(this)).transfer(1); } ")

/-- (7), a known difference: each payment succeeds and adds 11 to `x`. In the EVM the stipend of
2300 gas does not pay for the write: `s()` returns `false`, `t()` reverts, `x` stays `0`. -/
theorem stipend_limit (p : Pipeline) :
    outcomes p (payer "receive() external payable { x = x + 11; } ")
      [(selOf "s()", 1), (g, 0), (selOf "t()", 1), (g, 0)] = some [ret 1, ret 11, ok, ret 22] :=
  of_check (by decide +kernel) p

/-- (7): `send` returns `false` and `transfer` reverts when nothing takes the value. -/
theorem refused_payment (p : Pipeline) :
    outcomes p (payer "fallback() external { x = 22; } ")
      [(selOf "s()", 1), (g, 0), (selOf "t()", 1)] = some [ret 0, ret 0, reverts] :=
  of_check (by decide +kernel) p

/-- (8): an inherited `fallback` beside an own `receive`. -/
theorem inherited (p : Pipeline) :
    outcomes p "contract A { uint x; fallback() external payable { x = 22; }
function g() external returns (uint) { return x; } }
contract T is A { receive() external payable { x = 11; } }"
      [([], 1), (g, 0), ([1], 1), (g, 0)] = some [ok, ret 11, ok, ret 22] :=
  of_check (by decide +kernel) p

/-- `T` overrides the `fallback` of `A`, and inherits the `receive` with which `B` overrides
that of `A`. -/
def overriding (mutability : String) : String :=
  "contract A { uint x; receive() external payable virtual { x = 1; }
fallback() external payable virtual { x = 2; } function g() external returns (uint) { return x; } }
contract B is A { receive() external payable virtual override { x = 3; } }
contract T is B { fallback() external " ++ mutability ++ " override { x = 4; } }"

/-- (8): the most derived `receive` and `fallback` run. -/
theorem overridden (p : Pipeline) :
    outcomes p (overriding "payable") [([], 0), (g, 0), ([1], 1), (g, 0)] =
      some [ok, ret 3, ok, ret 4] :=
  of_check (by decide +kernel) p

/-- (8), a known difference: solc rejects this contract, and the model runs it. -/
theorem invalid_override (p : Pipeline) :
    outcomes p (overriding "") [([1], 0), (g, 0)] = some [ok, ret 4] :=
  of_check (by decide +kernel) p

-- The validator accepts the first contract and refuses the second (evaluated, not checked by the
-- kernel).
#guard fastValidateB (env (overriding "payable"))
#guard !fastValidateB (env (overriding ""))

open Lean Elab Command in
run_elab do
  for target in [``of_check, ``wrong_function, ``expected, ``interface_getter,
      ``receive_and_fallback, ``receive_only, ``neither, ``nonpayable_fallback, ``bytes_fallback,
      ``nonpayable_bytes_fallback, ``invalid_override,
      ``stipend_limit, ``refused_payment, ``inherited, ``overridden] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntEntryPoints
