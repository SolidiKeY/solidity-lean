import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.Recursion
import Solidity.Theory.Mutability.Assignable
import Solidity.Theory.Mutability.Payable
import Solidity.Theory.Mutability.Pure
import Solidity.Tools.Counterexample

/-!
# Mutability hunt: an `assignable` key that reads `this.balance` is read after the call

**Claim.** The keys of an `assignable` clause "are read in the pre-state" (`docs/function-specs.md`,
the frame `A`; `SpecLoc.compile` in `Solidity/Calculus/SurfaceSpec.lean`). So `spec!{pay}` below,
entered with `this.balance == 10`, says that `pay` changes no entry of `m` but `m[10]`.

**Culprit.** `assignableFml` compiles the keys against the snapshots `old` and `oldNet`, but
`SpecExpr.term` reads `this.balance` as the current `selfBalance` in every context. After a payout
the frame excuses the entry at the new balance and not the one at the old balance.

**Witness.** `spec_pay` derives the obligation. `pay_writes` and the explicit run `run_writes` show
`m[9]` going from `0` to `1` with `this.balance == 10` on entry: a location outside the clause.

**Controls.** `spec_bump`: a key that is a state variable the function changes is read in the
pre-state, as claimed. `check_refuses`: the static check `assignableCheck` of `Theory/Mutability`
refuses the body of `pay`, so `assignableCheck_sound` is not affected.

**Known cause, new effect.** `Examples/RedTeam/Calculus/SpecOldBalance.lean` records the missing
snapshot of the funds for `\old(this.balance)` in an `ensures`. Here no `\old` is written and the
false statement is a storage frame. `StmtAssignableDangling.lean` (same directory) is another
defect of the frame: words past an array's final length.

**solc.** It has no `assignable` clause, so there is no rule of its own to compare with. The run is
Solidity's: `m[9] = 1` is stored and the transfer takes 1 wei from the contract.

**Suggested fix.** Snapshot the funds where a key reads `this.balance`, or refuse such a key.

## The other points of the hunt

* **(5), a second finding (`ReturnKey`).** A key that names a return variable is read after the
  call too: `assignable m[r]` excuses the entry at the value `r` ends with.
  `SpecCtx` keeps the names of the returns when the clause is compiled. A fix would refuse them.
* **(1) Writes through aliases (`Aliases`): refused.** `Prog.within .view` refuses every listed
  body, and the run shows that each writes. solc rejects them: "Function cannot be declared as view
  because this expression (potentially) modifies the state."
* **(2) Hidden reads (`Reads`): refused.** solc rejects the listed `pure` bodies: the expression
  "(potentially) reads from the environment or state and thus requires "view"".
* **(3) External calls (`External`): refused, with one documented limit.** A `try` call is never
  within `view`, even of a callee solc allows there; a payment is refused as well. In the transient
  layer a write behind a `view` call, or in a callback from it, reverts. Limit: the typed run knows
  no `STATICCALL` (`docs/correctness.md`: "The call type does not encode static calls").
* **(4) `msg.value` and the balance (`Value`): the claim holds.** `pure` refuses both. A
  non-payable body may read `msg.value`, which solc rejects in a public function and
  `RedTeam/Typing/Mutability.lean` already records; its entry reverts unless the value is `0`. solc
  allows a non-payable function to read the balance.
* **(6) `delete`, `push` and `pop` (`Outside`): refused.** `assignableCheck` refuses a `delete` of
  another variable and every `push` and `pop`; the obligations `spec!{…}` are refuted. Limit: the
  static check compares state variables only, so it accepts `a[1] = 5` under `assignable a[0]`;
  `assignableCheck_sound` claims no more; `sibling_refuted` refutes its `spec!` obligation. solc has no such clause.

**Not covered.** The lists are samples, not all bodies. For all bodies the file relies on
`Prog.committed_view`, `Prog.pure_independent` and `assignableCheck_sound` of `Theory/Mutability`.
Writes past an array's final length are the finding of `StmtAssignableDangling.lean`, not repeated.
-/

namespace Solidity.Examples.RedTeam.Hunt.Mutability

def K : Contract := contract!{
  mapping(uint => uint) m;
  uint i;
  requires this.balance == 10;
  requires msg.sender != this;
  assignable m[this.balance];
  function pay() public { m[9] = 1; msg.sender.transfer(1); }
  assignable m[i], i;
  function bump() public { m[i] = 1; i = 9; }
}
local instance : InContract := ⟨K⟩
open scoped Scoped

/-- `pay` "changes `m[this.balance]` only", for a balance of `10` on entry, is proved. -/
theorem spec_pay : ⊢ spec!{ pay } := by sol_prove

/-- `pay` changes `m[9]`, although `this.balance` was `10` on entry; it is `9` afterwards. -/
theorem pay_writes : ⊢ dl!{ msg.sender != this ∧ address(this).balance == 10 ∧ m[9] == 0 →
    [ pay(); ] (m[9] == 1 ∧ address(this).balance == 9) } := by sol_prove

/--
info: dl{
  (msg.value = 0 ∧ selfBalance = 10 ∧ ¬msg.sender = this) →
    { old := storage }
      [ pay(); ]
        ((∀ uint k1; ¬k1 = selfBalance → find(storage, m[k1]) = find(old, m[k1])) ∧
            find(storage, i) = find(old, i)) } : Fml K []
-/
#guard_msgs in #check spec!{ pay }

/-- The entry state of the run: 10 wei, called by address `7`. -/
def entry : State K [] :=
  { State.init K with selfBalance := ⟨10, rfl⟩, tx := { msgSender := ⟨7, rfl⟩ } }

/-- The explicit run: `m[9]` is `0` on entry and `1` at the end. -/
theorem run_writes : (Prog.run entry
    (sol[K]{ assert(address(this).balance == 10); assert(m[9] == 0); pay(); assert(m[9] == 1);
      assert(address(this).balance == 9); })).halt? = none := by decide +kernel

/-- Control: the key `i` is read in the pre-state although `bump` changes `i`. -/
theorem spec_bump : ⊢ spec!{ bump } := by sol_prove

/--
info: dl{
  ((0 <= find(storage, i) ∧
            find(storage, i) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧
        msg.value = 0) →
    { old := storage }
      [ bump(); ] (∀ uint k1; ¬k1 = find(old, i) → find(storage, m[k1]) = find(old, m[k1])) } : Fml K []
-/
#guard_msgs in #check spec!{ bump }

/-- Control: the static check refuses the body of `pay`, which pays. -/
theorem check_refuses : Theory.Mutability.assignableCheck (sol[K]{ pay(); })
    [.index (.root "m") (.field (.name "this") "balance")] = false := by decide +kernel

/-! ## (5) again: a key that names a return variable -/

namespace ReturnKey

def K : Contract := contract!{
  mapping(uint => uint) m;
  assignable m[r];
  function f() public returns (uint r) { m[3] = 1; r = 3; }
}
local instance : InContract := ⟨K⟩

/-- `f` "changes `m[r]` only" is proved, with `r` the value returned.  On entry `r`
is `0`, as Solidity initialises it, and never `3`: `m[3]` is outside the clause read there. -/
theorem spec_f : ⊢ spec!{ f } := by sol_prove

/--
info: dl{
  msg.value = 0 →
    { old := storage }
      [ uint result; result = f(); ] (∀ uint k1; ¬k1 = result → find(storage, m[k1]) = find(old, m[k1])) } : Fml K []
-/
#guard_msgs in #check spec!{ f }

/-- The explicit run: `f` changes `m[3]` from `0` to `1`. -/
theorem run_writes : (Prog.run (State.init K)
    (sol[K]{ assert(m[3] == 0); uint z = f(); assert(m[3] == 1); })).halt? = none := by
  decide +kernel

end ReturnKey

open Theory.Mutability

/-! ## (1) Writes through a storage alias or a returned reference in a `view` function -/

namespace Aliases

def V : Contract := contract!{
  struct P { uint age; }
  P s; P[] ps;
  function ref() internal view returns (P storage r) { r = s; }
  function pick(P storage p) internal view returns (P storage r) { P storage q = p; r = q; }
  function set(P storage p) internal view { p.age = 5; }
  function viaAlias() public view { P storage r = s; r.age = 1; }
  function viaReturn() public view { P storage r = ref(); r.age = 2; }
  function viaChain() public view { P storage r = pick(s); r.age += 5; }
  function viaParam() public view { set(s); }
  function viaInc() public view { P storage r = s; r.age++; }
  function viaDelete() public view { P storage r = s; delete r.age; }
  function viaPush() public view { P storage r = ps.push(); r.age = 5; }
}

/-- None of these seven bodies, which write through an alias, is within `view`. -/
theorem refused :
    Prog.within .view (sol[V]{ viaAlias(); }) = false ∧
    Prog.within .view (sol[V]{ viaReturn(); }) = false ∧
    Prog.within .view (sol[V]{ viaChain(); }) = false ∧
    Prog.within .view (sol[V]{ viaParam(); }) = false ∧
    Prog.within .view (sol[V]{ viaInc(); }) = false ∧
    Prog.within .view (sol[V]{ viaDelete(); }) = false ∧
    Prog.within .view (sol[V]{ viaPush(); }) = false := by decide +kernel

/-- Control: taking the references without a write is within `view`. -/
theorem references_view : Prog.within .view (sol[V]{ P storage r = pick(s); r = ref(); }) = true := by
  decide +kernel

/-- Each refused body does write. -/
theorem run_writes : (Prog.run (State.init V) (sol[V]{
    viaAlias(); assert(s.age == 1); viaReturn(); assert(s.age == 2); viaChain(); assert(s.age == 7);
    viaParam(); assert(s.age == 5); viaInc(); assert(s.age == 6); viaDelete(); assert(s.age == 0);
    viaPush(); assert(ps.length == 1); })).halt? = none := by decide +kernel

end Aliases

/-! ## (2) State reads hidden in a `pure` function, and (4) the value and the balance -/

namespace Reads

def R : Contract := contract!{
  struct P { uint age; }
  P s; uint x;
  modifier zero() { require(x == 0); _; }
  function getX() internal view returns (uint) { return x; }
  function value() internal pure returns (uint) { return msg.value; }
  function viaModifier() public pure zero returns (uint r) { r = 1; }
  function viaGetter() public pure returns (uint r) { r = getX(); }
  function viaAlias() public pure returns (uint r) { P storage q = s; r = q.age; }
  function viaValue() public pure returns (uint r) { r = value(); }
  function viaBalance() public pure returns (uint r) { r = address(this).balance; }
  function plain() public pure returns (uint r) { r = 1; }
}

/-- None of these five bodies with a hidden read is within `pure`: a modifier, a getter,
an alias, `msg.value` in an
internal function, the contract's balance. -/
theorem refused :
    Prog.within .pure (sol[R]{ uint r = viaModifier(); }) = false ∧
    Prog.within .pure (sol[R]{ uint r = viaGetter(); }) = false ∧
    Prog.within .pure (sol[R]{ uint r = viaAlias(); }) = false ∧
    Prog.within .pure (sol[R]{ uint r = viaValue(); }) = false ∧
    Prog.within .pure (sol[R]{ uint r = viaBalance(); }) = false := by decide +kernel

/-- Control: `viaModifier`'s body without the modifier is within `pure`. -/
theorem plain_pure : Prog.within .pure (sol[R]{ uint r = plain(); }) = true := by decide +kernel

end Reads

namespace Value

/-- A transaction that a non-payable entry completes carried no value, whatever the body reads. -/
theorem value_zero {C : Contract} {D A : Type} (M : Lifetime.System C D A) (w : Lifetime.World C)
    (a : A) (tx : TTx) (hp : M.payable a = false) {t : Lifetime.World C}
    (h : M.run w a tx = .ok t) : tx.msgValue.1 = 0 := by
  by_cases hv : tx.msgValue.1 = 0
  · exact hv
  · rw [System.run_nonpayable M w a tx hp hv] at h
    cases h

end Value

/-! ## (3) External calls in a `view` function -/

namespace External

def E : Contract := contract!{
  uint x;
  function w() public { x = 5; }
  function viaCall() public view { try this.w() { } catch { } }
  function viaPayment() public view { msg.sender.transfer(1); }
  function viaInterface() public { try I(address(this)).w() { } catch { } }
}

/-- An external call and a payment are not within `view`. -/
theorem refused : Prog.within .view (sol[E]{ viaCall(); }) = false ∧
    Prog.within .view (sol[E]{ viaPayment(); }) = false := by decide +kernel

/-- No `try` call is within `view`, whatever its callee. -/
theorem try_refused {C : Contract} {Γ ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Ctx} (call : ExtCall C Γ)
    (rets : Binders ρ) (ok : Prog C (ρ ++ Γ) Γ₁) (err : Prog C Γ Γ₂) (code : CodeBinder κ)
    (pnc : Prog C (κ ++ Γ) Γ₃) (other : Prog C Γ Γ₄) (sargs : Args C Γ ps)
    (sbody : Prog C (ρ ++ ps) Γf) (self : Bool) :
    Stmt.within .view (.tryCall call rets ok err code pnc other sargs sbody self) = false := rfl

/-- The contract at address `1`, called by address `0`. -/
def entry : State E [] := { State.init E with tx := { selfAddress := ⟨1, rfl⟩ } }

/-- The refused `viaCall` does write: its callee sets `x`. -/
theorem run_writes : (Prog.run entry
    (sol[E]{ assert(x == 0); viaCall(); assert(x == 5); })).halt? = none := by decide +kernel

/-- Documented limit: the callee's write is kept too where the call goes through an interface.
solc compiles the call as `STATICCALL` if `I` declares `w` as `view`, and `x` then stays `0`.
The caller is not a `view` function. -/
theorem run_interface : (Prog.run entry
    (sol[E]{ viaInterface(); assert(x == 5); })).halt? = none := by decide +kernel

/-- `x = 5`, run by `w`, as a transient-layer effect. -/
def write : Transient.Program E [] Unit :=
  .ordinary .nonpayable (sol[E]{ w(); }) (by decide +kernel)

/-- From an ordinary frame, a callee called as `view` that writes reverts. -/
theorem callee_write : (Transient.Program.run (.selfCall .view false write) {}
    ⟨entry, ()⟩).halt? = some .revert := by decide +kernel

/-- So does one that calls back into a function that is not `view`, which writes. -/
theorem callback_write : (Transient.Program.run
    (.selfCall .view false (.selfCall .nonpayable false write)) {}
    ⟨entry, ()⟩).halt? = some .revert := by decide +kernel

/-- Control: the same write behind a non-payable call succeeds. -/
theorem ordinary_write : (Transient.Program.run (.selfCall .nonpayable false write) {}
    ⟨entry, ()⟩).halt? = none := by decide +kernel

end External

/-! ## (6) `delete`, `push` and `pop` outside the clause -/

namespace Outside

def A : Contract := contract!{
  uint[] a; uint[] b;
  requires a.length == 2;
  assignable b;
  function del() public { delete a; }
  assignable a[*];
  function grow() public { a.push(1); }
  requires a.length == 2;
  assignable a[1];
  function shrink() public { a.pop(); }
  requires a.length == 2;
  assignable a[0];
  function replace() public { a.pop(); a.push(7); }
  requires a.length == 2;
  assignable a[0];
  function sibling() public { a[1] = 5; }
}
local instance : InContract := ⟨A⟩

/-- Deleting `a` under `assignable b` is refuted. -/
theorem del_refuted : ¬ (⊨ᶠ spec!{ del }) := by sol_refute
/-- `push` under `assignable a[*]` is refuted: the length is no element. -/
theorem grow_refuted : ¬ (⊨ᶠ spec!{ grow }) := by sol_refute
/-- `pop` under `assignable a[1]`, the popped element, is refuted: the length changes. -/
theorem shrink_refuted : ¬ (⊨ᶠ spec!{ shrink }) := by sol_refute
/-- `pop` then `push`, the length as before, is refuted under `assignable a[0]`: `a[1]` changes. -/
theorem replace_refuted : ¬ (⊨ᶠ spec!{ replace }) := by sol_refute
/-- A write to `a[1]` under `assignable a[0]` is refuted. -/
theorem sibling_refuted : ¬ (⊨ᶠ spec!{ sibling }) := by sol_refute

/-- The static check refuses a `delete` of a variable the clause does not name. -/
theorem del_refused : assignableCheck (sol[A]{ del(); }) [.root "b"] = false := by decide +kernel

/-- It refuses a program that starts with a `pop`, whatever the clause. -/
theorem pop_refused {C : Contract} {Γ Δ : Ctx} {T : Ty} (b : SPath C Γ (.ref (.array T)))
    (P : Prog C Γ Δ) (locs : List SpecLoc) : assignableCheck (.cons (.pop b) P) locs = false := rfl

/-- It refuses a program that starts with a `push`, whatever the clause. -/
theorem push_refused {C : Contract} {Γ Δ : Ctx} {T : Ty} (b : SPath C Γ (.ref (.array T)))
    (v : Option (Src C Γ T)) (hd) (P : Prog C Γ Δ) (locs : List SpecLoc) :
    assignableCheck (.cons (.push b v hd) P) locs = false := rfl

/-- Limit: the static check sees the variable `a`, not the element, so it accepts `sibling`. -/
theorem sibling_accepted :
    assignableCheck (sol[A]{ sibling(); }) [.index (.root "a") (.num 0)] = true := by
  decide +kernel

end Outside

open Lean Elab Command in
run_elab do
  for target in [``spec_pay, ``pay_writes, ``run_writes, ``spec_bump, ``check_refuses,
      ``ReturnKey.spec_f, ``ReturnKey.run_writes, ``Aliases.refused, ``Aliases.references_view,
      ``Aliases.run_writes, ``Reads.refused, ``Reads.plain_pure, ``Value.value_zero,
      ``External.refused, ``External.try_refused, ``External.run_writes, ``External.run_interface,
      ``External.callee_write, ``External.callback_write, ``External.ordinary_write,
      ``Outside.del_refuted, ``Outside.grow_refuted, ``Outside.shrink_refuted,
      ``Outside.replace_refuted, ``Outside.sibling_refuted, ``Outside.del_refused,
      ``Outside.pop_refused, ``Outside.push_refused, ``Outside.sibling_accepted] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.Examples.RedTeam.Hunt.Mutability
