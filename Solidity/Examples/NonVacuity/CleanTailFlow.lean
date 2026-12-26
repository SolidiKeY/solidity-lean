import Solidity.Examples.Tactics.CleanTail
import Solidity.Typing.CleanTailFlow

/-!
# `cleanTailFlowCheck` says something about real programs

Fixed programs over `Token[] tokens` (`struct Token { uint value; }`), run in the
kernel from written-out states.  The goal is neither proved nor assumed.

1. `popLast_changes`: a program `exposesNone` accepts removes an element.
2. `popHeld_flow_only`: `exposesNoneFlow` accepts a program that `exposesNone`
   refuses for the alias it holds over a `pop`.
3. `popHeld_premises`: that program meets every premise of the second part from
   one state, and its run shortens the array.
4. `leaveDirty_refused`, `check_needed`: a write through an alias left dangling
   is refused, and its run from a clean storage ends in one that is not.
5. `clean_start_needed`, `no_alias_needed`: without either premise on the start
   the second part is false.
-/

namespace Solidity.CleanTailFlowNonVacuity

open Examples.Tactics.CleanTail (leaveDirty leaveDirty_run dangling_not_clean)

/-! ## States and runs -/

/-- `Token(a)` -/
def tok (a : Int) (h : PrimTy.uint.inRange a = true := by decide) :
    SVal (.ref (.struct "Token")) :=
  .struct (.cons (.prim ⟨a, h⟩) .nil)

/-- `tokens` with the live elements `xs`, and `tail` in the slots past its length. -/
def toks {n : Nat} (xs : SVec (.ref (.struct "Token")) n) (tail : SList (.ref (.struct "Token")))
    (h : n < 2 ^ 256 := by decide) : Storage Tokens :=
  .cons (.array xs tail h) .nil

/-- `tokens.length` -/
def length : Storage Tokens → Nat
  | .cons (.array (n := n) _ _ _) _ => n

/-- The state with storage `st`, no local and no memory. -/
def start (st : Storage Tokens) : State Tokens [] :=
  { State.init Tokens with storage := st }

/-- `P` runs from `σ` without an error and ends with storage `st`. -/
def EndsIn {C : Contract} {Γ Γ' : Ctx} (P : Prog C Γ Γ') (σ : State C Γ) (st : Storage C) :
    Prop :=
  ∃ o, P.run σ = .ok o ∧ o.st.storage = st

theorem EndsIn.of_run {C : Contract} {Γ Γ' : Ctx} {P : Prog C Γ Γ'} {σ : State C Γ}
    {st : Storage C}
    (h : (P.run σ).toOption.map (fun o => o.st.storage) = some st) : EndsIn P σ st := by
  cases hr : P.run σ with
  | error e => rw [hr] at h; cases h
  | ok o => rw [hr] at h; exact ⟨o, hr, Option.some.inj h⟩

/-- `[Token(5), Token(7)]`, nothing past the end. -/
def two : Storage Tokens := toks (.cons (tok 5) (.cons (tok 7) .nil)) .nil

theorem two_clean : two.CleanTail := (Storage.cleanTailB_iff _).mp (by decide +kernel)

/-! ## 1. What `exposesNone` accepts can change an array -/

/-- `tokens.pop();` -/
def popLast := (sol[Tokens]{
  tokens.pop();
} : Prog Tokens [] _)

/-- **`exposesNone` accepts a program that removes an element**: from
`[5, 7]` it ends in `[5]`, the slot of the `7` cleared. -/
theorem popLast_changes : popLast.exposesNone = true ∧ two.CleanTail ∧
    EndsIn popLast (start two) (toks (.cons (tok 5) .nil) (.cons (tok 0) .nil)) ∧
    length two = 2 ∧ length (toks (.cons (tok 5) .nil) (.cons (tok 0) .nil)) = 1 :=
  ⟨by decide +kernel, two_clean, .of_run (by decide +kernel), rfl, rfl⟩

/-! ## 2. The flow-sensitive check accepts more -/

/-- An alias held over a `pop`, written before it and read after it. -/
def popHeld := (sol[Tokens]{
  Token storage r = tokens[0];
  r.value = 9;
  tokens.pop();
  uint v = r.value;
} : Prog Tokens [] _)

/-- **`exposesNoneFlow` accepts what `exposesNone` refuses.**  With
`Prog.exposesNoneFlow_of_exposesNone`, it accepts strictly more. -/
theorem popHeld_flow_only : popHeld.exposesNoneFlow = true ∧ popHeld.exposesNone = false :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## 3. Its premises hold together -/

/-- `[Token(9)]`, and a cleared slot past the end. -/
def one : Storage Tokens := toks (.cons (tok 9) .nil) (.cons (tok 0) .nil)

theorem popHeld_run : EndsIn popHeld (start two) one := .of_run (by decide +kernel)

/-- **Every premise of the second part holds of `popHeld` from `[5, 7]`**: the
check accepts it, the start has clean tails, its context no alias, and the run
succeeds.  The run shortens the array. -/
theorem popHeld_premises : popHeld.exposesNoneFlow = true ∧
    (start two).storage.CleanTail ∧ Ctx.hasAlias [] = false ∧
    ∃ o, popHeld.run (start two) = .ok o ∧ length (start two).storage = 2 ∧
      length o.st.storage = 1 :=
  let ⟨o, hr, hs⟩ := popHeld_run
  ⟨popHeld_flow_only.1, two_clean, rfl, o, hr, rfl, hs ▸ rfl⟩

/-! ## 4. The refusal is needed -/

/-- `leaveDirty`: `Token storage r = tokens.push(); tokens.pop(); r.value = 7;`. -/
theorem leaveDirty_refused : leaveDirty.exposesNoneFlow = false := by decide +kernel

/-- It runs from the clean initial storage to one whose tail holds the `7`. -/
theorem leaveDirty_dirties : (State.init Tokens).storage.CleanTail ∧
    EndsIn leaveDirty (State.init Tokens) Tokens.dangling ∧ ¬ Tokens.dangling.CleanTail :=
  ⟨State.init_cleanTail Tokens, .of_run leaveDirty_run, dangling_not_clean⟩

/-- **Without the check the second part is false.** -/
theorem check_needed : ¬ ∀ {C : Contract} {Γ Γ' : Ctx} (P : Prog C Γ Γ') (σ : State C Γ),
    σ.storage.CleanTail → Γ.hasAlias = false →
      ∀ (o : Out C σ.H Γ'), P.run σ = .ok o → o.st.storage.CleanTail := fun h =>
  let ⟨hc, ⟨o, hr, hs⟩, hd⟩ := leaveDirty_dirties
  hd (hs ▸ h leaveDirty (State.init Tokens) hc rfl o hr)

/-! ## 5. The premises on the start are needed -/

/-- `[5, 7]` again, but with an `8` past the end. -/
def dirtyTwo : Storage Tokens := toks (.cons (tok 5) (.cons (tok 7) .nil)) (.cons (tok 8) .nil)

/-- `popHeld` from there: the `8` is still past the end. -/
def dirtyOne : Storage Tokens := toks (.cons (tok 9) .nil) (.cons (tok 0) (.cons (tok 8) .nil))

theorem not_clean {st : Storage Tokens} (h : st.cleanTailB = false) : ¬ st.CleanTail :=
  fun hc => absurd ((Storage.cleanTailB_iff st).mpr hc) (by simp [h])

theorem popHeld_dirty : popHeld.exposesNoneFlow = true ∧ ¬ dirtyTwo.CleanTail ∧
    EndsIn popHeld (start dirtyTwo) dirtyOne ∧ ¬ dirtyOne.CleanTail :=
  ⟨popHeld_flow_only.1, not_clean (by decide +kernel), .of_run (by decide +kernel),
    not_clean (by decide +kernel)⟩

/-- **Without clean tails at the start the second part is false.** -/
theorem clean_start_needed : ¬ ∀ {C : Contract} {Γ Γ' : Ctx} (P : Prog C Γ Γ'),
    P.exposesNoneFlow = true → ∀ (σ : State C Γ), Γ.hasAlias = false →
      ∀ (o : Out C σ.H Γ'), P.run σ = .ok o → o.st.storage.CleanTail := fun h =>
  let ⟨hf, _, ⟨o, hr, hs⟩, hd⟩ := popHeld_dirty
  hd (hs ▸ h popHeld hf (start dirtyTwo) rfl o hr)

/-- `leaveDirty` up to its write. -/
def pushPop := (sol[Tokens]{
  Token storage r = tokens.push();
  tokens.pop();
} : Prog Tokens [] _)

/-- `r.value = 7;`, where `r` is a storage alias of the context. -/
def writeHeld : Prog Tokens [.alias (.struct "Token")] [.alias (.struct "Token")] :=
  .cons (.assign (.field (.alias .here) "value" rfl) (.val (.simple (.lit 7 rfl)))) .nil

/-- An empty array with a cleared slot past its end, and `r` pointing at that slot. -/
def held : State Tokens [.alias (.struct "Token")] :=
  { storage := toks .nil (.cons (tok 0) .nil), H := [], heap := Heap.empty,
    env := (some (Examples.Tactics.CleanTail.tokens.append (.at (PrimTy.dflt .uint) .nil)), ()) }

attribute [local semireducible] Path.append Path.index SVec.toList SList.toList
  SVal.defaultOf SFields.defaultOf SVec.defaultOf in
theorem held_reached : pushPop.run (State.init Tokens) = .ok ⟨held, List.prefix_refl []⟩ := rfl

theorem writeHeld_dirties : writeHeld.exposesNoneFlow = true ∧ held.storage.CleanTail ∧
    EndsIn writeHeld held Tokens.dangling :=
  ⟨by decide +kernel, (Storage.cleanTailB_iff _).mp (by decide +kernel),
    .of_run (by decide +kernel)⟩

/-- **With a storage alias in the start context the second part is false**, even
from a state a run of the contract reaches (`held_reached`). -/
theorem no_alias_needed : ¬ ∀ {C : Contract} {Γ Γ' : Ctx} (P : Prog C Γ Γ'),
    P.exposesNoneFlow = true → ∀ (σ : State C Γ), σ.storage.CleanTail →
      ∀ (o : Out C σ.H Γ'), P.run σ = .ok o → o.st.storage.CleanTail := fun h =>
  let ⟨hf, hc, o, hr, hs⟩ := writeHeld_dirties
  dangling_not_clean (hs ▸ h writeHeld hf held hc o hr)

/-! ## Axioms -/

/-- info: 'Solidity.CleanTailFlowNonVacuity.popLast_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms popLast_changes

/-- info: 'Solidity.CleanTailFlowNonVacuity.popHeld_flow_only' depends on axioms: [propext] -/
#guard_msgs in
#print axioms popHeld_flow_only

/-- info: 'Solidity.CleanTailFlowNonVacuity.popHeld_premises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms popHeld_premises

/-- info: 'Solidity.CleanTailFlowNonVacuity.leaveDirty_refused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms leaveDirty_refused

/-- info: 'Solidity.CleanTailFlowNonVacuity.check_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_needed

/-- info: 'Solidity.CleanTailFlowNonVacuity.clean_start_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms clean_start_needed

/-- info: 'Solidity.CleanTailFlowNonVacuity.held_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms held_reached

/-- info: 'Solidity.CleanTailFlowNonVacuity.no_alias_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_alias_needed

end Solidity.CleanTailFlowNonVacuity
