import Solidity.Calculus.PortedStorage
import Solidity.Calculus.PortedMemory
import Solidity.Calculus.WalkSyntax
import Solidity.Calculus.Close
import Solidity.Calculus.ExactRun
import Solidity.Calculus.ProvesDerive
import Solidity.Goals.Verifier
import Solidity.Syntax.Splice

/-!
# The twelve claimed storage and memory taclets apply to programs

`Goals.storageMemoryTacletsClaimed` says that `RuleShapes.claims` holds of twelve taclets.  The rows behind it name
constructors of two judgements beside the rule table, `PortedStorage.StorageTaclet` (seven taclets) and
`PortedMemoryTaclet` (five taclets; the two reads have a second constructor for a memory target, used in
`Examples/Calculus/PortedMemory.lean` and not here).  Here one constructor of each taclet is applied to a statement
that comes from Solidity text.

What "fires" means here:

* The strategy (`Stmt.step`) fires none of the twelve (`strategy_claims_none`): on the eight blocks
  below it takes `blockEmpty` instead.  A rule *fires* on a statement if its
  constructor derives a premise for it.  No trace command knows the two judgements, so the constructor's name in
  the proof term is the check; `#rule_of` names the strategy's rule where a neighbour is one of its statements.
* Four memory taclets find a statement as the elaborator leaves it.
* The other eight find a `Stmt.block` around statements the elaborator has already split.  It makes no such block
  of the assignment, nor of braces around it (`braces_flattened`, checked on the first).  The strategy makes one when it inlines a
  call (`internalCallExpand`): `copy(3);`, with `function copy(uint v) { v = (total = v + 1); }`, leaves it.
  The `…_reached` theorems check this, by `rfl`, from the source of the call.
* `x.pop;` (the member not called) is not in `sol{ … }`'s grammar.  The three `pop;` forms are reached from the declaration
  the importer writes for it, `uint[] storage discarded1 = x;` (`Frontend/SolcJson/Body.lean`), written by hand
  here; the importer itself is not run.

| taclet | fires on | does not fire on, and the rule that does |
|---|---|---|
| `storageCopyAssignmentValue` | `v = (total = v + 1);` `copy_rule` | `v = who().age;` `age_rule` |
| `storagePopReferenceDiscard` | `values.pop;` `drop_rule` | `matrix[0].pop;` `dropAt_rule` |
| `storagePopReference_unfold_leftFstReceiver` | `matrix[0].pop;` `dropAt_rule` | `values.pop;` `drop_rule` |
| `storagePopReference_unfold_leftCallReceiver` | `valuesRef().pop;` `dropCall_rule` | `matrix[0].pop;` `dropAt_rule` |
| `storageFieldRead_unfold_rightCallReceiver` | `v = who().age;` `age_rule` | `v = valuesRef()[0];` `first_rule` |
| `storageIndexRead_unfold_rightCallReceiver` | `v = valuesRef()[0];` `first_rule` | `v = who().age;` `age_rule` |
| `storageLocalRootPush_unfold_leftCallReceiver` | `p = peopleRef().push();` `grow_rule` | `valuesRef().pop;` `dropCall_rule` |
| `memoryFieldRead_unfold_rightSndResult` | `total = carol.age;` `fieldRead_fires` | `x = carol.age;` `memoryFieldRead` |
| `memoryIndexRead_unfold_rightSndResult` | `total = row[2];` `indexRead_fires` | `x = row[2];` `memoryIndexReadArrayValue` |
| `memoryFieldWriteCaptureSrc` | `acc.token = savings.token;` `fieldWrite_fires` | `acc.token = tok;` `memoryFieldWriteCopy` |
| `memoryIndexWriteMemRefRhsCapture` | `tokens[2] = acc.token;` `indexWrite_fires` | `tokens[2] = tok;` `memoryIndexWriteCopy` |
| `memoryIndexWriteStorageRefRhsCapture` | `accounts[2] = alice.account;`, inlined, `put_fires` | `accounts[2] = david.account;`, inlined, `blockEmpty` |

The two last sections prove a storage and a memory formula through the rule, each with a value its postcondition
rejects: `copy(3);` ends with `total == 4`, `alice.age = carol.age;`
from `carol.age == 42` with `alice.age == 42`.

Existing examples: `Examples/Calculus/PortedStorage.lean` (each storage rule used under the postcondition `true`; the
discard at an unset pointer), `Examples/Calculus/PortedMemory.lean` (each memory rule as a step under any
postcondition) and `Examples/Chains/MemoryCoverage.lean` (the strategy's rules on the memory taclets' statements).
The storage forms and `putS` are the statements of the first two, at the contexts and fresh names a call gives them.
Their theorems are not repeated.
-/

namespace Solidity.Examples.NonVacuity.StorageMemoryTaclets

open Solidity.PortedStorage
open scoped Solidity.Scoped

/-- The contract of every program below. -/
def Shop : Contract := contract!{
  uint total; uint[] values; uint[][] matrix; Person alice; Person[] people;
  function valuesRef() returns (uint[] storage r) { r = values; }
  function who() returns (Person storage r) { r = alice; }
  function peopleRef() returns (Person[] storage r) { r = people; }
  function copy(uint v) { v = (total = v + 1); }
  function age(uint v) { v = who().age; }
  function first(uint v) { v = valuesRef()[0]; }
  function grow(Person storage p) { p = peopleRef().push(); }
  function drop() { uint[] storage discarded1 = values; }
  function dropAt() { uint[] storage discarded1 = matrix[0]; }
  function dropCall() { uint[] storage discarded1 = valuesRef(); }
  function put(Account[] memory accounts) { accounts[2] = alice.account; }
  function putMem(Account[] memory accounts, Person memory david) { accounts[2] = david.account; }
}

local instance : InContract := ⟨Shop⟩

variable {m : Modality}

/-! ## Reading a statement off a program -/

/-- A statement with its contexts. -/
abbrev AnyStmt : Type := (Γ : Ctx) × (Γ' : Ctx) × Stmt Shop Γ Γ'

/-- The last statement of a program; an empty block if it has none. -/
def last : {Γ Γ' : Ctx} → Prog Shop Γ Γ' → AnyStmt
  | Γ, _, .nil => ⟨Γ, Γ, .block .nil⟩
  | _, _, .cons s .nil => ⟨_, _, s⟩
  | _, _, .cons _ (.cons t ω) => last (.cons t ω)

/-- The last statement of the program a premise unfolds to; an empty block for another premise. -/
def lastOf {Γ Γ' : Ctx} : Premise Shop Γ Γ' → AnyStmt
  | .unfold P _ => last P
  | _ => ⟨[], [], .block .nil⟩

/-- What the strategy's step on the last statement of `P` leaves last: for a call of no value, its body as a block. -/
def inlined {Γ Γ' : Ctx} (P : Prog Shop Γ Γ') : AnyStmt := lastOf (Stmt.step 1 .box (last P).2.2)

/-- The call that ends `P` is inlined to the form `F`, its fresh locals at `k`. -/
def Reaches {Δ Γ : Ctx} (P : Prog Shop [] Δ) (k : Nat) (F : Find Shop Γ) : Prop :=
  inlined P = ⟨Γ, Γ, F.stmt k⟩

/-- info: Solidity.Taclet.internalCallExpand -/
#guard_msgs in #rule_of .box (last (sol{ copy(3); })).2.2

/-! ## What the strategy does with the twelve -/

/-- No row of the strategy's table, nor of the callback rules, names one of the twelve taclets. -/
theorem strategy_claims_none : Goals.storageMemoryTaclets.all (fun t =>
    !(RuleShapes.tacletOrigins ++ RuleShapes.callbackOrigins).any fun r => r.2.taclets.contains t) = true := by
  decide +kernel

/-- On every storage form, as a statement, the strategy's table has `blockEmpty`. -/
theorem forms_blockEmpty {Γ : Ctx} (k k' : Nat) (F : Find Shop Γ) : ∃ p, Taclet Shop k' m (F.stmt k) p := by
  cases F <;> exact ⟨_, .blockEmpty⟩

/-- Braces in the source leave no block: `uint v; { v = (total = v + 1); }` is `uint v; v = (total = v + 1);`. -/
theorem braces_flattened : (sol{ uint v; { v = (total = v + 1); } } : Prog Shop [] _) =
    sol{ uint v; v = (total = v + 1); } := rfl

/-! ## The seven storage taclets

Each `…_rule` gives every premise of `StorageTaclet` on the form.  Its first half has one case, the named rule:
Lean accepts that only because no other rule's `\find` or side condition matches. -/

/-- `valuesRef()`'s body. -/
abbrev valuesBody : Prog Shop [.alias (.array (.prim .uint))] [.alias (.array (.prim .uint))] :=
  .cons (.rebind .here (.path (.loc (.root "values" rfl)))) .nil

/-- `who()`'s body. -/
abbrev whoBody : Prog Shop [.alias (.struct "Person")] [.alias (.struct "Person")] :=
  .cons (.rebind .here (.path (.loc (.root "alice" rfl)))) .nil

/-- `peopleRef()`'s body. -/
abbrev peopleBody : Prog Shop [.alias (.array (.ref (.struct "Person")))]
    [.alias (.array (.ref (.struct "Person")))] :=
  .cons (.rebind .here (.path (.loc (.root "people" rfl)))) .nil

/-- `matrix[0]` -/
abbrev matrix0 : SPath Shop [] (.array (.prim .uint)) :=
  .loc (.index (.arr .dyn) (.loc (.root "matrix" rfl)) (.simple (.lit 0 rfl)))

/-- `v + 1` -/
abbrev succV : Val Shop [.val .uint] .uint :=
  .binop .add rfl rfl (.simple (.local .here)) (.simple (.lit 1 rfl))

/-- `v = (total = v + 1);` -/
abbrev copyF : Find Shop [.val .uint] := .assignValue .here (.root "total" rfl) succV

/-- `values.pop;` -/
abbrev dropF : Find Shop [] := .popRef (.loc (.root "values" rfl))

/-- `matrix[0].pop;` -/
abbrev dropAtF : Find Shop [] := .popRef matrix0

/-- `valuesRef().pop;` -/
abbrev dropCallF : Find Shop [] := .callPopRef "valuesRef" .nil (fsp 2) valuesBody

/-- `v = who().age;` -/
abbrev ageF : Find Shop [.val .uint] := .callFieldRead (.local .here) "who" .nil (fsp 3) whoBody "age" rfl

/-- `v = valuesRef()[0];` -/
abbrev firstF : Find Shop [.val .uint] :=
  .callIndexRead (.local .here) (.arr .dyn) "valuesRef" .nil (fsp 3) valuesBody (.simple (.lit 0 rfl))

/-- `p = peopleRef().push();` -/
abbrev growF : Find Shop [.alias (.struct "Person"), .alias (.struct "Person")] :=
  .callPush .here "peopleRef" .nil (fsp 4) peopleBody rfl

/-- `copy(3);` is inlined to `v = (total = v + 1);`. -/
theorem copy_reached : Reaches (sol{ copy(3); }) 2 copyF := rfl

/-- `drop();` is inlined to `values.pop;`. -/
theorem drop_reached : Reaches (sol{ drop(); }) 1 dropF := rfl

/-- `dropAt();` is inlined to `matrix[0].pop;`. -/
theorem dropAt_reached : Reaches (sol{ dropAt(); }) 1 dropAtF := rfl

/-- `dropCall();` is inlined to `valuesRef().pop;`. -/
theorem dropCall_reached : Reaches (sol{ dropCall(); }) 1 dropCallF := rfl

/-- `age(3);` is inlined to `v = who().age;`. -/
theorem age_reached : Reaches (sol{ age(3); }) 2 ageF := rfl

/-- `first(3);` is inlined to `v = valuesRef()[0];`. -/
theorem first_reached : Reaches (sol{ first(3); }) 2 firstF := rfl

/-- `grow(alice);` is inlined to `p = peopleRef().push();`. -/
theorem grow_reached : Reaches (sol{ grow(alice); }) 3 growF := rfl

/-- `storageCopyAssignmentValue`, and no other storage rule, fires on `v = (total = v + 1);`. -/
theorem copy_rule {p} : StorageTaclet Shop 2 m copyF p ↔
    p = .unfold (assignValueProg 2 .here (.root "total" rfl) succV) (.push .refl) :=
  ⟨fun | .storageCopyAssignmentValue => rfl, fun h => h ▸ .storageCopyAssignmentValue⟩

/-- `storagePopReferenceDiscard`, and no other storage rule, fires on `values.pop;`. -/
theorem drop_rule {p} : StorageTaclet Shop 1 m dropF p ↔ p = .unfold .nil .refl :=
  ⟨fun | .storagePopReferenceDiscard _ _ => rfl,
    fun h => h ▸ .storagePopReferenceDiscard rfl fun _ => ⟨_, rfl⟩⟩

/-- `storagePopReference_unfold_leftFstReceiver`, and no other storage rule, fires on `matrix[0].pop;`. -/
theorem dropAt_rule {p} : StorageTaclet Shop 1 m dropAtF p ↔
    p = .unfold (popRefUnfoldProg 1 matrix0) (.push .refl) :=
  ⟨fun | .storagePopReference_unfold_leftFstReceiver _ => rfl,
    fun h => h ▸ .storagePopReference_unfold_leftFstReceiver rfl⟩

/-- `storagePopReference_unfold_leftCallReceiver`, and no other storage rule, fires on `valuesRef().pop;`. -/
theorem dropCall_rule {p} : StorageTaclet Shop 1 m dropCallF p ↔
    p = .unfold (callPopRefUnfoldProg 1 "valuesRef" .nil (fsp 2) valuesBody) (.push (.push .refl)) :=
  ⟨fun | .storagePopReference_unfold_leftCallReceiver => rfl,
    fun h => h ▸ .storagePopReference_unfold_leftCallReceiver⟩

/-- `storageFieldRead_unfold_rightCallReceiver`, and no other storage rule, fires on `v = who().age;`. -/
theorem age_rule {p} : StorageTaclet Shop 2 m ageF p ↔
    p = .unfold (callFieldReadProg 2 (.local .here) "who" .nil (fsp 3) whoBody "age" rfl)
      (.push (.push .refl)) :=
  ⟨fun | .storageFieldRead_unfold_rightCallReceiver => rfl,
    fun h => h ▸ .storageFieldRead_unfold_rightCallReceiver⟩

/-- `storageIndexRead_unfold_rightCallReceiver`, and no other storage rule, fires on `v = valuesRef()[0];`. -/
theorem first_rule {p} : StorageTaclet Shop 2 m firstF p ↔
    p = .unfold (callIndexReadProg 2 (.local .here) (.arr .dyn) "valuesRef" .nil (fsp 3) valuesBody
      (.simple (.lit 0 rfl))) (.push (.push .refl)) :=
  ⟨fun | .storageIndexRead_unfold_rightCallReceiver => rfl,
    fun h => h ▸ .storageIndexRead_unfold_rightCallReceiver⟩

/-- `storageLocalRootPush_unfold_leftCallReceiver`, and no other storage rule, fires on `p = peopleRef().push();`. -/
theorem grow_rule {p} : StorageTaclet Shop 3 m growF p ↔
    p = .unfold (callPushProg 3 .here "peopleRef" .nil (fsp 4) peopleBody rfl) (.push (.push .refl)) :=
  ⟨fun | .storageLocalRootPush_unfold_leftCallReceiver => rfl,
    fun h => h ▸ .storageLocalRootPush_unfold_leftCallReceiver⟩

/-- On `p.pop;` through a storage pointer no storage rule fires under the diamond (the discard's deviation from
solkey, `Calculus/PortedStorage.lean`). -/
theorem dropPointer_none {k : Nat} {p} : ¬ StorageTaclet Shop k .diamond
    (Γ := [.alias (.array (.prim .uint))]) (.popRef (.alias .here)) p := by
  intro d
  cases d with
  | storagePopReferenceDiscard _ h => exact nomatch h rfl
  | storagePopReference_unfold_leftFstReceiver h => cases h

/-! ## The five memory taclets

A neighbour has no `PortedMemoryTaclet` premise at all; `#rule_of` names the strategy's rule for it. -/

/-- `memoryFieldRead_unfold_rightSndResult` fires on `total = carol.age;`. -/
theorem fieldRead_fires : ∃ p, PortedMemoryTaclet Shop 1 m (last (sol{ Person memory carol; total = carol.age; })).2.2 p :=
  ⟨_, .memoryFieldRead_unfold_rightSndResult⟩

/-- No ported memory rule fires on `x = carol.age;`: the target is a local. -/
theorem fieldRead_neighbour {k : Nat} {p} :
    ¬ PortedMemoryTaclet Shop k m (last (sol{ Person memory carol; uint x; x = carol.age; })).2.2 p :=
  nofun

/-- info: Solidity.Taclet.memoryFieldRead -/
#guard_msgs in #rule_of .box (last (sol{ Person memory carol; uint x; x = carol.age; })).2.2

/-- `memoryIndexRead_unfold_rightSndResult` fires on `total = row[2];`. -/
theorem indexRead_fires : ∃ p, PortedMemoryTaclet Shop 1 m (last (sol{ uint[] memory row; total = row[2]; })).2.2 p :=
  ⟨_, .memoryIndexRead_unfold_rightSndResult⟩

/-- No ported memory rule fires on `x = row[2];`: the target is a local. -/
theorem indexRead_neighbour {k : Nat} {p} :
    ¬ PortedMemoryTaclet Shop k m (last (sol{ uint[] memory row; uint x; x = row[2]; })).2.2 p :=
  nofun

/-- info: Solidity.Taclet.memoryIndexReadArrayValue -/
#guard_msgs in #rule_of .box (last (sol{ uint[] memory row; uint x; x = row[2]; })).2.2

/-- `memoryFieldWriteCaptureSrc` fires on `acc.token = savings.token;`. -/
theorem fieldWrite_fires : ∃ p, PortedMemoryTaclet Shop 1 m (last (sol{
    Account memory acc; Account memory savings; acc.token = savings.token; })).2.2 p :=
  ⟨_, .memoryFieldWriteCaptureSrc rfl rfl⟩

/-- No ported memory rule fires on `acc.token = tok;`: the source is a memory local. -/
theorem fieldWrite_neighbour {k : Nat} {p} :
    ¬ PortedMemoryTaclet Shop k m (last (sol{ Account memory acc; Token memory tok; acc.token = tok; })).2.2 p :=
  fun | .memoryFieldWriteCaptureSrc h _ => nomatch h

/-- info: Solidity.Taclet.memoryFieldWriteCopy -/
#guard_msgs in #rule_of .box (last (sol{ Account memory acc; Token memory tok; acc.token = tok; })).2.2

/-- `memoryIndexWriteMemRefRhsCapture` fires on `tokens[2] = acc.token;`. -/
theorem indexWrite_fires : ∃ p, PortedMemoryTaclet Shop 1 m (last (sol{
    Token[] memory tokens; Account memory acc; tokens[2] = acc.token; })).2.2 p :=
  ⟨_, .memoryIndexWriteMemRefRhsCapture rfl rfl⟩

/-- No ported memory rule fires on `tokens[2] = tok;`: the source is a memory local. -/
theorem indexWrite_neighbour {k : Nat} {p} :
    ¬ PortedMemoryTaclet Shop k m (last (sol{ Token[] memory tokens; Token memory tok; tokens[2] = tok; })).2.2 p :=
  fun | .memoryIndexWriteMemRefRhsCapture h _ => nomatch h

/-- info: Solidity.Taclet.memoryIndexWriteCopy -/
#guard_msgs in #rule_of .box (last (sol{ Token[] memory tokens; Token memory tok; tokens[2] = tok; })).2.2

/-- `{ Account memory mv3 = alice.account; accounts[2] = mv3; }`, under `put`'s parameter and its caller's locals. -/
abbrev putS : Stmt Shop [.mem (.array (.ref (.struct "Account"))), .mem (.array (.ref (.struct "Account"))),
    .mem (.array (.ref (.struct "Account")))] [.mem (.array (.ref (.struct "Account"))),
    .mem (.array (.ref (.struct "Account"))), .mem (.array (.ref (.struct "Account")))] :=
  .block (.cons (.declMem (.struct "Account") (fmv 3)
      (some (.copy (.loc (.field (.loc (.root "alice" rfl)) "account" rfl)) rfl)) rfl rfl)
    (.cons (.assignMem (.index .dyn (.var (.there .here) rfl) (.simple (.lit 2 rfl)))
      (.ref (.var .here rfl))) .nil))

/-- `put(accounts);` is inlined to the block of `accounts[2] = alice.account;`. -/
theorem put_reached : inlined (sol{ Account[] memory accounts; put(accounts); }) = ⟨_, _, putS⟩ := rfl

/-- `memoryIndexWriteStorageRefRhsCapture` fires on that block. -/
theorem put_fires : ∃ p, PortedMemoryTaclet Shop 3 m putS p :=
  ⟨_, .memoryIndexWriteStorageRefRhsCapture (R := .array (.ref (.struct "Account")))
    (R' := .struct "Account") (mk := .dyn) (ie := .simple (.lit 2 rfl)) (mv₁ := .var .here rfl)
    (src := .loc (.field (.loc (.root "alice" rfl)) "account" rfl)) (hm := rfl)⟩

/-- info: Solidity.Taclet.blockEmpty -/
#guard_msgs in #rule_of .box putS

/-- No ported memory rule fires on the block `putMem(accounts, david);` is inlined to, `{ accounts[2] = david.account; }`:
its source is in memory. -/
theorem putMem_neighbour {k : Nat} {p} : ¬ PortedMemoryTaclet Shop k m (inlined (sol{
    Account[] memory accounts; Person memory david; putMem(accounts, david); })).2.2 p := nofun

/-- info: Solidity.Taclet.blockEmpty -/
#guard_msgs in #rule_of .box (inlined (sol{
  Account[] memory accounts; Person memory david; putMem(accounts, david); })).2.2

/-! ## A storage formula proved through its rule -/

/-- A valid implication under a hidden binder, used at one value. -/
theorem under {t : LTy} {x : Var} {φ ψ : Fml Shop [t]} (h : Fml.Valid (.bind .diamond x t (.imp φ ψ)))
    {σ : State Shop []} {v : t.TDenote Shop σ.H} (hφ : holds (σ.push v) φ) : holds (σ.push v) ψ :=
  h σ v hφ

/-- `⟨ copy(3); ⟩ total == 4`: the call inlined, its parameter bound, then `storageCopyAssignmentValue` (`copy_rule`)
on `v = (total = v + 1);`; the strategy proves the rule's premise. -/
theorem copy_post : Fml.Valid (dl!{ ⟨ copy(3); ⟩ total == 4 } : Fml Shop []) := by
  intro σ
  refine Stmt.sound 1 .diamond _ _ rfl σ .nil .nil _ ?_
  refine (holds_modal_cons_iff σ _ _ _ _ _).mpr
    (show holds (σ.push (t := .val .uint) ⟨3, rfl⟩) _ ∧ _ from ⟨?_, nofun⟩)
  refine (copy_rule.mpr rfl).sound _ _ _ _ ?_
  refine under (x := .user "v") (φ := .eq (p := .uint) (.pvV .here) (.app0 (.lit ⟨3, rfl⟩))) ?_ rfl
  apply Proves.fmlValid; sol_derive; sol_leaf; sol_close

/-- The postcondition fails where `total` is another value: it is 0 in the initial state. -/
theorem copy_other : ¬ holds (State.init Shop) (dl!{ total == 4 }) := fun h => nomatch h

/-- `⟨ copy(3); ⟩ total == 5` is not valid: the run from the initial state ends with another value. -/
theorem copy_not : ¬ Fml.Valid (dl!{ ⟨ copy(3); ⟩ total == 5 } : Fml Shop []) :=
  fun h => nomatch (h (State.init Shop)).1

/-! ## A memory formula proved through its rule -/

/-- `carol.age == 42 → ⟨ alice.age = carol.age; ⟩ alice.age == 42`, by `memoryFieldRead_unfold_rightSndResult`; the
strategy proves the rule's premise. -/
theorem mem_post : Fml.Valid (dl!{ (carol.age == 42 → ⟨ alice.age = carol.age; ⟩ alice.age == 42)
    where Person memory carol } : Fml Shop []) := by
  intro σ v h
  refine PortedMemoryTaclet.sound (k := 1) .memoryFieldRead_unfold_rightSndResult _ .nil .nil _ ?_
  refine under (x := .user "carol") ?_ h
  apply Proves.fmlValid; sol_derive; sol_leaf; sol_close

/-- The postcondition fails where `alice.age` is another value: it is 0 in the initial state. -/
theorem mem_other : ¬ holds (State.init Shop) (dl!{ alice.age == 42 }) := by
  show ¬ Tm.denote _ _ = Tm.denote _ _; decide +kernel

/-- The state after `Person memory carol; carol.age = 42;` from the initial one. -/
def carol42 : State Shop [.mem (.struct "Person")] :=
  match Prog.runSt (State.init Shop) (sol{ Person memory carol; carol.age = 42; }) with
  | .ok τ => τ
  | .error _ => (State.init Shop).push none

/-- One run that ends does not satisfy two postconditions that exclude each other. -/
theorem other {Γ Γ₁ Γ₀ : Ctx} {σ : State Shop Γ} {P : Prog Shop Γ Γ₁} {κ : Frames Shop Γ₁ Γ₀}
    {φ ψ : Fml Shop Γ₀} (h : holds σ (.modal .diamond P κ φ)) (h' : holds σ (.modal .diamond P κ ψ))
    (ends : (Prog.runFrames σ P κ).isOk = true) (hne : ∀ τ, holds τ φ → ¬ holds τ ψ) : False := by
  change Modality.afterRunTR _ _ _ at h h'
  generalize Prog.runFrames σ P κ = r at h h' ends
  cases r with
  | ok τ => exact hne τ h.1 h'.1
  | error => cases ends

/-- With `alice.age == 43` the formula is not valid: it fails at `carol42`, which meets the precondition. -/
theorem mem_not : ¬ Fml.Valid (dl!{ (carol.age == 42 → ⟨ alice.age = carol.age; ⟩ alice.age == 43)
    where Person memory carol } : Fml Shop []) := by
  intro h
  have h₁ := mem_post carol42.glob carol42.env.1 (by
    show Tm.denote _ _ = Tm.denote _ _; decide +kernel)
  have h₂ := h carol42.glob carol42.env.1 (by
    show Tm.denote _ _ = Tm.denote _ _; decide +kernel)
  exact other h₁ h₂ (by decide +kernel) fun _ h h' => nomatch h.symm.trans h'

/-- info: 'Solidity.Examples.NonVacuity.StorageMemoryTaclets.strategy_claims_none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms strategy_claims_none

/-- info: 'Solidity.Examples.NonVacuity.StorageMemoryTaclets.copy_reached' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms copy_reached

/-- info: 'Solidity.Examples.NonVacuity.StorageMemoryTaclets.grow_rule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms grow_rule

/-- info: 'Solidity.Examples.NonVacuity.StorageMemoryTaclets.put_fires' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms put_fires

/-- info: 'Solidity.Examples.NonVacuity.StorageMemoryTaclets.copy_post' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms copy_post

/-- info: 'Solidity.Examples.NonVacuity.StorageMemoryTaclets.copy_not' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms copy_not

/-- info: 'Solidity.Examples.NonVacuity.StorageMemoryTaclets.mem_post' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_post

/-- info: 'Solidity.Examples.NonVacuity.StorageMemoryTaclets.mem_not' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_not

end Solidity.Examples.NonVacuity.StorageMemoryTaclets
