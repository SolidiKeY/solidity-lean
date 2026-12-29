import Solidity.Evm.Sim
import Solidity.Syntax.Splice
import Solidity.Tools.DiffTest
import Solidity.Tools.DifferentialObservationV2.ReadCorrespondence
import Solidity.Tools.DifferentialObservationV2.StateWire
import Solidity.Tools.SolCases

/-!
# Observation hunt: what the differential testers report as equal

Two findings, both in `Solidity/Tools/DiffTest.lean`. They concern its comparison, not the
compiler: `compile_correct` stays true and excludes both end pairs for the code of `P` itself.
`#difftest` exists to notice other code. `reported` below applies the comparator of `runOnce`'s
both-succeed branch to the compiled code of a second program. It is not `runOnce`: the start state
is fixed here, the initial mapping keys are left out and payments to address 3 are not refused.

## 1. A write at a mapping key that no storage names (`Unnamed`)

**Claim.** `DiffTest.lean:37-39`: the two agree when the machine represents the final state, "for
the mapping keys either storage mentions: the keys of a mapping entry nobody wrote are `0` on both
sides by construction".

**Culprit.** `differences` reads the machine at the slots of `encodeStorage` only. That the entry
is `0` is known of the typed storage; of the machine it is what the test should check. The limit
to mentioned keys is stated; the reason given for it is false, so the omission is not the harmless
one that the text describes.

**Witness.** Typed `m[1] = 7;` against the code of `m[1] = 7; m[42] = 9;`: no difference is
reported (`hidden`), slot `keccak(42, 0)` holds `9` (`machine_word`), and `ReprStore` is false
(`not_represented`). Once the typed run names `42`, the word is reported (`named_is_seen`).
**Suggested fix.** Compare the mapping slots that the machine wrote too, or say that a stray write
is not seen.

## 2. The contract's own account (`Funds`)

**Claim.** `DiffTest.lean:19`: "What is compared is what `compile_correct` claims". Its conclusion
`Sim` has `funds`: the typed `selfBalance` is the machine's balance of the contract.

**Culprit.** `differences` never reads `selfBalance`, and the list of what is not compared
(`DiffTest.lean:44-47`) does not say so.

**Witness.** The end machine with the contract's account emptied is reported equal to the typed
`100` (`drained_hidden`, `drained_funds`), and `Sim` is false (`not_sim`). So is the code that
also sends `30` away (`hidden`, `moved`); its recipient is not in the ledger, and the header says
that only the addresses in the ledger are compared.
**Suggested fix.** Compare `σ'.selfBalance` with `m'.bal m'.self`.

## The points of the hunt

"Limit" is an omission that the source states, unless marked "unstated".

1. Unnamed mapping keys: finding 1. The V2 boundary wire keeps the whole storage tree
   (`Wire.separates`). Limit: `#difftest` compares no mapping with another key type than `uint`.
2. Narrow values, in `#difftest`: `Seen.word_separates` (locals), `Seen.low_bits` (storage). In
   V2: `Wire.separates`, `Wire.signed_apart`. Limit: the V2 layout has no signedness, enum bound
   or address type (`Wire.layout_limit`). `bytesN` is not a `PrimTy`; `checkSubsetV2` refuses it.
3. Lengths: `Seen.length_only`, `Wire.separates` (shadow included). Limit: `ReprStore` leaves the
   slots past the end free, and `#difftest` does not read them (`Seen.past_end`). `checkSubsetV2`
   refuses `bytes` and `string`.
4. Nested paths: `Seen.nested` (mappings), `Seen.members` (structs); `Wire.separates` compares
   trees, not text. `SolCases` does compare printed text, but only of two `uint` roots.
5. Failures: `Wire.outcome_separates`, `Wire.panic_codes`, `Generated.failures_apart`. Limits: an
   empty revert has two V2 tags for one EVM result (`Wire.empty_revert_tags`); the model's `panic`
   has no code; `runOnce` takes a panic against a machine revert as agreement, and any machine
   revert too in code that pays, without checking that a payment was refused. Read, not proved:
   `DiffTest.lean:52-53` says that `compile_correct` excludes a diverging run, but its last case
   allows one.
6. Balances: finding 2; the V2 wire has the balance and the ledger (`Wire.separates`). Returned
   values: `Seen.returned`, `Wire.outcome_separates`. Limit: the boundary wire has no heap
   (`Wire.heap_limit`). Unstated limit: `State` has no log, so no event is compared. Read, not
   proved, and unstated: R3 of `checkStateRelationV2` compares the balances of the target and the
   sender only, so a changed balance of another known account alone is not reported.

The theorems on V2 are about its Lean codecs, not about the JavaScript readers.
-/

namespace Solidity.HuntDifferentialObservation

open Solidity.Evm Solidity.Tools
open Semantics (lookupBy encodePanic)

def u (n : Nat) (h : PrimTy.uint.inRange (n : Int) = true := by decide) : PrimTy.uint.Denote :=
  ⟨n, h⟩

/-- The contract's account starts with `100`, every other one with `0`. -/
def world : Machine := Machine.init (fun a => if a.1 = 0 then 100 else 0) (wmod 0)

def start (C : Contract) : State C [] := { State.init C with selfBalance := u 100 }

/-- The typed run of `P`. -/
def typed {C : Contract} {Γ : Ctx} (P : Prog C [] Γ) : Option (State C Γ) :=
  match Prog.run (start C) P with
  | .ok o => some o.st
  | _ => none

/-- The machine that the code of `Q` leaves. -/
def left {C : Contract} {Γ : Ctx} (Q : Prog C [] Γ) : Option Machine :=
  match run (compileProg 0 Q) world with
  | .ok m 0 => some m
  | _ => none

/-- What the comparator of `runOnce`, `differences`, reports from `start` for the typed run of `P`
and the code of `Q`: a compiler that turns `P` into the code of `Q`. -/
def reported {C : Contract} {Γ Γ' : Ctx} (P : Prog C [] Γ) (Q : Prog C [] Γ') :
    Option (List String) :=
  match typed P, left Q with
  | some σ, some m => some (differences C (P.outNames []) (storageKeys σ.storage) σ m)
  | _, _ => none

namespace Unnamed

def C : Contract := contract!{ mapping(uint => uint) m; }

def P := (sol[C]{ m[1] = 7; } : Prog C [] _)
def Q := (sol[C]{ m[1] = 7; m[42] = 9; } : Prog C [] _)
def P' := (sol[C]{ m[1] = 7; m[42] = 0; } : Prog C [] _)

def entry : Slot := .hash (wmod 42) (.root 0) 0

/-- Actual: no difference. -/
theorem hidden : reported P Q = some [] := by decide +kernel

/-- Expected: the machine holds `9` where the typed storage reads `0` (`absent`). -/
theorem machine_word : (left Q).map (·.store entry) = some 9 := by decide +kernel

/-- The same machine against a typed run that names the key. -/
theorem named_is_seen : (reported P' Q).map (·.length) = some 1 := by decide +kernel

def after : Storage C := .cons (.map (.cons (u 1) (.prim (u 7)) .nil) (.prim (u 0))) .nil

theorem typed_after : (typed P).map (·.storage) = some after := by decide +kernel

/-- The final storage reads the entry `42` at the default. -/
theorem absent : (lookupBy (((wmod 42).1 : Nat) : Int)
    (SMap.cons (u 1) (.prim (u 7)) .nil : SMap .uint (.prim .uint)).hashed).getD
      (.prim (u 0)) = .prim (u 0) := by decide +kernel

/-- `ReprStore`, the relation the header names, fails on the unreported pair, at every bound. -/
theorem not_represented (L : Nat) : ∃ σ m, typed P = some σ ∧ left Q = some m ∧
    ¬ ReprStore C L m.store σ.storage := by
  have hσ := typed_after
  have hm := machine_word
  cases h : typed P with
  | none => rw [h] at hσ; cases hσ
  | some σ =>
  cases h' : left Q with
  | none => rw [h'] at hm; cases hm
  | some m =>
  rw [h] at hσ; rw [h'] at hm
  refine ⟨σ, m, rfl, rfl, fun hr => ?_⟩
  rw [show σ.storage = after from Option.some.inj hσ] at hr
  have h9 : (m.store.cells entry).val = 9 := Option.some.inj hm
  cases hr "m" (.ref (.mapping .uint (.prim .uint))) rfl with
  | map hk =>
    have hv := hk rfl (wmod 42)
    rw [absent] at hv
    cases hv with
    | prim hv =>
      obtain ⟨a, ha, hz⟩ := hv
      have hz : (0 : Int) = a.1 := hz
      have ha : m.store.cells entry = a := Word.val.inj ha
      rw [ha] at h9
      omega

end Unnamed

namespace Funds

def C : Contract := contract!{ uint c; }

def P := (sol[C]{ c = 5; } : Prog C [] _)
def Q := (sol[C]{ c = 5; c.transfer(30); } : Prog C [] _)

/-- Actual: no difference, though `30` left the contract. -/
theorem hidden : reported P Q = some [] := by decide +kernel

/-- Expected: the typed run keeps `100` and an empty ledger, the machine has `70` and `30`. -/
theorem moved :
    (typed P).map (fun σ => (σ.selfBalance.1, σ.net.length)) = some (100, 0) ∧
    (left Q).map (fun m => (m.bal (wmod 0), m.bal (wmod 5))) = some (70, 30) := by
  decide +kernel

/-- `P`'s own end machine, its account alone drained. -/
def drained : Option Machine := (left P).map fun m =>
  { m with bal := fun a => if a = m.self then 0 else m.bal a }

/-- Actual: no difference. -/
theorem drained_hidden : (do
    let σ ← typed P
    let m ← drained
    pure (differences C (P.outNames []) (storageKeys σ.storage) σ m)) = some [] := by
  decide +kernel

/-- Expected: `100` against `0`. -/
theorem drained_funds : (typed P).map (·.selfBalance.1) = some 100 ∧
    drained.map (fun m => m.bal m.self) = some 0 := by decide +kernel

/-- `Sim`, which `compile_correct` concludes, fails on the unreported pair. -/
theorem not_sim (L b : Nat) (F : Frag []) : ∃ σ m, typed P = some σ ∧ drained = some m ∧
    ¬ Sim C L b F σ m := by
  obtain ⟨h1, h2⟩ := drained_funds
  cases h : typed P with
  | none => rw [h] at h1; cases h1
  | some σ =>
  cases h' : drained with
  | none => rw [h'] at h2; cases h2
  | some m =>
  rw [h] at h1; rw [h'] at h2
  refine ⟨σ, m, rfl, rfl, fun hs => ?_⟩
  have h3 : σ.selfBalance.1 = m.bal m.self := hs.funds
  have h1 : σ.selfBalance.1 = 100 := Option.some.inj h1
  have h2 : m.bal m.self = 0 := Option.some.inj h2
  omega

end Funds

/-! ## What `#difftest` separates -/

namespace Seen

/-- (2) Two values of one type have two words: `-1` and `255` are not cut to their low bits. -/
theorem word_separates {p : PrimTy} {v w : p.Denote} (h : wordOf p v = wordOf p w) : v = w := by
  cases p with
  | bool => cases v <;> cases w <;> first | rfl | (exact absurd h (by decide))
  | uint =>
    have hv := v.2; have hw := w.2
    simp only [PrimTy.inRange, decide_eq_true_eq] at hv hw
    have h := congrArg Fin.val (Word.val.inj h)
    change v.1.toNat % W = w.1.toNat % W at h
    rw [Nat.mod_eq_of_lt (by unfold W; omega), Nat.mod_eq_of_lt (by unfold W; omega)] at h
    exact Subtype.ext (by omega)
  | int =>
    have hv := v.2; have hw := w.2
    simp only [PrimTy.inRange, decide_eq_true_eq] at hv hw
    have h := congrArg Fin.val (Word.val.inj h)
    have hW := W_eq
    rw [sword_val (by unfold W; omega) (by unfold W; omega),
      sword_val (by unfold W; omega) (by unfold W; omega)] at h
    have h := congrArg sgn h
    rw [sgn_toWord (by unfold H; omega) (by unfold H; omega),
      sgn_toWord (by unfold H; omega) (by unfold H; omega)] at h
    exact Subtype.ext h

def A : Contract := contract!{ uint[] xs; }
def Zero := (sol[A]{ xs.push(0); } : Prog A [] _)
def Empty := (sol[A]{ delete xs; } : Prog A [] _)

/-- (3) Between `[]` and `[0]` exactly one difference is reported. The statement counts it; it does not
name the slot, which should be the length word. -/
theorem length_only : (reported Empty Zero).map (·.length) = some 1 ∧
    (reported Zero Empty).map (·.length) = some 1 := by decide +kernel

/-- (3) A word past the end is not reported; `ReprStore` leaves it free. -/
theorem past_end : (do
    let σ ← typed Empty
    let m ← left Empty
    pure (differences A (Empty.outNames []) [] σ
      { m with store := m.store.write (.data (.root 0) 0) 9 })) = some [] := by decide +kernel

def N : Contract := contract!{ mapping(uint => mapping(uint => uint)) n; }
def Row := (sol[N]{ n[1][2] = 7; } : Prog N [] _)
def Column := (sol[N]{ n[2][1] = 7; } : Prog N [] _)

/-- (4) Between `n[1][2] = 7` and `n[2][1] = 7` two differences are reported. The statement counts
them; it does not name the slots. -/
theorem nested : (reported Row Column).map (·.length) = some 2 := by decide +kernel

def I : Contract := contract!{ int i; Person p; }
def Minus := (sol[I]{ i = -1; } : Prog I [] _)
def Low := (sol[I]{ i = 255; } : Prog I [] _)
def Age := (sol[I]{ p.age = 7; } : Prog I [] _)
def Balance := (sol[I]{ p.account.balance = 7; } : Prog I [] _)

/-- (2) `-1` and `255` in storage have the same least significant byte; one difference is reported. -/
theorem low_bits : (reported Minus Low).map (·.length) = some 1 := by decide +kernel

/-- (4) Between writes to `p.age` and to `p.account.balance` two differences are reported; the
statement does not name the members. -/
theorem members : (reported Age Balance).map (·.length) = some 2 := by decide +kernel

def Seven := (sol[I]{ uint r = 7; } : Prog I [] _)
def Eight := (sol[I]{ uint r = 8; } : Prog I [] _)

/-- (6) A value local is compared: reported. No return statement is run. -/
theorem returned : (reported Seven Eight).map (·.length) = some 1 := by decide +kernel

end Seen

/-! ## The V2 codec and the generated cases -/

namespace Wire

open DifferentialObservationV2 DifferentialObservationV2.Codec
open DifferentialObservationV2.Codec.StateWire (boundarySnap encodeBoundary_injective)

/-- (1)-(4), (6): one boundary wire, one storage tree, ledger, balance and transaction. -/
theorem separates {C : Contract} {s t : State C []} (h : boundarySnap C s = boundarySnap C t) :
    s.storage = t.storage ∧ s.net = t.net ∧ s.selfBalance = t.selfBalance ∧ s.tx = t.tx := by
  have hb := encodeBoundary_injective _ _ h
  simp only [encodeState, StateWire.Boundary.mk.injEq] at hb
  obtain ⟨h1, h2, h3, h4⟩ := hb
  refine ⟨?_, ?_, Subtype.ext h3, ?_⟩
  · have := congrArg (StorageCodec.decodeFields · C.vars) h1
    simpa only [StorageCodec.decodeFields_encode, Option.some.injEq] using this
  · have := congrArg decodeLedger h2
    simpa only [decodeLedger_encodeLedger, Option.some.injEq] using this
  · have := congrArg decodeTx h4
    simpa only [decodeTx_encodeTx, Option.some.injEq] using this

/-- (5), (6): one encoded outcome, one halt with its bytes, or one end state with its locals
(the values returned) and heap. -/
theorem outcome_separates {C : Contract} {H : HTy} {Γ : Ctx} {o o' : TRes (Out C H Γ)}
    (h : encodeOutcome o = encodeOutcome o') : o = o' := by
  have := congrArg (decodeOutcome C H Γ) h
  simpa only [decodeOutcome_encode, Option.some.injEq] using this

/-- (2) `-1` and `2^256 - 1` have the same 256 bits and two wires. -/
theorem signed_apart : StateWire.encodePrimitive (.int (-1)) ≠
    StateWire.encodePrimitive (.uint (2 ^ 256 - 1)) := fun h => by
  have := congrArg StateWire.decodePrimitive h
  simp only [StateWire.decodePrimitive_encode, Option.some.injEq, reduceCtorEq] at this

/-- (2) The layout gives `int8`, `uint8` and an enum one byte each, and the same answer for an address
as for a `uint160` (the last equation compares the two answers, not their value): the source says
that signedness and enum bounds are not in it. -/
theorem layout_limit :
    Layout.valueBytes [("x", 8)] "x" .int = some 1 ∧
    Layout.valueBytes [("x", 8)] "x" .uint = some 1 ∧
    Layout.valueBytes [("x#enum", 3)] "x" .uint = some 1 ∧
    Layout.valueBytes [("x#address", 1)] "x" .uint = Layout.valueBytes [("x", 160)] "x" .uint := by
  decide +kernel

/-- (5) An empty revert keeps two tags, as the source says; the EVM result is one. -/
theorem empty_revert_tags : encodeHalt .revert ≠ encodeHalt (.revertWith []) := by decide

/-- (5) Three panic codes have three encodings; the model's own `panic` carries no code. -/
theorem panic_codes :
    ([1, 17, 18].map fun n => encodeHalt (.revertWith (encodePanic n))).Nodup := by
  decide +kernel

/-- (6) The heap is not in the boundary wire, as the source says. -/
theorem heap_limit {C : Contract} (s : State C []) :
    boundarySnap C { s with H := [], heap := Heap.empty, env := () } = boundarySnap C s := rfl

end Wire

namespace Generated

open SolCases

/-- The failure flag and the revert data that `SolCases.observation` gives a candidate. -/
def outcome (a b kind : Nat) : Option (Bool × String) := do
  let p ← (candidate kind).toOption
  let i ← (setup a b).toOption
  let .ok s := Prog.run (State.init caseContract) i | none
  let j ← (observation s.st p).toOption
  pure (← (j.getObjValAs? Bool "failed").toOption,
    ← (j.getObjValAs? String "revertData").toOption)

/-- (5) Overflow, division by zero, a failed `assert` and a plain revert are four outcomes. -/
theorem failures_apart :
    [outcome (2 ^ 256 - 1) 1 0, outcome 1 0 3, outcome 1 0 6, outcome 1 0 7].Nodup ∧
    [outcome (2 ^ 256 - 1) 1 0, outcome 1 0 3, outcome 1 0 6, outcome 1 0 7].all
      (fun o => (o.map (·.1)) == some true) = true := by decide +kernel

end Generated

open Lean Elab Command in
run_elab do
  for target in [``Unnamed.hidden, ``Unnamed.machine_word, ``Unnamed.named_is_seen,
      ``Unnamed.not_represented, ``Funds.hidden, ``Funds.moved, ``Funds.drained_hidden,
      ``Funds.drained_funds, ``Funds.not_sim, ``Seen.word_separates, ``Seen.length_only,
      ``Seen.past_end, ``Seen.nested, ``Seen.low_bits,
      ``Seen.members, ``Seen.returned, ``Wire.separates, ``Wire.outcome_separates,
      ``Wire.signed_apart, ``Wire.layout_limit, ``Wire.empty_revert_tags, ``Wire.panic_codes,
      ``Wire.heap_limit, ``Generated.failures_apart] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntDifferentialObservation
