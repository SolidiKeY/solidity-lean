import Solidity.Evm.SimLemmas
import Solidity.Evm.Compile

/-!
# Legal stack emission for a wide reference `push`

`rows.push(one)` with a static reference value of `n` leaves compiles
(`pushCode`, `Evm/Compile.lean`) to the two paths' code followed by a tail,
`oldPushTail`, that loads the `n` words under the source slot and then fetches
the array's slot from under them with `DUP(n+1)`: no EVM opcode once `n ≥ 16`
(the opcodes end at `DUP16`/`SWAP16`).

`legalPushTail` is the replacement.  Below sixteen leaves it *is* the old tail.
From sixteen on it is `schedPushTail`, a legal schedule: both slots stay on top
while the words are loaded (`SWAP2; SWAP1` puts each word under the pair
instead of `SWAP1` under the source alone), so the array's slot is on top when
the source is popped and no deep `DUP` is needed.

* `legalPushTail_legal`, `legalPushTail_index`: every `DUP`/`SWAP` index of the
  tail lies in `1..16`, for every list of leaves.
* `legalPushTail_run`: on **every** machine the tail's outcome under the
  current `Instr.step` is the old tail's: the same machine (stack, storage,
  all of memory) or the same revert or fault.  No premise on the leaves, the
  stack or the store.
* **No scratch cell.**  The schedule uses the stack only (no `MSTORE`), so no
  memory invariant has to be extended.

For the parent step: `pushCodeLegal` is `pushCode` with the tail swapped
(`pushCode_copy` names the old tail inside `pushCode`); nothing is wired into
`compileProg` here.  The tail definitions (`oldPushTail`, `loadLeavesUnder`,
`schedPushTail`, `legalPushTail`) need `Evm/Layout.lean` only, so they can
move there for `Compile.lean` to use.  The tails differ in length, so the
equality is of runs from the tail's start (`run`, no jump pending:
`run_append_legalPushTail`); a jump into the tail's middle has no counterpart.
-/

namespace Solidity
namespace Evm

variable {C : Contract}

/-! ## The sequences -/

/-- The tail of `pushCode`'s static copy as it is today, after the two paths:
`… s src → …`, with `DUP(n+1)` for `n` leaves. -/
def oldPushTail (os : List Nat) (z : Nat) : List Instr :=
  loadLeaves os ++ [.pop, .dup (os.length + 1)] ++ pushSlotCode z ++
    storeLeaves os.reverse ++ [.pop, .pop]

/-- `… s src → … v₁ … vₖ s src`: the words at `src + o` loaded in order under
*both* slots. -/
def loadLeavesUnder (os : List Nat) : List Instr :=
  os.flatMap fun o => [.dup 1, .push (.val (wmod o)), .add, .sload, .swap 2, .swap 1]

/-- The legal schedule: load under both slots, drop the source, grow the
array, store. -/
def schedPushTail (os : List Nat) (z : Nat) : List Instr :=
  loadLeavesUnder os ++ [.pop] ++ pushSlotCode z ++ storeLeaves os.reverse ++ [.pop]

/-- **The replacement tail**: the old one while its `DUP` is an opcode, the
legal schedule from sixteen leaves on. -/
def legalPushTail (os : List Nat) (z : Nat) : List Instr :=
  if os.length < 16 then oldPushTail os z else schedPushTail os z

/-- Below sixteen leaves nothing changes. -/
theorem legalPushTail_narrow {os : List Nat} (h : os.length < 16) (z : Nat) :
    legalPushTail os z = oldPushTail os z := if_pos h

/-- From sixteen leaves on the schedule is used. -/
theorem legalPushTail_wide {os : List Nat} (h : 16 ≤ os.length) (z : Nat) :
    legalPushTail os z = schedPushTail os z := if_neg (Nat.not_lt.2 h)

/-- `pushCode` with the legal tail. -/
def pushCodeLegal (b : Nat) {Γ : Ctx} : {E : Ty} → Option (Solidity.Src C Γ E) →
    Solidity.SPath C Γ (.array E) → List Instr
  | _, some (@Solidity.Src.copy _ _ R p _), q =>
    compileSPath b q ++ compileSPath b p ++ legalPushTail (leaves (.ref R)) (size (.ref R))
  | _, v, q => pushCode b v q

/-- The old tail is the tail of today's `pushCode`. -/
theorem pushCode_copy (b : Nat) {Γ : Ctx} {R : RefTy} (p : Solidity.SPath C Γ (.ref R))
    (h : (Ty.ref R).mapFree = true) (q : Solidity.SPath C Γ (.array (.ref R))) :
    pushCode b (some (Solidity.Src.copy p h)) q =
      compileSPath b q ++ compileSPath b p ++ oldPushTail (leaves (.ref R)) (size (.ref R)) := by
  simp only [pushCode, oldPushTail, List.append_assoc]

/-! ## Legal indices -/

mutual
/-- An instruction whose `DUP`/`SWAP` indices, a loop's included, are opcodes:
`1..16`. -/
def Instr.legal : Instr → Bool
  | .dup n | .swap n => decide (1 ≤ n ∧ n ≤ 16)
  | .loop c b => legalCode c && legalCode b
  | _ => true
/-- Code of legal instructions. -/
def legalCode : List Instr → Bool
  | [] => true
  | i :: c => i.legal && legalCode c
end

theorem legalCode_append (c₁ c₂ : List Instr) :
    legalCode (c₁ ++ c₂) = (legalCode c₁ && legalCode c₂) := by
  induction c₁ with
  | nil => rfl
  | cons i c ih => simp only [List.cons_append, legalCode, ih, Bool.and_assoc]

theorem legalCode_flatMap {α : Type} {f : α → List Instr} (h : ∀ a, legalCode (f a) = true) :
    ∀ os : List α, legalCode (os.flatMap f) = true
  | [] => rfl
  | o :: os => by
    rw [List.flatMap_cons, legalCode_append, h o, legalCode_flatMap h os]; rfl

theorem legalCode_addRep : ∀ z, legalCode (addRep z) = true
  | 0 => rfl
  | z + 1 => by rw [addRep, legalCode_append, legalCode_addRep z]; rfl

theorem legalCode_pushSlotCode (z : Nat) : legalCode (pushSlotCode z) = true := by
  simp only [pushSlotCode, elemSlot, legalCode_append, legalCode_addRep, Bool.and_true]; rfl

/-- Legal code holds legal instructions. -/
theorem legalCode_mem {c : List Instr} (h : legalCode c = true) {i : Instr} (hi : i ∈ c) :
    i.legal = true := by
  induction c with
  | nil => cases hi
  | cons j c ih =>
    simp only [legalCode, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hi with rfl | hi
    · exact h.1
    · exact ih h.2 hi

/-- **Every `DUP`/`SWAP` of the replacement tail is an opcode**, for every
list of leaves and element size. -/
theorem legalPushTail_legal (os : List Nat) (z : Nat) : legalCode (legalPushTail os z) = true := by
  have hs : legalCode (storeLeaves os.reverse) = true := legalCode_flatMap (fun _ => rfl) _
  unfold legalPushTail
  split
  · next h =>
    have hl : legalCode (loadLeaves os) = true := legalCode_flatMap (fun _ => rfl) _
    simp only [oldPushTail, legalCode_append, hl, hs, legalCode_pushSlotCode, legalCode,
      Instr.legal, Bool.and_true, Bool.true_and, decide_eq_true_eq]
    omega
  · have hl : legalCode (loadLeavesUnder os) = true := legalCode_flatMap (fun _ => rfl) _
    simp only [schedPushTail, legalCode_append, hl, hs, legalCode_pushSlotCode, Bool.and_true]
    rfl

/-- The same, read off the instructions: an index `n` of the tail has
`1 ≤ n ≤ 16`. -/
theorem legalPushTail_index (os : List Nat) (z n : Nat)
    (h : Instr.dup n ∈ legalPushTail os z ∨ Instr.swap n ∈ legalPushTail os z) :
    1 ≤ n ∧ n ≤ 16 := by
  rcases h with h | h <;>
    simpa only [Instr.legal, decide_eq_true_eq] using legalCode_mem (legalPushTail_legal os z) h

/-! ## The same run -/

/-- `pushSlotCode` reads the stack's top only: it faults, reverts, or leaves
one slot and one store, whatever lies below. -/
theorem pushSlotCode_frame (m : Machine) (z : Nat) (b : Word) :
    (∀ st, run (pushSlotCode z) { m with stack := b :: st } = .fault) ∨
    (∀ st, run (pushSlotCode z) { m with stack := b :: st } = .revert) ∨
    ∃ d sto, ∀ st, run (pushSlotCode z) { m with stack := b :: st } =
      .ok { m with stack := .slot d :: st, store := sto } 0 := by
  cases b with
  | val x => exact .inl fun st => by simp [pushSlotCode, run, Instr.step, Machine.next]
  | slot s =>
    by_cases hl : m.store s < Lmax
    · exact .inr (.inr ⟨_, _, fun st => pushSlotCode_run m st z s hl⟩)
    · exact .inr (.inl fun st => by
        simp [pushSlotCode, assertTop, run, Instr.step, Machine.next, hl, bword])

/-- After the loads the two tails agree: the array's slot fetched from under
the words, or already on top. -/
theorem tails_run (m : Machine) (z n : Nat) (os : List Nat) (hos : ∀ o ∈ os, o < W)
    (vs : List (Fin W)) (h : os.length = vs.length) (hn : n = vs.length) (a b : Word)
    (st : List Word) :
    run ([.pop] ++ pushSlotCode z ++ storeLeaves os ++ [.pop])
        { m with stack := a :: b :: (vs.map Word.val ++ st) } =
      run ([.pop, .dup (n + 1)] ++ pushSlotCode z ++ storeLeaves os ++ [.pop, .pop])
        { m with stack := a :: (vs.map Word.val ++ b :: st) } := by
  subst hn
  simp only [List.append_assoc]
  rw [run_append_ok (c₁ := [.pop]) (m' := { m with stack := b :: (vs.map Word.val ++ st) }) rfl,
    run_append_ok (c₁ := [.pop, .dup (vs.length + 1)])
      (m' := { m with stack := b :: (vs.map Word.val ++ b :: st) })
      (by simp [run, Instr.step, Machine.next])]
  rcases pushSlotCode_frame m z b with hf | hr | ⟨d, sto, hok⟩
  · rw [run_append_fault (hf _), run_append_fault (hf _)]
  · rw [run_append_revert (hr _), run_append_revert (hr _)]
  · rw [run_append_ok (hok _), run_append_ok (hok _),
      run_append_ok (storeLeaves_run m d os vs st sto hos h),
      run_append_ok (storeLeaves_run m d os vs (b :: st) sto hos h)]
    rfl

/-- `loadLeavesUnder`: the words at `s + o`, pushed in order below both slots. -/
theorem loadLeavesUnder_run (m : Machine) (s : Slot) (b : Word) : ∀ (os : List Nat),
    (∀ o ∈ os, o < W) → ∀ (st : List Word),
    run (loadLeavesUnder os) { m with stack := .slot s :: b :: st } =
      .ok { m with stack := .slot s :: b ::
        ((os.map fun o => m.store.cells (s.add o)).reverse.map Word.val ++ st) } 0
  | [], _, st => rfl
  | o :: os, hos, st => by
    rw [loadLeavesUnder, List.flatMap_cons, ← loadLeavesUnder,
      run_append_ok
        (m' := { m with stack := .slot s :: b :: .val (m.store.cells (s.add o)) :: st })
        (by simp [run, Instr.step, Machine.next, Nat.mod_eq_of_lt (hos o List.mem_cons_self)]),
      loadLeavesUnder_run m s b os fun o' h' => hos o' (List.mem_cons_of_mem _ h')]
    simp

/-- The schedule against the old tail, for offsets that are words. -/
theorem schedPushTail_run_fit (os : List Nat) (hos : ∀ o ∈ os, o < W) (z : Nat) (m : Machine) :
    run (schedPushTail os z) m = run (oldPushTail os z) m := by
  suffices key : ∀ stk, run (schedPushTail os z) { m with stack := stk } =
      run (oldPushTail os z) { m with stack := stk } from key m.stack
  have hrev : ∀ o ∈ os.reverse, o < W := fun o h => hos o (List.mem_reverse.1 h)
  intro stk
  -- both slots there and the source a slot: the loads, then `tails_run`
  have full : ∀ (src : Slot) (b : Word) (st : List Word),
      run (schedPushTail os z) { m with stack := .slot src :: b :: st } =
        run (oldPushTail os z) { m with stack := .slot src :: b :: st } := fun src b st => by
    simp only [schedPushTail, oldPushTail, List.append_assoc]
    rw [run_append_ok (loadLeavesUnder_run m src b os hos st),
      run_append_ok (loadLeaves_run m src os hos (b :: st))]
    simpa only [List.append_assoc] using
      tails_run m z os.length os.reverse hrev _ (by simp) (by simp) (.slot src) b st
  cases os with
  | nil =>
    match stk with
    | [] => simp [schedPushTail, oldPushTail, loadLeaves, loadLeavesUnder, run, Instr.step]
    | [a] =>
      simp [schedPushTail, oldPushTail, loadLeaves, loadLeavesUnder, pushSlotCode, run,
        Instr.step, Machine.next]
    | a :: b :: st =>
      simpa only [schedPushTail, oldPushTail, loadLeaves, loadLeavesUnder, List.flatMap_nil,
        List.nil_append, List.reverse_nil, List.length_nil, List.append_assoc] using
        tails_run m z 0 [] (by simp) [] rfl rfl a b st
  | cons o os =>
    match stk with
    | [] => simp [schedPushTail, oldPushTail, loadLeaves, loadLeavesUnder, run, Instr.step]
    | .val x :: st =>
      simp [schedPushTail, oldPushTail, loadLeaves, loadLeavesUnder, run, Instr.step,
        Machine.next]
    | .slot src :: b :: st => exact full src b st
    | [.slot src] =>
      have hnew : run (schedPushTail (o :: os) z) { m with stack := [.slot src] } = .fault := by
        simp [schedPushTail, loadLeavesUnder, run, Instr.step, Machine.next]
      have hold : run (oldPushTail (o :: os) z) { m with stack := [.slot src] } = .fault := by
        simp only [oldPushTail, List.append_assoc]
        rw [run_append_ok (loadLeaves_run m src (o :: os) hos [])]
        simp [run, Instr.step, Machine.next]
      rw [hnew, hold]

theorem wmod_mod (o : Nat) : wmod (o % W) = wmod o := Fin.ext (Nat.mod_mod _ _)

/-- **The schedule runs as the old tail** on every machine, for every list of
leaves: the code only ever uses an offset's word. -/
theorem schedPushTail_run (os : List Nat) (z : Nat) (m : Machine) :
    run (schedPushTail os z) m = run (oldPushTail os z) m := by
  have hs : schedPushTail os z = schedPushTail (os.map (· % W)) z := by
    simp only [schedPushTail, loadLeavesUnder, storeLeaves, ← List.map_reverse,
      List.flatMap_map, wmod_mod]
  have ho : oldPushTail os z = oldPushTail (os.map (· % W)) z := by
    simp only [oldPushTail, loadLeaves, storeLeaves, ← List.map_reverse, List.flatMap_map,
      wmod_mod, List.length_map]
  rw [hs, ho]
  exact schedPushTail_run_fit _ (fun o h => by
    obtain ⟨o', -, rfl⟩ := List.mem_map.1 h
    exact Nat.mod_lt _ W_pos) z m

/-- **The replacement tail runs as the old tail**: on every machine, for every
list of leaves and element size, the same outcome under today's `Instr.step`:
the same stack, storage and memory, or the same revert or fault. -/
theorem legalPushTail_run (os : List Nat) (z : Nat) (m : Machine) :
    run (legalPushTail os z) m = run (oldPushTail os z) m := by
  unfold legalPushTail
  split
  · rfl
  · exact schedPushTail_run os z m

/-- After any code that ends with no jump pending (the two paths), the
replacement tail runs as the old one. -/
theorem run_append_legalPushTail (c : List Instr) (os : List Nat) (z : Nat) (m : Machine)
    (hk : ∀ m' k, run c m = .ok m' k → k = 0) :
    run (c ++ legalPushTail os z) m = run (c ++ oldPushTail os z) m := by
  cases h : run c m with
  | ok m' k =>
    obtain rfl := hk m' k h
    rw [run_append_ok h, run_append_ok h, legalPushTail_run]
  | revert => rw [run_append_revert h, run_append_revert h]
  | fault => rw [run_append_fault h, run_append_fault h]

/-- **`pushCodeLegal` runs as `pushCode`** wherever the two paths end with no
jump pending. -/
theorem pushCodeLegal_run (b : Nat) {Γ : Ctx} {R : RefTy} (p : Solidity.SPath C Γ (.ref R))
    (h : (Ty.ref R).mapFree = true) (q : Solidity.SPath C Γ (.array (.ref R))) (m : Machine)
    (hk : ∀ m' k, run (compileSPath b q ++ compileSPath b p) m = .ok m' k → k = 0) :
    run (pushCodeLegal b (some (Solidity.Src.copy p h)) q) m =
      run (pushCode b (some (Solidity.Src.copy p h)) q) m := by
  rw [pushCode_copy, pushCodeLegal]
  exact run_append_legalPushTail _ _ _ m hk

end Evm
end Solidity
