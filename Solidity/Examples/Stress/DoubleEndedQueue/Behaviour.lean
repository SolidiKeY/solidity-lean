import Solidity.Examples.Stress.DoubleEndedQueue.Runs

/-!
# DoubleEndedQueue: any sequence of calls behaves like a list

From a storage whose indices are `int128`s, every sequence of committed pushes,
pops, `clear`s and `transferOwnership`s, in any order and across the wrap of either index, does to
`contents` what the same operations do to a list.  Each call starts with fresh
locals and any sender, ledger and time; no funds are sent.  The
other functions but the constructor are views.
-/
namespace Solidity.Examples.Stress.DoubleEndedQueue
open scoped Scoped

/-- A committed call, with its argument or its result. -/
inductive Op where
  | pushBack (v : PrimTy.uint.Denote) | pushFront (v : PrimTy.uint.Denote)
  | popBack (r : PrimTy.uint.Denote) | popFront (r : PrimTy.uint.Denote) | clear
  | transferOwnership (v : PrimTy.uint.Denote)

/-- What the operation does to a list. -/
def Op.OnList : Op → List Int → List Int → Prop
  | .pushBack v, l, l' => l' = l ++ [v.val]
  | .pushFront v, l, l' => l' = v.val :: l
  | .popBack r, l, l' => l = l' ++ [r.val]
  | .popFront r, l, l' => l = r.val :: l'
  | .clear, _, l' => l' = []
  | .transferOwnership _, l, l' => l' = l

/-- A run of the call from the storage of `σ` that commits with storage `st'`. -/
def Op.Run (σ : State DoubleEndedQueue []) (st' : Store) : Op → Prop
  | .pushBack v => ∃ o, Prog.run ((σ.push (t := .val .uint) v).push (t := .old) σ.storage)
      pushBackCall = .ok o ∧ o.st.storage = st'
  | .pushFront v => ∃ o, Prog.run ((σ.push (t := .val .uint) v).push (t := .old) σ.storage)
      pushFrontCall = .ok o ∧ o.st.storage = st'
  | .popBack r => ∃ o, Prog.run (σ.push (t := .old) σ.storage) popBackCall = .ok o ∧
      o.st.storage = st' ∧ o.st.locV (.val .uint) (.there .here) = r
  | .popFront r => ∃ o, Prog.run (σ.push (t := .old) σ.storage) popFrontCall = .ok o ∧
      o.st.storage = st' ∧ o.st.locV (.val .uint) (.there .here) = r
  | .clear => ∃ o, Prog.run (σ.push (t := .old) σ.storage) clearCall = .ok o ∧ o.st.storage = st'
  | .transferOwnership v => ∃ o, Prog.run ((σ.push (t := .val .uint) v).push (t := .old) σ.storage)
      transferCall = .ok o ∧ o.st.storage = st'

/-- Committed calls one after the other. -/
inductive Calls : Store → List Op → Store → Prop where
  | nil {st : Store} : Calls st [] st
  | cons {σ : State DoubleEndedQueue []} {st' st'' : Store} {op : Op} {ops : List Op}
      (unpaid : σ.tx.msgValue.val = 0) (run : op.Run σ st') (rest : Calls st' ops st'') :
      Calls σ.storage (op :: ops) st''

/-- The operations one after the other on a list. -/
inductive Lists : List Int → List Op → List Int → Prop where
  | nil {l : List Int} : Lists l [] l
  | cons {l l' l'' : List Int} {op : Op} {ops : List Op}
      (step : op.OnList l l') (rest : Lists l' ops l'') : Lists l (op :: ops) l''

/-- One committed call does to `contents` what its operation does to a list. -/
theorem Op.Run.onList {σ : State DoubleEndedQueue []} {st' : Store} {op : Op}
    (hv : σ.tx.msgValue.val = 0) (hσ : Ok σ.storage) (h : op.Run σ st') :
    op.OnList (contents σ.storage) (contents st') ∧ Ok st' := by
  cases op with
  | pushBack v => obtain ⟨o, hr, rfl⟩ := h; exact run_pushBack hv hσ hr
  | pushFront v => obtain ⟨o, hr, rfl⟩ := h; exact run_pushFront hv hσ hr
  | popBack r => obtain ⟨o, hr, rfl, rfl⟩ := h; exact run_popBack hv hσ hr
  | popFront r => obtain ⟨o, hr, rfl, rfl⟩ := h; exact run_popFront hv hσ hr
  | clear => obtain ⟨o, hr, rfl⟩ := h; exact run_clear hv hσ hr
  | transferOwnership v => obtain ⟨o, hr, rfl⟩ := h; exact run_transferOwnership hv hσ hr

/-- **The queue behaves like a list** under any sequence of committed calls. -/
theorem behaves_like_list {st st' : Store} {ops : List Op} (h : Calls st ops st') (hst : Ok st) :
    Lists (contents st) ops (contents st') ∧ Ok st' := by
  induction h with
  | nil => exact ⟨.nil, hst⟩
  | cons unpaid run _ ih =>
    obtain ⟨step, ok⟩ := run.onList unpaid hst
    exact ⟨.cons step (ih ok).1, (ih ok).2⟩

/-- A storage of zeros is the empty queue. -/
theorem initial : contents (Storage.init DoubleEndedQueue) = [] ∧ Ok (Storage.init DoubleEndedQueue) :=
  ⟨rfl, by constructor <;> constructor <;> decide⟩

/-- An empty queue whose indices are both `2^127 - 1`, the last before the wrap. -/
def last : Store :=
  .cons (.prim (CloseS.uintOf 0)) (.cons (.prim (CloseS.intOf 170141183460469231731687303715884105727))
    (.cons (.prim (CloseS.intOf 170141183460469231731687303715884105727))
      (.cons (.map .nil (.prim (CloseS.uintOf 0))) .nil)))

/-- The storage after a push, if it commits. -/
def pushed (P : Call1) (v : Int) (st : Store) : Option Store :=
  match Prog.run (((State.ofStorage st).push (t := .val .uint) (CloseS.uintOf v)).push
      (t := .old) st) P with
  | .ok o => some o.st.storage
  | .error _ => none

/-- The storage after a pop, if it commits. -/
def popped (P : CallR) (st : Store) : Option Store :=
  match Prog.run ((State.ofStorage st).push (t := .old) st) P with
  | .ok o => some o.st.storage
  | .error _ => none

/-- The runs themselves, evaluated: `pushBack(7); pushBack(8); popFront(); pushFront(9);` commits from `last`: both
indices cross the wrap, `_begin` in both directions, and the queue holds `9, 8`. -/
theorem crosses_wrap : (((pushed pushBackCall 7 last).bind (pushed pushBackCall 8)).bind
    (popped popFrontCall)).map contents = some [8] ∧
    ((((pushed pushBackCall 7 last).bind (pushed pushBackCall 8)).bind
      (popped popFrontCall)).bind (pushed pushFrontCall 9)).map contents = some [9, 8] := by
  decide +kernel

/-- info: 'Solidity.Examples.Stress.DoubleEndedQueue.behaves_like_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms behaves_like_list
/-- info: 'Solidity.Examples.Stress.DoubleEndedQueue.crosses_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms crosses_wrap

end Solidity.Examples.Stress.DoubleEndedQueue
