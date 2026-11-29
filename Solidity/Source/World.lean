import Solidity.Source.State
import Solidity.Source.Monetary


namespace Solidity.Source

open Solidity.Roadmap (Address Word Bytes Request)

variable {D : Layout}

structure Account (D : Layout) (L : SPath → STy) where
  balance : Monetary.Balance
  nonce : Nat
  code : Option Nat
  storage : Storage D L

def Account.empty (L : SPath → STy) : Account D L := ⟨0, 0, none, Storage.empty⟩

structure World (D : Layout) (L : Address → SPath → STy) where
  accounts : (a : Address) → Account D (L a)

structure Transient (D : Layout) (T : Address → SPath → STy) where
  cells : (a : Address) → Storage D (T a)

def Transient.empty {T : Address → SPath → STy} : Transient D T := ⟨fun _ => Storage.empty⟩

variable {L T : Address → SPath → STy}

def World.set (w : World D L) (a : Address) (x : Account D (L a)) : World D L :=
  ⟨fun b => if h : b = a then h ▸ x else w.accounts b⟩

def Transient.set (t : Transient D T) (a : Address) (x : Storage D (T a)) : Transient D T :=
  ⟨fun b => if h : b = a then h ▸ x else t.cells b⟩

theorem World.set_get (w : World D L) (a : Address) (x : Account D (L a)) :
    (w.set a x).accounts a = x := by
  simp only [World.set, dif_pos]

theorem World.set_other (w : World D L) {a b : Address} (h : b ≠ a) (x : Account D (L a)) :
    (w.set a x).accounts b = w.accounts b := by
  simp only [World.set, h, dif_neg, not_false_eq_true]

theorem World.set_restore (w : World D L) (a : Address) (x : Account D (L a)) :
    (w.set a x).set a (w.accounts a) = w := by
  cases w with
  | mk f =>
    simp only [World.set, World.mk.injEq]
    funext b
    by_cases h : b = a
    · subst h; simp only [dif_pos]
    · simp only [h, dif_neg, not_false_eq_true]

theorem Transient.set_restore (t : Transient D T) (a : Address) (x : Storage D (T a)) :
    (t.set a x).set a (t.cells a) = t := by
  cases t with
  | mk f =>
    simp only [Transient.set, Transient.mk.injEq]
    funext b
    by_cases h : b = a
    · subst h; simp only [dif_pos]
    · simp only [h, dif_neg, not_false_eq_true]

inductive Entry (D : Layout) (L T : Address → SPath → STy) where
  | account (a : Address) (old : Account D (L a))
  | transient (a : Address) (old : Storage D (T a))

structure ExecState (D : Layout) (L T : Address → SPath → STy) where
  world : World D L
  transient : Transient D T
  journal : List (Entry D L T)

inductive Op (D : Layout) (L T : Address → SPath → STy) where
  | account (a : Address) (f : Account D (L a) → Account D (L a))
  | transient (a : Address) (f : Storage D (T a) → Storage D (T a))

namespace ExecState

def apply (s : ExecState D L T) : Op D L T → ExecState D L T
  | .account a f => ⟨s.world.set a (f (s.world.accounts a)), s.transient,
      .account a (s.world.accounts a) :: s.journal⟩
  | .transient a f => ⟨s.world, s.transient.set a (f (s.transient.cells a)),
      .transient a (s.transient.cells a) :: s.journal⟩

def run (s : ExecState D L T) : List (Op D L T) → ExecState D L T
  | [] => s
  | o :: os => (s.apply o).run os

def undo (s : ExecState D L T) : ExecState D L T :=
  match s.journal with
  | [] => s
  | .account a old :: j => ⟨s.world.set a old, s.transient, j⟩
  | .transient a old :: j => ⟨s.world, s.transient.set a old, j⟩

def undoN : Nat → ExecState D L T → ExecState D L T
  | 0, s => s
  | k + 1, s => undoN k s.undo

theorem undo_apply (s : ExecState D L T) (o : Op D L T) : (s.apply o).undo = s := by
  cases s with
  | mk w t j =>
    cases o with
    | account a f => simp only [apply, undo, World.set_restore]
    | transient a f => simp only [apply, undo, Transient.set_restore]

theorem journal_apply (s : ExecState D L T) (o : Op D L T) :
    (s.apply o).journal.length = s.journal.length + 1 := by
  cases o <;> simp only [apply, List.length_cons]

theorem journal_run (s : ExecState D L T) (os : List (Op D L T)) :
    (s.run os).journal.length = s.journal.length + os.length := by
  induction os generalizing s with
  | nil => rfl
  | cons o os ih =>
    simp only [run, ih, journal_apply, List.length_cons]
    omega

theorem undoN_run (s : ExecState D L T) (os : List (Op D L T)) : undoN os.length (s.run os) = s := by
  induction os generalizing s with
  | nil => rfl
  | cons o os ih =>
    have key : ∀ (k : Nat) (x : ExecState D L T), undoN (k + 1) x = (undoN k x).undo := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ihk => intro x; simp only [undoN] at ihk ⊢; exact ihk x.undo
    simp only [run, List.length_cons, key, ih, undo_apply]

end ExecState


structure TxConfig where
  request : Request

def TxConfig.origin (c : TxConfig) : Address := c.request.sender

structure CallFrame where
  this : Address
  caller : Address
  value : Word
  input : Bytes
  static : Bool
  mark : Nat

def ExecState.enter (s : ExecState D L T) (this caller : Address) (value : Word) (input : Bytes)
    (static : Bool) : CallFrame :=
  ⟨this, caller, value, input, static, s.journal.length⟩

def TxConfig.frame (c : TxConfig) (s : ExecState D L T) : CallFrame :=
  s.enter c.request.target c.request.sender c.request.value c.request.input false

def CallFrame.rollback (f : CallFrame) (s : ExecState D L T) : ExecState D L T :=
  s.undoN (s.journal.length - f.mark)

def CallFrame.commit (_ : CallFrame) (s : ExecState D L T) : ExecState D L T := s

theorem rollback_run (s : ExecState D L T) (os : List (Op D L T)) (this caller : Address) (value : Word)
    (input : Bytes) (static : Bool) :
    (s.enter this caller value input static).rollback (s.run os) = s := by
  simp only [CallFrame.rollback, ExecState.enter, ExecState.journal_run]
  rw [show s.journal.length + os.length - s.journal.length = os.length by omega]
  exact ExecState.undoN_run s os

theorem rollback_inner (s : ExecState D L T) (os₁ os₂ : List (Op D L T)) (f g : Address → Address →
    Word → Bytes → Bool → CallFrame) (hf : f = s.enter) (hg : g = (s.run os₁).enter)
    (a c : Address) (v : Word) (i : Bytes) (st : Bool) :
    (g a c v i st).rollback ((s.run os₁).run os₂) = s.run os₁ ∧
      (f a c v i st).rollback ((g a c v i st).rollback ((s.run os₁).run os₂)) = s := by
  subst hf hg
  refine ⟨rollback_run _ _ _ _ _ _ _, ?_⟩
  rw [rollback_run]
  exact rollback_run _ _ _ _ _ _ _

theorem run_append (s : ExecState D L T) (os₁ os₂ : List (Op D L T)) :
    s.run (os₁ ++ os₂) = (s.run os₁).run os₂ := by
  induction os₁ generalizing s with
  | nil => rfl
  | cons o os ih => simp only [List.cons_append, ExecState.run, ih]

theorem rollback_outer_after_commit (s : ExecState D L T) (os₁ os₂ os₃ : List (Op D L T))
    (a c : Address) (v : Word) (i : Bytes) (st : Bool) :
    let inner := (s.run os₁).enter a c v i st
    (s.enter a c v i st).rollback ((inner.commit ((s.run os₁).run os₂)).run os₃) = s := by
  simp only [CallFrame.commit, ← run_append]
  exact rollback_run _ _ _ _ _ _ _

theorem commit_keeps (f : CallFrame) (s : ExecState D L T) : f.commit s = s := rfl


def Account.withBalance {L : SPath → STy} (x : Account D L) (b : Monetary.Balance) : Account D L :=
  { x with balance := b }

def ExecState.transferNat (s : ExecState D L T) (src dst : Address)
    (amount : Monetary.Balance) : Option (ExecState D L T) :=
  let bs := (s.world.accounts src).balance
  let bd := (s.world.accounts dst).balance
  if src = dst then (if amount ≤ bs then some s else none)
  else if _h : amount ≤ bs ∧ bd + amount < 2 ^ 256 then
    some ((s.apply (.account src fun x => x.withBalance (bs - amount))).apply
      (.account dst fun x => x.withBalance (bd + amount)))
  else none

example (s : ExecState D L T) (a : Address) (amount : Monetary.Balance) :
    s.transferNat a a amount =
      (if amount ≤ (s.world.accounts a).balance then some s else none) := if_pos rfl

def ExecState.transfer (s : ExecState D L T) (src dst : Address) (v : Word) : Option (ExecState D L T) :=
  s.transferNat src dst v.val

theorem transfer_none_iff (s : ExecState D L T) {src dst : Address} (hne : src ≠ dst) (v : Word) :
    s.transfer src dst v = none ↔
      ¬ (v.val ≤ (s.world.accounts src).balance ∧
        (s.world.accounts dst).balance + v.val < 2 ^ 256) := by
  simp only [ExecState.transfer, ExecState.transferNat, hne, if_false]
  constructor
  · intro h hc
    simp only [hc, and_self, dif_pos, reduceCtorEq] at h
  · intro h
    simp only [h, dif_neg, not_false_eq_true]

theorem rollback_transferNat (s s' : ExecState D L T) {src dst : Address} (hne : src ≠ dst)
    (amount : Monetary.Balance) (h : s.transferNat src dst amount = some s')
    (a c : Address) (value : Word) (input : Bytes) (static : Bool) :
    (s.enter a c value input static).rollback s' = s := by
  simp only [ExecState.transferNat, hne, if_false] at h
  split at h
  · cases h
    exact rollback_run s [_, _] a c value input static
  · cases h

theorem rollback_transfer (s s' : ExecState D L T) {src dst : Address} (hne : src ≠ dst) (v : Word)
    (h : s.transfer src dst v = some s') (a c : Address) (i : Bytes) (st : Bool) :
    (s.enter a c v i st).rollback s' = s :=
  rollback_transferNat s s' hne v.val h a c v i st

def ExecState.endTx (s : ExecState D L T) : ExecState D L T := ⟨s.world, Transient.empty, []⟩

theorem endTx_world (s : ExecState D L T) : s.endTx.world = s.world := rfl

theorem endTx_transient (s : ExecState D L T) (a : Address) (p : SPath) :
    (s.endTx.transient.cells a).read p = Val.default D (T a p) := rfl


def RequestFunded (F : Roadmap.Fixed) (opening : Address → Word)
    (history : List Roadmap.Event) (q : Request) : Prop :=
  q.value.val ≤ (F.ledger opening history q.sender).val

def requestFunded (F : Roadmap.Fixed) (opening : Address → Word)
    (history : List Roadmap.Event) (q : Request) : Bool :=
  decide (q.value.val ≤ (F.ledger opening history q.sender).val)

theorem requestFunded_true_iff (F : Roadmap.Fixed) (opening : Address → Word)
    (history : List Roadmap.Event) (q : Request) :
    requestFunded F opening history q = true ↔ RequestFunded F opening history q := by
  simp only [requestFunded, RequestFunded, decide_eq_true_eq]

theorem requestFunded_false_iff (F : Roadmap.Fixed) (opening : Address → Word)
    (history : List Roadmap.Event) (q : Request) :
    requestFunded F opening history q = false ↔
      (F.ledger opening history q.sender).val < q.value.val := by
  simp only [requestFunded, decide_eq_false_iff_not, Nat.not_le]

end Solidity.Source
