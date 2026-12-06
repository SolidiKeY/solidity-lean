import Lean.Expr
import Solidity.AST
import Init.Data.Array.Find

/-!
# Versioned quote memo representation

An additive replacement representation for `Syntax/Quote.lean`'s `QMemo`.
Entries retain their bodies, recursive frame names, context expressions and
quoted expressions. Insertion appends; lookup returns the oldest matching entry.
The logical list operations and explicit safe compiled array operations agree
on the entire representation, for every body comparator (including collisions).
The array entrypoints are `lookupImpl`, `insertImpl`, `findImpl` and `addImpl`;
there is no compiler override. A future versioned consumer chooses them explicitly.
Unlike v1, `Body` is fixed per memo. A consumer spanning indexed program types
must retain the indices and body in a dependent package; choosing and comparing
that package remains part of parent integration. This is not a drop-in API.

No existing quoter uses this representation yet. Body-comparison soundness,
`Lean.Expr` comparison versus expression equality, cache validity for each
consumer, and the original consumers' logical/compiled equality remain separate
parent obligations. In particular, `Lean.Expr`'s BEq is alpha equivalence, not
structural equality. This module neither asserts that a hit is a correct quote
nor changes v1's pointer-based operations.
-/

namespace Solidity

/-- V2 retains typed bodies rather than casting them to pointer keys. -/
structure QMemoV2 (Body : Type) where
  /-- Entries are stored in insertion order, including duplicates. -/
  entries : Array (Body × List Name × Lean.Expr × Lean.Expr) := #[]

namespace QMemoV2

variable {Body : Type}

/-- A retained body, frames, context term, and quoted result. -/
abbrev Entry (Body : Type) := Body × List Name × Lean.Expr × Lean.Expr

/-- The complete logical representation, not merely a lookup observation. -/
def model (q : QMemoV2 Body) : List (Entry Body) := q.entries.toList

/-- Matching deliberately makes no body-identity or expression-equality claim. -/
def matchEntry (sameBody : Body → Body → Bool) (body : Body)
    (hs : List Name) (k : Lean.Expr) (entry : Entry Body) : Option Lean.Expr :=
  let (b, hs', k', e) := entry
  if sameBody b body && hs' == hs && k' == k then some e else none

/-- Safe compiled lookup in insertion order. -/
def lookupImpl (sameBody : Body → Body → Bool) (body : Body)
    (hs : List Name) (k : Lean.Expr) (q : QMemoV2 Body) : Option Lean.Expr :=
  q.entries.findSome? (matchEntry sameBody body hs k)

/-- Logical list lookup, retained as an executable reference. -/
def lookup (sameBody : Body → Body → Bool) (body : Body)
    (hs : List Name) (k : Lean.Expr) (q : QMemoV2 Body) : Option Lean.Expr :=
  q.model.findSome? (matchEntry sameBody body hs k)

/-- Lookup agreement requires no assumption about the comparator. -/
theorem lookup_eq_lookupImpl (sameBody : Body → Body → Bool) (body : Body)
    (hs : List Name) (k : Lean.Expr) (q : QMemoV2 Body) :
    lookup sameBody body hs k q = lookupImpl sameBody body hs k q :=
  Array.findSome?_toList

/-- Safe compiled insertion retains all prior entries. -/
def insertImpl (entry : Entry Body) (q : QMemoV2 Body) : QMemoV2 Body :=
  ⟨q.entries.push entry⟩

/-- Logical insertion appends, matching v1's compiled insertion order. -/
def insert (entry : Entry Body) (q : QMemoV2 Body) : QMemoV2 Body :=
  ⟨(q.model ++ [entry]).toArray⟩

/-- Insertion agrees on the whole state, not just future lookup results. -/
theorem insert_eq_insertImpl (entry : Entry Body) (q : QMemoV2 Body) :
    insert entry q = insertImpl entry q := by
  simp only [insert, model, ← Array.toList_push, Array.toArray_toList, insertImpl]

/-- The model records every insertion, including duplicates and collisions. -/
theorem model_insert (entry : Entry Body) (q : QMemoV2 Body) :
    (insert entry q).model = q.model ++ [entry] := by
  simp only [insert, model, List.toList_toArray]

/-- A previous hit takes priority over a newly appended entry. -/
theorem lookup_insert (sameBody : Body → Body → Bool) (body : Body)
    (hs : List Name) (k : Lean.Expr) (entry : Entry Body) (q : QMemoV2 Body) :
    lookup sameBody body hs k (insert entry q) =
      (lookup sameBody body hs k q).or (matchEntry sameBody body hs k entry) := by
  simp only [lookup, model_insert, List.findSome?_append, List.findSome?_cons,
    List.findSome?_nil]
  cases matchEntry sameBody body hs k entry <;> rfl

/-- Stateful lookup preserves the memo; usable with a parent's versioned quoter. -/
def find {m : Type → Type} [Monad m] [MonadStateOf (QMemoV2 Body) m]
    (sameBody : Body → Body → Bool) (body : Body) (hs : List Name)
    (k : Lean.Expr) : m (Option Lean.Expr) := do
  pure (lookup sameBody body hs k (← getThe (QMemoV2 Body)))

/-- Stateful insertion retains the body's type and all key components. -/
def add {m : Type → Type} [Monad m] [MonadStateOf (QMemoV2 Body) m]
    (body : Body) (hs : List Name) (k e : Lean.Expr) : m Unit :=
  modifyThe (QMemoV2 Body) (insert (body, hs, k, e))

/-- Explicit safe compiled stateful lookup; no hidden compiler substitution. -/
def findImpl {m : Type → Type} [Monad m] [MonadStateOf (QMemoV2 Body) m]
    (sameBody : Body → Body → Bool) (body : Body) (hs : List Name)
    (k : Lean.Expr) : m (Option Lean.Expr) := do
  pure (lookupImpl sameBody body hs k (← getThe (QMemoV2 Body)))

/-- Explicit safe compiled stateful insertion. -/
def addImpl {m : Type → Type} [Monad m] [MonadStateOf (QMemoV2 Body) m]
    (body : Body) (hs : List Name) (k e : Lean.Expr) : m Unit :=
  modifyThe (QMemoV2 Body) (insertImpl (body, hs, k, e))

/-- Stateful lookup agreement for the entire polymorphic API, without monad laws. -/
theorem find_eq_findImpl {m : Type → Type} [Monad m] [MonadStateOf (QMemoV2 Body) m]
    (sameBody : Body → Body → Bool) (body : Body) (hs : List Name) (k : Lean.Expr) :
    (find sameBody body hs k : m (Option Lean.Expr)) = findImpl sameBody body hs k := by
  simp only [find, findImpl, lookup_eq_lookupImpl]

/-- Stateful insertion agreement for any monad and state instance. -/
theorem add_eq_addImpl {m : Type → Type} [Monad m] [MonadStateOf (QMemoV2 Body) m]
    (body : Body) (hs : List Name) (k e : Lean.Expr) :
    (add body hs k e : m Unit) = addImpl body hs k e := by
  exact congrArg (modifyThe (QMemoV2 Body)) (funext (insert_eq_insertImpl (body, hs, k, e)))

/-- The stateful read agrees with compiled lookup and leaves the state intact. -/
theorem find_run (sameBody : Body → Body → Bool) (body : Body)
    (hs : List Name) (k : Lean.Expr) (q : QMemoV2 Body) :
    (find sameBody body hs k : StateM (QMemoV2 Body) (Option Lean.Expr)).run q =
      (lookupImpl sameBody body hs k q, q) := by
  change (lookup sameBody body hs k q, q) = _
  rw [lookup_eq_lookupImpl]

/-- The stateful write agrees with the full compiled successor state. -/
theorem add_run (body : Body) (hs : List Name) (k e : Lean.Expr)
    (q : QMemoV2 Body) :
    (add body hs k e : StateM (QMemoV2 Body) Unit).run q =
      ((), insertImpl (body, hs, k, e) q) := by
  change ((), insert (body, hs, k, e) q) = _
  rw [insert_eq_insertImpl]

end QMemoV2
end Solidity
