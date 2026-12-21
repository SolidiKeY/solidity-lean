import Lean.Expr
import Solidity.AST
import Init.Data.Array.Find
import Std.Data.DHashMap.Lemmas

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

/-! ## Certified quotation cache, version 2

The fixed quotation function determines the meaning of every key. Future
consumers must supply an immutable typed body identity and all quotation inputs;
a bare identifier with no fixed interpretation is not such a key. This cache
makes no claim about the compiled dependencies of a supplied quotation function
or equivalence to the frozen partial quoters. -/

namespace QMemoV2.Certified

variable {Key : Type} [BEq Key] [Hashable Key] [LawfulBEq Key]

/-- A cache entry contains the exact quotation for its key. The certificate is
erased at runtime; a hit reads the stored expression without quoting again. -/
abbrev Result (quote : Key → Lean.Expr) (key : Key) :=
  { expr : Lean.Expr // expr = quote key }

/-- One fixed interpretation of keys throughout a cache's lifetime. -/
abbrev Cache (quote : Key → Lean.Expr) := Std.DHashMap Key (Result quote)

/-- Read a certified quotation, using the same safe implementation in both readings. -/
def find {quote : Key → Lean.Expr} (key : Key) (memo : Cache quote) :
    Option (Result quote key) := memo.get? key

/-- Store the certified result. Replacing an existing entry cannot change its
expression: both certificates identify the same quotation. -/
def add {quote : Key → Lean.Expr} (key : Key) (result : Result quote key)
    (memo : Cache quote) : Cache quote := memo.insert key result

/-- A stored result is retrieved under exactly its own key. -/
theorem find_add {quote : Key → Lean.Expr} (key : Key) (result : Result quote key)
    (memo : Cache quote) : find key (add key result memo) = some result := by
  exact Std.DHashMap.get?_insert_self

/-- Cache a quotation once, preserving the entire cache on a hit. -/
def quoteWith (quote : Key → Lean.Expr) (key : Key) (memo : Cache quote) :
    Lean.Expr × Cache quote :=
  match find key memo with
  | some result => (result.val, memo)
  | none =>
    let expr := quote key
    (expr, add key ⟨expr, rfl⟩ memo)

/-- Every certified cache is transparent to the returned quotation. -/
theorem quoteWith_value (quote : Key → Lean.Expr) (key : Key) (memo : Cache quote) :
    (quoteWith quote key memo).1 = quote key := by
  unfold quoteWith
  cases find key memo with
  | none => rfl
  | some result => exact result.property

/-- A hit preserves the exact stored expression and complete cache. -/
theorem quoteWith_hit (quote : Key → Lean.Expr) (key : Key) (memo : Cache quote)
    (result : Result quote key) (h : find key memo = some result) :
    quoteWith quote key memo = (result.val, memo) := by
  simp only [quoteWith, h]

/-- A miss computes once and inserts exactly its certified result. -/
theorem quoteWith_miss (quote : Key → Lean.Expr) (key : Key) (memo : Cache quote)
    (h : find key memo = none) :
    quoteWith quote key memo = (quote key, add key ⟨quote key, rfl⟩ memo) := by
  simp only [quoteWith, h]

/-- Quoting a just-stored body is a hit, with no further state change. -/
theorem quoteWith_add (quote : Key → Lean.Expr) (key : Key) (memo : Cache quote) :
    quoteWith quote key (add key ⟨quote key, rfl⟩ memo) =
      (quote key, add key ⟨quote key, rfl⟩ memo) := by
  exact quoteWith_hit quote key _ _ (find_add key _ memo)

/-- Repeating a quotation preserves the first call's full result and cache. -/
theorem quoteWith_repeat (quote : Key → Lean.Expr) (key : Key) (memo : Cache quote) :
    quoteWith quote key (quoteWith quote key memo).2 = quoteWith quote key memo := by
  cases h : find key memo with
  | some result => simp only [quoteWith_hit quote key memo result h]
  | none =>
    rw [quoteWith_miss quote key memo h]
    exact quoteWith_add quote key memo

/-- A client threading the cache through two requests gets the exact quotation
and the first request's complete final state. -/
example (quote : Key → Lean.Expr) (key : Key) (memo : Cache quote) :
    quoteWith quote key (quoteWith quote key memo).2 =
      (quote key, (quoteWith quote key memo).2) := by
  rw [quoteWith_repeat]
  exact Prod.ext (quoteWith_value quote key memo) rfl

end QMemoV2.Certified

end Solidity
