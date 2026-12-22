import Solidity.Tools.RefuteFirst.Core
import Solidity.Tools.Counterexample

/-!
# Refute-first: small generators

Words come from the pools of `#counterexample` (`poolDom`: small numbers and the ends of
each type) with a full-width draw now and then; storages and states from its
`genCandidate`; memories are grown one typed object at a time.
-/

namespace Solidity.Tools.RefuteFirst

/-! ## Combinators -/

/-- One of `xs` (nonempty lists only: an empty one draws nothing). -/
def oneOf {α : Type} (xs : List α) : Gen (Option α) := do return xs[← randBelow xs.length]?

/-- `f`, `n` times. -/
def times {α : Type} (n : Nat) (f : Gen α) : Gen (List α) := (List.range n).mapM fun _ => f

/-- Up to three draws of `f`. -/
def upTo3 {α : Type} (f : Gen α) : Gen (List α) := do times (← randBelow 4) f

/-- The variants of a list: one element dropped, or one element shrunk. -/
def shrinkList {α : Type} (f : α → List α) (xs : List α) : List (List α) :=
  (List.range xs.length).map (xs.eraseIdx ·) ++
    (List.range xs.length).flatMap fun i =>
      match xs[i]? with
      | some x => (f x).map (xs.set i ·)
      | none => []

/-- A generator that always draws, printed by `Repr`. -/
def Arb.ofGen {α : Type} [Repr α] (f : Nat → Gen α) (shrink : α → List α := fun _ => []) : Arb α where
  gen n := do return some (← f n)
  shrink := shrink
  text a := (repr a).pretty 200

/-- One of a fixed list, the first the simplest. -/
def Arb.ofList {α : Type} [Repr α] (xs : List α) : Arb α where
  gen _ := oneOf xs
  text a := (repr a).pretty 200

/-! ## Words and data -/

/-- A natural number: small, near a power of two, or any 256-bit one. -/
def genNat (n : Nat) : Gen Nat := do
  match ← randBelow 6 with
  | 0 | 1 | 2 => randBelow (n + 2)
  | 3 => randBelow 256
  | 4 => do
    let k ← pickD 8 [8, 16, 128, 160, 255, 256]
    return 2 ^ k + (← randBelow 3) - 1
  | _ => randBelow (2 ^ 256)

/-- Halving towards zero. -/
def shrinkNat (n : Nat) : List Nat := if n = 0 then [] else [0, n / 2, n - 1].eraseDups

/-- A word of `p`, from the pool or the whole range. -/
def genWord (p : PrimTy) : Gen p.Denote := do
  if (← randBelow 4) = 0 then
    let n ← randBelow (2 ^ 256)
    return PrimTy.ofIntD p (match p with | .int => (n : Int) - 2 ^ 255 | _ => n)
  pickD (PrimTy.dflt p) (poolDom [] p)

instance : Arb Nat := .ofGen genNat shrinkNat
instance : Arb Int := .ofGen fun n => do
  let k ← genNat n
  return if (← randBelow 2) = 0 then (k : Int) else -k
instance : Arb Bool := .ofList [false, true]
instance : Arb Unit := .ofList [()]
instance : Arb String := .ofList ["", "x", "y", "f", "se1", "_r"]
instance : Arb PrimTy := .ofList [.uint, .bool, .int]
instance {n : Nat} : Arb (Fin n) where
  gen _ := do let k ← randBelow n; return if h : k < n then some ⟨k, h⟩ else none
  text a := toString a.1
instance {p : PrimTy} : Arb p.Denote where
  gen _ := do return some (← genWord p)
  text a := PrimTy.fmt a

instance {α β : Type} [Arb α] [Arb β] : Arb (α × β) where
  gen n := do
    let some a ← Arb.gen n | return none
    let some b ← Arb.gen n | return none
    return some (a, b)
  shrink := fun (a, b) => (Arb.shrink a).map (·, b) ++ (Arb.shrink b).map (a, ·)
  text := fun (a, b) => s!"({Arb.text a}, {Arb.text b})"
instance {α : Type} [Arb α] : Arb (Option α) where
  gen n := do if (← randBelow 4) = 0 then return some none else return (← Arb.gen n).map some
  shrink := fun | none => [] | some a => none :: (Arb.shrink a).map some
  text := fun | none => "none" | some a => s!"some {Arb.text a}"
instance {α : Type} [Arb α] : Arb (List α) where
  gen n := do return some ((← times (← randBelow (min n 6 + 1)) (Arb.gen n)).filterMap id)
  shrink := shrinkList Arb.shrink
  text as := "[" ++ ", ".intercalate (as.map Arb.text) ++ "]"
instance {α : Type} [Arb α] : Arb (Array α) where
  gen n := do return (← Arb.gen (α := List α) n).map List.toArray
  shrink as := (Arb.shrink as.toList).map List.toArray
  text as := "#" ++ Arb.text as.toList

/-! ## Types, storage, memory and states -/

/-- A type at most `n` levels deep; no struct, whose members the table of the file fixes. -/
def genTy : Nat → Gen Ty
  | 0 => do return .prim (← pickD .uint [.uint, .bool, .int])
  | n + 1 => do
    match ← randBelow 5 with
    | 0 => return .ref (.array (← genTy n))
    | 1 => return .ref (.fixed (← genTy n) (← randBelow 4))
    | 2 => return .ref (.mapping (← pickD .uint [.uint, .bool, .int]) (← genTy n))
    | _ => return .prim (← pickD .uint [.uint, .bool, .int])

instance : Arb Ty := .ofGen fun n => genTy (min n 2)
instance : Arb RefTy where
  gen n := do return match ← genTy (min n 2 + 1) with | .ref R => some R | _ => none
  text R := (repr R).pretty 200

/-- A state with no memory, as `#counterexample` draws one: storage, transaction, ledger
and funds. -/
instance {C : Contract} : Arb (State C []) where
  gen _ := do return some ((← genCandidate C [] [] true).tstate C)
  text σ := "; ".intercalate (fmtTx σ ++ [fmtStorageLine C σ.storage true])

instance {C : Contract} : Arb (Storage C) where
  gen _ := do return some (← genCandidate C [] [] true).st
  text st := fmtStorageLine C st true

/-- The members of a mapping-free struct over the heap typing `H`. -/
def genFields {H : HTy} (f : (T : Ty) → Gen (Option (MVal H T))) :
    (fs : List (Name × Ty)) → Gen (Option (MFields H fs))
  | [] => pure (some ())
  | (_, T) :: fs => do
    let some v ← f T | return none
    let some w ← genFields f fs | return none
    return some (v, w)

/-- A memory value: a word, or a reference to an object of its type that `H` lists. -/
def genMVal {H : HTy} : (T : Ty) → Gen (Option (MVal H T))
  | .prim p => do return some (← genWord p)
  | .ref R => do
    let some i ← oneOf ((List.range H.length).filter fun i => decide (H[i]? = some R)) | return none
    return if h : H[i]? = some R then some ⟨i, h⟩ else none

/-- An object of type `R`: its references point into `H`, so cycles and aliases occur. -/
def genMObj {H : HTy} : (R : RefTy) → Gen (Option (MObj H R))
  | .struct s => genFields genMVal (Semantics.structDef s)
  | .array E => do
    let l := (← times (← randBelow 4) (genMVal E)).filterMap id
    return if h : l.length < 2 ^ 256 then some ⟨l, h⟩ else none
  | .fixed E n => do
    let l := (← times n (genMVal E)).filterMap id
    return if h : l.length = n then some ⟨l, h⟩ else none
  | .mapping .. => pure none

/-- One object per type in `Rs`. -/
def genObjs {H : HTy} : (Rs : List RefTy) → Gen (Option (Objs H Rs))
  | [] => pure (some ())
  | R :: Rs => do
    let some o ← genMObj R | return none
    let some os ← genObjs Rs | return none
    return some (o, os)

/-- A heap of the given typing; none if the typing has none, or an element type has no
object to point at. -/
instance {H : HTy} : Arb (Heap H) where
  gen _ := genObjs H
  text _ := s!"a heap of {H.length} objects"
instance {H : HTy} {T : Ty} : Arb (MVal H T) where
  gen _ := genMVal T
  text v := match T, v with
    | .prim _, v => PrimTy.fmt v
    | .ref _, (r : HRef H _) => s!"object {r.id}"
instance {H : HTy} {R : RefTy} : Arb (HRef H R) where
  gen _ := genMVal (.ref R)
  text r := s!"object {r.id}"

end Solidity.Tools.RefuteFirst
