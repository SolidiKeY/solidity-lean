import Solidity.Calculus.MemRead

/-!
# Mutation kills: the memory-read rules

Each theorem is a law of a definition of `Calculus/MemRead/` that one small change of
the definition breaks, where the memory-read files and the consumers and examples
rebuilt on them still checked: the change only makes the reader weaker (or answers
outside its domain), so no soundness theorem sees it.  The docstrings name the change.
-/

namespace Solidity.MutationKillsCalcMemRead

open Solidity.Decide

variable {C : Contract}

/-- Only an identity or an address is ever found older than an allocation.
Mutant: `Op1.boundStep` answers `true` at the other unary symbols. -/
theorem boundedIn_sort {u : Srt} {t : LTm C u} {M : LTm C .mem} (h : t.boundedIn M = true) :
    (∃ R, u = .ident R) ∨ ∃ T, u = .addr T := by
  cases t with
  | app1 o x => cases o <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩ | cases h
  | app2 o x y => cases o <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩ | cases h
  | _ => cases h

/-- A struct member and an array element never meet, whatever their objects and the
index, in either order.  Mutant: `LTm.apart?` answers `false` at a member and an
element (in that order). -/
theorem member_apart_element {s f : Name} {T E : Ty} {R : RefTy} (hf : C.fieldType s f = some T)
    (o : LTm C (.ident (.struct s))) (arr : ArrTy R E) (a : LTm C (.ident R))
    (i : LTm C (.val .uint)) :
    LTm.apart? (.app1 (.mfield hf) o) (.app2 (.mat arr) a i) = true ∧
      LTm.apart? (.app2 (.mat arr) a i) (.app1 (.mfield hf) o) = true := ⟨rfl, rfl⟩

/-- The memory `m` after the writes `ws`, the newest first. -/
def pastWrites (ws : List ((T : Ty) × LTm C (.addr T) × LTm C (.mv T))) (m : LTm C .mem) :
    LTm C .mem :=
  ws.foldr (fun w m => .app3 .write m w.2.1 w.2.2) m

/-- The length of a dynamic array allocated by default on the initial memory reads `0`
past up to 255 writes, whatever they write.
Mutant: `memFuel` is 255. -/
theorem fresh_length_past_writes {E : Ty} (h : (Ty.ref (.array E)).mapFree = true)
    (ws : List ((T : Ty) × LTm C (.addr T) × LTm C (.mv T))) (hw : ws.length ≤ 255) :
    lenAtN memFuel (pastWrites ws (.app1 (.addM (.array E) h) (.app0 .memory)))
      (.app1 (.alloc (.array E) h) (.app0 .memory)) = .nat 0 := by
  have walk : ∀ (ws : List ((T : Ty) × LTm C (.addr T) × LTm C (.mv T))) (n : Nat),
      ws.length < n → lenAtN n (pastWrites ws (.app1 (.addM (.array E) h) (.app0 .memory)))
        (.app1 (.alloc (.array E) h) (.app0 .memory)) = .nat 0 := by
    intro ws
    induction ws with
    | nil =>
      intro n hn
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp only [List.length_nil] at hn; omega⟩
      show (if ((LTm.app0 .memory : LTm C .mem).beqR (.app0 .memory) &&
        (RefTy.array E) == .array E) = true then _ else _) = _
      rw [show (LTm.app0 .memory : LTm C .mem).beqR (.app0 .memory) = true from rfl,
        beq_self_eq_true]; rfl
    | cons w ws ih =>
      intro n hn
      simp only [List.length_cons] at hn
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact ih n (by omega)
  exact walk ws memFuel (Nat.lt_succ_of_le hw)

/-- A byte string whose length and bytes are read off the memory is hashed where it has
at most 64 bytes, and its hash is left as it is where it has more.
Mutants: `keccakMaxBytes` is 63; `keccakAt` compares with `<`. -/
theorem hash_of_known_bytes (k : HashKind) (X : LTm C .mem)
    (t : LTm C (.ident (.array (.prim .uint)))) {n : PrimTy.uint.Denote}
    {vs : List PrimTy.uint.Denote} (hn : (lenAtN memFuel X t).litIn? = some n)
    (hvs : keccakWords (fun iv => (memReadN memFuel X (.app2 (.mat .dyn) t (.lit iv))).litIn?)
      n.1.toNat 0 = some vs) :
    keccakAt k X t = if n.1.toNat ≤ 64 then
        .orElse (.seq (seqMemL X (lenAtN memFuel X t)) (.lit (k.apply (vs.map (·.1)))))
          (.app2 (.hash k) X t)
      else .app2 (.hash k) X t := by
  simp only [keccakAt, hn, hvs, keccakMaxBytes]

/-- `b` of `bytes memory b = new bytes(n)`. -/
private def bytesRef (n : Nat) : LTm C (.ident (.array (.prim .uint))) :=
  .app2 (.copy rfl) (.app0 .memory) (.app1 (.newArr rfl) (.nat n))

/-- Its memory after `b[i] = i` for each `i < j`. -/
private def bytesMem (n : Nat) : Nat → LTm C .mem
  | 0 => .app2 (.copySt (T := .ref (.array (.prim .uint))) rfl) (.app0 .memory)
      (.app1 (.newArr rfl) (.nat n))
  | j + 1 => .app3 .write (bytesMem n j) (.app2 (.mat .dyn) (bytesRef n) (.nat j))
      (.app1 .mval (.nat j))

/-- Whether the hash of `n` bytes written one by one is evaluated. -/
private def hashed (n : Nat) : Bool :=
  match keccakAt (C := StandardExample) .keccak (bytesMem n n) (bytesRef n) with
  | .orElse _ _ => true
  | _ => false

-- The two sides of the bound of `hash_of_known_bytes`, on a program's memory.
#guard hashed 64
#guard !hashed 65

/-- A term that is itself a `find`, `len` or `sfind` counts as having a storage read
left, whatever the storage and the path.
Mutants: `Op2.isStRd` drops `find`, `len` or `sfind`. -/
theorem storage_read_noticed {p : PrimTy} {E T : Ty} (st : LTm C .st)
    (q : LTm C (.path (.prim p))) (a : LTm C (.path (.ref (.array E)))) (r : LTm C (.path T)) :
    (LTm.app2 .find st q).hasStRd = true ∧ (LTm.app2 .len st a).hasStRd = true ∧
      (LTm.app2 .sfind st r).hasStRd = true := ⟨rfl, rfl, rfl⟩

/-- info: 'Solidity.MutationKillsCalcMemRead.boundedIn_sort' depends on axioms: [propext] -/
#guard_msgs in #print axioms boundedIn_sort
/-- info: 'Solidity.MutationKillsCalcMemRead.member_apart_element' depends on axioms: [propext] -/
#guard_msgs in #print axioms member_apart_element
/-- info: 'Solidity.MutationKillsCalcMemRead.fresh_length_past_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fresh_length_past_writes
/-- info: 'Solidity.MutationKillsCalcMemRead.hash_of_known_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hash_of_known_bytes
/-- info: 'Solidity.MutationKillsCalcMemRead.storage_read_noticed' depends on axioms: [propext] -/
#guard_msgs in #print axioms storage_read_noticed

end Solidity.MutationKillsCalcMemRead
