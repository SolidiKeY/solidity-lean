import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncodedSyntax

/-!
# The statements a decoder generates

`Decoded V` is the raw syntax of the ABI decoder's statements over the offset and
length `V` of its source: reads of words, conversions of a captured word, checks,
allocations, and loops of such statements at any depth. The reader of nested types
(`abiReadGen`) stays inside it at every `AbiTy`. This proves no decrease, defines
no `rankV3` and proves no part of `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases
open Semantics ElabControlProof

/-- What a decoder stores: a word, or a captured word converted by one call. -/
inductive Read (V : RawExpr → Prop) : RawExpr → Prop
  | word {e : RawExpr} (h : Word V e) : Read V e
  | cast (f x : String) : Read V (.call f [.name x])

/-- The decoder's statements over the inputs `V`. -/
inductive Decoded (V : RawExpr → Prop) : RawStmt → Prop
  | decl {e : RawExpr} (T : RawTy) (x : String) (h : Read V e) : Decoded V (.decl T x (some e))
  | memory {e : RawExpr} (T : RawTy) (x : String) (h : Read V e) :
      Decoded V (.declMemory T x (some e))
  | allocate (T : RawTy) (x : String) : Decoded V (.declMemory T x none)
  | assign {l r : RawExpr} (h : Word V l) (h' : Read V r) : Decoded V (.assign l r)
  | require {e : RawExpr} (h : Word V e) : Decoded V (.require e)
  | sign {a b : RawExpr} (h : Word V a) (h' : Word V b) :
      Decoded V (.require (.binop .eqB a (.ternary b (.num 255) (.num 0))))
  | revert : Decoded V .revert
  | loop {c : RawExpr} {body : List RawStmt} (h : Word V c)
      (h' : ∀ s ∈ body, Decoded V s) : Decoded V (.whileLoop {} c body)

/-- Every statement of a list is a decoder's. -/
abbrev AllDecoded (V : RawExpr → Prop) (ss : List RawStmt) : Prop := ∀ s ∈ ss, Decoded V s

/-- A byte source whose offset and length are plain words over `V`. -/
structure SourceWithin (V : RawExpr → Prop) (d : ByteSrc) : Prop where
  off : ∀ o, d.off = some o → Word V o
  len : Word V d.len

variable {V : RawExpr → Prop} {d : ByteSrc}

theorem dec_nil : AllDecoded V [] := fun _ h => nomatch h
theorem dec_cons {s : RawStmt} {ss : List RawStmt} (h : Decoded V s) (h' : AllDecoded V ss) :
    AllDecoded V (s :: ss) := fun _ m => (List.mem_cons.mp m).elim (· ▸ h) (h' _)
theorem dec_append {ss ts : List RawStmt} (h : AllDecoded V ss) (h' : AllDecoded V ts) :
    AllDecoded V (ss ++ ts) := fun _ m => (List.mem_append.mp m).elim (h _) (h' _)

theorem byte_word (hd : SourceWithin V d) {o : RawExpr} (h : Word V o) :
    Word V (abiByte d o) := by
  unfold abiByte
  refine .cell _ ?_
  split
  · exact .num _
  · exact .add (hd.off _ ‹_›) h
  · exact h

theorem assemble_decoded (hd : SourceWithin V d) (w : String) {o : RawExpr} (m : Nat)
    (h : Word V o) : AllDecoded V (abiAssemble d w o m) := by
  refine dec_cons (.decl _ _ (.word (byte_word hd h))) fun s hs => ?_
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
  exact .assign (.name _) (.word (.add (.mul (.name _) (.num _)) (byte_word hd (h.addN _))))

theorem zeros_decoded (hd : SourceWithin V d) {o : RawExpr} (ps : List Nat) (h : Word V o) :
    AllDecoded V (abiZeros d o ps) := fun s hs => by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
  exact .require (.arith rfl (byte_word hd (h.addN _)) (.num _))

/-- Reading one word at any value type. -/
theorem word_decoded (hd : SourceWithin V d) {T w : String} {o v : RawExpr}
    {reads : List RawStmt} (h : Word V o) (run : abiDecodeAt T d w o = some (reads, v)) :
    AllDecoded V reads ∧ Read V v := by
  unfold abiDecodeAt at run
  dsimp only at run
  have low (m) := dec_append (zeros_decoded hd (List.range (32 - m)) h)
    (assemble_decoded hd w m (h.addN (32 - m)))
  repeat' split at run
  all_goals cases run
  · exact ⟨dec_append (zeros_decoded hd _ h) (dec_cons (.require (.lt (byte_word hd (h.addN _))
      (.num _))) dec_nil), .word (.arith rfl (byte_word hd (h.addN _)) (.num _))⟩
  · exact ⟨low _, .word (.name _)⟩
  · exact ⟨assemble_decoded hd _ _ h, .word (.name _)⟩
  · exact ⟨assemble_decoded hd _ _ h, .cast _ _⟩
  · exact ⟨low _, .cast _ _⟩
  · refine ⟨dec_append (fun s hs => ?_) (assemble_decoded hd _ _ (h.addN _)), .cast _ _⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
    exact .sign (byte_word hd (h.addN _)) (.arith rfl (byte_word hd (h.addN _)) (.num _))
  · exact ⟨dec_append (zeros_decoded hd _ (h.addN _)) (assemble_decoded hd _ _ h), .cast _ _⟩

theorem bounds_decoded (hd : SourceWithin V d) {o n : RawExpr} (h : Word V o)
    (h' : Word V n) : AllDecoded V (abiBounds d o n) :=
  dec_cons (.require (.arith rfl h hd.len))
    (dec_cons (.require (.arith rfl h' (.sub hd.len h))) dec_nil)

theorem seqBounds_decoded (hd : SourceWithin V d) (stride : Nat) {n q : RawExpr}
    (h : Word V n) (h' : Word V q) : AllDecoded V (abiSeqBounds d stride n q) := by
  unfold abiSeqBounds
  refine dec_append (dec_cons (.require (.arith rfl h' hd.len)) dec_nil) ?_
  split
  · exact dec_nil
  · exact dec_cons (.require (.arith rfl h (.arith rfl (.sub hd.len h') (.num _)))) dec_nil

variable [FreshNames]

theorem wordAt_decoded (hd : SourceWithin V d) (k : AbiKind) {o : RawExpr} (h : Word V o) :
    Obs (abiWordAt d k o) fun out => AllDecoded V out.1 ∧ Read V out.2 := by
  unfold abiWordAt
  refine obs_any fun w => ?_
  split
  · have := word_decoded hd h ‹_›
    exact obs_pure ⟨dec_append (bounds_decoded hd h (.num _)) this.1, this.2⟩
  · exact obs_throw

/-- An offset or length word is a captured name. -/
theorem offsetAt_decoded (hd : SourceWithin V d) {o : RawExpr} (h : Word V o) :
    Obs (abiWordAt d (.uint 256) o) fun out => AllDecoded V out.1 ∧ Word V out.2 := by
  unfold abiWordAt
  refine obs_any fun w => ?_
  have run : abiDecodeAt (AbiKind.uint 256).tyName d w o = some (abiAssemble d w o 32, .name w) :=
    by rw [show (AbiKind.uint 256).tyName = "uint256" from rfl]; rfl
  rw [run]
  exact obs_pure ⟨dec_append (bounds_decoded hd h (.num _)) (assemble_decoded hd _ _ h), .name _⟩

variable {C : Contract}

/-- What a reader owes at the type `t`. -/
def ReadWithin (C : Contract) (V : RawExpr → Prop) (d : ByteSrc) (t : AbiTy) : Prop :=
  ∀ T p put below key, Word V p → (∀ v, Read V v → Decoded V (put v)) →
    Obs (abiReadGen C d t T p put below key) (AllDecoded V)

omit [FreshNames] in
theorem next_decoded (i : String) :
    Decoded V (.assign (.name i) (.binop .add (.name i) (.num 1))) :=
  .assign (.name _) (.word (.add (.name _) (.num _)))

theorem seqRead_within (hd : SourceWithin V d) {e : AbiTy} (he : ReadWithin C V d e)
    (T : RawTy) {L q : RawExpr} (hL : Word V L) (hq : Word V q)
    {put : RawExpr → RawExpr → RawStmt}
    (hput : ∀ i v, Word V i → Read V v → Decoded V (put i v)) (below key) :
    Obs (abiSeqReadGen C d e T L q put below key) (AllDecoded V) := by
  rw [abiSeqReadGen_eq C d e T L q put below key]
  refine obs_any fun i => obs_any fun pos => obs_any fun qn => ?_
  dsimp only
  have close {body : List RawStmt} (h : AllDecoded V body) := dec_append
    (dec_append (dec_cons (Decoded.decl (.named "uint") qn (.word hq)) dec_nil)
      (seqBounds_decoded hd e.headSize hL (.name qn)))
    (dec_cons (.decl (.named "uint") i (.word (.num 0))) (dec_cons
      (.loop (.lt (.name i) hL) (dec_append (dec_append (dec_cons (.decl (.named "uint") pos
        (.word (.add (.name qn) (.mul (.num e.headSize) (.name i))))) dec_nil) h)
        (dec_cons (next_decoded i) dec_nil))) dec_nil))
  split
  · exact obs_bind (he _ _ _ _ _ (.name _) fun v => hput _ v (.name _)) fun _ h =>
      obs_pure (close h)
  · refine obs_bind (offsetAt_decoded hd (.name _)) fun out ho => obs_any fun at0 =>
      obs_bind (he _ _ _ _ _ (.name _) fun v => hput _ v (.name _)) fun _ h => ?_
    exact obs_pure (close (dec_append (dec_append (dec_append ho.1
      (bounds_decoded hd (.name _) ho.2))
      (dec_cons (.decl _ _ (.word (.add (.name _) ho.2))) dec_nil)) h))

/-- **The nested reader**, at every `AbiTy`. -/
theorem read_within (hd : SourceWithin V d) : ∀ (n : Nat) (t : AbiTy), sizeOf t < n →
    ReadWithin C V d t
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, t, h => fun T p put below key hp hput => by
    have elem {x : String} (i v : RawExpr) (hi : Word V i) (hv : Read V v) :
        Decoded V (.assign (.index (.name x) i) v) := .assign (.cell _ hi) hv
    rw [abiReadGen_eq C d t T p put below key]
    split
    · refine obs_bind (wordAt_decoded hd _ hp) fun out ho => ?_
      have checked (T x : String) (m : Nat) {v : RawExpr} (hv : Read V v) : AllDecoded V (out.1 ++
          [.decl (.named T) x (some out.2), .require (.binop .lt (.name x) (.num m)), put v]) :=
        dec_append ho.1 (dec_cons (.decl _ _ ho.2) (dec_cons (.require (.lt (.name _) (.num _)))
          (dec_cons (hput _ hv) dec_nil)))
      have plain := obs_pure (dec_append ho.1 (dec_cons (hput _ ho.2) dec_nil))
      dsimp only
      split
      · exact obs_any fun w => obs_pure (checked _ _ _ (.word (.name _)))
      · refine obs_any fun _ => ?_
        split
        · split
          · exact obs_any fun w => obs_pure (checked _ _ _ (.cast _ _))
          · exact obs_any fun _ => plain
        · exact obs_any fun _ => plain
    · refine obs_bind (offsetAt_decoded hd hp) fun out ho => obs_any fun m => obs_any fun x =>
        obs_any fun j => obs_pure ?_
      refine dec_append (dec_append (dec_append ho.1 (dec_cons (.decl _ _ (.word ho.2)) dec_nil))
        (bounds_decoded hd (hp.addN _) (.name _))) ?_
      refine dec_cons (.memory _ _ (.word (.newArr _ (.name _)))) (dec_cons
        (.decl _ _ (.word (.num _))) (dec_cons (.loop (.lt (.name _) (.name _)) ?_)
          (dec_cons (hput _ (.word (.name _))) dec_nil)))
      exact dec_cons (.assign (.cell _ (.name _))
        (.word (byte_word hd (.add (hp.addN _) (.name _))))) (dec_cons (next_decoded _) dec_nil)
    · refine obs_bind (offsetAt_decoded hd hp) fun out ho => obs_any fun m => obs_any fun x =>
        obs_bind (seqRead_within hd (read_within hd n _ (by simp at h; omega)) _ (.name _)
          (hp.addN _) elem _ _) fun ss hs => obs_pure ?_
      exact dec_append (dec_append (dec_append (dec_append (dec_append ho.1
        (dec_cons (.decl _ _ (.word ho.2)) dec_nil))
        (seqBounds_decoded hd _ (.name _) (hp.addN _)))
        (dec_cons (.memory _ _ (.word (.newArr _ (.name _)))) dec_nil)) hs)
        (dec_cons (hput _ (.word (.name _))) dec_nil)
    · refine obs_any fun x => obs_bind (seqRead_within hd
        (read_within hd n _ (by simp at h; omega)) _ (.num _) hp elem _ _) fun ss hs => obs_pure ?_
      exact dec_append (dec_append (dec_append (seqBounds_decoded hd _ (.num _) hp)
        (dec_cons (.allocate _ _) dec_nil)) hs) (dec_cons (hput _ (.word (.name _))) dec_nil)
    · rename_i s ms
      refine obs_any fun x => obs_bind (P := fun s => AllDecoded V s.2) (obs_forIn ms _
        (dec_append (bounds_decoded hd hp (.num _)) (dec_cons (.allocate _ _) dec_nil))
        fun m hm s hs => ?_) fun s hs =>
        obs_pure (dec_append hs (dec_cons (hput _ (.word (.name _))) dec_nil))
      obtain ⟨f, mt⟩ := m
      have := List.sizeOf_lt_of_mem hm
      have small : sizeOf mt < n := by simp at h this; omega
      have member (v) (hv : Read V v) : Decoded V (.assign (.field (.name (toString x)) f) v) :=
        .assign (.field _ (.name _)) hv
      dsimp only
      split
      · refine obs_bind (offsetAt_decoded hd (hp.addN _)) fun out ho => obs_any fun at0 =>
          obs_bind (read_within hd n _ small _ _ _ _ _ (.name _) member) fun ss h => obs_pure ?_
        rintro s' (h' | h') <;> cases h'
        exact dec_append (dec_append (dec_append (dec_append hs ho.1)
          (bounds_decoded hd hp ho.2))
          (dec_cons (.decl _ _ (.word (.add hp ho.2))) dec_nil)) h
      · refine obs_bind (read_within hd n _ small _ _ _ _ _ (hp.addN _) member) fun ss h =>
          obs_pure ?_
        rintro s' (h' | h') <;> cases h'
        exact dec_append hs h

end Solidity.ElabAgree.HoistBuiltinDecreases
