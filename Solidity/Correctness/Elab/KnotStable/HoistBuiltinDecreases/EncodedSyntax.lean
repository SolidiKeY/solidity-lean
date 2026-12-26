import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EarlyBuiltins

/-!
# The statements an encoder generates

`Encoded V` is the raw syntax of the ABI encoders' statements over input
expressions `V`: plain words in declarations and assignments, the byte
conversion of a captured word, and loops of such statements at any depth. The
generators of nested types (`abiTupleSizeGen`, `abiTupleWriteGen`) stay inside
it at every `AbiTy`; the flat and packed encoders are not treated here. This proves
no decrease and no part of `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases
open Semantics ElabControlProof

/-- Plain arithmetic, member and element reads over the inputs `V`. -/
inductive Word (V : RawExpr → Prop) : RawExpr → Prop
  | input {e : RawExpr} (h : V e) : Word V e
  | num (n : Nat) : Word V (.num n)
  | name (x : String) : Word V (.name x)
  | field {e : RawExpr} (f : String) (h : Word V e) : Word V (.field e f)
  | cell (x : String) {i : RawExpr} (h : Word V i) : Word V (.index (.name x) i)
  | row {e : RawExpr} (x : String) (h : Word V e) : Word V (.index e (.name x))
  | item {e : RawExpr} (n : Nat) (h : Word V e) : Word V (.index e (.num n))
  | newArr {e : RawExpr} (T : RawTy) (h : Word V e) : Word V (.newArr T e)
  | arith {op : BinOp} {a b : RawExpr} (plain : (op == .pow || op.shortCircuits) = false)
      (h : Word V a) (h' : Word V b) : Word V (.binop op a b)

/-- The encoders' statements over the inputs `V`. -/
inductive Encoded (V : RawExpr → Prop) : RawStmt → Prop
  | word {e : RawExpr} (T : RawTy) (x : String) (k : AbiKind) (h : Word V e) :
      Encoded V (.decl T x (some (k.word e)))
  | memory {e : RawExpr} (T : RawTy) (x : String) (h : Word V e) :
      Encoded V (.declMemory T x (some e))
  | assign {l r : RawExpr} (h : Word V l) (h' : Word V r) : Encoded V (.assign l r)
  | byte {l w : RawExpr} (n : Nat) (h : Word V l) (h' : Word (fun _ => False) w) :
      Encoded V (.assign l (.call "uint8" [.binop .shr w (.num n)]))
  | loop {c : RawExpr} {body : List RawStmt} (h : Word V c)
      (h' : ∀ s ∈ body, Encoded V s) : Encoded V (.whileLoop {} c body)

/-- Every statement of a list is an encoder's. -/
abbrev AllEncoded (V : RawExpr → Prop) (ss : List RawStmt) : Prop := ∀ s ∈ ss, Encoded V s

variable {V : RawExpr → Prop}

theorem Encoded.decl {e : RawExpr} (T : RawTy) (x : String) (h : Word V e) :
    Encoded V (.decl T x (some e)) := .word T x (.uint 256) h

theorem Word.add {a b : RawExpr} (h : Word V a) (h' : Word V b) :
    Word V (.binop .add a b) := .arith rfl h h'
theorem Word.sub {a b : RawExpr} (h : Word V a) (h' : Word V b) :
    Word V (.binop .sub a b) := .arith rfl h h'
theorem Word.mul {a b : RawExpr} (h : Word V a) (h' : Word V b) :
    Word V (.binop .mul a b) := .arith rfl h h'
theorem Word.lt {a b : RawExpr} (h : Word V a) (h' : Word V b) :
    Word V (.binop .lt a b) := .arith rfl h h'

theorem Word.addN {a : RawExpr} (h : Word V a) (n : Nat) : Word V (a.addN n) := by
  unfold RawExpr.addN
  split
  · exact h
  · split
    · exact .num _
    · exact h.add (.num n)

theorem Word.pad {a : RawExpr} (h : Word V a) : Word V (abiPad a) :=
  .mul (.arith rfl (h.addN 31) (.num _)) (.num _)

theorem all_nil : AllEncoded V [] := fun _ h => nomatch h
theorem all_cons {s : RawStmt} {ss : List RawStmt} (h : Encoded V s) (h' : AllEncoded V ss) :
    AllEncoded V (s :: ss) := fun _ m => (List.mem_cons.mp m).elim (· ▸ h) (h' _)
theorem all_append {ss ts : List RawStmt} (h : AllEncoded V ss) (h' : AllEncoded V ts) :
    AllEncoded V (ss ++ ts) := fun _ m => (List.mem_append.mp m).elim (h _) (h' _)

theorem bytes_encoded (r : String) {o w : RawExpr} (m : Nat) (h : Word V o)
    (h' : Word (fun _ => False) w) : AllEncoded V (abiBytes r o w m) := by
  intro s hs
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
  exact .byte _ (.cell r (h.addN j)) h'

theorem static_encoded (r : String) {o : RawExpr} (k : AbiKind) (w : String) (h : Word V o) :
    AllEncoded V (abiEncodeStaticE r o k (.name w)) := by
  unfold abiEncodeStaticE
  split <;> exact bytes_encoded r _ (by first | exact h.addN _ | exact h) (.name w)

/-- A list loop keeps an invariant of its state that every step keeps. -/
theorem obs_forIn {β γ : Type} {I : γ → Prop} {f : β → γ → ElabM (ForInStep γ)} :
    ∀ (xs : List β) (init : γ), I init →
      (∀ x ∈ xs, ∀ s, I s → Obs (f x s) (fun r => ∀ s', r = .yield s' ∨ r = .done s' → I s')) →
      Obs (forIn xs init f) I
  | [], _, h, _ => obs_pure h
  | x :: xs, init, h, step => by
    rw [List.forIn_cons]
    refine obs_bind (step x List.mem_cons_self init h) fun r hr => ?_
    cases r with
    | done s => exact obs_pure (hr s (.inr rfl))
    | yield s =>
      exact obs_forIn xs s (hr s (.inl rfl))
        (fun y hy => step y (List.mem_cons_of_mem _ hy))

variable [FreshNames]

/-- What a size generator owes at the type `t`. -/
def SizeWithin (V : RawExpr → Prop) (t : AbiTy) : Prop :=
  ∀ v, Word V v → Obs (abiSizeGen t v) fun out => AllEncoded V out.1 ∧ Word V out.2

/-- What a writer owes at the type `t`. -/
def WriteWithin (V : RawExpr → Prop) (t : AbiTy) : Prop :=
  ∀ r v p, Word V v → Obs (abiWriteGen r t v p) (AllEncoded V)

theorem seqSize_within {e : AbiTy} (he : SizeWithin V e) {L : RawExpr} (hL : Word V L)
    {elem : RawExpr → RawExpr} (hv : ∀ x, Word V (elem (.name x))) :
    Obs (abiSeqSizeGen e L elem) fun out => AllEncoded V out.1 ∧ Word V out.2 := by
  rw [abiSeqSizeGen.eq_def]
  refine obs_any fun acc => obs_any fun i => obs_bind (he _ (hv _)) fun out h => ?_
  refine obs_pure ⟨?_, .name acc⟩
  refine all_cons (.decl _ _ (.mul (.num _) hL)) (all_cons (.decl _ _ (.num _))
    (all_cons (.loop (.lt (.name _) hL) (all_append h.1 ?_)) all_nil))
  exact all_cons (.assign (.name _) (.add (.name _) h.2))
    (all_cons (.assign (.name _) (.add (.name _) (.num _))) all_nil)

theorem tupleSize_within {ms : List (AbiTy × RawExpr)}
    (h : ∀ m ∈ ms, Word V m.2 ∧ SizeWithin V m.1) :
    Obs (abiTupleSizeGen ms) fun out => AllEncoded V out.1 ∧ Word V out.2 := by
  rw [abiTupleSizeGen.eq_def]
  refine obs_bind (P := fun s => AllEncoded V s.1 ∧ Word V s.2)
    (obs_forIn ms _ ⟨all_nil, .num _⟩ fun m hm s hs => ?_) fun s hs => obs_pure hs
  dsimp only
  split
  · refine obs_bind ((h m hm).2 _ (h m hm).1) fun out ho => obs_pure ?_
    rintro s' (h | h) <;> cases h
    exact ⟨all_append hs.1 ho.1, .add hs.2 ho.2⟩
  · refine obs_pure ?_
    rintro s' (h | h) <;> cases h
    exact hs

theorem size_within : ∀ (n : Nat) (t : AbiTy), sizeOf t < n → SizeWithin V t
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, t, h => fun v hv => by
    rw [abiSizeGen.eq_def]
    dsimp only
    split
    · exact obs_pure ⟨all_nil, .num _⟩
    split
    · exact obs_pure ⟨all_nil, (Word.pad (.field _ hv)).addN 32⟩
    · split
      · exact obs_pure ⟨all_nil, (Word.mul (.num _) (.field _ hv)).addN 32⟩
      · refine obs_any fun _ => obs_bind (seqSize_within
          (size_within n _ (by simp_wf; simp at h; omega)) (.field _ hv)
          fun i => .row i hv) fun out ho => obs_pure ⟨ho.1, ho.2.addN 32⟩
    · exact seqSize_within (size_within n _ (by simp at h; omega)) (.num _)
        fun i => .row i hv
    · refine tupleSize_within fun m hm => ?_
      obtain ⟨⟨f, mt⟩, hf, rfl⟩ := List.mem_map.mp hm
      have := List.sizeOf_lt_of_mem hf
      exact ⟨.field _ hv, size_within n _ (by simp at h this ⊢; omega)⟩
    · exact obs_pure ⟨all_nil, .num _⟩

theorem seqWrite_within {e : AbiTy} (he : WriteWithin V e) (hs : SizeWithin V e) (r q : String)
    {L : RawExpr} (hL : Word V L) {elem : RawExpr → RawExpr}
    (hv : ∀ x, Word V (elem (.name x))) :
    Obs (abiSeqWriteGen r e L elem q) (AllEncoded V) := by
  rw [abiSeqWriteGen_eq]
  refine obs_any fun i => obs_any fun pos => ?_
  have next : Encoded V (.assign (.name i) (.binop .add (.name i) (.num 1))) :=
    .assign (.name _) (.add (.name _) (.num _))
  dsimp only
  split
  · refine obs_bind (he r _ pos (hv _)) fun body hb => obs_pure ?_
    exact all_cons (.decl _ _ (.num _)) (all_cons (.loop (.lt (.name _) hL)
      (all_append (all_append (all_cons (.decl _ _ (.add (.name _) (.mul (.num _) (.name _))))
        all_nil) hb) (all_cons next all_nil))) all_nil)
  · refine obs_any fun _ => obs_any fun c => obs_any fun off =>
      obs_bind (he r _ c (hv _)) fun body hb =>
      obs_bind (hs _ (hv _)) fun out ho => obs_pure ?_
    refine all_cons (.decl _ _ (.add (.name _) (.mul (.num _) hL))) (all_cons (.decl _ _ (.num _))
      (all_cons (.loop (.lt (.name _) hL) ?_) all_nil))
    refine all_append (all_append (all_append (all_append ?_
      (bytes_encoded r _ (.name _) (.name _))) hb) ho.1) ?_
    · exact all_cons (.decl _ _ (.add (.name _) (.mul (.num _) (.name _))))
        (all_cons (.decl _ _ (.sub (.name _) (.name _))) all_nil)
    · exact all_cons (.assign (.name _) (.add (.name _) ho.2)) (all_cons next all_nil)

theorem tupleWrite_within {ms : List (AbiTy × RawExpr)}
    (h : ∀ m ∈ ms, Word V m.2 ∧ SizeWithin V m.1 ∧ WriteWithin V m.1) (r p : String) :
    Obs (abiTupleWriteGen r ms p) (AllEncoded V) := by
  rw [abiTupleWriteGen.eq_def]
  refine obs_any fun c => obs_bind (P := fun s => AllEncoded V s.2)
    (obs_forIn ms _ (all_cons (.decl _ _ ((Word.name p).addN _)) all_nil)
      fun m hm s hs => ?_) fun s hs => obs_pure hs
  obtain ⟨hv, size, write⟩ := h m hm
  refine obs_any fun hpos => ?_
  have head := all_append hs (all_cons (Encoded.decl (.named "uint") hpos
    ((Word.name (V := V) p).addN s.1)) all_nil)
  dsimp only
  split
  · refine obs_any fun off => obs_bind (size _ hv) fun out ho =>
      obs_bind (write r _ c hv) fun body hb => obs_pure ?_
    rintro s' (h | h) <;> cases h
    refine all_append (all_append (all_append (all_append (all_append head ?_)
      (bytes_encoded r _ (.name _) (.name _))) hb) ho.1) ?_
    · exact all_cons (.decl _ _ (.sub (.name _) (.name _))) all_nil
    · exact all_cons (.assign (.name _) (.add (.name _) ho.2)) all_nil
  · refine obs_bind (write r _ hpos hv) fun body hb => obs_pure ?_
    rintro s' (h | h) <;> cases h
    exact all_append head hb

theorem write_within : ∀ (n : Nat) (t : AbiTy), sizeOf t < n → WriteWithin V t
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, t, h => fun r v p hv => by
    rw [abiWriteGen_eq]
    split
    · exact obs_any fun w => obs_pure (all_cons (.word _ _ _ hv)
        (static_encoded r _ w (.name p)))
    · refine obs_any fun L => obs_any fun j => obs_pure ?_
      refine all_append (all_append (all_cons (.decl _ _ (.field _ hv)) all_nil)
        (bytes_encoded r _ (.name _) (.name _))) ?_
      refine all_cons (.decl _ _ (.num _)) (all_cons (.loop (.lt (.name _) (.name _)) ?_) all_nil)
      exact all_cons (.assign (.cell _ (.add ((Word.name p).addN 32) (.name _)))
        (.row _ hv)) (all_cons (.assign (.name _) (.add (.name _) (.num _))) all_nil)
    · rename_i e
      have small : sizeOf e < n := by simp at h; omega
      refine obs_any fun L => obs_any fun q => obs_bind
        (seqWrite_within (write_within n e small) (size_within n e small) r q (.name L)
          fun i => .row i hv) fun ss hs => obs_pure ?_
      exact all_append (all_append (all_append (all_cons (.decl _ _ (.field _ hv)) all_nil)
        (bytes_encoded r _ (.name _) (.name _)))
        (all_cons (.decl _ _ ((Word.name p).addN 32)) all_nil)) hs
    · rename_i e m
      have small : sizeOf e < n := by simp at h; omega
      exact seqWrite_within (write_within n e small) (size_within n e small) r p (.num _)
        fun i => .row i hv
    · refine tupleWrite_within (fun m hm => ?_) r p
      obtain ⟨⟨f, mt⟩, hf, rfl⟩ := List.mem_map.mp hm
      have := List.sizeOf_lt_of_mem hf
      have small : sizeOf mt < n := by simp at h this; omega
      exact ⟨.field _ hv, size_within n _ small, write_within n _ small⟩

/-- **The nested encoder's argument tuple**, at every `AbiTy`: its sizes. -/
theorem encodedSize {ms : List (AbiTy × RawExpr)} (h : ∀ m ∈ ms, Word V m.2) :
    Obs (abiTupleSizeGen ms) fun out => AllEncoded V out.1 ∧ Word V out.2 :=
  tupleSize_within fun m hm => ⟨h m hm, size_within _ _ (Nat.lt_succ_self _)⟩

/-- Its writes. -/
theorem encodedWrite {ms : List (AbiTy × RawExpr)} (h : ∀ m ∈ ms, Word V m.2)
    (r p : String) : Obs (abiTupleWriteGen r ms p) (AllEncoded V) :=
  tupleWrite_within (fun m hm => ⟨h m hm, size_within _ _ (Nat.lt_succ_self _),
    write_within _ _ (Nat.lt_succ_self _)⟩) r p

end Solidity.ElabAgree.HoistBuiltinDecreases
