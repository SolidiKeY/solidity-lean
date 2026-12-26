import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Decode
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncodedSyntax

/-!
# The statements a decoder generates

`Decoded V` is the raw syntax of the ABI decoder's statements over `V`, the parts of its
source and the conversions of a captured word: declarations, assignments, checks, allocations,
and loops of such statements at any depth. The nested reader (`abiReadGen`) stays inside it at
every `AbiTy`, and so does every statement of `DecodeGenerated` but the copy of the byte string
(`generated_decoded`). This proves no decrease, defines no `rankV3` and does not prove
`Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases.CallEntry
open Semantics ElabControlProof

/-- The decoder's statements over the inputs `V`. -/
inductive Decoded (V : RawExpr → Prop) : RawStmt → Prop
  | decl {e} (T x) (h : Word V e) : Decoded V (.decl T x (some e))
  | memory {e} (T x) (h : Word V e) : Decoded V (.declMemory T x (some e))
  | allocate (T x) : Decoded V (.declMemory T x none)
  | assign {l r : RawExpr} (h : Word V l) (h' : Word V r) : Decoded V (.assign l r)
  | require {e : RawExpr} (h : Word V e) : Decoded V (.require e)
  | sign {a b} (h : Word V a) (h' : Word V b) :
      Decoded V (.require (.binop .eqB a (.ternary b (.num 255) (.num 0))))
  | revert : Decoded V .revert
  | loop {c body} (h : Word V c) (h' : ∀ s ∈ body, Decoded V s) :
      Decoded V (.whileLoop {} c body)

/-- Every statement of a list is a decoder's. -/
abbrev AllDecoded (V : RawExpr → Prop) (ss : List RawStmt) : Prop := ∀ s ∈ ss, Decoded V s

/-- `V` holds the offset and the length of the source, and every conversion of a name. -/
structure SourceWithin (V : RawExpr → Prop) (d : ByteSrc) : Prop where
  off : ∀ o, d.off = some o → Word V o
  len : Word V d.len
  cast : ∀ f x, V (.call f [.name x])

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
  refine dec_cons (.decl _ _ (byte_word hd h)) (List.forall_mem_map.mpr fun j _ => ?_)
  exact .assign (.name _) (.add (.mul (.name _) (.num _)) (byte_word hd (h.addN _)))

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

/-- Follow the syntax of a block down to its hypotheses, and `h` at the read value. -/
local macro "decoded" h:(ppSpace colGt ident)? : tactic => do
  let h := h.getD (Lean.mkIdent ``trivial)
  `(tactic| repeat' first
  | assumption | refine $h _ ?_
  | refine assemble_decoded ‹_› _ _ ?_ | refine bounds_decoded ‹_› ?_ ?_
  | refine seqBounds_decoded ‹_› _ ?_ ?_
  | exact dec_nil | refine dec_append ?_ ?_ | refine dec_cons ?_ ?_
  | exact .num _ | exact .name _ | apply byte_word ‹_› | exact SourceWithin.len ‹_›
  | apply Word.addN | apply Word.cell | apply Word.field | apply Word.newArr
  | apply Word.arith rfl
  | exact .input (SourceWithin.cast ‹_› _ _)
  | apply Decoded.decl | apply Decoded.memory | apply Decoded.allocate | apply Decoded.assign
  | apply Decoded.require | exact .revert | apply Decoded.loop)

/-- Reading one word at any value type. -/
theorem word_decoded (hd : SourceWithin V d) {T w : String} {o v : RawExpr}
    {reads : List RawStmt} (h : Word V o) (run : abiDecodeAt T d w o = some (reads, v)) :
    AllDecoded V reads ∧ Word V v := by
  unfold abiDecodeAt at run
  dsimp only at run
  repeat' split at run
  all_goals cases run
  all_goals
    refine ⟨?_, by decoded⟩
    first
      | exact dec_append (List.forall_mem_map.mpr fun j _ => .sign (by decoded) (by decoded))
          (by decoded)
      | exact dec_append (List.forall_mem_map.mpr fun j _ => by decoded) (by decoded)
      | decoded

variable [FreshNames]

theorem wordAt_decoded (hd : SourceWithin V d) (k : AbiKind) {o : RawExpr} (h : Word V o) :
    Obs (abiWordAt d k o) fun out => AllDecoded V out.1 ∧ Word V out.2 := by
  unfold abiWordAt
  refine obs_any fun w => ?_
  split
  · have := word_decoded hd h ‹_›
    exact obs_pure ⟨dec_append (by decoded) this.1, this.2⟩
  · exact obs_throw

variable {C : Contract}

/-- What a reader owes at the type `t`. -/
def ReadWithin (C : Contract) (V : RawExpr → Prop) (d : ByteSrc) (t : AbiTy) : Prop :=
  ∀ T p put below key, Word V p → (∀ v, Word V v → Decoded V (put v)) →
    Obs (abiReadGen C d t T p put below key) (AllDecoded V)

theorem seqRead_within (hd : SourceWithin V d) {e : AbiTy} (he : ReadWithin C V d e)
    (T : RawTy) {L q : RawExpr} (hL : Word V L) (hq : Word V q)
    {put : RawExpr → RawExpr → RawStmt}
    (hput : ∀ i v, Word V i → Word V v → Decoded V (put i v)) (below key) :
    Obs (abiSeqReadGen C d e T L q put below key) (AllDecoded V) := by
  rw [abiSeqReadGen_eq C d e T L q put below key]
  refine obs_any fun i => obs_any fun pos => obs_any fun qn => ?_
  dsimp only
  split
  · exact obs_bind (he _ _ _ _ _ (.name _) fun v => hput _ v (.name _)) fun _ h =>
      obs_pure (by decoded)
  · refine obs_bind (wordAt_decoded hd _ (.name _)) fun out ⟨_, _⟩ => obs_any fun at0 =>
      obs_bind (he _ _ _ _ _ (.name _) fun v => hput _ v (.name _)) fun _ h => ?_
    exact obs_pure (by decoded)

/-- **The nested reader**, at every `AbiTy`. -/
theorem read_within (hd : SourceWithin V d) : ∀ (n : Nat) (t : AbiTy), sizeOf t < n →
    ReadWithin C V d t
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, t, h => fun T p put below key hp hput => by
    have elem {x : String} (i v : RawExpr) (hi : Word V i) (hv : Word V v) :
        Decoded V (.assign (.index (.name x) i) v) := .assign (.cell _ hi) hv
    rw [abiReadGen_eq C d t T p put below key]
    split
    · refine obs_bind (wordAt_decoded hd _ hp) fun out ⟨_, _⟩ => ?_
      dsimp only
      repeat' first | split | refine obs_any fun _ => ?_
      all_goals exact obs_pure (by decoded hput)
    · exact obs_bind (wordAt_decoded hd _ hp) fun out ⟨_, _⟩ => obs_any fun m => obs_any fun x =>
        obs_any fun j => obs_pure (by decoded hput)
    · exact obs_bind (wordAt_decoded hd _ hp) fun out ⟨_, _⟩ => obs_any fun m => obs_any fun x =>
        obs_bind (seqRead_within hd (read_within hd n _ (by simp at h; omega)) _ (.name _)
          (hp.addN _) elem _ _) fun ss hs => obs_pure (by decoded hput)
    · exact obs_any fun x => obs_bind (seqRead_within hd (read_within hd n _
        (by simp at h; omega)) _ (.num _) hp elem _ _) fun ss hs => obs_pure (by decoded hput)
    · rename_i s ms
      refine obs_any fun x => obs_bind (P := fun s => AllDecoded V s.2) (obs_forIn ms _
        (by decoded) fun m hm s hs => ?_) fun s hs => obs_pure (by decoded hput)
      obtain ⟨f, mt⟩ := m
      have := List.sizeOf_lt_of_mem hm
      have small : sizeOf mt < n := by simp at h this; omega
      have member (v) (hv : Word V v) : Decoded V (.assign (.field (.name (toString x)) f) v) :=
        .assign (.field _ (.name _)) hv
      dsimp only
      split
      · refine obs_bind (wordAt_decoded hd _ (hp.addN _)) fun out ⟨_, _⟩ => obs_any fun at0 =>
          obs_bind (read_within hd n _ small _ _ _ _ _ (.name _) member) fun ss h => obs_pure ?_
        rintro s' (h' | h') <;> cases h' <;> decoded
      · refine obs_bind (read_within hd n _ small _ _ _ _ _ (hp.addN _) member) fun ss h =>
          obs_pure ?_
        rintro s' (h' | h') <;> cases h' <;> decoded

/-- What decoding `b` puts in words: the parts of a view, and conversions of a name. -/
def Part (b e : RawExpr) : Prop :=
  (∃ base o L, b = .call sliceViewName [.name base, o, L] ∧ (e = o ∨ e = L)) ∨
    ∃ f x, e = .call f [.name x]

omit [FreshNames] in
theorem input_within {b : RawExpr} (h : Decode.DecodeInput b d) : SourceWithin (Part b) d := by
  cases h with
  | view base o L h =>
    refine ⟨fun o' ho => ?_, .input (.inl ⟨_, _, _, h, .inr rfl⟩), fun f x => .inr ⟨f, x, rfl⟩⟩
    dsimp only at ho
    split at ho <;> cases ho
    exact .input (.inl ⟨_, _, _, h, .inl rfl⟩)
  | memory x _ =>
    exact ⟨fun _ h => (nomatch h), .field _ (.name _), fun f x => .inr ⟨f, x, rfl⟩⟩

omit [FreshNames] in
theorem check_decoded (hd : SourceWithin V d) (n : Nat) : Decoded V (Decode.headCheck d n) := by
  unfold Decode.headCheck
  repeat' split
  all_goals decoded

theorem wordOf_decoded (hd : SourceWithin V d) {sc k o put ss} (h : Word V o)
    (hput : ∀ v, Word V v → Decoded V (put v)) : AbiDecodeWord sc d k o put ss → AllDecoded V ss
  | ⟨_, _, _, _, run, eq⟩ => have ⟨_, _⟩ := word_decoded hd h run; eq ▸ by decoded hput

omit [FreshNames] in
theorem pairs_decoded {β : Type} {Q : β → List RawStmt → Prop} {xs reads}
    (each : ∀ x r, Q x r → AllDecoded V r) : AbiDecodePairs Q xs reads → AllDecoded V reads.flatten
  | .nil => dec_nil
  | .cons h t => dec_append (each _ _ h) (pairs_decoded each t)

/-- **Every block of the internal decoder**, at every type. -/
theorem block_decoded (hd : SourceWithin V d) {sc T i enough ss} (check : Decoded V enough)
    (h : AbiDecodeStmts C sc T d i enough ss) : AllDecoded V ss := by
  have read {t T p x key ss} (hp : Word V p) : Out sc (abiReadGen C d t T p
      (fun v => .declMemory T x (some v)) key) ss → AllDecoded V ss := fun ⟨_, _, _, _, run⟩ =>
    read_within hd _ t (Nat.lt_succ_self _) T p _ key _ hp (fun _ h => .memory _ _ h) _ _ _ _ _ _ run
  cases h with
  | enum _ _ _ _ _ _ _ _ hr => have := (word_decoded hd (.num _) hr).1; decoded
  | value _ _ _ _ _ _ _ _ hr => have ⟨_, _⟩ := word_decoded hd (.num _) hr; decoded
  | nested _ _ _ _ _ _ _ _ _ hr => have := read (.num _) hr; decoded
  | nestedDyn _ _ _ _ _ _ _ _ _ _ _ _ hw hr =>
    obtain ⟨_, _, _, _, run⟩ := hw
    have ⟨_, _⟩ := wordAt_decoded hd _ (.num _) _ _ _ _ _ _ run
    have := read (.name _) hr; decoded
  | struct _ _ _ _ _ _ _ hr | fixed _ _ _ _ _ _ _ _ _ hr =>
    have := pairs_decoded (V := V) (fun _ _ => wordOf_decoded hd (.num _) fun _ h => by
      decoded) hr
    decoded
  | array _ _ _ _ _ _ _ _ _ _ hr =>
    have := wordOf_decoded hd (by decoded) (fun _ => .assign (.cell _ (.name _))) hr
    decoded

/-- **What the internal decoder elaborates**: a copy of its byte string, or a statement over
the parts of its view. -/
theorem generated_decoded {R : RawExpr → RawExpr → Prop} {e : RawExpr} {s : RawStmt}
    (h : Decode.DecodeGenerated C R e s) : ∃ b T i n,
      e = .call abiDecodeName [b, T, .num i, .num n] ∧
        ((∃ x b', R b b' ∧ s = .declMemory (.named "bytes") x (some b')) ∨
          Decoded (Part b) s) := by
  cases h with
  | copy T i n x _ h => exact ⟨_, _, _, _, rfl, .inl ⟨_, _, h, rfl⟩⟩
  | block input _ h hs =>
    exact ⟨_, _, _, _, rfl, .inr
      (block_decoded (input_within input) (check_decoded (input_within input) _) h _ hs)⟩
  | bytes o L x j input _ hs =>
    refine ⟨_, _, _, _, rfl, .inr ?_⟩
    have hd := input_within input
    exact (by unfold Decode.bytesBlock; decoded : AllDecoded _ _) _ hs

/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.CallEntry.generated_decoded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms generated_decoded

end Solidity.ElabAgree.HoistBuiltinDecreases.CallEntry
