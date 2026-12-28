import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.CallEntry.DecodedSyntax
import Solidity.Correctness.Elab.KnotStable.RankClosed.EncoderCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.NestedBuiltinLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceDecodeCosts

/-!
# The count and the payment at the statements and the request of `abi.decode`

The inequalities for `DecodeRequest` and `DecodeGenerated` at the nested rank
`pair (pair c payment) (potential C)`, at the call's own scope. The operand that `#abiDecode` hoists
is not treated here; `EncoderCodings.argument_drop` has its count.

* `generated_named`: a statement of `DecodeGenerated` copies an admitted output, or is `Decoded` over
  the parts of the source and conversions `f(x)` with `SliceDecodeCosts.Converts C f`: `int256`,
  a narrow integer, a `bytesN` or an enum of `C`. `CallEntry.generated_decoded` admits every `f`, so
  also a decoder. Its lemmas on readers assume that (`SourceWithin.cast`), so they are proved again
  here from `Source`; `Decoded` and the lemmas without a source are reused.
* The count of a generated statement, only where `R` does not raise the count (`keep`):
  `generated_args` bounds it by the largest count of an argument if `u` is zero at each of these names;
  `generated_lt` is the strict drop if `u` is lower at each of them than at `#abiDecode`.
* `codings_drop`: the strict drop at `codingCost sc`, under `keep` and `EnumsFree`, where `sc` does
  not declare `#abiDecode`.
* `request_codings`, `request_payment`, `request_potential`: the request of `abi.decode`.
* `request_drops`, `generated_drops`, `decode_drops`: the nested rank, for a leading component that
  `Leads`, under the conditions that each states.

**The enum guard.** An enum block converts with the enum's own name, and a `Contract` may name an
enum like an encoder or decoder. The count then need not drop (`coder_enum_stays`). `EnumsFree` is the
exact condition at `codingCost sc` under the other two hypotheses of `codings_drop` (`codings_drop_iff`);
`enumsFree_of_names` suffices. `et3r-rank-closed-builtin-routes` must supply the guard. A charge that
meets `names` of `generated_lt` does without it, but none does if an enum is named `#abiDecode`
(`enum_not_free`): there the route needs a condition on the contract or another argument.

Not proved here: `Solidity.Goals.elabKernelTotal`, the route (`et3r-rank-closed-decode-lex-lift`) and
`keep`, which `OutputCodings.outputsWithin_codings` proves of the measured knot's outputs at `codingCost`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.DecodeCodings
open Semantics ElabV2 ElabV3 ElabControlProof ElabAgree ElabAgree.HoistBuiltinDecreases
open CallEntry Decode OutputCodings RankPotential Correctness.Lowering.Total
open EncoderCodings (stmtCount stmtCodings stmtCount_le counts_le parts Leads)
open SliceDecodeCosts (Converts)
open SlicePayment (paymentAt sliced)
open LoopPayment (hoistWeights)
open StatementLexLift (pair rel_iff stays_nat_iff)

variable {C : Contract} {V : RawExpr → Prop} {d : ByteSrc} {u : String → Nat} {n : Nat}
  {R : RawExpr → RawExpr → Prop} {sc : ElabScope}

/-! ## The landed charge -/

/-- The names of the enums of `C` are free. A `Contract` need not meet this at `codingCost`
(`coder_enum_stays`). -/
def EnumsFree (C : Contract) (u : String → Nat) : Prop :=
  ∀ E, (lookupBy E C.enums).isSome = true → u E = 0

/-- At `codingCost sc`, a conversion name is free if the enums of `C` are. -/
theorem converts_free (enums : EnumsFree C (codingCost sc)) {f : String} (h : Converts C f) :
    codingCost sc f = 0 := by
  rcases h with rfl | h | h | h
  · exact codingCost_silent sc _ (.inl (by unfold castTy?; split <;> rfl))
  · refine codingCost_silent sc _ (.inl ?_)
    obtain ⟨t, h⟩ := Option.isSome_iff_exists.mp h
    unfold castTy?; rw [h]; rfl
  · exact codingCost_silent sc _ (.inr (.inr h))
  · exact enums f h

/-- It is enough that no enum is named like an encoder or decoder. -/
theorem enumsFree_of_names (h : ∀ f ∈ coders, lookupBy f C.enums = none) (sc : ElabScope) :
    EnumsFree C (codingCost sc) := fun E enum => by
  have : coders.contains E = false := Bool.eq_false_iff.mpr fun hc => by
    rw [h E (List.contains_iff_mem.mp hc)] at enum; cases enum
  simp only [codingCost, this, Bool.false_and, Bool.false_eq_true, if_false]

/-- A decoder that `sc` does not declare counts one. -/
private theorem coder_one {f : String} (hf : f ∈ coders) (builtin : sc.funs.all (·.1 != f) = true) :
    codingCost sc f = 1 := by
  simp only [codingCost, List.contains_iff_mem.mpr hf, builtin, Bool.or_true, Bool.and_self, if_true]

/-- A conversion is cheaper than `#abiDecode` if `sc` does not declare it and the enums are free. -/
theorem converts_lt (enums : EnumsFree C (codingCost sc))
    (builtin : sc.funs.all (·.1 != abiDecodeName) = true) (f : String) (h : Converts C f) :
    codingCost sc f < codingCost sc abiDecodeName := by
  rw [converts_free enums h, coder_one (by decide) builtin]; exact Nat.zero_lt_one

/-! ## The request of `abi.decode` -/

section Request
variable {e a : RawExpr} (h : DecodeRequest C e a)
include h

/-- The two calls differ in the charge of their names only. -/
theorem request_charge (w : ExprWeights) (atom : w.atom = 0) : ∃ m,
    exprPotential w a = w.call abiDecodeName + m ∧ exprPotential w e = w.call "abi.decode" + m := by
  cases h with
  | internal b T => exact ⟨exprPotentials w [b, T], by
      simp only [exprPotential, exprPotentials, atom, Nat.max_self], rfl⟩

/-- **The count at the request**, in a scope that does not declare `abi.decode`: equal if
`#abiDecode` is not declared either, and a strict drop if it is. -/
theorem request_codings (builtin : sc.funs.all (·.1 != "abi.decode") = true) :
    (sc.funs.all (·.1 != abiDecodeName) = true → codings sc a = codings sc e) ∧
      (sc.funs.all (·.1 != abiDecodeName) = false → codings sc a < codings sc e) := by
  obtain ⟨m, ha, he⟩ := request_charge h (callWeights (codingCost sc)) rfl
  have one := coder_one (by decide) builtin
  rw [show codings sc a = codingCost sc abiDecodeName + m from ha,
    show codings sc e = codingCost sc "abi.decode" + m from he]
  refine ⟨fun inner => by rw [one, coder_one (by decide) inner], fun shadowed => ?_⟩
  have : codingCost sc abiDecodeName = 0 := by simp only [codingCost, shadowed, Bool.or_false]; rfl
  omega

/-- **The payment does not rise at the request**, exactly when the internal decoder is charged no
more than the public one. -/
theorem request_payment {v : String → Nat} (sc : ElabScope) :
    paymentAt v (.hoist a) sc ≤ paymentAt v (.hoist e) sc ↔ v abiDecodeName ≤ v "abi.decode" := by
  obtain ⟨m, ha, he⟩ := request_charge h (SlicePayment.withCalls v) rfl
  simp only [paymentAt, SlicePayment.cost, ha, he]
  exact Nat.add_le_add_iff_right

/-- The landed potential drops at the request, in every contract and scope. -/
theorem request_potential (sc : ElabScope) : potential C (.hoist a) sc < potential C (.hoist e) sc :=
  match h with | .internal b T _ => SliceDecodeCosts.decode_internal b T _

end Request

private theorem byte_type : narrowTy? "uint8" = some (.uint, 8) := by
  unfold narrowTy?
  rw [show "uint8".startsWith "uint" = _ from
      FunctionTypeParserLaws.Str.startsWith_mk "uint8".data "uint".data,
    show "uint8".drop 4 = ⟨[Char.ofNat 56]⟩ from FunctionTypeParserLaws.Str.drop_mk "uint8".data 4]
  change (match (⟨[Char.ofNat 56]⟩ : String).toNat? with | some n => _ | none => none) = _
  rw [FunctionTypeRoundTrip.toNat?_mk]; rfl

/-! ## The syntax, with the names of the conversions -/

/-- `CallEntry.SourceWithin`, except that `V` holds the calls of the names in `Converts C` only. -/
structure Source (C : Contract) (V : RawExpr → Prop) (d : ByteSrc) : Prop where
  off : ∀ o, d.off = some o → Word V o
  len : Word V d.len
  cast : ∀ f x, Converts C f → V (.call f [.name x])

theorem byte_word (hd : Source C V d) {o} (h : Word V o) : Word V (abiByte d o) := by
  unfold abiByte
  refine .cell _ ?_
  split <;> first | exact .num _ | exact h | exact .add (hd.off _ ‹_›) h

theorem assemble_decoded (hd : Source C V d) (w : String) {o : RawExpr} (m : Nat)
    (h : Word V o) : AllDecoded V (abiAssemble d w o m) :=
  List.forall_mem_cons.mpr ⟨.decl _ _ (byte_word hd h), List.forall_mem_map.mpr fun _ _ =>
    .assign (.name _) (.add (.mul (.name _) (.num _)) (byte_word hd (h.addN _)))⟩

/-- Follow the syntax of a block down to its hypotheses, and `h` at the read value. -/
local macro "decoded" h:(ppSpace colGt ident)? : tactic => do
  let h := h.getD (Lean.mkIdent ``trivial)
  `(tactic| repeat' first
  | assumption | refine $h _ ?_ | refine assemble_decoded ‹_› _ _ ?_
  | exact List.forall_mem_nil _ | refine List.forall_mem_append.mpr ⟨?_, ?_⟩
  | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  | exact .num _ | exact .name _ | apply byte_word ‹_› | exact Source.len ‹_›
  | apply Word.addN | apply Word.cell | apply Word.field | apply Word.newArr
  | apply Word.arith rfl | exact .input (Source.cast ‹_› _ _ (by simp_all [Converts]))
  | apply Decoded.decl | apply Decoded.memory | apply Decoded.allocate | apply Decoded.assign
  | apply Decoded.require | exact .revert | apply Decoded.loop | split)

/-- Reading one word at any value type: it converts with `int256`, a narrow integer or a
`bytesN`. -/
theorem word_decoded (hd : Source C V d) {T w o v reads} (h : Word V o)
    (run : abiDecodeAt T d w o = some (reads, v)) : AllDecoded V reads ∧ Word V v := by
  unfold abiDecodeAt at run
  dsimp only at run
  repeat' split at run
  all_goals cases run
  all_goals
    refine ⟨?_, by decoded⟩
    first
      | exact List.forall_mem_append.mpr ⟨List.forall_mem_map.mpr fun j _ =>
          .sign (by decoded) (by decoded), by decoded⟩
      | exact List.forall_mem_append.mpr ⟨List.forall_mem_map.mpr fun j _ => by decoded, by decoded⟩
      | decoded

variable [FreshNames]

theorem wordAt_decoded (hd : Source C V d) (k : AbiKind) {o} (h : Word V o) :
    Obs (abiWordAt d k o) fun out => AllDecoded V out.1 ∧ Word V out.2 := by
  unfold abiWordAt
  refine obs_any fun w => ?_
  split
  · have := word_decoded hd h ‹_›
    exact obs_pure ⟨List.forall_mem_append.mpr ⟨by decoded, this.1⟩, this.2⟩
  · exact obs_throw

theorem seqRead_within (hd : Source C V d) {e : AbiTy} (he : ReadWithin C V d e)
    (T : RawTy) {L q put} (hL : Word V L) (hq : Word V q)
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

/-- **The nested reader**, at every `AbiTy`: it converts with the names in `Converts C` only, an
enum's included. -/
theorem read_within (hd : Source C V d) : ∀ (n : Nat) (t : AbiTy), sizeOf t < n →
    ReadWithin C V d t
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, t, h => fun T p put below key hp hput => by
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
          (hp.addN _) (fun _ _ hi => .assign (.cell _ hi)) _ _) fun ss hs => obs_pure (by decoded hput)
    · exact obs_any fun x => obs_bind (seqRead_within hd (read_within hd n _
        (by simp at h; omega)) _ (.num _) hp (fun _ _ hi => .assign (.cell _ hi)) _ _)
        fun ss hs => obs_pure (by decoded hput)
    · rename_i s ms
      refine obs_any fun x => obs_bind (P := fun s => AllDecoded V s.2) (obs_forIn ms _
        (by decoded) fun m hm s hs => ?_) fun s hs => obs_pure (by decoded hput)
      obtain ⟨f, mt⟩ := m
      have := List.sizeOf_lt_of_mem hm
      have small : sizeOf mt < n := by simp at h this; omega
      dsimp only
      split
      · refine obs_bind (wordAt_decoded hd _ (hp.addN _)) fun out ⟨_, _⟩ => obs_any fun at0 =>
          obs_bind (read_within hd n _ small _ _ _ _ _ (.name _) fun _ => .assign (.field _ (.name _)))
          fun ss h => obs_pure ?_
        rintro s' (h' | h') <;> cases h' <;> decoded
      · refine obs_bind (read_within hd n _ small _ _ _ _ _ (hp.addN _) fun _ =>
          .assign (.field _ (.name _))) fun ss h => obs_pure ?_
        rintro s' (h' | h') <;> cases h' <;> decoded

/-- What decoding `b` puts in words: the parts of a view, and the calls of the names in
`Converts C`. -/
def Part (C : Contract) (b e : RawExpr) : Prop :=
  (∃ base o L, b = .call sliceViewName [.name base, o, L] ∧ (e = o ∨ e = L)) ∨
    ∃ f x, Converts C f ∧ e = .call f [.name x]

omit [FreshNames] in
/-- Both forms of `DecodeInput`. -/
theorem input_source {b : RawExpr} (h : DecodeInput b d) : Source C (Part C b) d := by
  cases h with
  | view base o L h =>
    refine ⟨fun o' ho => ?_, .input (.inl ⟨_, _, _, h, .inr rfl⟩), fun f x hf => .inr ⟨f, x, hf, rfl⟩⟩
    dsimp only at ho
    split at ho <;> cases ho
    exact .input (.inl ⟨_, _, _, h, .inl rfl⟩)
  | memory => exact ⟨nofun, .field _ (.name _), fun f x hf => .inr ⟨f, x, hf, rfl⟩⟩

theorem wordOf_decoded (hd : Source C V d) {sc k o put ss} (h : Word V o)
    (hput : ∀ v, Word V v → Decoded V (put v)) : AbiDecodeWord sc d k o put ss → AllDecoded V ss
  | ⟨_, _, _, _, run, eq⟩ => have ⟨_, _⟩ := word_decoded hd h run; eq ▸ by decoded hput

/-- **Every block of `AbiDecodeStmts`**, the enum's included. -/
theorem block_decoded (hd : Source C V d) {sc T i enough ss} (check : Decoded V enough)
    (h : AbiDecodeStmts C sc T d i enough ss) : AllDecoded V ss := by
  have read {t T p x key ss} (hp : Word V p) : ElabAgree.Out sc (abiReadGen C d t T p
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
      decoded) hr; decoded
  | array _ _ _ _ _ _ _ _ _ _ hr =>
    have := wordOf_decoded hd (by decoded) (fun _ => .assign (.cell _ (.name _))) hr; decoded

/-- **Every statement of `DecodeGenerated`** declares a `bytes` copy at an admitted output of the
byte string `b`, or is `Decoded` over the parts of `b` and the calls of the names in `Converts C`.
`CallEntry.generated_decoded` admits a call of any name there. -/
theorem generated_named {args : List RawExpr} {s : RawStmt}
    (h : DecodeGenerated C R (.call abiDecodeName args) s) : ∃ b T i n,
      args = [b, T, .num i, .num n] ∧
        ((∃ x b', R b b' ∧ s = .declMemory (.named "bytes") x (some b')) ∨
          Decoded (Part C b) s) := by
  cases h with
  | copy T i n x _ h => exact ⟨_, _, _, _, rfl, .inl ⟨_, _, h, rfl⟩⟩
  | block input _ h hs =>
    have hd := input_source (C := C) input
    exact ⟨_, _, _, _, rfl, .inr (block_decoded hd (by
      unfold Decode.headCheck; repeat' split
      all_goals decoded) h _ hs)⟩
  | bytes o L x j input _ hs =>
    have hd := input_source (C := C) input
    exact ⟨_, _, _, _, rfl, .inr ((by unfold bytesBlock; decoded : AllDecoded _ _) _ hs)⟩

/-! ## The count -/

omit [FreshNames] in
/-- A `Decoded` statement counts at most `n` if each input that `V` admits does. -/
theorem decoded_le (hV : ∀ v, V v → count u v ≤ n) {s : RawStmt} (h : Decoded V s) :
    stmtCount u s ≤ n := by
  have word {e} (h : Word V e) := EncoderCodings.word_le hV h
  induction h with
  | loop h _ ih => exact EncoderCodings.written.2.2.2 _ _ |>.mpr ⟨word h, ih⟩
  | _ =>
    refine stmtCount_le.mpr ⟨?_, ?_⟩ <;>
      simp_all [statementCallExprs, RawStmt.exprs, RawStmt.blocks, parts, Nat.max_le]

/-- **The bound at a level `n`** that covers the arguments and the charge of each conversion name, if
`R` does not raise the count. -/
theorem generated_le (names : ∀ f, Converts C f → u f ≤ n)
    (keep : ∀ e a, R e a → count u a ≤ count u e) {args : List RawExpr} {s : RawStmt}
    (low : exprPotentials (callWeights u) args ≤ n)
    (h : DecodeGenerated C R (.call abiDecodeName args) s) : stmtCount u s ≤ n := by
  obtain ⟨b, T, i, m, rfl, ⟨x, b', r, rfl⟩ | h⟩ := generated_named h
  · exact EncoderCodings.written.2.1 _ _ _ |>.mpr
      (Nat.le_trans (keep _ _ r) (counts_le.mp low _ List.mem_cons_self))
  · refine decoded_le (fun v hv => ?_) h
    have hb := counts_le.mp low _ List.mem_cons_self
    rcases hv with ⟨base, o, L, rfl, hv⟩ | ⟨f, x, hf, rfl⟩
    · refine Nat.le_trans (argument_le _ ?_) (Nat.le_trans (Nat.le_add_left _ _) hb)
      rcases hv with rfl | rfl <;> simp
    · exact names f hf

private theorem generated_call {e : RawExpr} {s : RawStmt}
    (h : DecodeGenerated C R e s) : ∃ args, e = .call abiDecodeName args := by
  cases h <;> exact ⟨_, rfl⟩

/-- **The count of a generated statement is at most the largest count of an argument**, where the
conversion names are free, those of the enums of `C` included, and `R` does not raise the count. -/
theorem generated_args (names : ∀ f, Converts C f → u f = 0)
    (keep : ∀ e a, R e a → count u a ≤ count u e) {args : List RawExpr} {s : RawStmt}
    (h : DecodeGenerated C R (.call abiDecodeName args) s) :
    stmtCount u s ≤ exprPotentials (callWeights u) args :=
  generated_le (fun f hf => names f hf ▸ Nat.zero_le _) keep (Nat.le_refl _) h

/-- **The strict drop** at a charge that is lower at each conversion name, those of the enums of `C`
included, than at `#abiDecode`, if `R` does not raise the count. -/
theorem generated_lt (names : ∀ f, Converts C f → u f < u abiDecodeName)
    (keep : ∀ e a, R e a → count u a ≤ count u e) {e : RawExpr} {s : RawStmt}
    (h : DecodeGenerated C R e s) : stmtCount u s < count u e := by
  obtain ⟨args, rfl⟩ := generated_call h
  have call : count u (.call abiDecodeName args) =
      u abiDecodeName + exprPotentials (callWeights u) args := rfl
  have pos := names "int256" (.inl rfl)
  have := generated_le (n := u abiDecodeName + exprPotentials (callWeights u) args - 1)
    (fun f hf => by have := names f hf; omega) keep (by omega) h
  omega

/-! ## Enums: the conversion name comes from the contract -/

/-- **The block of an enum `E` holds a statement that counts `u E`**, at a byte string that is a
name, so that the arguments count zero. `bytes` and `string` are read as byte strings instead. -/
theorem enum_written (R : RawExpr → RawExpr → Prop) (u : String → Nat) {E : String}
    (enum : (lookupBy E C.enums).isSome = true) (plain : dynBytesTy E = false) (b : String) (i n : Nat) :
    ∃ s, DecodeGenerated C R (.call abiDecodeName [.name b, .name E, .num i, .num n]) s ∧
      stmtCount u s = u E := by
  obtain ⟨ms, he⟩ := Option.isSome_iff_exists.mp enum
  obtain ⟨w, hw⟩ : ∃ w, AbiDecodeFresh { funs := [] } "se" w := ⟨_, _, ⟨([], 0), {}, _, _, rfl⟩, rfl⟩
  obtain ⟨⟨reads, v⟩, hr⟩ : ∃ out, abiDecodeAt "uint8" (b : ByteSrc) w (.num (32 * i)) = some out := by
    unfold abiDecodeAt; simp only [byte_type]; exact ⟨_, rfl⟩
  refine ⟨.decl (.named E) w (some (.call E [.name w])),
    .block (.memory b nofun) (fun ty h => by cases h; exact plain)
      (.enum E w w ms reads v rfl he hr hw hw) (by simp), ?_⟩
  simp [stmtCount, TailCodings.statement, TailCodings.most, TailCodings.nested,
    statementCallExprs, RawStmt.exprs, exprPotential, exprPotentials, callWeights]

/-- **The guard is needed at every charge**, for an enum not named `bytes` or `string`:
`u E = 0` for the bound by the arguments, `u E < u "#abiDecode"` for the strict drop. -/
theorem enum_needed {E : String} (enum : (lookupBy E C.enums).isSome = true)
    (plain : dynBytesTy E = false) :
    ((∀ args s, DecodeGenerated C R (.call abiDecodeName args) s →
      stmtCount u s ≤ exprPotentials (callWeights u) args) → u E = 0) ∧
    ((∀ e s, DecodeGenerated C R e s → stmtCount u s < count u e) → u E < u abiDecodeName) := by
  obtain ⟨s, h, eq⟩ := enum_written R u enum plain "b" 0 1
  have zero : exprPotentials (callWeights u) [.name "b", .name E, .num 0, .num 1] = 0 := rfl
  exact ⟨fun low => by have := low _ _ h; omega, fun low => by
    simpa only [count, exprPotential, zero, eq] using low _ _ h⟩

/-- **No charge gives the strict drop if an enum is named `#abiDecode`.** -/
theorem enum_not_free (enum : (lookupBy abiDecodeName C.enums).isSome = true) (u : String → Nat) :
    ¬ ∀ e s, DecodeGenerated C R e s → stmtCount u s < count u e := fun low =>
  absurd ((enum_needed enum (by decide)).2 low) (Nat.lt_irrefl _)

section Builtin
variable (builtin : sc.funs.all (·.1 != abiDecodeName) = true)
include builtin

/-- **The count drops from `#abiDecode(b, T, i, n)` to each generated statement** at `codingCost sc`,
if `sc` does not declare `#abiDecode`, the enums of `C` are free and `R` does not raise the count. -/
theorem codings_drop (enums : EnumsFree C (codingCost sc))
    (keep : ∀ e a, R e a → codings sc a ≤ codings sc e) {e : RawExpr} {s : RawStmt}
    (h : DecodeGenerated C R e s) : stmtCodings sc s < codings sc e :=
  generated_lt (converts_lt enums builtin) keep h

/-- **`EnumsFree` is the weakest guard** at `codingCost sc`, if `sc` does not declare `#abiDecode` and
`R` does not raise the count. -/
theorem codings_drop_iff (keep : ∀ e a, R e a → codings sc a ≤ codings sc e) :
    (∀ e s, DecodeGenerated C R e s → stmtCodings sc s < codings sc e) ↔
      EnumsFree C (codingCost sc) := by
  refine ⟨fun low E enum => ?_, fun enums _ _ h => codings_drop builtin enums keep h⟩
  cases plain : dynBytesTy E with
  | false =>
    have := (enum_needed enum plain).2 low
    rw [coder_one (by decide) builtin] at this; omega
  | true =>
    simp only [dynBytesTy, Bool.or_eq_true, beq_iff_eq] at plain
    rcases plain with rfl | rfl <;> simp [codingCost, coders, abiDecodeName]

/-- **The counterexample**: an enum named like an encoder or decoder `f`, where `sc` declares neither
`f` nor `#abiDecode`. A statement of its block counts as much as the call. -/
theorem coder_enum_stays (R : RawExpr → RawExpr → Prop) {f : String} (coder : f ∈ coders)
    (enum : (lookupBy f C.enums).isSome = true) (free : sc.funs.all (·.1 != f) = true) :
    ∃ e s, DecodeGenerated C R e s ∧ stmtCodings sc s = codings sc e := by
  obtain ⟨s, h, eq⟩ := enum_written R (codingCost sc) enum
    ((by decide : ∀ f ∈ coders, dynBytesTy f = false) f coder) "b" 0 1
  refine ⟨_, s, h, eq.trans ?_⟩
  change _ = codingCost sc abiDecodeName + 0
  rw [coder_one coder free, coder_one (by decide) builtin]

end Builtin

/-- Such a contract exists: the model puts no condition on the names of enums. -/
example : ∃ C : Contract, ∃ e s, DecodeGenerated C (fun _ _ => False) e s ∧
    stmtCodings { funs := [] } s = codings { funs := [] } e :=
  ⟨{ (default : Contract) with enums := [("abi.decode", ["A"])] },
    coder_enum_stays rfl _ (f := "abi.decode") (by decide) rfl rfl⟩

/-! ## The nested rank -/

/-- The nested rank at the charges `v` of the payment. -/
abbrev nested (C : Contract) (c : Call → ElabScope → Nat) (v : String → Nat) :=
  pair (pair c (paymentAt v)) (potential C)

variable {c : Call → ElabScope → Nat} {u : ElabScope → String → Nat} {v : String → Nat}
  {q r : Call → ElabScope → Nat} {e : RawExpr}

omit [FreshNames] in
/-- **The nested rank drops at the request**, for a leading component `c` that is the count at the
charges `u`, where `abi.decode` is charged no less than `#abiDecode`, at `u sc` and at `v`. -/
theorem request_drops (lead : Leads (pair c (paymentAt v)) u)
    (first : u sc abiDecodeName ≤ u sc "abi.decode") (paid : v abiDecodeName ≤ v "abi.decode")
    {a : RawExpr} (h : DecodeRequest C e a) :
    LowerV2 C (nested C c v) e sc (.hoist a) sc := by
  obtain ⟨m, ha, he⟩ := request_charge h (callWeights (u sc)) rfl
  have low : c (.hoist a) sc ≤ c (.hoist e) sc := by
    rw [show c (.hoist a) sc = u sc abiDecodeName + m from (lead.hoist a sc).trans ha,
      show c (.hoist e) sc = u sc "abi.decode" + m from (lead.hoist e sc).trans he]
    exact Nat.add_le_add_right first m
  exact lowerV2_hoist (rel_iff.mpr (.of_stays (LoopPaymentCharges.middle_stays
    (stays_nat_iff.mpr low) (stays_nat_iff.mpr ((request_payment h sc).mpr paid)))
    (request_potential h sc)))

/-- **The nested rank drops at a generated statement**, for a leading component that is the count at
the charges `u`, if `u sc` is lower at each conversion name than at `#abiDecode` and `R` does not raise
the count. The other two components are arbitrary; `NestedBuiltinLift.nested_drops` fixes the middle one
to the landed payment. -/
theorem generated_drops (lead : Leads (pair c q) u)
    (names : ∀ f, Converts C f → u sc f < u sc abiDecodeName)
    (keep : ∀ e a, R e a → count (u sc) a ≤ count (u sc) e) {s : RawStmt}
    (h : DecodeGenerated C R e s) : LowerV2 C (pair (pair c q) r) e sc (.stmt s) sc :=
  lowerV2_stmt (rel_iff.mpr (.first
    (EncoderCodings.first_lt (by rw [lead.stmt, lead.hoist]; exact generated_lt names keep h))))

/-- **The inequalities of the `abi.decode` route** at the landed charges, in the scopes of
`RankCompose.OpenRoutes.decode`: `sc` does not declare the called decoder `f`. The request drops
without more; the statements drop if the enums of `C` are free and `R` does not raise the count. -/
theorem decode_drops (lead : Leads (pair c (paymentAt (sliced hoistWeights.call))) codingCost)
    {f : String} {args : List RawExpr} (builtin : sc.funs.all (·.1 != f) = true) :
    (∀ a, DecodeRequest C (.call f args) a →
      LowerV2 C (nested C c (sliced hoistWeights.call)) (.call f args) sc (.hoist a) sc) ∧
    (EnumsFree C (codingCost sc) → (∀ e a, R e a → codings sc a ≤ codings sc e) →
      ∀ s, DecodeGenerated C R (.call f args) s →
        LowerV2 C (nested C c (sliced hoistWeights.call)) (.call f args) sc (.stmt s) sc) := by
  refine ⟨fun a h => request_drops lead ?_ (by decide) h, fun enums keep s h => ?_⟩
  · cases h
    rw [coder_one (by decide) builtin]
    unfold codingCost; split <;> decide
  · obtain ⟨_, ⟨⟩⟩ := generated_call h
    exact generated_drops lead (converts_lt enums builtin) keep h

/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeCodings.generated_args' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms generated_args
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeCodings.codings_drop_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codings_drop_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeCodings.coder_enum_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms coder_enum_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeCodings.decode_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode_drops

end Solidity.ElabKnotLaws.RankClosed.DecodeCodings
