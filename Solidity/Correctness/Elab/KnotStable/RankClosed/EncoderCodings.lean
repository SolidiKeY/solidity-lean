import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.BoundsV2
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncodedSyntax
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputCodings

/-!
# What the encoders generate counts no more than what they encode

`stmtCodings sc s` takes the maximum of `codings sc` over `statementCallExprs` throughout
`s`, including branches, loop conditions and bodies. These roots are `RawStmt.exprs` plus
a call expression for a statement whose callee is a bare name. A discarded member call
such as `abi.encode()` contributes zero in raw form and one in an unshadowed scope after
the elaborator turns it into an evaluation of the named call. The count makes no claim
of invariance under this normalization.

The generator bounds concern declarations, assignments and loops as emitted, with
calls already in expression position. They hold for any charge `u` with `u "uint8" = 0`.

* `size_below`, `tupleSize_below`: the statements and the size that `abiSizeGen` and
  `abiTupleSizeGen` return count no more than the value, or the members, at every type.
* `writeGen_below`, `tupleWrite_below`: the same for the statements of `abiWriteGen` and
  `abiTupleWriteGen`, at every buffer name and position. Both follow from `EncodedSyntax`.
* `seqSize_below` and `seqWrite_below` bound the sequence loops by a common bound on
  their length expression and the element reads at fresh index names.
* `value_codings` and `tuple_codings` specialize the value and tuple bounds to the scoped count.
* `nested_hold`: the same for each statement that the nested encoder `EncodingM.nested`
  elaborates, over its arguments and its selector.

None of them raises the count. The flat and packed encoders, and the drop below the call that
encodes, are not treated here. No potential is defined, and this does not prove
`Solidity.Goals.elabKernelTotal`, which stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EncoderCodings
open Semantics ElabV3 ElabControlProof ElabAgree ElabAgree.HoistConditional
  ElabAgree.HoistBuiltinDecreases OutputCodings

/-! ## The count of a statement -/

/-- Maximum over the roots supplied by `statementCallExprs` at each nested statement.
A member callee contributes its field expression and arguments, without a call wrapper. -/
def stmtCount (u : String → Nat) (s : RawStmt) : Nat :=
  exprPotentials (callWeights u) (s.flatMapDeep statementCallExprs)

/-- The maximum coding depth over those roots, for names read in `sc`. -/
abbrev stmtCodings (sc : ElabScope) : RawStmt → Nat := stmtCount (codingCost sc)

-- The discarded builtin member call before and after the rewrite in Elab/Arms.
example : let sc : ElabScope := { funs := [] }
    stmtCodings sc (.call (.field (.name "abi") "encode") []) = 0 ∧
    stmtCodings sc (.eval [.call "abi.encode" []]) = 1 := by
  simp only [stmtCodings, stmtCount, RawStmt.flatMapDeep_eq, RawStmt.blocks, List.flatMap_nil, List.append_nil]
  decide

variable {u : String → Nat} {n : Nat}

theorem counts_le {es : List RawExpr} :
    exprPotentials (callWeights u) es ≤ n ↔ ∀ e ∈ es, count u e ≤ n :=
  ⟨fun h _ he => Nat.le_trans (argument_le _ he) h, potentials_le _ _ _⟩

/-- A statement counts at most `n` if its own expressions and its nested statements do. -/
theorem stmtCount_le {s : RawStmt} : stmtCount u s ≤ n ↔
    (∀ e ∈ statementCallExprs s, count u e ≤ n) ∧
      ∀ b ∈ s.blocks, ∀ t ∈ b, stmtCount u t ≤ n := by
  simp only [stmtCount, counts_le]
  rw [RawStmt.flatMapDeep_eq]
  simp only [List.forall_mem_append, List.mem_flatMap]
  exact and_congr_right fun _ => ⟨fun h b hb t ht e he => h e ⟨b, hb, t, ht, he⟩,
    fun h e ⟨b, hb, t, ht, he⟩ => h b hb t ht e he⟩

/-- Every statement of `ss` counts at most `n`. -/
abbrev Below (u : String → Nat) (n : Nat) (ss : List RawStmt) : Prop :=
  ∀ s ∈ ss, stmtCount u s ≤ n

/-- What a size generator returns counts at most `n`: its statements and the size. -/
abbrev Sized (u : String → Nat) (n : Nat) (out : List RawStmt × RawExpr) : Prop :=
  Below u n out.1 ∧ count u out.2 ≤ n

/-- The four statements an encoder writes, by their parts. -/
theorem written : (∀ T x e, stmtCount u (.decl T x (some e)) ≤ n ↔ count u e ≤ n) ∧
    (∀ T x e, stmtCount u (.declMemory T x (some e)) ≤ n ↔ count u e ≤ n) ∧
    (∀ l e, stmtCount u (.assign l e) ≤ n ↔ count u l ≤ n ∧ count u e ≤ n) ∧
    ∀ c ss, stmtCount u (.whileLoop {} c ss) ≤ n ↔ count u c ≤ n ∧ Below u n ss := by
  refine ⟨fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩ <;>
    rw [stmtCount_le] <;>
    simp [statementCallExprs, RawStmt.exprs, RawStmt.blocks, RawLoopSpec.exprs]

/-- The expressions an encoder writes add nothing to their operands. -/
theorem parts : (∀ k, count u (.num k) = 0) ∧ (∀ x, count u (.name x) = 0) ∧
    (∀ a f, count u (.field a f) = count u a) ∧ (∀ op a, count u (.unop op a) = count u a) ∧
    (∀ T a, count u (.newArr T a) = count u a) ∧
    (∀ a b, count u (.index a b) = max (count u a) (count u b)) ∧
    (∀ op a b, count u (.binop op a b) = max (count u a) (count u b)) ∧
    ∀ a b c, count u (.ternary a b c) = max (count u a) (max (count u b) (count u c)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> first | rfl | exact Nat.zero_add _

theorem count_addN (e : RawExpr) (k : Nat) : count u (e.addN k) = count u e := by
  unfold RawExpr.addN
  split
  · rfl
  · split <;> simp [parts]

theorem count_word (k : AbiKind) (e : RawExpr) : count u (k.word e) = count u e := by
  unfold AbiKind.word; split <;> simp [parts]

/-- Take written statements and expressions apart, down to the assumptions. -/
local macro "fits" : tactic => `(tactic| first | assumption | simp_all only [
  List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
  and_true, true_and, and_self, Nat.max_le, Nat.zero_le, written, parts, count_addN,
  count_word, List.cons_append, List.nil_append, Below, Sized])

theorem binop_le (op : BinOp) {a b : RawExpr} (ha : count u a ≤ n) (hb : count u b ≤ n) :
    count u (.binop op a b) ≤ n := by fits

theorem index_le {a b : RawExpr} (ha : count u a ≤ n) (hb : count u b ≤ n) :
    count u (.index a b) ≤ n := by fits

theorem field_le {a : RawExpr} (ha : count u a ≤ n) (f : String) :
    count u (.field a f) ≤ n := by fits

section Bytes
variable (byte : u "uint8" = 0) (r : String) {o w : RawExpr} (ho : count u o ≤ n)
  (hw : count u w ≤ n)
include ho

include byte

include hw in
/-- Writing the bytes of a word costs a cast, which does not count. -/
theorem bytes_below (m : Nat) : Below u n (abiBytes r o w m) := by
  intro s hs
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
  have : count u (.call "uint8" [.binop .shr w (.num (8 * (m - 1 - j)))]) = count u w := by
    change u "uint8" + max (count u (.binop .shr w _)) 0 = _
    simp [parts, byte]
  fits

end Bytes

/-! ## Walking a producer -/

/-- A monad whose computations request statements: `Holds Φ x Q` says that every request of `x`
satisfies `Φ` and every result `Q`. -/
class Walk (M : Type → Type v) [Monad M] where
  Holds : (RawStmt → Prop) → {β : Type} → M β → (β → Prop) → Prop
  lift : {β : Type} → ElabM β → M β
  lifted {Φ} {β} {x : ElabM β} {Q : β → Prop} : Obs x Q → Holds Φ (lift x) Q
  done {Φ} {β} {v : β} {Q : β → Prop} : Q v → Holds Φ (pure v) Q
  next {Φ} {β γ} {x : M β} {f : β → M γ} {P : β → Prop} {Q : γ → Prop} :
    Holds Φ x P → (∀ v, P v → Holds Φ (f v) Q) → Holds Φ (x >>= f) Q

namespace Walk
section Rules
variable {M : Type → Type v} [Monad M] [Walk M] {Φ : RawStmt → Prop} {β γ : Type} {Q : γ → Prop}

/-- Forget the value of a stage without requests. -/
theorem any {x : ElabM β} {f : β → M γ} (h : ∀ v, Holds Φ (f v) Q) :
    Holds Φ (lift x >>= f) Q :=
  next (P := fun _ => True) (lifted fun _ _ _ _ _ _ _ => trivial) fun v _ => h v

/-- Pass a returned value on. -/
theorem skip {v : β} {f : β → M γ} (h : Holds Φ (f v) Q) : Holds Φ (pure v >>= f) Q :=
  next (P := (· = v)) (done rfl) fun _ e => e ▸ h

/-- The state a loop step leaves satisfies `I`. -/
def Keeps (I : γ → Prop) : ForInStep γ → Prop
  | .yield s | .done s => I s

theorem yield {I : γ → Prop} {s : γ} (h : I s) :
    Holds Φ (pure (.yield s) : M (ForInStep γ)) (Keeps I) := done h

/-- A loop over a list keeps an invariant that each step keeps. -/
theorem loop {I : γ → Prop} {f : β → γ → M (ForInStep γ)} : ∀ (xs : List β) (init : γ), I init →
    (∀ x ∈ xs, ∀ s, I s → Holds Φ (f x s) (Keeps I)) → Holds Φ (forIn xs init f) I
  | [], _, h, _ => done h
  | x :: xs, init, h, step => by
    rw [List.forIn_cons]
    refine next (step x List.mem_cons_self init h) fun r hr => ?_
    cases r with
    | done s => exact done hr
    | yield s => exact loop xs s hr fun y hy => step y (List.mem_cons_of_mem _ hy)

end Rules
end Walk
open Walk

/-! ## The size and write generators, at every type -/

section Generators
variable [FreshNames]

omit [FreshNames] in
theorem word_le {V : RawExpr → Prop} (hV : ∀ v, V v → count u v ≤ n) {e : RawExpr}
    (h : Word V e) : count u e ≤ n := by
  induction h with
  | input h => exact hV _ h
  | field f _ ih => exact field_le ih f
  | cell _ _ ih => exact index_le (Nat.zero_le _) ih
  | row _ _ ih | item _ _ ih => exact index_le ih (Nat.zero_le _)
  | arith _ _ _ ih ih' => exact binop_le _ ih ih'
  | _ => fits

omit [FreshNames] in
/-- The encoders' statements over `V` count no more than `V`. -/
theorem encoded_le (byte : u "uint8" = 0) {V : RawExpr → Prop} (hV : ∀ v, V v → count u v ≤ n)
    {s : RawStmt} (h : Encoded V s) : stmtCount u s ≤ n := by
  induction h with
  | word _ _ _ h | memory _ _ h => have := word_le hV h; fits
  | assign h h' => exact written.2.2.1 _ _ |>.mpr ⟨word_le hV h, word_le hV h'⟩
  | loop h _ ih => exact written.2.2.2 _ _ |>.mpr ⟨word_le hV h, ih⟩
  | @byte l w m h h' =>
    refine written.2.2.1 _ _ |>.mpr ⟨word_le hV h, ?_⟩
    have : count u w ≤ n := word_le (fun _ h => h.elim) h'
    change u "uint8" + max (count u (.binop .shr w _)) 0 ≤ n
    simpa [parts, byte] using this

variable (byte : u "uint8" = 0)
include byte

omit [FreshNames] in
/-- What a size generator returns within `V` counts no more than `V`. -/
theorem sized_le {V : RawExpr → Prop} (hV : ∀ v, V v → count u v ≤ n)
    {x : ElabM (List RawStmt × RawExpr)} (h : Obs x fun o => AllEncoded V o.1 ∧ Word V o.2) :
    Obs x (Sized u n) := fun sc st m v st' m' run =>
  have ⟨hs, hn⟩ := h sc st m v st' m' run
  ⟨fun s m => encoded_le byte hV (hs s m), word_le hV hn⟩

/-- The statements and the size of a value count no more than the value, at every type. -/
theorem size_below (t : AbiTy) (v : RawExpr) (hv : count u v ≤ n) :
    Obs (abiSizeGen t v) (Sized u n) :=
  sized_le byte (V := (count u · ≤ n)) (fun _ h => h)
    (size_within _ t (Nat.lt_succ_self _) v (.input hv))

/-- Those of a tuple count no more than its members. -/
theorem tupleSize_below {ms : List (AbiTy × RawExpr)} (hv : ∀ m ∈ ms, count u m.2 ≤ n) :
    Obs (abiTupleSizeGen ms) (Sized u n) :=
  sized_le byte (V := (count u · ≤ n)) (fun _ h => h) (encodedSize fun m hm => .input (hv m hm))

/-- **The encoding of a value counts no more than the value**, at every type. -/
theorem writeGen_below (r : String) (t : AbiTy) (v : RawExpr) (hv : count u v ≤ n) (p : String) :
    Obs (abiWriteGen r t v p) (Below u n) := fun sc st m v' st' m' run s hs =>
  encoded_le byte (V := (count u · ≤ n)) (fun _ h => h)
    (write_within _ t (Nat.lt_succ_self _) r v p (.input hv) sc st m v' st' m' run s hs)

/-- The encoding of a tuple counts no more than its members. -/
theorem tupleWrite_below (r : String) {ms : List (AbiTy × RawExpr)}
    (hv : ∀ m ∈ ms, count u m.2 ≤ n) (p : String) :
    Obs (abiTupleWriteGen r ms p) (Below u n) := fun sc st m v st' m' run s hs =>
  encoded_le byte (V := (count u · ≤ n)) (fun _ h => h)
    (encodedWrite (fun m hm => .input (hv m hm)) r p sc st m v st' m' run s hs)

/-- Sequence lengths can themselves contain calls. The bound also covers the
element expression at every index name that the generator may allocate. -/
theorem seqSize_below (e : AbiTy) {L : RawExpr} {elem : RawExpr → RawExpr}
    (hL : count u L ≤ n) (hv : ∀ i, count u (elem (.name i)) ≤ n) :
    Obs (abiSeqSizeGen e L elem) (Sized u n) :=
  sized_le byte (V := (count u · ≤ n)) (fun _ h => h)
    (seqSize_within (elem := elem) (size_within _ e (Nat.lt_succ_self _))
      (.input hL) (fun i => .input (hv i)))

/-- The same bound covers both the static stride loop and the dynamic offset loop,
including the latter's recursive sizing pass. -/
theorem seqWrite_below (r : String) (e : AbiTy) {L : RawExpr} {elem : RawExpr → RawExpr}
    (hL : count u L ≤ n) (hv : ∀ i, count u (elem (.name i)) ≤ n) (q : String) :
    Obs (abiSeqWriteGen r e L elem q) (Below u n) := by
  intro sc st m ss st' m' run s hs
  have he : WriteWithin (count u · ≤ n) e := write_within _ e (Nat.lt_succ_self _)
  have size : SizeWithin (count u · ≤ n) e := size_within _ e (Nat.lt_succ_self _)
  have all := seqWrite_within (elem := elem) he size r q (.input hL)
    (fun i => .input (hv i)) sc st m ss st' m' run
  exact encoded_le byte (fun _ h => h) (all s hs)

end Generators

section Scoped
variable [FreshNames]

/-- At the landed charge the bound is exactly the input depth. The run can take
place in a different scope from the one used to count calls. -/
theorem value_codings (sc : ElabScope) (t : AbiTy) (v : RawExpr) (r p : String) :
    Obs (abiSizeGen t v) (Sized (codingCost sc) (codings sc v)) ∧
    Obs (abiWriteGen r t v p) (Below (codingCost sc) (codings sc v)) := by
  have byte : codingCost sc "uint8" = 0 := by simp [codingCost, coders, abiDecodeName]
  exact ⟨size_below byte t v (Nat.le_refl _), writeGen_below byte r t v (Nat.le_refl _) p⟩

/-- The maximum is zero for an empty tuple. Repeating a member does not increase it. -/
theorem tuple_codings (sc : ElabScope) (ms : List (AbiTy × RawExpr)) (r p : String) :
    let depth := exprPotentials (callWeights (codingCost sc)) (ms.map Prod.snd)
    Obs (abiTupleSizeGen ms) (Sized (codingCost sc) depth) ∧
    Obs (abiTupleWriteGen r ms p) (Below (codingCost sc) depth) := by
  intro depth
  have byte : codingCost sc "uint8" = 0 := by simp [codingCost, coders, abiDecodeName]
  have members : ∀ m ∈ ms, count (codingCost sc) m.2 ≤ depth := by
    intro m hm
    exact argument_le _ (List.mem_map_of_mem hm)
  exact ⟨tupleSize_below byte members, tupleWrite_below byte r members p⟩

end Scoped

/-! ## The nested encoder -/

section Encoders
open HoistEncodeConditional HoistEncodeConditional.EncodingM
variable {C : Contract} {Φ : RawStmt → Prop}

/-- The standard encoder's requests, at the scope it runs in. -/
instance : Walk (EncodingM C) where
  Holds := fun Φ {_} x Q => ∀ f sc st m,
    (∀ site s sc' st' m', x.reaches f sc st m site s sc' st' m' → sc' = sc ∧ Φ s) ∧
      ∀ v st' m', x.run f sc st m = .ok ((v, st'), m') → Q v
  lift := EncodingM.lift
  lifted h := fun _ sc st m => ⟨fun _ _ _ _ _ h => h.elim, h sc st m⟩
  done h := fun _ _ _ _ => ⟨fun _ _ _ _ _ h => h.elim, fun _ _ _ run => by cases run; exact h⟩
  next {_ _ _ x g _ _} hx hf := fun f sc st m => by
    obtain ⟨sites, result⟩ := hx f sc st m
    refine ⟨fun site s sc' st' m' h => ?_, fun v st' m' h => ?_⟩
    · rcases h with h | ⟨a, sta, ma, run, h⟩
      · exact sites _ _ _ _ _ h
      · exact (hf a (result _ _ _ run) f sc sta ma).1 _ _ _ _ _ h
    · change (EncodingM.bind x g).run f sc st m = _ at h
      rw [run_bind] at h
      change (x.run f sc st m >>= fun r => (g r.1.1).run f sc r.1.2 r.2) = _ at h
      cases run : x.run f sc st m with
      | error e => rw [run] at h; cases h
      | ok r =>
        rw [run] at h
        exact (hf r.1.1 (result _ _ _ run) f sc r.1.2 r.2).2 _ _ _ h

theorem statements_hold {site : HoistEncodeConditional.Site} : ∀ {ss : List RawStmt},
    (∀ s ∈ ss, Φ s) → Holds Φ (EncodingM.statements site ss : EncodingM C (SProg C)) fun _ => True
  | [], _ => done trivial
  | s :: ss, h => next (P := fun _ => True) (fun f sc st m => ⟨by
      rintro _ _ _ _ _ ⟨_, rfl, rfl, _, _⟩; exact ⟨rfl, h _ List.mem_cons_self⟩,
      fun _ _ _ _ => trivial⟩) fun _ _ =>
    next (statements_hold fun s hs => h s (List.mem_cons_of_mem _ hs)) fun _ _ => done trivial

variable [FreshNames]

theorem bytes_hold {site : HoistEncodeConditional.Site} {a : RawExpr} (h : count u a ≤ n) :
    Holds (stmtCount u · ≤ n) (EncodingM.bytes site a : EncodingM C (SProg C × String))
      fun _ => True := by
  unfold EncodingM.bytes
  split
  · refine any fun Γ => ?_
    split
    · exact done trivial
    · exact skip (any fun x => next (statements_hold (by fits)) fun _ _ => done trivial)
  · exact skip (any fun x => next (statements_hold (by fits)) fun _ _ => done trivial)

section Words
variable (byte : u "uint8" = 0)
include byte

/-- The nested encoder: byte literals put in memory, the selector, the buffer, the size and the
encoding of the arguments. -/
theorem nested_hold (args : List RawExpr) (marks : List (Option AbiKind)) (sel : Option RawExpr)
    (ha : ∀ a ∈ args, count u a ≤ n) (hs : ∀ e, sel = some e → count u e ≤ n) :
    Holds (stmtCount u · ≤ n) (EncodingM.nested args marks sel : EncodingM C _)
      fun _ => True := by
  unfold EncodingM.nested
  refine any fun Γ => ?_
  dsimp only
  split
  case isFalse => exact done trivial
  refine skip ?_
  refine next (P := fun s => ∀ m ∈ s.2, count u m.2 ≤ n) (loop _ _ (by simp) ?_) fun s hms => ?_
  · rintro ⟨a, mark⟩ hm s hms
    have va := ha a (List.of_mem_zip hm).1
    have more (T : AbiTy) {v : RawExpr} (hv : count u v ≤ n) :
        ∀ m ∈ s.2 ++ [(T, v)], count u m.2 ≤ n := by fits
    dsimp only
    split
    · exact skip (yield (more _ va))
    split
    · exact next (bytes_hold va) fun _ _ => skip (yield (more _ (by fits)))
    refine any fun Δ => ?_
    split
    · split
      · exact skip (yield (more _ va))
      · exact any fun _ => yield hms
    · split
      · exact skip (yield (more _ va))
      · exact any fun _ => yield hms
    · exact any fun _ => skip (yield (more _ va))
    · exact any fun _ => yield hms
  · refine any fun r => any fun tot => any fun q => next (lifted (tupleSize_below byte hms))
      fun out ho => ?_
    split
    · exact skip (next (lifted (tupleWrite_below byte _ hms _)) fun W hW =>
        next (statements_hold (by fits)) fun _ _ => done trivial)
    · rename_i e
      have he := hs e rfl
      refine any fun w => skip (next (lifted (tupleWrite_below byte _ hms _)) fun W hW =>
        next (statements_hold ?_) fun _ _ => done trivial)
      have := bytes_below (n := n) byte (toString r) (o := .num 0) (w := .name w)
        (by fits) (by fits) 4
      fits

end Words
end Encoders

/--
info: 'Solidity.ElabKnotLaws.RankClosed.EncoderCodings.nested_hold' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms nested_hold

end Solidity.ElabKnotLaws.RankClosed.EncoderCodings
