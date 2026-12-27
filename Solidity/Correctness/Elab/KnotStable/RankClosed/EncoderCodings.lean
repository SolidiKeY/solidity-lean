import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.BoundsV2
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncodedSyntax
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputCodings

/-!
# What the encoders generate counts no more than what they encode

`stmtCodings sc s` is the largest `codings sc` of an expression of the statement `s`, at any
depth: in its blocks, branches, loop conditions and loop bodies. A discarded call of a member,
such as `abi.encode();` before the elaborator normalizes it, does not count itself
(`discarded_member`); no encoder generates one. `count u` is the same measure
of an expression at any charge `u` of the called names (`stmtLevel` of `EncoderCosts` is it at one
fixed charge, which does not see the scope). The generators and encoders below need only that
the cast `uint8` is free.

* `size_below`, `tupleSize_below`: the statements and the size that `abiSizeGen` and
  `abiTupleSizeGen` return count no more than the value, or the members, at every type.
* `writeGen_below`, `tupleWrite_below`: the same for the statements of `abiWriteGen` and
  `abiTupleWriteGen`, at every buffer name and position. Both follow from `EncodedSyntax`.
* `nested_hold`: the same for each statement that the nested encoder `EncodingM.nested`
  elaborates, over its arguments and its selector.
* `inputs_drop`: the selector, the arguments and the receiver that the seven routes hoist count
  less than the call. The charge `u` is any that is positive at the encoder's name and zero at
  `uint8` and `keccak256` (`Charges`); `codings sc` is one where `sc` does not declare the name
  (`charges_codings`). What hoisting these expressions requests in turn is not bounded here.

None of these raises the count. Not treated here: the statements of the flat and packed encoders,
what hoisting returns, and the drop of the generated statements below the call. No potential is
defined, and this does not prove `Solidity.Goals.elabKernelTotal`, which stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EncoderCodings
open Semantics ElabV3 ElabControlProof ElabAgree ElabAgree.HoistConditional
  ElabAgree.HoistBuiltinDecreases OutputCodings

/-! ## The count of a statement -/

/-- The largest count of an expression of `s`, at any depth: its operands and its condition, and
those of the statements in its blocks, branches and loop bodies. The call `f(…);` of a name also
counts itself. The call `a.f(…);` of a member does not: only `a` and the arguments count. -/
def stmtCount (u : String → Nat) (s : RawStmt) : Nat :=
  exprPotentials (callWeights u) (s.flatMapDeep statementCallExprs)

/-- The codings on one path of an expression of `s`, for names read in `sc`. -/
abbrev stmtCodings (sc : ElabScope) : RawStmt → Nat := stmtCount (codingCost sc)

/-- As the parser writes it, a discarded `abi.encode();` counts nothing. It counts one after the
elaborator has normalized it to an expression statement. -/
theorem discarded_member : let c := stmtCodings { funs := [] }
    c (.call (.field (.name "abi") "encode") []) = 0 ∧ c (.eval [.call "abi.encode" []]) = 1 := by
  simp [stmtCount, RawStmt.flatMapDeep_eq, statementCallExprs, RawStmt.exprs, RawStmt.blocks,
    callWeights, exprPotentials, exprPotential, codingCost, coders]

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

theorem count_pad (e : RawExpr) : count u (abiPad e) = count u e := by
  simp [abiPad, parts, count_addN]

theorem count_word (k : AbiKind) (e : RawExpr) : count u (k.word e) = count u e := by
  unfold AbiKind.word; split <;> simp [parts]

/-- Take written statements and expressions apart, down to the assumptions. -/
local macro "fits" : tactic => `(tactic| first | assumption | simp_all only [
  List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
  and_true, true_and, and_self, Nat.max_le, Nat.zero_le, written, parts, count_addN, count_pad,
  count_word, List.cons_append, List.nil_append, Below, Sized])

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

end Generators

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

/-! ## The seven calls -/

/-- What an encoder hoists: its arguments, a `bytesN` marker removed, zero for a byte literal. -/
abbrev prepared (args : List RawExpr) : List RawExpr :=
  (encodeInputs args).map fun (a : RawExpr) => if a.bytesLit?.isSome then .num 0 else a

theorem strip_le (e : RawExpr) : count u (stripEncodeSelector e) ≤ count u e := by
  unfold stripEncodeSelector
  split
  · split
    · exact Nat.le_trans (argument_le _ List.mem_cons_self) (Nat.le_add_left _ _)
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem inputs_le {args : List RawExpr} (h : ∀ a ∈ args, count u a ≤ n) :
    ∀ a ∈ encodeInputs args, count u a ≤ n := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact Nat.le_trans (strip_le b) (h b hb)

theorem prepared_le {args : List RawExpr} (h : ∀ a ∈ args, count u a ≤ n) :
    ∀ a ∈ prepared args, count u a ≤ n := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  split
  · exact Nat.zero_le _
  · exact inputs_le h b hb

section Calls
variable [FreshNames] {C : Contract} {sc : ElabScope} {f : String} {args : List RawExpr}

/-- The selector and the arguments after it count no more than the arguments of the call. -/
theorem selection_le (hash : u "keccak256" = 0) (h : ∀ a ∈ args, count u a ≤ n) {Γ : ECtx}
    {sel : RawExpr} {rest : List RawExpr}
    (run : encodeSelector? C Γ f args = .ok (some (sel, rest))) :
    count u sel ≤ n ∧ ∀ a ∈ rest, count u a ≤ n := by
  have members {t : RawExpr} (ht : count u t ≤ n) :
      ∀ a ∈ (match t with | .tuple as => as | a => [a]), count u a ≤ n := by
    split
    · exact counts_le.mp (Nat.le_trans (Nat.le_add_left _ _) ht)
    · fits
  unfold encodeSelector? at run
  split at run
  · cases run; fits
  · rename_i s _ _
    have hs : count u (.call "keccak256" [s]) = count u s := by
      change u "keccak256" + max (count u s) 0 = _
      simp [hash]
    split at run <;> cases run <;> fits
  · rename_i g t _ _
    have single : ∀ a ∈ [t], count u a ≤ n := by fits
    have ht := members (h t (by simp))
    have num (k) : count u (.num k) ≤ n := Nat.zero_le _
    clear h
    dsimp only at run
    repeat' split at run
    all_goals cases run
    all_goals exact ⟨by first | exact num _ | simp [parts], by first | exact ht | exact single⟩
  · cases run

/-- The charges at which an encoder's call costs more than what it generates. -/
structure Charges (u : String → Nat) (f : String) : Prop where
  byte : u "uint8" = 0
  hash : u "keccak256" = 0
  call : 0 < u f

omit [FreshNames] in
/-- `codings sc` charges an encoder whose name `sc` does not declare. -/
theorem charges_codings (hf : f ∈ coders) (builtin : sc.funs.all (·.1 != f) = true) :
    Charges (codingCost sc) f :=
  ⟨by simp [codingCost, coders, abiDecodeName], by simp [codingCost, coders, abiDecodeName], by
    simp only [codingCost, List.contains_iff_mem.mpr hf, builtin, Bool.or_true, Bool.and_self,
      if_true, Nat.zero_lt_one]⟩

omit [FreshNames] in
theorem Charges.lt (c : Charges u f) {m : Nat} (h : m ≤ exprPotentials (callWeights u) args) :
    m < count u (.call f args) := by
  have := c.call
  change m < u f + _
  omega

/-- **What the seven routes hoist counts less than the call**: the selector, the arguments and
the receiver of `abi.encodeCall`. -/
theorem inputs_drop (c : Charges u f) :
    (∀ Γ sel rest, encodeSelector? C Γ f args = .ok (some (sel, rest)) →
      ∀ a ∈ stripEncodeSelector sel :: prepared rest, count u a < count u (.call f args)) ∧
    (∀ a ∈ prepared args, count u a < count u (.call f args)) ∧
    ∀ r g t, args = [.field r g, t] → count u r < count u (.call f args) := by
  have h := counts_le.mp (Nat.le_refl (exprPotentials (callWeights u) args))
  refine ⟨fun Γ sel rest run => ?_, fun a ha => c.lt (prepared_le h a ha), ?_⟩
  · obtain ⟨hs, hr⟩ := selection_le c.hash h run
    exact List.forall_mem_cons.mpr ⟨c.lt (Nat.le_trans (strip_le _) hs),
      fun a ha => c.lt (prepared_le hr a ha)⟩
  · rintro r g t rfl
    exact c.lt (by simpa only [parts] using h (.field r g) List.mem_cons_self)

end Calls

/--
info: 'Solidity.ElabKnotLaws.RankClosed.EncoderCodings.inputs_drop' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms inputs_drop

/--
info: 'Solidity.ElabKnotLaws.RankClosed.EncoderCodings.nested_hold' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms nested_hold

end Solidity.ElabKnotLaws.RankClosed.EncoderCodings
