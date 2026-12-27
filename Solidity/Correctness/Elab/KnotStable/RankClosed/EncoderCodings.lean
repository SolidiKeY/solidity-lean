import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.BoundsV2
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncodedSyntax
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailCodings

/-!
# Coding depth of ABI encoder statements

`stmtCodings` uses `TailCodings.statement` over `statementCallExprs` at every depth,
including branches and loop conditions and bodies. Only bare-name statement calls
gain a call root. A discarded `abi.encode();` counts zero before normalization and
one after rewriting to `eval` in an unshadowed scope, as checked below.

The generators emit declarations, assignments and loops with calls in expression
position. `size_below`, `writeGen_below`, `tupleSize_below` and `tupleWrite_below`
apply the inductions in EncodedSyntax at every ABI type. `seqSize_below` and
`seqWrite_below` cover the sequence loops. `value_codings` and `tuple_codings` use
the scoped depth of the input or the maximum over members. `nested_hold` covers
the nested encoder including its selector. The flat and packed helper bounds
include `elements_below`, `stmts_hold` and `memBytes_hold`. Their complete routes
and strict descent remain open here. This does not prove `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EncoderCodings
open Semantics ElabV3 ElabControlProof ElabAgree ElabAgree.HoistConditional
  ElabAgree.HoistBuiltinDecreases OutputCodings

/-! ## The count of a statement -/

/-- Specialize the landed statement maximum. A member callee contributes its field
and arguments without a synthetic call, unlike a bare name. -/
def stmtCount (u : String → Nat) (s : RawStmt) : Nat := TailCodings.statement (count u) s

/-- Maximum scoped coding depth over the same roots. -/
abbrev stmtCodings (sc : ElabScope) : RawStmt → Nat := stmtCount (codingCost sc)

example : let sc : ElabScope := { funs := [] }
    stmtCodings sc (.call (.field (.name "abi") "encode") []) = 0 ∧
    stmtCodings sc (.eval [.call "abi.encode" []]) = 1 := by decide

variable {u : String → Nat} {n : Nat}

theorem counts_le {es : List RawExpr} :
    exprPotentials (callWeights u) es ≤ n ↔ ∀ e ∈ es, count u e ≤ n :=
  ⟨fun h _ he => Nat.le_trans (argument_le _ he) h, potentials_le _ _ _⟩

/-- A statement counts at most `n` if its own expressions and its nested statements do. -/
theorem stmtCount_le {s : RawStmt} : stmtCount u s ≤ n ↔
    (∀ e ∈ statementCallExprs s, count u e ≤ n) ∧
      ∀ b ∈ s.blocks, ∀ t ∈ b, stmtCount u t ≤ n :=
  TailCodings.statement_le (g := count u)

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
    simp [stmtCount, TailCodings.statement, Nat.max_le, TailCodings.most_le, TailCodings.nested,
      TailCodings.nestedList_le, statementCallExprs, RawStmt.exprs, RawLoopSpec.exprs, Below]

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

theorem append_below {ss ts : List RawStmt} (hs : Below u n ss) (ht : Below u n ts) :
    Below u n (ss ++ ts) := List.forall_mem_append.mpr ⟨hs, ht⟩

theorem binop_le (op : BinOp) {a b : RawExpr} (ha : count u a ≤ n) (hb : count u b ≤ n) :
    count u (.binop op a b) ≤ n := by fits

theorem index_le {a b : RawExpr} (ha : count u a ≤ n) (hb : count u b ≤ n) :
    count u (.index a b) ≤ n := by fits

theorem field_le {a : RawExpr} (ha : count u a ≤ n) (f : String) :
    count u (.field a f) ≤ n := by fits

theorem addN_le {e : RawExpr} (h : count u e ≤ n) (k : Nat) : count u (e.addN k) ≤ n := by fits

/-- Moving the position of the next value. -/
theorem move_below (o : String) {e : RawExpr} (h : count u e ≤ n) :
    Below u n [.assign (.name o) e] := by fits

/-- The size, the buffer and the first position. -/
theorem buffer_below (tot r o : String) {total : RawExpr} (h : count u total ≤ n) (k : Nat) :
    Below u n ([.decl (.named "uint") tot (some total), .declMemory (.named "bytes") r
      (some (.newArr (.named "bytes") (.name tot)))] ++
        [.decl (.named "uint") o (some (.num k))]) := by fits

theorem total_le {β : Type} {f : RawExpr → β → RawExpr}
    (h : ∀ acc b, count u acc ≤ n → count u (f acc b) ≤ n) : ∀ (xs : List β) (acc : RawExpr),
    count u acc ≤ n → count u (xs.foldl f acc) ≤ n
  | [], _, ha => ha
  | x :: xs, _, ha => total_le h xs _ (h _ x ha)

section Bytes
variable (byte : u "uint8" = 0) (r : String) {o w : RawExpr} (ho : count u o ≤ n)
  (hw : count u w ≤ n)
include ho

theorem litBytes_below (v m : Nat) : Below u n (abiLitBytes r o v m) := by
  intro s hs
  obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hs
  dsimp only at hj
  split at hj <;> cases hj
  fits

theorem literal_below (bs : List Nat) : Below u n (bs.zipIdx.filterMap fun (b, j) =>
    if b == 0 then none else some (.assign (.index (.name r) (o.addN j)) (.num b))) := by
  intro s hs
  obtain ⟨⟨b, j⟩, _, hj⟩ := List.mem_filterMap.mp hs
  dsimp only at hj
  split at hj <;> cases hj
  fits

theorem copy_below (x j L : String) : Below u n (abiCopy r x j L o) := by
  unfold abiCopy; fits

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

include hw in
theorem static_below (k : AbiKind) : Below u n (abiEncodeStaticE r o k w) := by
  unfold abiEncodeStaticE
  split <;> exact bytes_below byte r (by fits) hw _

theorem write_below (x : String) (m : Nat) : Below u n (abiWrite r o x m) := by
  unfold abiWrite
  split
  · exact litBytes_below r ho _ _
  · exact bytes_below byte r ho (by fits) _

omit ho in
theorem flatStatic_below (o : Nat) (k : AbiKind) (x : String) : Below u n (abiStatic r o k x) := by
  unfold abiStatic abiEncodeStatic
  split
  · dsimp only; split <;> exact litBytes_below r (by fits) _ _
  · split <;> exact bytes_below byte r (by fits) (by fits) _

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

omit byte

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
  have members : ∀ m ∈ ms, count (codingCost sc) m.2 ≤ depth :=
    fun _ hm => argument_le _ (List.mem_map_of_mem hm)
  exact ⟨tupleSize_below byte members, tupleWrite_below byte r members p⟩

include byte

/-- One word, read into a fresh local and written. -/
theorem word_below (r : String) {p e : RawExpr} (hp : count u p ≤ n) (k : AbiKind)
    (he : count u e ≤ n) : Obs (do
      let w := toString (← freshCapture "se")
      pure (.decl (.named "uint") w (some (k.word e)) ::
        abiEncodeStaticE r p k (.name w))) (Below u n) :=
  obs_any fun _ => obs_pure (List.forall_mem_cons.mpr
    ⟨by fits, static_below byte r hp (by fits) _⟩)

/-- The loop over an array's elements. -/
theorem elements_below (r L : String) {p a : RawExpr} (hp : count u p ≤ n) (ha : count u a ≤ n)
    (k : AbiKind) : Obs (do
      let j := toString (← freshCapture "se")
      let body ← (do
        let w := toString (← freshCapture "se")
        pure (.decl (.named "uint") w (some (k.word (.index a (.name j)))) ::
          abiEncodeStaticE r (.binop .add p (.binop .mul (.num 32) (.name j))) k (.name w)))
      pure [.decl (.named "uint") j (some (.num 0)),
        .whileLoop {} (.binop .lt (.name j) (.name L))
          (body ++ [.assign (.name j) (.binop .add (.name j) (.num 1))])]) (Below u n) :=
  obs_any fun _ => obs_bind (word_below (n := n) byte r (by fits) k (by fits)) fun _ _ => obs_pure (by fits)

end Generators

/-! ## Statement requests of the nested encoder and packed primitives -/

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

/-- The requests of a packed plan. -/
def planHolds (Φ : RawStmt → Prop) {β : Type} : Packed.Plan C β → (β → Prop) → Prop
  | .pure v, Q => Q v
  | .effect x next, Q => ∀ v, (∃ sc, ElabAgree.Out sc x v) → planHolds Φ (next v) Q
  | .stmt s next, Q => Φ s ∧ ∀ v, planHolds Φ (next v) Q

instance : Walk (Packed.Plan C) where
  Holds := fun Φ {_} x Q => planHolds Φ x Q
  lift x := liftM x
  lifted h := fun v ⟨_, _, _, _, _, run⟩ => h _ _ _ v _ _ run
  done h := h
  next {Φ _ _ x f P Q} hx hf := by
    change planHolds Φ (Packed.Plan.bind x f) Q
    induction x with
    | pure v => exact hf v hx
    | effect y k ih => exact fun v h => ih v (hx v h)
    | stmt s k ih => exact ⟨hx.1, fun v => ih v (hx.2 v)⟩

theorem statements_hold {site : HoistEncodeConditional.Site} : ∀ {ss : List RawStmt},
    (∀ s ∈ ss, Φ s) → Holds Φ (EncodingM.statements site ss : EncodingM C (SProg C)) fun _ => True
  | [], _ => done trivial
  | s :: ss, h => next (P := fun _ => True) (fun f sc st m => ⟨by
      rintro _ _ _ _ _ ⟨_, rfl, rfl, _, _⟩; exact ⟨rfl, h _ List.mem_cons_self⟩,
      fun _ _ _ _ => trivial⟩) fun _ _ =>
    next (statements_hold fun s hs => h s (List.mem_cons_of_mem _ hs)) fun _ _ => done trivial

theorem stmts_hold : ∀ {ss : List RawStmt}, (∀ s ∈ ss, Φ s) →
    Holds Φ (Packed.stmts C ss) fun _ => True
  | [], _ => trivial
  | _ :: _, h => next (P := fun _ => True) (x := Packed.Plan.stmt _ Packed.Plan.pure)
      ⟨h _ List.mem_cons_self, fun _ => trivial⟩ fun _ _ =>
    next (stmts_hold fun s hs => h s (List.mem_cons_of_mem _ hs)) fun _ _ => done trivial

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

theorem memBytes_hold {a : RawExpr} (h : count u a ≤ n) :
    Holds (stmtCount u · ≤ n) (Packed.memBytes C a) fun _ => True := by
  unfold Packed.memBytes
  split
  · refine any fun Γ => ?_
    split
    · trivial
    · exact skip (any fun x => next (stmts_hold (by fits)) fun _ _ => trivial)
  · exact skip (any fun x => next (stmts_hold (by fits)) fun _ _ => trivial)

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
