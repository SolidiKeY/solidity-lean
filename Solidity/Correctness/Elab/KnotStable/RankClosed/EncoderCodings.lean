import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputCodings

/-!
# What the encoders generate counts no more than what they encode

`stmtCodings sc s` is the largest `codings sc` of an expression of the statement `s`, at any
depth: in its blocks, branches, loop conditions and loop bodies. `count u` is the same measure
of an expression at any charge `u` of the called names. The generators below
need only that the cast `uint8` is free.

* `size_below`, `tupleSize_below`: the statements and the size that `abiSizeGen` and
  `abiTupleSizeGen` return count no more than the value, or the members, at every type.
* `writeGen_below`, `tupleWrite_below`: the same for the statements of `abiWriteGen` and
  `abiTupleWriteGen`, at every buffer name and position.

None of them raises the count. The encoders that call these generators are not treated here. No
potential is defined, and this does not prove `Solidity.Goals.elabKernelTotal`, which stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EncoderCodings
open Semantics ElabV3 ElabControlProof ElabAgree ElabAgree.HoistConditional
  ElabAgree.HoistBuiltinDecreases OutputCodings

/-! ## The count of a statement -/

/-- The largest count of an expression of `s`, at any depth: its operands, its condition, the
call it makes if it is one, and those of the statements in its blocks, branches and loop bodies. -/
def stmtCount (u : String → Nat) (s : RawStmt) : Nat :=
  exprPotentials (callWeights u) (s.flatMapDeep statementCallExprs)

/-- The codings on one path of an expression of `s`, for names read in `sc`. -/
abbrev stmtCodings (sc : ElabScope) : RawStmt → Nat := stmtCount (codingCost sc)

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

/-- The elaborator itself requests nothing. -/
instance : Walk ElabM where
  Holds := fun _ {_} x Q => Obs x Q
  lift x := x
  lifted h := h
  done := obs_pure
  next := obs_bind

/-! ## The size and write generators, at every type -/

section Generators
variable [FreshNames]

private theorem seqSize {e : AbiTy} {L : RawExpr} {elem : RawExpr → RawExpr} (hL : count u L ≤ n)
    (ih : ∀ i, Obs (abiSizeGen e (elem (.name i))) (Sized u n)) :
    Obs (abiSeqSizeGen e L elem) (Sized u n) := by
  rw [abiSeqSizeGen_eq]
  exact obs_any fun _ => obs_any fun i => obs_bind (ih i) fun _ ⟨hs, hn⟩ => obs_pure (by fits)

private theorem tupleSize {ms : List (AbiTy × RawExpr)}
    (ih : ∀ m ∈ ms, Obs (abiSizeGen m.1 m.2) (Sized u n)) :
    Obs (abiTupleSizeGen ms) (Sized u n) := by
  rw [abiTupleSizeGen_eq]
  refine obs_bind (P := fun w => Below u n w.1 ∧ count u w.2 ≤ n)
    (loop (M := ElabM) (Φ := fun _ => True) _ _ (by fits) fun m hm s hs => ?_)
    fun _ h => obs_pure h
  dsimp only
  split
  · exact obs_bind (ih m hm) fun _ ⟨hs, hn⟩ => obs_pure (by simp only [Keeps]; fits)
  · exact obs_pure hs

/-- The size of a value counts no more than the value, at every type. -/
theorem size_below (t : AbiTy) (v : RawExpr) (hv : count u v ≤ n) :
    Obs (abiSizeGen t v) (Sized u n) := by
  induction h : sizeOf t using Nat.strongRecOn generalizing t v with
  | ind _ ih =>
  subst h
  rw [abiSizeGen_eq]
  dsimp only
  split
  · refine obs_pure ?_; fits
  simp only [pure_bind]
  split
  · refine obs_pure ?_; fits
  · split
    · refine obs_pure ?_; fits
    · refine obs_bind (seqSize (n := n) (by fits) fun i => ih _ (by simp <;> omega) _ _ (by fits) rfl)
        fun _ ⟨hs, hn⟩ => obs_pure ?_
      fits
  · exact seqSize (by fits) fun i => ih _ (by simp <;> omega) _ _ (by fits) rfl
  · refine tupleSize fun m hm => ?_
    obtain ⟨⟨f, mt⟩, h, rfl⟩ := List.mem_map.mp hm
    have := List.sizeOf_lt_of_mem h
    exact ih _ (by simp at *; omega) mt _ (by fits) rfl
  · refine obs_pure ?_; fits

/-- The size of a tuple counts no more than its members. -/
theorem tupleSize_below {ms : List (AbiTy × RawExpr)} (hv : ∀ m ∈ ms, count u m.2 ≤ n) :
    Obs (abiTupleSizeGen ms) (Sized u n) := tupleSize fun m hm => size_below m.1 m.2 (hv m hm)

variable (byte : u "uint8" = 0)
include byte

private theorem seqWrite {r q : String} {e : AbiTy} {L : RawExpr} {elem : RawExpr → RawExpr}
    (hL : count u L ≤ n) (he : ∀ i, count u (elem (.name i)) ≤ n)
    (ih : ∀ i p, Obs (abiWriteGen r e (elem (.name i)) p) (Below u n)) :
    Obs (abiSeqWriteGen r e L elem q) (Below u n) := by
  rw [abiSeqWriteGen_eq]
  refine obs_any fun i => obs_any fun pos => ?_
  dsimp only
  split
  · exact obs_bind (ih _ _) fun _ hb => obs_pure (by fits)
  · refine skip (M := ElabM) (Φ := fun _ => True) (obs_any fun c => obs_any fun off =>
      obs_bind (ih _ _) fun _ hb => obs_bind (size_below e _ (he i)) fun _ ⟨hs, hn⟩ => obs_pure ?_)
    have := bytes_below (n := n) byte r (o := .name pos) (w := .name off) (by fits) (by fits) 32
    fits

private theorem tupleWrite {r p : String} {ms : List (AbiTy × RawExpr)}
    (hv : ∀ m ∈ ms, count u m.2 ≤ n)
    (ih : ∀ m ∈ ms, ∀ p, Obs (abiWriteGen r m.1 m.2 p) (Below u n)) :
    Obs (abiTupleWriteGen r ms p) (Below u n) := by
  rw [abiTupleWriteGen_eq]
  refine obs_any fun c => obs_bind (P := fun w => Below u n w.2)
    (loop (M := ElabM) (Φ := fun _ => True) _ _ (by fits) fun m hm s hs => ?_) fun _ h => obs_pure h
  refine obs_any fun hpos => ?_
  dsimp only
  split
  · refine obs_any fun off => obs_bind (size_below m.1 _ (hv m hm)) fun _ ⟨ha, hn⟩ =>
      obs_bind (ih m hm c) fun _ hb => obs_pure ?_
    have := bytes_below (n := n) byte r (o := .name hpos) (w := .name off) (by fits) (by fits) 32
    simp only [Keeps]; fits
  · exact obs_bind (ih m hm hpos) fun _ hb => obs_pure (by simp only [Keeps]; fits)

/-- **The encoding of a value counts no more than the value**, at every type. -/
theorem writeGen_below (r : String) (t : AbiTy) (v : RawExpr) (hv : count u v ≤ n) (p : String) :
    Obs (abiWriteGen r t v p) (Below u n) := by
  induction h : sizeOf t using Nat.strongRecOn generalizing t v p with
  | ind _ ih =>
  subst h
  rw [abiWriteGen_eq]
  split
  · exact obs_any fun w => obs_pure (List.forall_mem_cons.mpr
      ⟨by fits, static_below byte r (by fits) (by fits) _⟩)
  · refine obs_any fun L => obs_any fun j => obs_pure ?_
    have := bytes_below (n := n) byte r (o := .name p) (w := .name L) (by fits) (by fits) 32
    fits
  · refine obs_any fun L => obs_any fun q => obs_bind (seqWrite byte (by fits) (by fits)
      fun i p => ih _ (by simp <;> omega) _ _ (by fits) p rfl) fun _ hb => obs_pure ?_
    have := bytes_below (n := n) byte r (o := .name p) (w := .name L) (by fits) (by fits) 32
    fits
  · exact seqWrite byte (by fits) (by fits) fun i p => ih _ (by simp <;> omega) _ _ (by fits) p rfl
  · refine tupleWrite byte (fun m hm => ?_) fun m hm p => ?_ <;>
      obtain ⟨⟨f, mt⟩, h, rfl⟩ := List.mem_map.mp hm
    · fits
    · have := List.sizeOf_lt_of_mem h
      exact ih _ (by simp at *; omega) mt _ (by fits) p rfl

/-- The encoding of a tuple counts no more than its members. -/
theorem tupleWrite_below (r : String) {ms : List (AbiTy × RawExpr)}
    (hv : ∀ m ∈ ms, count u m.2 ≤ n) (p : String) :
    Obs (abiTupleWriteGen r ms p) (Below u n) :=
  tupleWrite byte hv fun m hm => writeGen_below byte r m.1 m.2 (hv m hm)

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

/-! ## The two encoders -/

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
  | .effect x next, Q => ∀ v, (∃ sc, Out sc x v) → planHolds Φ (next v) Q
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

end Encoders

end Solidity.ElabKnotLaws.RankClosed.EncoderCodings
