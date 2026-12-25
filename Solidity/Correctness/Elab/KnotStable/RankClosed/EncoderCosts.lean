import Solidity.Correctness.Elab.AbiDecodeCongruence
import Solidity.Correctness.Elab.UncheckedNegationEntryV2
import Solidity.Correctness.Elab.KnotStable.CallDecreases.Prefixes
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncodingNesting
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential

/-! # Encoder statements below their call

`abi.encode` of nested types writes one loop per array level, so no potential in `Nat` puts its
statements below the call and loop bodies below their loops (`nat_excluded`; at the landed `C`,
`potential_encoding_unbounded`). `pair` does, in `Nat × Nat` in lexicographic order
(`pair_encoderBounds`): first how deep encoder calls nest (`level`), then `C`. It keeps `ScopeBounds`
in full and `MemberBounds` where a hoisted value nests encoder calls no deeper than its source
(`PairWithin`); at `Within` alone it fails (`pair_within_conflict`).

`EncStmt` holds what `abiSizeGen`, `abiWriteGen` and the tuple generators return at every `AbiTy`. The
flat and packed encoders, the buffer's allocation, the selector and the decoder's loops are not in it.
That production's outputs are `PairWithin` is not proved, `CallTailBounds` is not treated, and lowering
a loop need not decrease `C` or the pair (`lowered_loop_same`). Nothing here proves
`Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankClosed
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases RankPotential

/-- The order of a potential. -/
local infix:50 " ≺ " => WellFoundedRelation.rel

/-- **The landed potential puts the encoder's statements below no cutoff common to all types**, such
as the call's own potential: `encoding_unbounded` at `C`, whose descent into loop bodies is
`stmtCost_child`. It leaves open which types production encodes: `AbiTy.of` is `partial`, so the
kernel does not know which types it returns. -/
theorem potential_encoding_unbounded [FreshNames] (C : Contract) (sc : ElabScope) (r q : String)
    (v : RawExpr) (cutoff : Nat) :
    ¬∀ (t : AbiTy) st m ss st' m', abiTupleWriteGen r [(t, v)] q sc st m = .ok ((ss, st'), m') →
      ∀ s ∈ ss, potential C (.stmt s) sc < cutoff :=
  encoding_unbounded (p := potential C)
    (fun a c body _ hs => stmtCost_child (s := .whileLoop a c body) (.head _) hs) r q v cutoff

/-- Expressions the encoder writes over the arguments `A`. -/
inductive EncExpr (A : RawExpr → Prop) : RawExpr → Prop
  | arg {e} (h : A e) : EncExpr A e
  | num (n) : EncExpr A (.num n)
  | name (x) : EncExpr A (.name x)
  | field {e} (h : EncExpr A e) (f) : EncExpr A (.field e f)
  | index {a b} (ha : EncExpr A a) (hb : EncExpr A b) : EncExpr A (.index a b)
  | binop (op) {a b} (ha : EncExpr A a) (hb : EncExpr A b) : EncExpr A (.binop op a b)
  | signed {e} (h : EncExpr A e) : EncExpr A (.unop .toUint e)
  | truth {e} (h : EncExpr A e) : EncExpr A (.ternary e (.num 1) (.num 0))
  | byte {e} (h : EncExpr A e) : EncExpr A (.call "uint8" [e])

/-- **The statements the nested encoder writes** over the arguments `A`: assignments, local
declarations and loops over such statements. -/
inductive EncStmt (A : RawExpr → Prop) : RawStmt → Prop
  | assign {l e} (hl : EncExpr A l) (he : EncExpr A e) : EncStmt A (.assign l e)
  | decl (x) {e} (h : EncExpr A e) : EncStmt A (.decl (.named "uint") x (some e))
  | loop {c body} (hc : EncExpr A c) (h : ∀ s ∈ body, EncStmt A s) : EncStmt A (.whileLoop {} c body)

variable {A : RawExpr → Prop}

/-- The predicate is closed under entering blocks, branches and loop bodies. -/
theorem EncStmt.enter {s t : RawStmt} {b : List RawStmt} (h : EncStmt A s) (hb : b ∈ s.blocks)
    (ht : t ∈ b) : EncStmt A t := by
  cases h with
  | loop _ h => cases List.mem_singleton.mp hb; exact h t ht
  | _ => cases hb

/-- What a size generator returns: statements and the size. -/
abbrev Sized (A : RawExpr → Prop) (o : List RawStmt × RawExpr) : Prop :=
  (∀ s ∈ o.1, EncStmt A s) ∧ EncExpr A o.2

theorem addN_enc {e : RawExpr} (h : EncExpr A e) (n : Nat) : EncExpr A (e.addN n) := by
  unfold RawExpr.addN
  split
  · exact h
  · split <;> first | exact .num _ | exact .binop _ h (.num _)

theorem abiBytes_enc {r : String} {o w : RawExpr} (ho : EncExpr A o) (hw : EncExpr A w) (m : Nat) :
    ∀ s ∈ abiBytes r o w m, EncStmt A s := by
  intro s hs
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
  exact .assign (.index (.name _) (addN_enc ho _)) (.byte (.binop _ hw (.num _)))

/-- Take a written list or expression apart; the parts over the arguments are assumptions. -/
local macro "enc" : tactic => `(tactic|
  repeat' first
    | assumption | exact EncExpr.name _ | exact EncExpr.num _ | apply And.intro | apply addN_enc
    | apply EncExpr.field | apply EncExpr.index | apply EncExpr.binop | apply EncExpr.signed
    | apply EncExpr.truth | apply EncStmt.decl | apply EncStmt.assign
    | apply EncStmt.loop | apply abiBytes_enc
    | simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.cons_append, List.nil_append])

/-- Take a successful run apart into its stages and read off its value. -/
local macro "stages " run:ident : tactic => `(tactic| (
  repeat (with_reducible obtain ⟨_, _, next⟩ := Out.bind $run; clear $run; have $run := next; clear next)
  cases Out.pure_value $run))

section Generators
variable [FreshNames] {sc : ElabScope}

omit [FreshNames] in
/-- A loop of the generators keeps `P`. -/
private theorem loop_keeps {α β : Type} {P : β → Prop} {f : α → β → ElabM (ForInStep β)} {xs : List α}
    {init out : β} (step : ∀ a ∈ xs, ∀ b r, P b → ElabAgree.Out sc (f a b) r → ∃ n, r = .yield n ∧ P n)
    (start : P init) (h : ElabAgree.Out sc (forIn xs init f) out) : P out :=
  CallArm.out_forIn_prefix (P := fun _ => P) (seen := []) (fun _ a b r ha => step a ha b r) start h

private theorem size_seq {e : AbiTy} {elem : RawExpr → RawExpr} {L : RawExpr} (hL : EncExpr A L)
    (ih : ∀ i o, ElabAgree.Out sc (abiSizeGen e (elem (.name i))) o → Sized A o) {o}
    (run : ElabAgree.Out sc (abiSeqSizeGen e L elem) o) : Sized A o := by
  rw [abiSeqSizeGen_eq] at run
  stages run
  obtain ⟨hs, hn⟩ := ih _ _ (by assumption)
  dsimp only [Sized] at *
  enc

private theorem size_tuple {ms : List (AbiTy × RawExpr)}
    (ih : ∀ m ∈ ms, ∀ o, ElabAgree.Out sc (abiSizeGen m.1 m.2) o → Sized A o) {o}
    (run : ElabAgree.Out sc (abiTupleSizeGen ms) o) : Sized A o := by
  rw [abiTupleSizeGen_eq] at run
  obtain ⟨w, hw, run⟩ := run.bind
  cases run.pure_value
  refine loop_keeps (P := fun w => Sized A (w.1, w.2)) (fun m hm b r hp step => ?_)
    ⟨by simp, .num _⟩ hw
  dsimp only at step
  split at step <;> stages step
  · obtain ⟨hs, hn⟩ := ih m hm _ (by assumption)
    exact ⟨_, rfl, List.forall_mem_append.mpr ⟨hp.1, hs⟩, .binop _ hp.2 hn⟩
  · exact ⟨_, rfl, hp⟩

/-- **The size of a value at any type** is computed within the predicate. -/
theorem abiSizeGen_enc (t : AbiTy) (v : RawExpr) (hv : EncExpr A v) (o)
    (run : ElabAgree.Out sc (abiSizeGen t v) o) : Sized A o := by
  induction hn : sizeOf t using Nat.strongRecOn generalizing t v o with
  | ind n ih =>
    subst hn
    rw [abiSizeGen_eq] at run
    dsimp only at run
    split at run
    · stages run; exact ⟨by simp, .num _⟩
    simp only [pure_bind] at run
    split at run
    · stages run; exact ⟨by simp, by unfold abiPad; enc⟩
    · split at run
      · stages run; exact ⟨by simp, by enc⟩
      · obtain ⟨⟨ss, n⟩, h, run⟩ := run.bind
        have := size_seq (.field hv _) (fun i o h => ih _ (by simp <;> omega) _ _ (.index hv (.name i)) o h rfl) h
        cases run.pure_value
        exact ⟨this.1, addN_enc (e := n) this.2 32⟩
    · exact size_seq (.num _) (fun i o h => ih _ (by simp <;> omega) _ _ (.index hv (.name i)) o h rfl) run
    · refine size_tuple (fun m hm o h' => ?_) run
      obtain ⟨⟨f, mt⟩, h, rfl⟩ := List.mem_map.mp hm
      have := List.sizeOf_lt_of_mem h
      exact ih _ (by simp at *; omega) mt _ (.field hv _) o h' rfl
    · stages run; exact ⟨by simp, .num _⟩

private theorem write_seq {r q : String} {e : AbiTy} {elem : RawExpr → RawExpr} {L : RawExpr}
    (hL : EncExpr A L) (he : ∀ i, EncExpr A (elem (.name i)))
    (ih : ∀ i p ss, ElabAgree.Out sc (abiWriteGen r e (elem (.name i)) p) ss → ∀ s ∈ ss, EncStmt A s) {ss}
    (run : ElabAgree.Out sc (abiSeqWriteGen r e L elem q) ss) : ∀ s ∈ ss, EncStmt A s := by
  rw [abiSeqWriteGen_eq] at run
  obtain ⟨i, _, run⟩ := run.bind
  obtain ⟨pos, _, run⟩ := run.bind
  dsimp only at run
  split at run <;> stages run <;> have := ih _ _ _ (by assumption)
  · enc
  · obtain ⟨hs, hn⟩ := abiSizeGen_enc _ _ (he i) _ (by assumption)
    enc

private theorem write_tuple {r p : String} {ms : List (AbiTy × RawExpr)}
    (hv : ∀ m ∈ ms, EncExpr A m.2)
    (ih : ∀ m ∈ ms, ∀ p ss, ElabAgree.Out sc (abiWriteGen r m.1 m.2 p) ss → ∀ s ∈ ss, EncStmt A s) {ss}
    (run : ElabAgree.Out sc (abiTupleWriteGen r ms p) ss) : ∀ s ∈ ss, EncStmt A s := by
  rw [abiTupleWriteGen_eq] at run
  obtain ⟨c, _, run⟩ := run.bind
  obtain ⟨w, hw, run⟩ := run.bind
  cases run.pure_value
  refine loop_keeps (P := fun w => ∀ s ∈ w.2, EncStmt A s) (fun m hm b res hp step => ?_)
    (by enc) hw
  dsimp only at step
  obtain ⟨hpos, _, step⟩ := step.bind
  split at step <;> stages step <;> have := ih m hm _ _ (by assumption)
  · obtain ⟨hs, hn⟩ := abiSizeGen_enc _ _ (hv m hm) _ (by assumption)
    exact ⟨_, rfl, by enc⟩
  · exact ⟨_, rfl, by enc⟩

/-- **The writer of a value at any type** stays within the predicate. -/
theorem abiWriteGen_enc (r : String) (t : AbiTy) (v : RawExpr) (hv : EncExpr A v) (p ss)
    (run : ElabAgree.Out sc (abiWriteGen r t v p) ss) : ∀ s ∈ ss, EncStmt A s := by
  induction hn : sizeOf t using Nat.strongRecOn generalizing t v p ss with
  | ind n ih =>
    subst hn
    rw [abiWriteGen_eq] at run
    split at run
    · stages run
      refine List.forall_mem_cons.mpr ⟨.decl _ ?_, ?_⟩
      · unfold AbiKind.word; split <;> enc
      · unfold abiEncodeStaticE; split <;> enc
    · stages run; enc
    · stages run
      rename_i body hb
      have := write_seq (.name _) (fun i => .index hv (.name i))
        (fun i p ss h => ih _ (by simp <;> omega) _ _ (.index hv (.name i)) p ss h rfl) hb
      enc
    · exact write_seq (.num _) (fun i => .index hv (.name i))
        (fun i p ss h => ih _ (by simp <;> omega) _ _ (.index hv (.name i)) p ss h rfl) run
    · refine write_tuple (fun m hm => ?_) (fun m hm p ss h' => ?_) run <;>
        obtain ⟨⟨f, mt⟩, h, rfl⟩ := List.mem_map.mp hm
      · exact .field hv _
      · have := List.sizeOf_lt_of_mem h
        exact ih _ (by simp at *; omega) mt _ (.field hv _) p ss h' rfl

/-- The size of an argument list, at any types. -/
theorem abiTupleSizeGen_enc {ms : List (AbiTy × RawExpr)} (hv : ∀ m ∈ ms, EncExpr A m.2) {o}
    (run : ElabAgree.Out sc (abiTupleSizeGen ms) o) : Sized A o :=
  size_tuple (fun m hm => abiSizeGen_enc m.1 m.2 (hv m hm)) run

/-- **The writer of an argument list**, at any types. -/
theorem abiTupleWriteGen_enc {r p : String} {ms : List (AbiTy × RawExpr)}
    (hv : ∀ m ∈ ms, EncExpr A m.2) {ss} (run : ElabAgree.Out sc (abiTupleWriteGen r ms p) ss) :
    ∀ s ∈ ss, EncStmt A s :=
  write_tuple hv (fun m hm => abiWriteGen_enc r m.1 m.2 (hv m hm)) run

end Generators

section Bounds
variable {α : Type} [WellFoundedRelation α] {G : RawStmt → Prop} {p : Call → ElabScope → α}
  {e : RawExpr} {sc : ElabScope}

/-- **What a potential owes the statements `G` written for the call `e`**: each is below the call,
and what one encloses is below it, at the scope of the call or inside a block of it. It asks for
nothing else, so it is the weakest condition that gives both. -/
structure EncoderBounds (G : RawStmt → Prop) (p : Call → ElabScope → α) (e : RawExpr)
    (sc : ElabScope) : Prop where
  below : ∀ s, G s → p (.stmt s) sc ≺ p (.hoist e) sc
  nested : ∀ s, G s → ∀ sc', sc' = sc ∨ sc' = {sc with top := false} → ∀ b ∈ s.blocks, ∀ t ∈ b,
    p (.stmt t) {sc with top := false} ≺ p (.stmt s) sc'

/-- In a transitive order a statement entered from one below the call is below the call too, so
every depth follows from `below` and `nested`. -/
theorem EncoderBounds.entered (B : EncoderBounds G p e sc) (trans : Transitive α) {s t : RawStmt}
    {b : List RawStmt} {sc' : ElabScope} (hs : G s) (hsc : sc' = sc ∨ sc' = {sc with top := false})
    (low : p (.stmt s) sc' ≺ p (.hoist e) sc) (hb : b ∈ s.blocks) (ht : t ∈ b) :
    p (.stmt t) {sc with top := false} ≺ p (.hoist e) sc :=
  trans (B.nested s hs sc' hsc b hb t ht) low

/-- **No potential in `Nat` meets them**, for any statements `G` that hold the writer's output for
`v` at every type and are closed under entering loops. Unlike `encoding_unbounded` this asks for
descent into the loops of `G` only. -/
theorem nat_excluded [FreshNames] {p : Call → ElabScope → Nat} (r q : String) (v : RawExpr)
    (written : ∀ t ss, ElabAgree.Out sc (abiTupleWriteGen r [(t, v)] q) ss → ∀ s ∈ ss, G s)
    (enter : ∀ s, G s → ∀ b ∈ s.blocks, ∀ t ∈ b, G t) : ¬ EncoderBounds G p e sc := fun B => by
  have deep {n : Nat} {s : RawStmt} (nest : LoopNest n s) : G s → ∀ sc',
      sc' = sc ∨ sc' = {sc with top := false} → n ≤ p (.stmt s) sc' := by
    induction nest with
    | zero => exact fun _ _ _ => Nat.zero_le _
    | succ a c hs _ ih =>
      exact fun hg sc' hsc => Nat.lt_of_le_of_lt (ih (enter _ hg _ (.head _) _ hs) _ (.inr rfl))
        (B.nested _ hg sc' hsc _ (.head _) _ hs)
  obtain ⟨ss, st', m', run, s, hs, nest⟩ := tuple_nest r (p (.hoist e) sc) v q sc ([], 0) {}
  have hg := written _ ss ⟨_, _, _, _, run⟩ s hs
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (deep nest hg sc (.inl rfl)) (B.below s hg))

end Bounds

/-- The calls that write encoder statements, or request one that does. -/
def encoders : List String :=
  ["abi.encode", "abi.encodePacked", "abi.encodeWithSelector", "abi.encodeWithSignature",
    "abi.encodeCall", "string.concat", "bytes.concat", "ecrecover", "erc7201"]

/-- Reserves that count nested encoder calls and nothing else. -/
def encoderWeights : ExprWeights :=
  ⟨0, 0, fun _ => 0, 0, 0, fun _ => 0, fun f => if f ∈ encoders then 1 else 0, 0, 0⟩

/-- How deep encoder calls nest in an expression, and the maximum of a list. -/
abbrev level (e : RawExpr) : Nat := exprPotential encoderWeights e
abbrev levels (es : List RawExpr) : Nat := exprPotentials encoderWeights es

/-- The maximum level of the expressions in a statement, at any depth. -/
def stmtLevel (s : RawStmt) : Nat := levels (s.flatMapDeep statementCallExprs)

/-- **The pair**: the level first, then the landed potential `C`, in lexicographic order. -/
def pair (C : Contract) (i : Call) (sc : ElabScope) : Nat × Nat :=
  (match i with
    | .hoist e => level e
    | .stmt s => stmtLevel s
    | .callRet f args .. => level (.call f args), potential C i sc)

theorem levels_le {es : List RawExpr} {n : Nat} : levels es ≤ n ↔ ∀ e ∈ es, level e ≤ n :=
  ⟨fun h _ he => Nat.le_trans (argument_le _ he) h, potentials_le _ _ _⟩

theorem stmtLevel_le {s : RawStmt} {n : Nat} : stmtLevel s ≤ n ↔
    (∀ e ∈ statementCallExprs s, level e ≤ n) ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, stmtLevel t ≤ n := by
  simp only [stmtLevel, levels_le]
  rw [RawStmt.flatMapDeep_eq]
  simp only [List.mem_append, List.mem_flatMap]
  exact ⟨fun h => ⟨fun e he => h e (.inl he), fun b hb t ht e he => h e (.inr ⟨b, hb, t, ht, he⟩)⟩,
    fun h e he => he.elim (h.1 e) fun ⟨b, hb, t, ht, he⟩ => h.2 b hb t ht e he⟩

theorem stmtLevel_child {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) :
    stmtLevel t ≤ stmtLevel s := (stmtLevel_le.mp (Nat.le_refl _)).2 b hb t ht

theorem pair_lt {a a' b b' : Nat} (first : a ≤ a') (second : b < b') : (a, b) ≺ (a', b') :=
  Prod.lex_def.mpr ((Nat.lt_or_eq_of_le first).imp id fun h => ⟨h, second⟩)

theorem pair_first {x y : Nat × Nat} (h : x ≺ y) : x.1 ≤ y.1 := by
  rcases Prod.lex_def.mp h with h | h
  · exact Nat.le_of_lt h
  · exact Nat.le_of_eq h.1

theorem pair_transitive : Transitive (Nat × Nat) := by
  rintro _ _ _ (⟨_, _, h⟩ | ⟨_, h⟩) (⟨_, _, h'⟩ | ⟨_, h'⟩) <;> first
    | exact Prod.Lex.right _ (Nat.lt_trans h h') | exact Prod.Lex.left _ _ (Nat.lt_trans h h')
    | exact Prod.Lex.left _ _ h | exact Prod.Lex.left _ _ h'

theorem encExpr_level {n : Nat} (arg : ∀ a, A a → level a ≤ n) {e : RawExpr} (h : EncExpr A e) :
    level e ≤ n := by
  induction h with
  | arg h => exact arg _ h
  | byte _ ih =>
    simp only [level, exprPotential, exprPotentials, encoderWeights,
      show "uint8" ∉ encoders by decide, if_false] at *
    omega
  | _ => simp only [level, exprPotential, encoderWeights] at * <;> omega

theorem encStmt_level {n : Nat} (arg : ∀ a, A a → level a ≤ n) {s : RawStmt} (h : EncStmt A s) :
    stmtLevel s ≤ n := by
  induction h <;> refine stmtLevel_le.mpr ⟨?_, by simp [RawStmt.blocks]; try assumption⟩ <;>
    simp only [statementCallExprs, RawStmt.exprs, RawLoopSpec.exprs, List.flatMap_nil,
      Option.toList, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
  case assign hl he => exact ⟨encExpr_level arg hl, encExpr_level arg he⟩
  all_goals exact encExpr_level arg ‹_›

/-- **The pair meets the encoder's inequalities** at each encoder call, over every argument whose
level does not exceed that of the call's own arguments. -/
theorem pair_encoderBounds (C : Contract) (f : String) (args : List RawExpr) (enc : f ∈ encoders)
    (sc : ElabScope) :
    EncoderBounds (EncStmt fun v => level v ≤ levels args) (pair C) (.call f args) sc where
  below s hs := by
    refine Prod.Lex.left _ _ (Nat.lt_of_le_of_lt (encStmt_level (fun _ h => h) hs) ?_)
    simp only [level, exprPotential, encoderWeights, enc, if_true]
    exact Nat.lt_add_of_pos_left Nat.one_pos
  nested s _ sc' hsc b hb t ht := by
    refine pair_lt (stmtLevel_child hb ht) ?_
    have same : ({sc with top := false} : ElabScope).funs = sc'.funs := by rcases hsc with rfl | rfl <;> rfl
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (stmtCost_scope _ _ same t)) (stmtCost_child hb ht)

section Landed
variable {α : Type} [WellFoundedRelation α] {C : Contract} {R : RawExpr → RawExpr → Prop}

/-- `MemberBounds` for a potential in any order. -/
abbrev MemberBoundsV2 (C : Contract) (R : RawExpr → RawExpr → Prop) (p : Call → ElabScope → α) : Prop :=
  BuiltinBoundsV2 (fun e a => Request e a ∧ MemberCount C e a) (Generated R) p

/-- `ScopeBounds` for a potential in any order. -/
structure ScopeBoundsV2 (p : Call → ElabScope → α) : Prop where
  block : ∀ ss sc, ∀ t ∈ ss, p (.stmt t) {sc with top := false} ≺ p (.stmt (.block ss)) sc
  branch : ∀ c t e sc, ∀ s, s ∈ t ∨ s ∈ e →
    p (.stmt s) {sc with top := false} ≺ p (.stmt (.ite c t e)) sc
  unchecked : ∀ ss body sc, uncheckStmts ss = .ok body → ∀ t ∈ body,
    p (.stmt t) {sc with unchecked := true, top := false} ≺ p (.stmt (.unchecked ss)) sc
  checked : ∀ o ss sc, sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss,
    p (.stmt t) {sc with overflow := some o, top := false} ≺ p (.stmt (.checked o ss)) sc

/-- On natural numbers the two are the landed bounds. -/
theorem boundsV2_nat {p : Call → ElabScope → Nat} :
    (MemberBoundsV2 C R p ↔ MemberBounds C R p) ∧ (ScopeBoundsV2 p ↔ ScopeBounds p) :=
  ⟨⟨fun ⟨r, s⟩ => ⟨fun sc e a q c => r sc e a ⟨q, c⟩, s⟩, fun ⟨r, s⟩ => ⟨fun sc e a q => r sc e a q.1 q.2, s⟩⟩,
    fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-- The output relation of the pair: no heavier, and no deeper in encoder calls. That production's
outputs meet the second half is not proved here. -/
def PairWithin (C : Contract) (e e' : RawExpr) : Prop := Within C e e' ∧ level e' ≤ level e

theorem generated_mono {R' : RawExpr → RawExpr → Prop} (sub : ∀ a b, R a b → R' a b) {e : RawExpr}
    {s : RawStmt} (h : Generated R e s) : Generated R' e s := by
  cases h <;> first
    | (rename_i hx hy body hs; exact .power hx hy body hs)
    | exact .shortLeft _ _ ‹_› (sub _ _ ‹_›) | exact .shortRight _ _ _ ‹_›
    | exact .conditional (sub _ _ ‹_›) ‹_› ‹_› | exact .assign _ (sub _ _ ‹_›) ‹_› | exact .opAssign ..
    | exact .array ‹_› | exact .bytes ‹_› ‹_› | exact .hashBytes _ _ (sub _ _ ‹_›)
    | exact .recoverBytes _ (sub _ _ ‹_›) | exact .hashWord ..

theorem request_level {e a : RawExpr} (h : Request e a) : level a ≤ level e := by
  cases h with
  | operand h =>
    cases e <;> simp only [operands, List.mem_cons, List.not_mem_nil, or_false] at h
    case call f args => exact Nat.le_trans (argument_le _ h) (Nat.le_add_left ..)
    all_goals rcases h with rfl | rfl | rfl <;> simp only [level, exprPotential] <;> omega
  | named f ns args args' h =>
    have : levels args' ≤ levels args := levels_le.mpr fun a ha =>
      (h a ha).elim (argument_le _) fun h => h ▸ Nat.zero_le _
    simp only [level, levels, exprPotential] at *; omega
  | ecrecover args => exact Nat.le_refl _

theorem bytes_level (bs : List Nat) : level (.bytesLit bs) = 0 := by
  have : levels (bs.map .num) ≤ 0 := levels_le.mpr fun a ha => by
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp ha; exact Nat.le_refl _
  simp only [level, levels, RawExpr.bytesLit, exprPotential, encoderWeights,
    show bytesLitName ∉ encoders by decide, if_false] at *
  omega

theorem atom_level {e : RawExpr} (h : ElabCaptureProof.CaptureAtom e) : level e = 0 := by
  rcases ElabCaptureProof.captureAtom_cases e h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨bs, rfl⟩ <;>
    first | rfl | exact bytes_level bs

/-- Reduce the level of a concrete statement to those of its variables. -/
local macro "stmt_level" : tactic => `(tactic| (
  simp only [stmtLevel, RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs, RawLoopSpec.exprs,
    List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, List.cons_append,
    Option.toList, levels, level, exprPotentials, exprPotential, encoderWeights] at *
  try omega))

theorem generated_level {e : RawExpr} {s : RawStmt} (h : Generated (PairWithin C) e s) :
    stmtLevel s ≤ level e := by
  cases h with
  | power hx hy body hs =>
    have hx := atom_level hx
    have hy := atom_level hy
    obtain ⟨n, r, i⟩ := body
    have lit := bytes_level ((encodePanic 0x11).map UInt8.toNat)
    generalize RawExpr.bytesLit ((encodePanic 0x11).map UInt8.toNat) = panic at hs lit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> stmt_level
  | shortLeft b x short h | hashBytes kind x h => have := h.2; stmt_level
  | shortRight a b x short => split <;> stmt_level
  | conditional h body hs =>
    have := h.2
    cases body <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs <;>
      rcases hs with rfl | rfl <;> stmt_level
  | assign l h held =>
    have := h.2
    rcases held with rfl | atom
    · stmt_level
    · have := atom_level atom; stmt_level
  | opAssign | hashWord => stmt_level
  | @array T args x s hs =>
    simp only [inlineArrayBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨a, i⟩, hm, rfl⟩
    · stmt_level
    · have := argument_le encoderWeights
        (List.mem_zipIdx' hm |>.2 ▸ List.getElem_mem _ : a ∈ args)
      stmt_level
  | bytes literal hs =>
    simp only [bytesLiteralBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨a, i⟩, hm, rfl⟩ <;> stmt_level
  | recoverBytes x h => exact Nat.le_trans (by stmt_level) (h.2 : _ ≤ level (.call "abi.encode" _))

/-- **The pair keeps `MemberBounds`**, at the output relation `PairWithin`. -/
theorem pair_memberBounds (C : Contract) : MemberBoundsV2 C (PairWithin C) (pair C) where
  request sc e a r := pair_lt (request_level r.1) ((potential_memberBounds C).request sc e a r.1 r.2)
  statement sc e s g := pair_lt (generated_level g)
    ((potential_memberBounds C).statement sc e s (generated_mono (fun _ _ h => h.1) g))

/-- **At the landed relation `Within` it does not**: `Within` admits `abi.encode(x)` as the hoisted
value of `uint8(x)`, which weighs as much and calls no encoder. No run of production is claimed. -/
theorem pair_within_conflict (C : Contract) : ¬ MemberBoundsV2 C (Within C) (pair C) := fun b => by
  let x : RawExpr := .name "x"
  have admitted : Within C (.call "uint8" [x]) (.call "abi.encode" [x]) := by
    have u : callReserve C "uint8" 1 = unit C * 1 + 0 := rfl
    have e : callReserve C "abi.encode" 1 = unit C * 1 + 0 := rfl
    simp only [Within, weight, List.length_cons, List.length_nil, Nat.zero_add, u, e, Nat.le_refl]
  have low := b.statement { funs := [] } _ _ (.conditional admitted (.copy (a := x) (b := x) "x") (.head _))
  have : stmtLevel (.ite (.call "abi.encode" [x]) [.assign (.name "x") x] [.assign (.name "x") x]) = 1 := by
    stmt_level; decide
  exact absurd (Nat.le_trans (Nat.le_of_eq this.symm) (pair_first low)) (show ¬1 ≤ 0 by decide)

theorem uncheck_level (e out : RawExpr) (h : e.uncheck = .ok out) : level out ≤ level e := by
  refine mapM_potential encoderWeights _ (fun a b hab => ?_) e out h
  obtain ⟨mid, hm, hab⟩ := RankPotential.bind_ok hab
  have := UncheckedNegationEntryV2.foldConst_output_potential encoderWeights rfl rfl a mid hm
  cases mid <;> simp only [] at hab <;> cases hab <;> exact this

private theorem uncheck_levels {es out : List RawExpr} {m : Nat} (h : es.mapM RawExpr.uncheck = .ok out)
    (low : ∀ e ∈ es, level e ≤ m) : ∀ e ∈ out, level e ≤ m :=
  levels_le.mp (Nat.le_trans (mapM_potentials encoderWeights _ uncheck_level es out h) (levels_le.mpr low))

private theorem uncheck_option {e out : Option RawExpr} (h : e.mapM RawExpr.uncheck = .ok out) :
    ∀ b ∈ out.toList, ∃ a ∈ e.toList, a.uncheck = .ok b := by
  cases e with
  | none => cases h; simp
  | some e =>
    cases he : e.uncheck <;> simp only [Option.mapM, he, Functor.map, Except.map] at h <;> cases h
    simpa using he

/-- Rewriting a statement's own expressions keeps its level: they come from the source
(`mapExprsM_origin`), its blocks stay, and a named call keeps its callee. -/
private theorem leaf_level {s out : RawStmt} (h : s.mapExprsM RawExpr.uncheck = .ok out) :
    stmtLevel out ≤ stmtLevel s := by
  have ⟨own, blocks⟩ := stmtLevel_le.mp (Nat.le_refl (stmtLevel s))
  have sub : ∀ e ∈ s.exprs, level e ≤ stmtLevel s := fun e he => own e (by
    unfold statementCallExprs; split <;> simp [he])
  have low : ∀ e ∈ out.exprs, level e ≤ stmtLevel s := fun e he => by
    obtain ⟨a, ha, rfl | run⟩ := RawStmt.mapExprsM_origin _ s out h e he
    · exact sub a ha
    · exact Nat.le_trans (uncheck_level a e run) (sub a ha)
  refine stmtLevel_le.mpr ⟨?_, RawStmt.mapExprsM_blocks _ s out h ▸ blocks⟩
  unfold statementCallExprs
  split
  · rename_i g as'
    refine List.forall_mem_cons.mpr ⟨?_, low⟩
    cases s <;> simp only [RawStmt.mapExprsM] at h <;>
      (repeat' (obtain ⟨_, _, h⟩ := RankPotential.bind_ok h)) <;> cases h
    cases uncheck_name_of_output _ g ‹_ = Except.ok (RawExpr.name g)›
    exact Nat.le_trans (Nat.add_le_add_left (mapM_potentials encoderWeights _ uncheck_level _ _
      ‹List.mapM RawExpr.uncheck _ = _›) _) (own (.call g _) (.head _))
  · exact low

attribute [local irreducible] RawExpr.uncheck

private theorem uncheck_list (n : Nat) : ∀ ss, CalleeKernel.listWeight ss = n → ∀ out m,
    uncheckStmts ss = .ok out → (∀ s ∈ ss, stmtLevel s ≤ m) → ∀ s ∈ out, stmtLevel s ≤ m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro (_ | ⟨s, ss⟩) rfl out m h low
    · rw [uncheckStmts.eq_def] at h; cases h; exact low
    obtain ⟨hs, htail⟩ := List.forall_mem_cons.mp low
    have rest {b out : List RawStmt} (h : uncheckStmts b = .ok out)
        (hb : CalleeKernel.listWeight b < CalleeKernel.stmtWeight s + CalleeKernel.listWeight ss)
        (low : ∀ s ∈ b, stmtLevel s ≤ m) : ∀ s ∈ out, stmtLevel s ≤ m := ih _ hb b rfl out m h low
    clear ih low
    have pos := CalleeKernel.stmtWeight_pos s
    rw [uncheckStmts.eq_def] at h
    have ⟨own, blocks⟩ := stmtLevel_le.mp hs
    cases s <;> try cases ‹OFMode›
    all_goals first
      | (cases h; done)
      | (obtain ⟨s', head, h⟩ := RankPotential.bind_ok h
         have low := Nat.le_trans (leaf_level head) hs
         obtain ⟨ss', run, h⟩ := RankPotential.bind_ok h
         cases h
         exact List.forall_mem_cons.mpr ⟨low, rest run (by omega) htail⟩)
      | (simp only [pure_bind] at h
         repeat' (obtain ⟨_, _, next⟩ := RankPotential.bind_ok h; clear h; have h := next; clear next)
         cases h
         refine List.forall_mem_cons.mpr ⟨stmtLevel_le.mpr ?_, rest ‹uncheckStmts ss = .ok _› (by omega) htail⟩
         clear hs htail
         simp only [CalleeKernel.stmtWeight, RawStmt.blocks, statementCallExprs, RawStmt.exprs,
           List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
           implies_true, and_true, true_and] at *
         have num (n : Nat) : exprPotential encoderWeights (.num n) = 0 := rfl
         grind [→ uncheck_level, uncheck_levels, → uncheck_option])

theorem uncheckStmts_level {ss body : List RawStmt} (h : uncheckStmts ss = .ok body) {t : RawStmt}
    (ht : t ∈ body) : stmtLevel t ≤ stmtLevel (.unchecked ss) :=
  uncheck_list _ ss rfl body _ h (fun _ hs => stmtLevel_child (s := .unchecked ss) (.head _) hs) t ht

/-- **The pair keeps `ScopeBounds`**, in full. -/
theorem pair_scopeBounds (C : Contract) : ScopeBoundsV2 (pair C) :=
  have B := potential_scopeBounds C
  { block := fun ss sc t ht => pair_lt (stmtLevel_child (s := .block ss) (.head _) ht) (B.block ss sc t ht)
    branch := fun c t e sc s hs => pair_lt
      (hs.elim (stmtLevel_child (s := .ite c t e) (.head _))
        (stmtLevel_child (s := .ite c t e) (.tail _ (.head _)))) (B.branch c t e sc s hs)
    unchecked := fun ss body sc h t ht => pair_lt (uncheckStmts_level h ht) (B.unchecked ss body sc h t ht)
    checked := fun o ss sc ho t ht =>
      pair_lt (stmtLevel_child (s := .checked o ss) (.head _) ht) (B.checked o ss sc ho t ht) }

end Landed

/-- Neither `C` nor the pair pays for lowering a loop: the source form and the lowered form cost the
same, so a request for the lowered loop does not decrease. -/
theorem lowered_loop_same (C : Contract) (a : RawLoopSpec) (c : RawExpr) (body : List RawStmt)
    (sc : ElabScope) : pair C (.stmt (.loop a c body)) sc = pair C (.stmt (.whileLoop a c body)) sc := by
  simp only [pair, stmtLevel, RawStmt.flatMapDeep]
  rfl

/-- info: 'Solidity.ElabKnotLaws.RankClosed.potential_encoding_unbounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms potential_encoding_unbounded
/-- info: 'Solidity.ElabKnotLaws.RankClosed.abiTupleSizeGen_enc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms abiTupleSizeGen_enc
/-- info: 'Solidity.ElabKnotLaws.RankClosed.abiTupleWriteGen_enc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms abiTupleWriteGen_enc
/-- info: 'Solidity.ElabKnotLaws.RankClosed.nat_excluded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nat_excluded
/-- info: 'Solidity.ElabKnotLaws.RankClosed.pair_encoderBounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pair_encoderBounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.pair_memberBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pair_memberBounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.pair_within_conflict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pair_within_conflict
/-- info: 'Solidity.ElabKnotLaws.RankClosed.pair_scopeBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pair_scopeBounds

end Solidity.ElabKnotLaws.RankClosed
