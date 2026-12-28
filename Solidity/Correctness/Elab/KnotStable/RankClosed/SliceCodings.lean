import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Slices
import Solidity.Correctness.Elab.KnotStable.RankClosed.LexLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.EncoderCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceDecodeCosts

/-!
# The count of codings at the slice and byte-index calls

`count u e` charges calls on one path by name. `codings sc` uses `codingCost sc`.
`EncoderCodings.stmtCount` takes the maximum over `statementCallExprs` at each
block depth. These roots include a bare-name call itself and omit the typed-send
result binder, following the landed statement measure.

* `Charges` gives sufficient inequalities for `request_count`. With outputs bounded
  by `CodingsWithin`, `codings_request` covers every scope, including scopes that
  declare `abi.decode`.
* For charges whose count `R` preserves or lowers, `statement_count_or_raw` bounds each
  generated statement by its call except possibly the prelude of a `#sliceRaw`.
  These statements can hold results of the opaque `sliceNode`, and
  no landed bound counts calls in them (`inlineSliceOpen_raw_atoms` bounds the view only).
  `RawOpens u` is that fact and a hypothesis here. Where `#sliceLength` is free no weaker one is
  enough (`rawOpens_iff`).
* **`codings` can rise there.** Opening a slice whose bound is `abi.decode(b[0:])` writes
  `#sliceDecode`, which always counts, while a scope that declares `abi.decode` counts that name
  nothing. `codings_raise` refutes `RawOpens` in each such scope from one step of `sliceNode`
  (`DecodeArm`), which is evaluated below since the kernel cannot run it.
* `settled` changes one charge so that `#sliceDecode` costs what `abi.decode` does (`settled_charges`).
  Given `DecodeArm` and free slice markers, `Charges` and `RawOpens` force that equality
  (`decode_eq`).
  The changed count agrees with `codings` in scopes without a declaration of
  `abi.decode` (`settled_eq`). Whether it satisfies `RawOpens` remains open.
* `codings_bounds_iff` identifies the exact raw opening condition given the bounds of `q`
  and the output restriction. `codings_bounds_impossible` refutes the pair bounds given
  `DecodeArm`, independently of `q`. The generic
  `count_slices` gives the statement of `RankCompose.OpenRoutes.slices` for compatible charges.
  `codings_structural_impossible` rules out the structural premise at the landed charges,
  independently of raw opening or the second component.
* `raw_iff_remaining` and `strict_iff_remaining` reduce the two comparisons
  to successful callback paths outside `LocalStmt`. The latter uses `Within`
  and the landed potential. `strict_fails` refutes its residual under
  `MappedDecode`, an evaluated callback result beyond the head in `DecodeArm`.
  `slices_of_remaining_at` leaves the second component open and transfers
  only checked comparisons. It still needs the two residuals at the chosen
  charges and second component, plus structural and output bounds.

No potential is defined, and `Solidity.Goals.elabKernelTotal` is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.SliceCodings
open Semantics ElabV2 ElabV3 ElabControlProof ElabAgree ElabAgree.HoistBuiltinDecreases
  ElabAgree.HoistConditional OutputCodings RankPotential

open EncoderCodings (stmtCount stmtCount_le parts)

variable {u : String → Nat} {n : Nat} {R : RawExpr → RawExpr → Prop}

example : stmtCount (codingCost { funs := [] }) (.call (.name "abi.encode") []) = 1 :=
  by decide

/-! ## Views -/

private theorem call_parts :
    (∀ f as, count u (.call f as) = u f + exprPotentials (callWeights u) as) ∧
    exprPotentials (callWeights u) [] = 0 ∧
    ∀ a as, exprPotentials (callWeights u) (a :: as) =
      max (count u a) (exprPotentials (callWeights u) as) := by
  exact ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩

/-- The offset and the length of an opened view count no more than the view. For `#sliceRaw` they
count nothing, whatever the opaque `sliceNode` does: its bounds satisfy `ElabSliceOpen.BoundAtom`. -/
theorem open_count {t : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt}
    (h : inlineSliceOpen t view = .ok (v, pre)) :
    count u v.off ≤ count u view ∧ count u v.len ≤ count u view := by
  have len : count u v.len = max (count u v.fin) (count u v.off) :=
    sliceSub_potential_max (callWeights u) rfl rfl _ _
  rcases ElabCallHeight.inlineSliceOpen_cases t view v pre h with ⟨rfl, _⟩ | ⟨b, i, j, rfl⟩
  · simp only [parts, call_parts, len, Nat.max_zero, Nat.zero_max, Nat.max_le]
    have bound := Nat.le_add_left (max (count u v.off) (count u v.fin)) (u "#sliceDesc")
    exact ⟨(Nat.max_le.mp bound).1, (Nat.max_le.mp bound).2, (Nat.max_le.mp bound).1⟩
  · obtain ⟨off, _, size⟩ :=
      inlineSliceOpen_raw_potential_zero (callWeights u) rfl rfl rfl t b i j v pre h
    simp only [count, off, size, Nat.zero_le, and_self]

/-! ## Requests -/

/-- Sufficient charges for each request to count at most its call. -/
structure Charges (u : String → Nat) : Prop where
  element : u "#sliceIndex" ≤ u "#sliceAt"
  decode : u "abi.decode" + u sliceViewName ≤ u "#sliceDecode"

/-- An operand, or the name that holds it, counts no more than the operand. -/
private theorem held_count (sub : ∀ e a, R e a → count u a ≤ count u e) {a a' : RawExpr}
    (h : Held R a a') : count u a' ≤ count u a := by
  rcases h with h | ⟨x, rfl⟩
  · exact sub _ _ h
  · exact Nat.zero_le _

/-- **No expression of `SliceRequest R` counts more than its call.** Only `element` and `decode`
use the charges; `shifted`, `offset` and `length` hold at every charge. -/
theorem request_count (charges : Charges u) (sub : ∀ e a, R e a → count u a ≤ count u e)
    {e a : RawExpr} (h : SliceRequest R e a) : count u a ≤ count u e := by
  have element := charges.element
  have decode := charges.decode
  cases h with
  | shifted n hb hi =>
    have := held_count sub hb; have := held_count sub hi
    simp only [parts, call_parts]; omega
  | @offset off len ix past xv h =>
    have : count u (sliceAdd off xv) = max (count u off) (count u xv) :=
      sliceAdd_potential_max (callWeights u) rfl rfl _ _
    have : count u xv = 0 := by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    simp only [call_parts]; omega
  | element ix h =>
    have := open_count (u := u) h
    simp only [parts, call_parts]; omega
  | length h =>
    have := open_count (u := u) h
    simp only [call_parts]; omega
  | decode rest h =>
    have := open_count (u := u) h
    simp only [parts, call_parts]; omega

/-! ## Statements -/

/-- **The fact about the opaque part**: the statements that open a raw slice count no more than
the slice. They hold what the `partial` `sliceNode` and `sliceOpen` return, of which the kernel
knows nothing, so it is a hypothesis wherever it is used. -/
def RawOpens (u : String → Nat) : Prop :=
  ∀ t b i j v pre, inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre) →
    ∀ s ∈ pre, stmtCount u s ≤ count u (.call "#sliceRaw" [b, i, j])

/-- Reduce the generated declarations, assignments and loops to their measured roots. -/
local macro "written" : tactic => `(tactic| (
  repeat rw [stmtCount_le]
  simp only [statementCallExprs, RawStmt.exprs, RawStmt.blocks, RawLoopSpec.exprs, Option.toList,
    List.flatMap_nil, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, parts, call_parts, Nat.max_le, Nat.zero_le, true_and]))

/-- **The element copy**, in both its forms, counts no more than what it reads and writes. -/
theorem elementCopy_count {source target : RawExpr} {copy : List RawStmt}
    (h : ElementCopy source target copy) (hs : count u source ≤ n) (ht : count u target ≤ n) :
    ∀ s ∈ copy, stmtCount u s ≤ n := by
  cases h <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  · written; exact ⟨ht, hs⟩
  · refine ⟨by written, by written, ?_, by written; exact ht⟩
    rw [stmtCount_le]
    simp only [RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨by written, by written; exact hs, by written⟩

/-- When outputs in `R` do not raise the count, the call bounds the held index and both
forms of the copy. A descriptor writes no prelude. Only a raw opening can remain. -/
theorem statement_count_or_raw (sub : ∀ e a, R e a → count u a ≤ count u e) {e : RawExpr}
    {s : RawStmt} (h : SliceGenerated R e s) : stmtCount u s ≤ count u e ∨
      ∃ f t b i j v pre rest, e = .call f (.call "#sliceRaw" [b, i, j] :: rest) ∧
        inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre) ∧ s ∈ pre := by
  cases h with
  | held off len past x h =>
    have := sub _ _ h
    refine .inl ?_
    written; omega
  | prelude rest hf h hs =>
    rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ h with ⟨_, rfl⟩ | ⟨b, i, j, rfl⟩
    · cases hs
    · exact .inr ⟨_, _, _, _, _, _, _, _, rfl, h, hs⟩
  | @copy t view v pre copy s T L j r h hc hs =>
    have := open_count (u := u) h
    have add : count u (sliceAdd v.off (.name j)) = max (count u v.off) (count u (.name j)) :=
      sliceAdd_potential_max (callWeights u) rfl rfl _ _
    simp only [parts] at add
    have inner := elementCopy_count (u := u) (n := count u (.call "#sliceCopy" [view])) hc
      (by simp only [parts, call_parts]; omega) (by simp only [parts, call_parts]; omega)
    refine .inl (?_ : _ ≤ _)
    revert s
    simp only [sliceCopyBody, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    refine ⟨?_, by written, by written, ?_⟩
    · written; omega
    · rw [stmtCount_le]
      simp only [RawStmt.blocks, List.forall_mem_singleton, List.forall_mem_append]
      exact ⟨by written, inner, by written⟩

/-- With bounded outputs and `RawOpens`, the call bounds every generated statement. -/
theorem statement_count (raw : RawOpens u) (sub : ∀ e a, R e a → count u a ≤ count u e)
    {e : RawExpr} {s : RawStmt} (h : SliceGenerated R e s) : stmtCount u s ≤ count u e := by
  rcases statement_count_or_raw sub h with h | ⟨f, t, b, i, j, v, pre, rest, rfl, h, hs⟩
  · exact h
  · have := raw t b i j v pre h s hs
    simp only [call_parts] at this ⊢
    omega

private theorem raw_of_statements (free : u "#sliceLength" = 0)
    (all : ∀ e s, SliceGenerated R e s → stmtCount u s ≤ count u e) : RawOpens u := by
  intro t b i j v pre h s hs
  have := all _ _ (.prelude (f := "#sliceLength") [] rfl h hs)
  simp only [call_parts, free] at this ⊢
  omega

/-- With bounded outputs and free `#sliceLength`, the raw prelude bound is exact. -/
theorem rawOpens_iff (free : u "#sliceLength" = 0) (sub : ∀ e a, R e a → count u a ≤ count u e) :
    RawOpens u ↔ ∀ e s, SliceGenerated R e s → stmtCount u s ≤ count u e :=
  ⟨fun raw _ _ => statement_count raw sub, raw_of_statements free⟩

/-! ## Where `codings` rises -/

/-- `abi.decode(b[0:])`, a bound that `sliceNode` turns into a `#sliceDecode`. -/
def decoded : RawExpr :=
  .call "abi.decode" [.call "#slice" [.name "b", .num 0, .call "#sliceEnd" []]]

/-- A slice of an empty view that starts there. -/
def decodedStart : RawExpr :=
  .call "#sliceRaw" [.call "#sliceDesc" [.name "b", .num 0, .num 0], decoded, .call "#sliceEnd" []]

/-- What `sliceNode` does at that bound: it asks for the decoding of a view. -/
def DecodeArm : Prop :=
  ∃ as, (sliceNode decoded (false, false) ([], [], 0, #[])).1.1 = .call "#sliceDecode" as

/-- `RawExpr.mapM` keeps the head of the call that its node returns. -/
private theorem mapped (node : RawExpr → SliceM RawExpr) (e : RawExpr) (u s f as)
    (h : (node e u s).1.1 = .call f as) : ∃ as', (RawExpr.mapM node e u s).1.1 = .call f as' := by
  unfold RawExpr.mapM
  obtain ⟨n, hn⟩ : ∃ n, RawExpr.mapMSlack + e.fuel = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by unfold RawExpr.mapMSlack; omega)).symm⟩
  rw [hn, RawExpr.mapMFuel_succ]
  generalize ho : node e u s = out at h
  obtain ⟨⟨r, u'⟩, s'⟩ := out
  cases h
  simp only [bind, StateT.bind, ho]
  exact ⟨_, rfl⟩

attribute [local irreducible] RawExpr.mapM in
private theorem decodedStart_capture (t : String) {as' : List RawExpr}
    (h : (RawExpr.mapM sliceNode decoded (false, false) ([], [], 0, #[])).1.1 =
      .call "#sliceDecode" as') : ∃ v pre x,
    inlineSliceOpen t decodedStart = .ok (v, pre) ∧
      .decl (.named "uint") x (some (.call "#sliceDecode" as')) ∈ pre := by
  generalize ho : RawExpr.mapM sliceNode decoded (false, false) ([], [], 0, #[]) = out at h
  obtain ⟨⟨r, u'⟩, vs, os, k, ss⟩ := out
  cases h
  unfold decodedStart; rw [ElabSliceOpen.inlineSliceOpen_raw_eq]; unfold ElabSliceOpen.openWith
  simp only [StateT.run', StateT.run, bind, StateT.bind, ho, pure, StateT.pure, modifyThe,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.lift, monadLift,
    MonadLift.monadLift, Functor.map, StateT.map, SliceView.len, sliceSub, if_true]
  simp only [Except.pure]
  refine ⟨_, _, "#slice$" ++ t ++ "$view$" ++ "s", rfl, ?_⟩
  simp only [ElabSliceOpen.bindBound_eq, sliceAdd]
  simp; split <;> simp

attribute [local irreducible] RawExpr.mapM in
/-- Opening it writes a statement that holds the `#sliceDecode`. -/
theorem decodedStart_open (arm : DecodeArm) (t : String) : ∃ v pre x as,
    inlineSliceOpen t decodedStart = .ok (v, pre) ∧
      .decl (.named "uint") x (some (.call "#sliceDecode" as)) ∈ pre := by
  obtain ⟨as, h⟩ := arm
  obtain ⟨as', h⟩ := mapped _ _ _ _ _ _ h
  obtain ⟨v, pre, x, run, mem⟩ := decodedStart_capture t h
  exact ⟨v, pre, x, as', run, mem⟩

/-- **So `RawOpens` needs `#sliceDecode` to cost no more than `abi.decode`**, where the other
slice names are free. -/
theorem decode_le_of_rawOpens (arm : DecodeArm) (raw : RawOpens u) (h : u "#sliceRaw" = 0)
    (h₁ : u "#sliceDesc" = 0) (h₂ : u "#slice" = 0) (h₃ : u "#sliceEnd" = 0) :
    u "#sliceDecode" ≤ u "abi.decode" := by
  obtain ⟨v, pre, x, as, h, hs⟩ := decodedStart_open arm "t"
  have := (stmtCount_le.mp (raw _ _ _ _ _ _ h _ hs)).1 _ (.head _)
  simp only [decoded, parts, call_parts, *] at this
  omega

/-- **A necessary equality**: where the slice names are free, `Charges` and `RawOpens` together
force `#sliceDecode` and `abi.decode` to cost the same. -/
theorem decode_eq (arm : DecodeArm) (charges : Charges u) (raw : RawOpens u)
    (h : u "#sliceRaw" = 0) (h₁ : u "#sliceDesc" = 0) (h₂ : u "#slice" = 0)
    (h₃ : u "#sliceEnd" = 0) : u "#sliceDecode" = u "abi.decode" :=
  Nat.le_antisymm (decode_le_of_rawOpens arm raw h h₁ h₂ h₃)
    (Nat.le_trans (Nat.le_add_right ..) charges.decode)

private theorem uncharged {sc : ElabScope} {f : String} (h : coders.contains f = false) :
    codingCost sc f = 0 := by
  simp only [codingCost, h, Bool.false_and, Bool.false_eq_true, if_false]

/-- The landed charges meet `Charges` in every scope: `#sliceDecode` counts one, and `abi.decode`
at most one, whether or not the scope declares it. -/
theorem codings_charges (sc : ElabScope) : Charges (codingCost sc) where
  element := by rw [uncharged (by decide)]; exact Nat.zero_le _
  decode := by
    have : codingCost sc sliceViewName = 0 := uncharged (by decide)
    have : codingCost sc "#sliceDecode" = 1 := by simp [codingCost, coders]
    have : codingCost sc "abi.decode" ≤ 1 := by unfold codingCost; split <;> decide
    omega

/-- **`codings` does not rise at any constructor of `SliceRequest R`**, in any scope. -/
theorem codings_request (sub : ∀ e a, R e a → CodingsWithin e a) (sc : ElabScope) {e a : RawExpr}
    (h : SliceRequest R e a) : codings sc a ≤ codings sc e :=
  request_count (codings_charges sc) (fun e a h => sub e a h sc) h

/-- **`codings` does not rise at a statement of `SliceGenerated R`**, given `RawOpens` for the
scope; without it, `statement_count_or_raw` covers all but the opening of a `#sliceRaw`. -/
theorem codings_statement (sub : ∀ e a, R e a → CodingsWithin e a) (sc : ElabScope)
    (raw : RawOpens (codingCost sc)) {e : RawExpr} {s : RawStmt} (h : SliceGenerated R e s) :
    stmtCount (codingCost sc) s ≤ codings sc e :=
  statement_count raw (fun e a h => sub e a h sc) h

/-- **At `codings`, `RawOpens` fails in every scope that declares `abi.decode`**, given
`DecodeArm`, which is evaluated below and not proved: the free
`abi.decode` of `decodedStart` becomes a `#sliceDecode`, which counts one. -/
theorem codings_raise (arm : DecodeArm) (sc : ElabScope)
    (declared : sc.funs.all (·.1 != "abi.decode") = false) : ¬ RawOpens (codingCost sc) := by
  intro raw
  have := decode_le_of_rawOpens arm raw (uncharged (by decide)) (uncharged (by decide))
    (uncharged (by decide)) (uncharged (by decide))
  simp [codingCost, coders, declared] at this

/-- **One change of charges**: `#sliceDecode` costs what the `abi.decode` it requests costs. -/
def settled (u : String → Nat) (f : String) : Nat :=
  if f = "#sliceDecode" then u "abi.decode" else u f

/-- It meets `Charges` where the names of a view are free. -/
theorem settled_charges (index : u "#sliceIndex" ≤ u "#sliceAt") (view : u sliceViewName = 0) :
    Charges (settled u) where
  element := index
  decode := by
    change u "abi.decode" + u sliceViewName ≤ u "abi.decode"
    omega

/-- It changes `codings` only where the scope declares `abi.decode`. -/
theorem settled_eq (sc : ElabScope) (undeclared : sc.funs.all (·.1 != "abi.decode") = true) :
    settled (codingCost sc) = codingCost sc := by
  funext f
  unfold settled
  split
  · subst f; simp [codingCost, coders, undeclared]
  · rfl

/-- The corrected charges of `codings` meet `Charges` in every scope. -/
theorem settled_codings_charges (sc : ElabScope) : Charges (settled (codingCost sc)) :=
  settled_charges (codings_charges sc).element (uncharged (by decide))

/-- They are zero on the silent calls. -/
theorem settled_silent (sc : ElabScope) (f : String) (h : Silent f) :
    settled (codingCost sc) f = 0 := by
  unfold settled
  split
  · subst f; exact absurd h (coder_not_silent (by decide))
  · exact codingCost_silent sc f h

/-- **Hoisting raises neither a count nor the weight**, at every measured knot and at all charges
that are zero on the silent calls. -/
theorem outputsWithin_count [FreshNames] {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : Call → ElabScope → α) (C : Contract)
    {w : ElabScope → String → Nat} (silent : ∀ sc f, Silent f → w sc f = 0) :
    OutputsWithin (fun e a => (∀ sc, count (w sc) a ≤ count (w sc) e) ∧ Within C e a)
      (knotWith μ C) := fun e sc v run =>
  ⟨fun sc' => Nat.le_trans (Nat.le_of_eq (outputs_count_zero μ C (silent sc') e sc v run))
    (Nat.zero_le _), outputsWithin_knotWith μ C e sc v run⟩

/-! The facts about the `partial` functions, evaluated: `DecodeArm`; then, at `decodedStart`, the
largest count that opening it writes beside the count of the slice. It rises for `codings` in a
scope that declares `abi.decode`, not in one that does not, nor with the changed charge on this example. -/

#guard (sliceNode decoded (false, false) ([], [], 0, #[])).1.1 matches .call "#sliceDecode" _

private def opened (u : String → Nat) (view : RawExpr := decodedStart) : Option (Nat × Nat) :=
  (inlineSliceOpen "t" view).toOption.map fun out =>
    ((out.2.map (stmtCount u)).foldr max 0, count u view)
private def declares : ElabScope := { funs := [("abi.decode", { params := [], body := [] })] }

#guard opened (codingCost declares) == some (1, 0)
#guard opened (codingCost { funs := [] }) == some (1, 1)
#guard opened (settled (codingCost declares)) == some (0, 0)

-- A single base name also suffices, with no trailing arguments to the decoder.
#guard opened (codingCost declares)
  (.call "#sliceRaw" [.name "b", decoded, .num 0]) == some (1, 0)

/-! ## The pair -/

section Pair
variable {d q : Call → ElabScope → Nat} {C : Contract}

/-- `d` is the count at the charges `w sc` on expressions, and its value on statements. What it is
at a call that returns is left open. -/
structure Counts (w : ElabScope → String → Nat) (d : Call → ElabScope → Nat) : Prop where
  hoist : ∀ e sc, d (.hoist e) sc = count (w sc) e
  stmt : ∀ s sc, d (.stmt s) sc = stmtCount (w sc) s

variable {w : ElabScope → String → Nat}

/-- **A count does not rise** at the requests and statements of the slice calls. -/
theorem count_noRise (counts : Counts w d) (charges : ∀ sc, Charges (w sc))
    (raw : ∀ sc, RawOpens (w sc)) (sub : ∀ e a, R e a → ∀ sc, count (w sc) a ≤ count (w sc) e) :
    LexLift.NoRise (SliceRequest R) (SliceGenerated R) d where
  request sc e a h := by
    rw [counts.hoist, counts.hoist]
    exact request_count (charges sc) (fun e a h => sub e a h sc) h
  statement sc e s h := by
    rw [counts.hoist, counts.stmt]
    exact statement_count (raw sc) (fun e a h => sub e a h sc) h

/-- **The bounds at the pair** with a count in front, where `q` meets the same bounds in `Nat`. -/
theorem count_bounds (counts : Counts w d) (charges : ∀ sc, Charges (w sc))
    (raw : ∀ sc, RawOpens (w sc)) (sub : ∀ e a, R e a → ∀ sc, count (w sc) a ≤ count (w sc) e)
    (B : BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) q) :
    BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) (CallLexLift.pair d q) :=
  LexLift.pair_bounds_of_noRise (count_noRise counts charges raw sub) B

/-- The slice pair bounds alone force the raw prelude condition in every scope. -/
theorem raw_of_codings_bounds (counts : Counts codingCost d)
    (P : BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) (CallLexLift.pair d q))
    (sc : ElabScope) : RawOpens (codingCost sc) := by
  apply raw_of_statements (R := R) (uncharged (by decide))
  intro e s h
  have le := (LexLift.noRise_of_pair P).statement sc e s h
  rwa [counts.stmt, counts.hoist] at le

/-- Given the second component bounds and output restriction, raw opening is the exact
remaining condition for the slice bounds at the landed charges. -/
theorem codings_bounds_iff (counts : Counts codingCost d)
    (sub : ∀ e a, R e a → CodingsWithin e a)
    (B : BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) q) :
    BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) (CallLexLift.pair d q) ↔
      ∀ sc, RawOpens (codingCost sc) :=
  ⟨raw_of_codings_bounds counts, fun raw => count_bounds counts codings_charges raw sub B⟩

/-- The evaluated decode arm rules out the slice bounds even without structural bounds
or any assumption on the second component or the output relation. -/
theorem codings_bounds_impossible (arm : DecodeArm) (counts : Counts codingCost d) :
    ¬ BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) (CallLexLift.pair d q) :=
  fun P => codings_raise arm declares rfl (raw_of_codings_bounds counts P declares)

/-- Even the empty argument list raises the first component from zero to one at the
structural request for `ecrecover`. No choice of `q` can compensate for this. -/
theorem codings_structural_impossible (counts : Counts codingCost d) :
    ¬ BuiltinBoundsV2 (MemberRequest C) (Generated R) (CallLexLift.pair d q) := by
  intro B
  have le := (LexLift.noRise_of_pair B).request { funs := [] } _ _ (.ecrecover [])
  rw [counts.hoist, counts.hoist] at le
  exact Nat.not_le_of_lt requests_raise.1.2 le

variable [FreshNames]

/-- The statement of `RankCompose.OpenRoutes.slices`. -/
abbrev SlicesBelow (C : Contract) (p : Call → ElabScope → Nat × Nat) (k : DecodeKnot C) : Prop :=
  ∀ f args sc st memo, f ≠ "#array" → Conversion.dedicated f args = true →
    SliceEntryBelow (ElabV3.weightedRank C p) (ElabV3.weightedRank C p (.hoist (.call f args)) sc)
      k f args sc st memo

/-- **The slice route with a count in front**: the statement of `RankCompose.OpenRoutes.slices`.
`counts` identifies the first component. The consumer must supply compatible `charges`.
The remaining obligations are as follows.

* `structural`: `et3r-rank-closed-builtin-codings` for `d`, lifted by `et3r-rank-closed-lex-lift`.
  It fails for `d` at `codingCost`: `ecrecover` requests an `abi.encode`, which counts more
  (`codings_structural_impossible`).
* `B`, at the final `q`: `et3r-rank-closed-builtin-routes`. `et3r-rank-closed-slice-decode-costs`
  has the inequalities at the landed potential, except for statements that open a view. For a
  `#sliceRaw` that part is a strict bound on what `sliceNode` returns: like `raw`, it remains open.
* `out` and `sub`: `outputsWithin_count`, whose relation also keeps the weight, which `B` needs
  at the held index. For `codings` it is `outputsWithin_codings_weight`
  (`et3r-rank-closed-output-codings`).
* `raw` remains open. A proof by unfolding needs `sliceOpen` and `sliceNode` with equations the kernel can use. -/
theorem count_slices (counts : Counts w d) (charges : ∀ sc, Charges (w sc))
    (raw : ∀ sc, RawOpens (w sc)) (sub : ∀ e a, R e a → ∀ sc, count (w sc) a ≤ count (w sc) e)
    (structural : BuiltinBoundsV2 (MemberRequest C) (Generated R) (CallLexLift.pair d q))
    (B : BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) q) {k : DecodeKnot C}
    (out : OutputsWithin R k) : SlicesBelow C (CallLexLift.pair d q) k :=
  fun f args sc st memo selected dedicated => sliceEntry_below LexLift.pair_trans structural
    (count_bounds counts charges raw sub B) out f args sc st memo selected dedicated

section Opening
omit [FreshNames]
/-! ## The successful raw opening

The two comparisons have different parents. The count must fit the raw argument
itself. The cost must be strictly below the enclosing call, with its actual
name and remaining arguments. We can check a statement by its roots without
assuming that a callback preserves its input state or the shape of its result. -/

open SliceDecodeCosts

/-- Inputs available to the binding policy, including the fields of a descriptor. -/
inductive Operand (b i j : RawExpr) : RawExpr → Prop
  | arg {a} (h : a ∈ [b, i, j]) : Operand b i j a
  | field {x o z a} (desc : b = .call "#sliceDesc" [.name x, o, z])
      (h : a ∈ [o, z]) : Operand b i j a
  | atom {a} (h : ElabSliceOpen.BoundAtom a) : Operand b i j a

variable {b i j a : RawExpr}

private theorem operand_bounds (C : Contract) (u : String → Nat) (h : Operand b i j a) :
    count u a ≤ count u (.call "#sliceRaw" [b, i, j]) ∧
    weight C a ≤ 2 + weights C [b, i, j] := by
  cases h with
  | arg h =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp only [call_parts, weights] <;> omega
  | field desc h =>
    subst b
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp only [call_parts, weights, call_weight] <;> omega
  | atom h =>
    unfold ElabSliceOpen.BoundAtom at h
    split at h <;> first | contradiction | (simp only [parts, weight]; omega)

/-- Captures, absolute offsets, lengths, and the two checks of `openWith`.
The implicit end can be a subtraction even when the start is an atom. -/
inductive LocalRoot (b i j : RawExpr) : RawExpr → Prop
  | value {x} (hx : Operand b i j x) : LocalRoot b i j x
  | add {x y} (hx : Operand b i j x) (hy : Operand b i j y) : LocalRoot b i j (sliceAdd x y)
  | len {x y} (hx : Operand b i j x) (hy : Operand b i j y) : LocalRoot b i j (sliceSub x y)
  | invalid : LocalRoot b i j (.bool false)
  | order {x y} (hx : Operand b i j x) (hy : Operand b i j y) : LocalRoot b i j (.binop .le x y)
  | upper {x y z} (hx : Operand b i j x) (hy : Operand b i j y) (hz : Operand b i j z) :
      LocalRoot b i j (.binop .le x (sliceSub y z))

private theorem root_bounds (C : Contract) (u : String → Nat) (h : LocalRoot b i j a) :
    count u a ≤ count u (.call "#sliceRaw" [b, i, j]) ∧
    weight C a ≤ 10 + weights C [b, i, j] := by
  have combine {x y z} (hx : Operand b i j x) (hy : Operand b i j y)
      (cost : weight C z ≤ 4 + max (weight C x) (weight C y))
      (calls : count u z = max (count u x) (count u y)) :
      count u z ≤ count u (.call "#sliceRaw" [b, i, j]) ∧
      weight C z ≤ 10 + weights C [b, i, j] := by
    have := operand_bounds C u hx
    have := operand_bounds C u hy
    omega
  cases h with
  | value hx => have := operand_bounds C u hx; omega
  | invalid => exact ⟨Nat.zero_le _, by simp only [weight]; omega⟩
  | add hx hy =>
    exact combine hx hy (sliceAdd_weight ..)
      (sliceAdd_potential_max (callWeights u) rfl rfl _ _)
  | len hx hy =>
    exact combine hx hy (sliceSub_weight ..)
      (sliceSub_potential_max (callWeights u) rfl rfl _ _)
  | order hx hy =>
    have := operand_bounds C u hx; have := operand_bounds C u hy
    simp only [parts, weight, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false]; omega
  | @upper x y z hx hy hz =>
    have := operand_bounds C u hx; have := operand_bounds C u hy; have := operand_bounds C u hz
    have := sliceSub_weight (C := C) y z
    have : count u (sliceSub y z) = max (count u y) (count u z) :=
      sliceSub_potential_max (callWeights u) rfl rfl _ _
    simp only [parts, weight, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false]; omega

/-- In particular this covers capture of the original base and checks on bound atoms.
Use statement call roots, since a callback may also emit a bare-name call. -/
def LocalStmt (b i j : RawExpr) (s : RawStmt) : Prop :=
  s.blocks = [] ∧ ∀ a ∈ statementCallExprs s, LocalRoot b i j a

theorem local_bounds (C : Contract) (sc : ElabScope) (u : String → Nat)
    (f : String) (rest : List RawExpr) {s : RawStmt} (h : LocalStmt b i j s) :
    stmtCount u s ≤ count u (.call "#sliceRaw" [b, i, j]) ∧
    stmtCost C sc s < hoistCost C (.call f (.call "#sliceRaw" [b, i, j] :: rest)) := by
  have room := weights_lt_hoistCost (C := C) f (.call "#sliceRaw" [b, i, j] :: rest)
  rw [weights_cons, call_weight_of_cost (n := 1) rfl (by decide)] at room
  unfold unit at room
  constructor
  · exact stmtCount_le.mpr ⟨fun a ha => (root_bounds C u (h.2 a ha)).1, by simp [h.1]⟩
  · refine stmtCost_lt (by omega) (fun a ha => ?_) (by simp [h.1])
    have := (root_bounds C u (h.2 a ha)).2
    omega

open ElabSliceOpen

private theorem binding (t base tag : String) (x : RawExpr) (ss : Array RawStmt) :
    BoundAtom (bindBound t base tag x ss).1 ∧
    ∀ s ∈ (bindBound t base tag x ss).2, s ∈ ss ∨
      s = .decl (.named "uint") (t ++ "$view$" ++ tag) (some x) := by
  rw [bindBound_eq]
  split <;> try simp only [if_true, Bool.false_eq_true, if_false]
  all_goals try split
  all_goals first
    | exact ⟨by trivial, fun _ hs => .inl hs⟩
    | exact ⟨by trivial, fun _ hs => Array.mem_push.mp hs⟩

private theorem local_decl {x} (name : String) (h : LocalRoot b i j x) :
    LocalStmt b i j (.decl (.named "uint") name (some x)) :=
  ⟨rfl, by simpa only [statementCallExprs, RawStmt.exprs, Option.toList,
    List.forall_mem_singleton] using h⟩

private theorem local_check {x} (h : LocalRoot b i j x) : LocalStmt b i j (.require x) :=
  ⟨rfl, by simpa only [statementCallExprs, RawStmt.exprs, List.forall_mem_singleton] using h⟩

/-- Suffix cases that may depend on a mapped bound or a recursive outer view.
The prefix is treated separately in `CallbackPath`. -/
def Callback (b i j : RawExpr) (t : String) (outer : SliceView)
    (x y : RawExpr) (s : RawStmt) : Prop :=
  s = .decl (.named "uint") (t ++ "$view$" ++ "s") (some x) ∨
  s = .decl (.named "uint") (t ++ "$view$" ++ "e") (some y) ∨
  ¬ (Operand b i j outer.off ∧ Operand b i j outer.fin)

private theorem suffix_cases (t : String) (outer : SliceView) (x y : RawExpr) (toEnd : Bool) :
    let bind := bindBound t outer.base
    let (st, ss) := bind "s" x #[]
    let (e, ss) := bind "e" y ss
    let check := fun a => ss.push (.require a)
    let ss := match st, e with
      | .num a, .num c => if a > c then check (.bool false) else ss
      | .num 0, _ => ss
      | _, _ => check (.binop .le st e)
    let ss := if toEnd then ss else ss.push (.require (.binop .le e outer.len))
    let (_, ss) := bind "o" (sliceAdd outer.off st) ss
    let (_, ss) := bind "f" (sliceAdd outer.off e) ss
    ∀ s ∈ ss, ¬ LocalStmt b i j s → Callback b i j t outer x y s := by
  dsimp only
  let sb := bindBound t outer.base "s" x #[]
  let eb := bindBound t outer.base "e" y sb.2
  have st : Operand b i j sb.1 := .atom (binding ..).1
  have en : Operand b i j eb.1 := .atom (binding ..).1
  intro s hs outside
  by_cases ho : Operand b i j outer.off ∧ Operand b i j outer.fin
  · rcases (binding ..).2 s hs with hs | rfl
    · rcases (binding ..).2 s hs with hs | rfl
      · have strip (ss : Array RawStmt) {a} (h : LocalRoot b i j a)
            (hm : s ∈ ss.push (.require a)) : s ∈ ss := by
          rcases Array.mem_push.mp hm with hm | rfl
          · exact hm
          · exact absurd (local_check h) outside
        have prior : s ∈ eb.2 := by
          split at hs
          case' isFalse => replace hs := strip _ (.upper en ho.2 ho.1) hs
          all_goals
            split at hs
            · split at hs
              · exact strip _ .invalid hs
              · exact hs
            · exact hs
            · exact strip _ (.order st en) hs
        rcases (binding ..).2 s prior with prior | h
        · rcases (binding ..).2 s prior with empty | h
          · simp at empty
          · exact .inl h
        · exact .inr (.inl h)
      · exact absurd (local_decl _ (.add ho.1 st)) outside
    · exact absurd (local_decl _ (.add ho.1 en)) outside
  · exact .inr (.inr ho)

/-- State at the first bound. Recursion has to return an actual view. -/
inductive Starts (t : String) (b : RawExpr) : SliceView → Bool × Bool → SliceSt → Prop
  | capture {base : String} (name : base = t ++ "$view$base")
      (desc : ∀ x o z, b ≠ .call "#sliceDesc" [.name x, o, z])
      (slice : ∀ a l r, b ≠ .call "#slice" [a, l, r])
      (raw : ∀ a l r, b ≠ .call "#sliceRaw" [a, l, r]) :
      Starts t b ⟨base, .num 0, .field (.name base) "length"⟩ (false, false)
        ([], [], 0, #[.declMemory (.named "#sliceBase") base (some b)])
  | desc {base o z} (h : b = .call "#sliceDesc" [.name base, o, z]) :
      Starts t b ⟨base, o, z⟩ (false, false) ([], [], 0, #[])
  | nested {f a l r outer flags st} (h : b = .call f [a, l, r])
      (hf : f = "#slice" ∨ f = "#sliceRaw")
      (run : sliceOpen (t ++ "$outer") a l r (false, false) ([], [], 0, #[]) =
        ((some outer, flags), st)) : Starts t b outer flags st

def CallbackPath (t : String) (b i j : RawExpr) (s : RawStmt) : Prop :=
  ∃ outer flags st x flags' st' y flags'' st'',
    Starts ("#slice$" ++ t) b outer flags st ∧
    i.mapM sliceNode flags st = ((x, flags'), st') ∧
    (if j matches .call "#sliceEnd" [] then pure outer.len else j.mapM sliceNode : SliceM RawExpr)
      flags' st' = ((y, flags''), st'') ∧
    (s ∈ st''.2.2.2 ∨ Callback b i j ("#slice$" ++ t) outer x y s)

attribute [local irreducible] RawExpr.mapM in
private theorem callback_path {t v flags st s}
    (run : openWith sliceOpen sliceNode t b i j (false, false) ([], [], 0, #[]) =
      ((some v, flags), st)) (hs : s ∈ st.2.2.2) (outside : ¬ LocalStmt b i j s) :
    CallbackPath t b i j s := by
  let succeeds (act : SliceM (Option SliceView)) :=
    act (false, false) ([], [], 0, #[]) = ((some v, flags), st)
  change succeeds (openWith sliceOpen sliceNode t b i j) at run
  unfold openWith at run
  extract_lets tag toEnd body at run
  have next (outer u state) (start : Starts tag b outer u state)
      (h : body outer u state = ((some v, flags), st)) : CallbackPath t b i j s := by
    generalize hi : i.mapM sliceNode u state = first
    rcases first with ⟨⟨x, u'⟩, state'⟩
    generalize hj :
      (if toEnd then pure outer.len else j.mapM sliceNode : SliceM RawExpr) u' state' = result
    rcases result with ⟨⟨y, u''⟩, vs, os, k, pre⟩
    refine ⟨outer, u, state, x, u', state', y, u'', (vs, os, k, pre), start, hi, hj, ?_⟩
    dsimp only [body] at h
    simp only [bind, StateT.bind, hi] at h
    rw [hj] at h
    cases h
    change s ∈ pre ++ _ at hs
    rcases Array.mem_append.mp hs with hp | ht
    · exact .inl hp
    · exact .inr (suffix_cases tag outer x y toEnd s ht outside)
  clear_value body
  unfold succeeds at run
  split at run
  · exact next _ _ _ (.capture rfl (by simp) (by simp) (by simp)) run
  · exact next _ _ _ (.desc rfl) run
  case h_5 => exact next _ _ _ (.capture rfl (by assumption) (by assumption) (by assumption)) run
  all_goals
    simp only [bind, StateT.bind] at run
    generalize he : sliceOpen (tag ++ "$outer") _ _ _ (false, false) ([], [], 0, #[]) = out at run
    rcases out with ⟨⟨_ | outer, u⟩, state⟩
    · cases run
    · exact next _ _ _ (.nested rfl (by simp) he) run

/-- The state returned by the real callbacks, with the success and membership
guards retained. No prefix preservation is assumed of either partial function. -/
def Remaining (t : String) (b i j : RawExpr) (v : SliceView) (pre : List RawStmt)
    (s : RawStmt) : Prop :=
  inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre) ∧ s ∈ pre ∧
  (∃ flags st, ElabSliceOpen.openWith sliceOpen sliceNode t b i j
    (false, false) ([], [], 0, #[]) = ((some v, flags), st) ∧ st.2.2.2.toList = pre) ∧
  ¬ LocalStmt b i j s ∧ CallbackPath t b i j s

private theorem local_or_remaining {t v pre s}
    (h : inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre)) (hs : s ∈ pre) :
    LocalStmt b i j s ∨ Remaining t b i j v pre s := by
  by_cases localCase : LocalStmt b i j s
  · exact .inl localCase
  refine .inr ⟨h, hs, ?_⟩
  suffices prod : ∃ flags st, openWith sliceOpen sliceNode t b i j
      (false, false) ([], [], 0, #[]) = ((some v, flags), st) ∧ st.2.2.2.toList = pre by
    refine ⟨prod, localCase, ?_⟩
    obtain ⟨flags, st, run, rfl⟩ := prod
    exact callback_path run (by simpa using hs) localCase
  rw [ElabSliceOpen.inlineSliceOpen_raw_eq] at h
  simp only [StateT.run', StateT.run, Functor.map, StateT.map] at h
  generalize he : ElabSliceOpen.openWith sliceOpen sliceNode t b i j
    (false, false) ([], [], 0, #[]) = out at h
  rcases out with ⟨⟨opt, flags⟩, vs, os, k, ss⟩
  cases opt with
  | none => cases h
  | some w =>
    cases h
    exact ⟨flags, (vs, os, k, ss), rfl, rfl⟩

/-- Only emitted statements outside the checked shapes still need a count proof. -/
def RemainingCount (u : String → Nat) : Prop :=
  ∀ t b i j v pre s, Remaining t b i j v pre s →
    stmtCount u s ≤ count u (.call "#sliceRaw" [b, i, j])

/-- Retain the enclosing name, opening guard and arbitrary tail even for unary builtins. -/
def RemainingStrict (q : Call → ElabScope → Nat) : Prop :=
  ∀ sc f rest t b i j v pre s, opensView f = true → Remaining t b i j v pre s →
    q (.stmt s) sc < q (.hoist (.call f (.call "#sliceRaw" [b, i, j] :: rest))) sc

/-- Exact reduction at arbitrary charges, even if the opening builtin is charged. -/
theorem raw_iff_remaining : RawOpens u ↔ RemainingCount u := by
  constructor
  · exact fun raw t b i j v pre s h => raw t b i j v pre h.1 s h.2.1
  · intro rem t b i j v pre h s hs
    rcases local_or_remaining h hs with localCase | other
    · exact (local_bounds (default : Contract) { funs := [] } u "" [] localCase).1
    · exact rem _ _ _ _ _ _ _ other

/-- At a free length call the residual is necessary even for just the statement part. -/
theorem remaining_iff_statements (free : u "#sliceLength" = 0)
    (sub : ∀ e a, R e a → count u a ≤ count u e) :
    RemainingCount u ↔ ∀ e s, SliceGenerated R e s → stmtCount u s ≤ count u e :=
  raw_iff_remaining.symm.trans (rawOpens_iff free sub)

/-- The decode example really reaches the residual under `DecodeArm`.
This is the count obstruction behind `codings_bounds_impossible` (also conditional
on `DecodeArm`), independent of the structural `ecrecover` counterexample. -/
theorem remaining_raise (arm : DecodeArm) : ¬ RemainingCount (codingCost declares) :=
  fun rem => codings_raise arm declares rfl (raw_iff_remaining.mpr rem)

private theorem held_within (sub : ∀ e a, R e a → Within C e a)
    {e a} (h : Held R e a) : Within C e a := by
  rcases h with h | ⟨x, rfl⟩
  · exact sub _ _ h
  · exact within_name _ _

theorem request_strict (sub : ∀ e a, R e a → Within C e a)
    {e a} (h : SliceRequest R e a) : hoistCost C a < hoistCost C e := by
  cases h with
  | shifted n hb hi => exact bytesIndex_shifted n (held_within sub hb) (held_within sub hi)
  | offset off len ix past h =>
    apply sliceIndex_position
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact weight_pos ix
  | element ix h => exact sliceAt_element ix h
  | length h => exact sliceLength_length h
  | decode rest h => exact sliceDecode_decode rest h

/-- `sliceCopy_body` takes an actual producer run. The route has only
`ElementCopy`, whose row type and temporary names are unrestricted. -/
private theorem copy_strict {t view v pre copy} (T : RawTy) (L j r : String)
    (h : inlineSliceOpen t view = .ok (v, pre))
    (hc : ElementCopy (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j)) copy) (sc : ElabScope) :
    ∀ s ∈ sliceCopyBody v T L j r copy, stmtCost C sc s < hoistCost C (.call "#sliceCopy" [view]) := by
  have := slice_open_weight (C := C) h
  have add := sliceAdd_weight (C := C) v.off (.name j)
  rw [call_cost (k := 1) rfl (by decide) (by decide) (by decide)]
  simp only [weights, weight, unit] at *
  simp only [sliceCopyBody, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  refine ⟨by statement_cost, by statement_cost, by statement_cost, ?_⟩
  refine stmtCost_lt (by omega) ?_ ?_
  · simp only [statementCallExprs, RawStmt.exprs, RawLoopSpec.exprs, Option.toList,
      List.flatMap_nil, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true, weight, binary, BinOp.shortCircuits,
      Bool.false_eq_true, if_false]
    omega
  · simp only [RawStmt.blocks, List.forall_mem_singleton, List.forall_mem_append]
    refine ⟨?_, by statement_cost⟩
    cases hc <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    · statement_cost
    · exact ⟨by statement_cost, by statement_cost, by statement_cost, by statement_cost⟩

/-- Transfer a strict comparison on a slice edge when the landed costs prove it.
This makes no demand on the ordering of an edge where those costs rise. -/
structure Transfers (C : Contract) (R : RawExpr → RawExpr → Prop)
    (q : Call → ElabScope → Nat) : Prop where
  request : ∀ sc e a, SliceRequest R e a → hoistCost C a < hoistCost C e →
    q (.hoist a) sc < q (.hoist e) sc
  statement : ∀ sc e s, SliceGenerated R e s → stmtCost C sc s < hoistCost C e →
    q (.stmt s) sc < q (.hoist e) sc

/-- For instance a common increase on hoists, with statements increasing
by at most that much, transfers every checked comparison. This alone says
nothing about either callback residual or structural charges. -/
theorem Transfers.of_slack (extra : ElabScope → Nat)
    (hoist : ∀ sc e, q (.hoist e) sc = hoistCost C e + extra sc)
    (stmt : ∀ sc s, q (.stmt s) sc ≤ stmtCost C sc s + extra sc) : Transfers C R q where
  request sc e a _ lt := by rw [hoist, hoist]; omega
  statement sc e s _ lt := by rw [hoist]; have := stmt sc s; omega

private theorem landed_transfer : Transfers C R (potential C) :=
  ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩

/-- At a component preserving the checked comparisons, the remaining strict
inequalities concern actual raw openings at their original parents. -/
theorem strict_iff_transfer (sub : ∀ e a, R e a → Within C e a) (tr : Transfers C R q) :
    BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) q ↔ RemainingStrict q := by
  constructor
  · intro B sc f rest t b i j v pre s hf h
    exact B.statement sc _ _ (.prelude rest hf h.1 h.2.1)
  · intro rem
    refine ⟨fun sc e a h => tr.request sc e a h (request_strict sub h), ?_⟩
    intro sc e s h
    have move := tr.statement sc e s h
    cases h with
    | held off len past x h => exact move (sliceIndex_held x (sub _ _ h))
    | copy T L j r h hc hs => exact move (copy_strict T L j r h hc sc _ hs)
    | @prelude f t view v pre s rest hf h hs =>
      rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ h with ⟨_, rfl⟩ | ⟨b, i, j, rfl⟩
      · cases hs
      rcases local_or_remaining h hs with localCase | other
      · exact move (local_bounds C sc (fun _ => 0) f rest localCase).2
      · exact rem sc f rest t b i j v pre s hf other

/-- Exact reduction at the landed costs. Both sides fail under `MappedDecode`. -/
theorem strict_iff_remaining (sub : ∀ e a, R e a → Within C e a) :
    BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) (potential C) ↔
      RemainingStrict (potential C) :=
  strict_iff_transfer sub landed_transfer

/-- The actual argument after mapping, beyond the call head supplied by `DecodeArm`.
The kernel cannot unfold the partial callback. -/
def MappedDecode : Prop :=
  (RawExpr.mapM sliceNode decoded (false, false) ([], [], 0, #[])).1.1 =
    .call "#sliceDecode" [.call "#sliceRaw" [.name "b", .num 0, .call "#sliceEnd" []]]

#guard (RawExpr.mapM sliceNode decoded (false, false) ([], [], 0, #[])).1.1 matches
  .call "#sliceDecode" [.call "#sliceRaw" [.name "b", .num 0, .call "#sliceEnd" []]]

/-- The initializer after mapping costs exactly as much as the length call. -/
theorem mapped_cost (C : Contract) :
    hoistCost C (.call "#sliceDecode" [.call "#sliceRaw" [.name "b", .num 0, .call "#sliceEnd" []]]) =
      hoistCost C (.call "#sliceLength" [decodedStart]) := by
  unfold decodedStart decoded
  rw [call_cost (k := 5) rfl (by decide) (by decide) (by decide),
      call_cost (k := 2) rfl (by decide) (by decide) (by decide)]
  simp only [weight, weights,
    reserve_eq (C := C) (f := "#sliceRaw") (n := 1) rfl (by decide),
    reserve_eq (C := C) (f := "#sliceDesc") (n := 1) rfl (by decide),
    reserve_eq (C := C) (f := "#sliceEnd") (n := 1) rfl (by decide),
    reserve_eq (C := C) (f := "#slice") (n := 1) rfl (by decide),
    reserve_eq (C := C) (f := "abi.decode") (n := 2) rfl (by decide), unit]
  omega

/-- With the evaluated mapped result the declaration exceeds the parent
even in the empty scope, independently of the leading charges. -/
theorem strict_fails (mappedDecode : MappedDecode) (C : Contract) :
    ¬ RemainingStrict (potential C) := by
  intro rem
  have B := (strict_iff_remaining (C := C) (R := Within C) (fun _ _ h => h)).mpr rem
  obtain ⟨v, pre, x, run, mem⟩ := decodedStart_capture "t" mappedDecode
  let sc : ElabScope := { funs := [] }
  let init := RawExpr.call "#sliceDecode" [.call "#sliceRaw" [.name "b", .num 0, .call "#sliceEnd" []]]
  have below := B.statement sc _ _ (.prelude (f := "#sliceLength") [] rfl run mem)
  have above := charge_lt_stmtCost (C := C) (sc := sc)
    (s := .decl (.named "uint") x (some init)) (e := init) (.head _)
  change hoistCost C init < _ at above
  have bad : hoistCost C init < hoistCost C (.call "#sliceLength" [decodedStart]) :=
    Nat.lt_trans above below
  exact (Nat.ne_of_lt bad) (mapped_cost C)

end Opening

/-- Apply `count_slices` with the checked inequalities transferred to the final
component. In particular the callback residual is required only at that component. -/
theorem slices_of_remaining_at (tr : Transfers C R q) (counts : Counts w d)
    (charges : ∀ sc, Charges (w sc))
    (raw : ∀ sc, RemainingCount (w sc)) (strict : RemainingStrict q)
    (sub : ∀ e a, R e a → ∀ sc, count (w sc) a ≤ count (w sc) e)
    (within : ∀ e a, R e a → Within C e a)
    (structural : BuiltinBoundsV2 (MemberRequest C) (Generated R)
      (CallLexLift.pair d q)) {k : DecodeKnot C} (out : OutputsWithin R k) :
    SlicesBelow C (CallLexLift.pair d q) k :=
  count_slices counts charges (fun sc => raw_iff_remaining.mpr (raw sc)) sub structural
    ((strict_iff_transfer within tr).mpr strict) out

/-- The landed specialization is unusable under `MappedDecode` by `strict_fails`.
Use `slices_of_remaining_at` for the final component. -/
theorem slices_of_remaining (counts : Counts w d) (charges : ∀ sc, Charges (w sc))
    (raw : ∀ sc, RemainingCount (w sc)) (strict : RemainingStrict (potential C))
    (sub : ∀ e a, R e a → ∀ sc, count (w sc) a ≤ count (w sc) e)
    (within : ∀ e a, R e a → Within C e a)
    (structural : BuiltinBoundsV2 (MemberRequest C) (Generated R)
      (CallLexLift.pair d (potential C))) {k : DecodeKnot C} (out : OutputsWithin R k) :
    SlicesBelow C (CallLexLift.pair d (potential C)) k :=
  slices_of_remaining_at landed_transfer counts charges raw strict sub within structural out

end Pair

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.codings_request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codings_request
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.statement_count_or_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement_count_or_raw
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.codings_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codings_raise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.count_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms count_slices

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.count_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms count_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.codings_bounds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codings_bounds_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.codings_bounds_impossible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codings_bounds_impossible
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.codings_structural_impossible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codings_structural_impossible

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.raw_iff_remaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raw_iff_remaining
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.remaining_iff_statements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms remaining_iff_statements
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.remaining_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms remaining_raise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.strict_iff_remaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms strict_iff_remaining
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.slices_of_remaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slices_of_remaining

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.strict_iff_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms strict_iff_transfer
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.mapped_cost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mapped_cost
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.strict_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms strict_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.slices_of_remaining_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slices_of_remaining_at

end Solidity.ElabKnotLaws.RankClosed.SliceCodings
