import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Slices
import Solidity.Correctness.Elab.KnotStable.RankClosed.CallLexLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.EncoderCosts
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputCodings

/-!
# The count of codings at the slice and byte-index calls

The slice route at a lexicographic pair `CallLexLift.pair d q`, with a count of encoder and
decoder calls in front. `count u e` charges the calls on one path of `e` by name; `codings sc` is it at the
charges `codingCost sc`. The value of a statement, `stmtCount u`, is the largest count of an
expression in it, at any depth (`stmtCount_le`).

* `request_count`: no expression of `SliceRequest R` counts more than its call. `Charges` lists
  what the names must cost. `codings_request` is the case of `codings`, in every scope, whether
  or not it declares `abi.decode`.
* `statement_count_or_raw`: no statement of `SliceGenerated R` does either, at every charge,
  except perhaps one that opens a `#sliceRaw`. Those hold what the opaque `sliceNode` returns;
  no landed bound counts calls in them (`inlineSliceOpen_raw_atoms` bounds the view only).
  `RawOpens u` is that fact and a hypothesis here. Where `#sliceLength` is free no weaker one is
  enough (`rawOpens_iff`).
* **`codings` can rise there.** Opening a slice whose bound is `abi.decode(b[0:])` writes
  `#sliceDecode`, which always counts, while a scope that declares `abi.decode` counts that name
  nothing. `codings_raise` refutes `RawOpens` in each such scope from one step of `sliceNode`
  (`DecodeArm`), which is evaluated below since the kernel cannot run it.
* `settled` is a correction: `#sliceDecode` costs what `abi.decode` does (`settled_charges`).
  Where the slice names are free the two costs must be equal (`decode_eq`, given `DecodeArm`).
  It differs from `codings` only in those scopes (`settled_eq`). That `RawOpens` holds with it
  is read off the arms of `sliceNode` and not proved.
* `lex_bounds`, `count_slices`, `codings_slices`: the bounds at the pair, and the statement of
  `RankCompose.OpenRoutes.slices`, under named hypotheses. Those of `codings_slices` cannot all
  be met: beside `RawOpens`, the structural bounds fail for `codings` at `ecrecover`.

No potential is defined, and `Solidity.Goals.elabKernelTotal` is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.SliceCodings
open Semantics ElabV2 ElabV3 ElabControlProof ElabAgree ElabAgree.HoistBuiltinDecreases
  ElabAgree.HoistConditional OutputCodings

/-! ## The count of a statement -/

/-- **The value of a statement**: the largest count of an expression in it, at any depth. The
call that a call statement makes is one of them. -/
def stmtCount (u : String → Nat) (s : RawStmt) : Nat :=
  exprPotentials (callWeights u) (s.flatMapDeep statementCallExprs)

variable {u : String → Nat} {n : Nat} {R : RawExpr → RawExpr → Prop}

theorem counts_le {es : List RawExpr} :
    exprPotentials (callWeights u) es ≤ n ↔ ∀ e ∈ es, count u e ≤ n :=
  ⟨fun h _ he => Nat.le_trans (argument_le _ he) h, potentials_le _ _ _⟩

/-- It is that maximum: over the statement's own expressions and over its nested statements. -/
theorem stmtCount_le {s : RawStmt} : stmtCount u s ≤ n ↔
    (∀ e ∈ statementCallExprs s, count u e ≤ n) ∧
      ∀ b ∈ s.blocks, ∀ t ∈ b, stmtCount u t ≤ n := by
  simp only [stmtCount, counts_le]
  rw [RawStmt.flatMapDeep_eq]
  simp only [List.forall_mem_append, List.mem_flatMap]
  exact and_congr_right fun _ => ⟨fun h b hb t ht e he => h e ⟨b, hb, t, ht, he⟩,
    fun h e ⟨b, hb, t, ht, he⟩ => h b hb t ht e he⟩

/-! ## Views -/

/-- Only calls are charged. -/
private theorem parts : (∀ k, count u (.num k) = 0) ∧ (∀ x, count u (.name x) = 0) ∧
    (∀ a f, count u (.field a f) = count u a) ∧ (∀ T a, count u (.newArr T a) = count u a) ∧
    (∀ a b, count u (.index a b) = max (count u a) (count u b)) ∧
    (∀ op a b, count u (.binop op a b) = max (count u a) (count u b)) ∧
    (∀ f as, count u (.call f as) = u f + exprPotentials (callWeights u) as) ∧
    exprPotentials (callWeights u) [] = 0 ∧
    ∀ a as, exprPotentials (callWeights u) (a :: as) =
      max (count u a) (exprPotentials (callWeights u) as) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> first | rfl | exact Nat.zero_add _

theorem sliceAdd_count (o k : RawExpr) : count u (sliceAdd o k) ≤ max (count u o) (count u k) := by
  unfold sliceAdd; split <;> simp only [parts] <;> omega

theorem sliceSub_count (e o : RawExpr) : count u (sliceSub e o) ≤ max (count u e) (count u o) := by
  unfold sliceSub; split <;> simp only [parts] <;> omega

/-- The offset and the length of an opened view count no more than the view. For `#sliceRaw` they
count nothing, whatever the opaque `sliceNode` does: its bounds are bound to names first. -/
theorem open_count {t : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt}
    (h : inlineSliceOpen t view = .ok (v, pre)) :
    count u v.off ≤ count u view ∧ count u v.len ≤ count u view := by
  have len : count u v.len ≤ _ := sliceSub_count v.fin v.off
  rcases ElabCallHeight.inlineSliceOpen_cases t view v pre h with ⟨rfl, _⟩ | ⟨b, i, j, rfl⟩
  · simp only [parts]; omega
  · have atom (e : RawExpr) (h : ElabSliceOpen.BoundAtom e) : count u e = 0 := by
      unfold ElabSliceOpen.BoundAtom at h
      split at h <;> first | rfl | exact h.elim
    obtain ⟨ho, hf⟩ := ElabSliceOpen.inlineSliceOpen_raw_atoms t b i j v pre h
    rw [atom _ ho, atom _ hf] at len
    rw [atom _ ho]; omega

/-! ## Requests -/

/-- **What the names must be charged** for no request to count more than its call. -/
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
    simp only [parts]; omega
  | @offset off len ix past xv h =>
    have := sliceAdd_count (u := u) off xv
    have : count u xv = 0 := by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    simp only [parts]; omega
  | element ix h =>
    have := open_count (u := u) h
    simp only [parts]; omega
  | length h =>
    have := open_count (u := u) h
    simp only [parts]; omega
  | decode rest h =>
    have := open_count (u := u) h
    simp only [parts]; omega

/-! ## Statements -/

/-- **The fact about the opaque part**: the statements that open a raw slice count no more than
the slice. They hold what the `partial` `sliceNode` and `sliceOpen` return, of which the kernel
knows nothing, so it is a hypothesis wherever it is used. -/
def RawOpens (u : String → Nat) : Prop :=
  ∀ t b i j v pre, inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre) →
    ∀ s ∈ pre, stmtCount u s ≤ count u (.call "#sliceRaw" [b, i, j])

/-- Reduce the count of a written statement to those of its expressions. -/
local macro "written" : tactic => `(tactic| (
  repeat rw [stmtCount_le]
  simp only [statementCallExprs, RawStmt.exprs, RawStmt.blocks, RawLoopSpec.exprs, Option.toList,
    List.flatMap_nil, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, parts, Nat.max_le, Nat.zero_le, true_and]))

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

/-- **Every statement of `SliceGenerated R` but the opening of a raw slice** counts no more than
its call, at every charge: the held index, the copy in both its forms, and the opening of a
descriptor, which writes none. -/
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
    have add := sliceAdd_count (u := u) v.off (.name j)
    simp only [parts] at add
    have inner := elementCopy_count (u := u) (n := count u (.call "#sliceCopy" [view])) hc
      (by simp only [parts]; omega) (by simp only [parts]; omega)
    refine .inl (?_ : _ ≤ _)
    revert s
    simp only [sliceCopyBody, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    refine ⟨?_, by written, by written, ?_⟩
    · written; omega
    · rw [stmtCount_le]
      simp only [RawStmt.blocks, List.forall_mem_singleton, List.forall_mem_append]
      exact ⟨by written, inner, by written⟩

/-- **No statement of `SliceGenerated R` counts more than its call**, given `RawOpens`. -/
theorem statement_count (raw : RawOpens u) (sub : ∀ e a, R e a → count u a ≤ count u e)
    {e : RawExpr} {s : RawStmt} (h : SliceGenerated R e s) : stmtCount u s ≤ count u e := by
  rcases statement_count_or_raw sub h with h | ⟨f, t, b, i, j, v, pre, rest, rfl, h, hs⟩
  · exact h
  · have := raw t b i j v pre h s hs
    simp only [parts] at this ⊢
    omega

/-- **`RawOpens` is necessary**, where one of the opening calls is free, as `#sliceLength` is. -/
theorem rawOpens_iff (free : u "#sliceLength" = 0) (sub : ∀ e a, R e a → count u a ≤ count u e) :
    RawOpens u ↔ ∀ e s, SliceGenerated R e s → stmtCount u s ≤ count u e := by
  refine ⟨fun raw _ _ => statement_count raw sub, fun all t b i j v pre h s hs => ?_⟩
  have := all _ _ (.prelude (f := "#sliceLength") [] rfl h hs)
  simp only [parts, free] at this ⊢
  omega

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
/-- Opening it writes a statement that holds the `#sliceDecode`. -/
theorem decodedStart_open (arm : DecodeArm) (t : String) : ∃ v pre x as,
    inlineSliceOpen t decodedStart = .ok (v, pre) ∧
      .decl (.named "uint") x (some (.call "#sliceDecode" as)) ∈ pre := by
  obtain ⟨as, h⟩ := arm
  obtain ⟨as', h⟩ := mapped _ _ _ _ _ _ h
  generalize ho : RawExpr.mapM sliceNode decoded (false, false) ([], [], 0, #[]) = out at h
  obtain ⟨⟨r, u'⟩, vs, os, k, ss⟩ := out
  cases h
  unfold decodedStart; rw [ElabSliceOpen.inlineSliceOpen_raw_eq]; unfold ElabSliceOpen.openWith
  simp only [StateT.run', StateT.run, bind, StateT.bind, ho, pure, StateT.pure, modifyThe,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.lift, monadLift,
    MonadLift.monadLift, Functor.map, StateT.map, SliceView.len, sliceSub, if_true]
  simp only [Except.pure]
  refine ⟨_, _, "#slice$" ++ t ++ "$view$" ++ "s", as', rfl, ?_⟩
  simp only [ElabSliceOpen.bindBound_eq, sliceAdd]
  simp; split <;> simp

/-- **So `RawOpens` needs `#sliceDecode` to cost no more than `abi.decode`**, where the other
slice names are free. -/
theorem decode_le_of_rawOpens (arm : DecodeArm) (raw : RawOpens u) (h : u "#sliceRaw" = 0)
    (h₁ : u "#sliceDesc" = 0) (h₂ : u "#slice" = 0) (h₃ : u "#sliceEnd" = 0) :
    u "#sliceDecode" ≤ u "abi.decode" := by
  obtain ⟨v, pre, x, as, h, hs⟩ := decodedStart_open arm "t"
  have := (stmtCount_le.mp (raw _ _ _ _ _ _ h _ hs)).1 _ (.head _)
  simp only [decoded, parts, *] at this
  omega

/-- **The weakest correction**: where the slice names are free, `Charges` and `RawOpens` together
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

/-- **A correction**: `#sliceDecode` costs what the `abi.decode` it requests costs. -/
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
    OutputsWithin (fun e a => (∀ sc, count (w sc) a ≤ count (w sc) e) ∧ RankPotential.Within C e a)
      (knotWith μ C) := fun e sc v run =>
  ⟨fun sc' => Nat.le_trans (Nat.le_of_eq (outputs_count_zero μ C (silent sc') e sc v run))
    (Nat.zero_le _), RankPotential.outputsWithin_knotWith μ C e sc v run⟩

/-! The facts about the `partial` functions, evaluated: `DecodeArm`; then, at `decodedStart`, the
largest count that opening it writes beside the count of the slice. It rises for `codings` in a
scope that declares `abi.decode`, not in one that does not, nor with the correction. -/

#guard (sliceNode decoded (false, false) ([], [], 0, #[])).1.1 matches .call "#sliceDecode" _

private def opened (u : String → Nat) : Option (Nat × Nat) :=
  (inlineSliceOpen "t" decodedStart).toOption.map fun out =>
    ((out.2.map (stmtCount u)).foldr max 0, count u decodedStart)
private def declares : ElabScope := { funs := [("abi.decode", { params := [], body := [] })] }

#guard opened (codingCost declares) == some (1, 0)
#guard opened (codingCost { funs := [] }) == some (1, 1)
#guard opened (settled (codingCost declares)) == some (0, 0)

/-! ## The pair -/

section Pair
variable {d q : Call → ElabScope → Nat} {C : Contract}

/-- **The bounds at the pair**, where `d` does not rise and `q` meets the same bounds in `Nat`, for
any requests `Q` and statements `G`; used at `SliceRequest R` and `SliceGenerated R`. -/
theorem lex_bounds {Q : RawExpr → RawExpr → Prop} {G : RawExpr → RawStmt → Prop}
    (request : ∀ sc e a, Q e a → d (.hoist a) sc ≤ d (.hoist e) sc)
    (statement : ∀ sc e s, G e s → d (.stmt s) sc ≤ d (.hoist e) sc)
    (B : BuiltinBoundsV2 Q G q) :
    BuiltinBoundsV2 Q G (CallLexLift.pair d q) where
  request sc e a h := pair_lt (request sc e a h) (B.request sc e a h)
  statement sc e s h := pair_lt (statement sc e s h) (B.statement sc e s h)

/-- `d` is the count at the charges `w sc` on expressions, and its value on statements. What it is
at a call that returns is left open. -/
structure Counts (w : ElabScope → String → Nat) (d : Call → ElabScope → Nat) : Prop where
  hoist : ∀ e sc, d (.hoist e) sc = count (w sc) e
  stmt : ∀ s sc, d (.stmt s) sc = stmtCount (w sc) s

variable {w : ElabScope → String → Nat}

/-- The bounds at the pair with a count in front. -/
theorem count_bounds (counts : Counts w d) (charges : ∀ sc, Charges (w sc))
    (raw : ∀ sc, RawOpens (w sc)) (sub : ∀ e a, R e a → ∀ sc, count (w sc) a ≤ count (w sc) e)
    (B : BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) q) :
    BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) (CallLexLift.pair d q) :=
  lex_bounds
    (fun sc e a h => by
      rw [counts.hoist, counts.hoist]
      exact request_count (charges sc) (fun e a h => sub e a h sc) h)
    (fun sc e s h => by
      rw [counts.hoist, counts.stmt]
      exact statement_count (raw sc) (fun e a h => sub e a h sc) h) B

variable [FreshNames]

/-- The statement of `RankCompose.OpenRoutes.slices`. -/
abbrev SlicesBelow (C : Contract) (p : Call → ElabScope → Nat × Nat) (k : DecodeKnot C) : Prop :=
  ∀ f args sc st memo, f ≠ "#array" → Conversion.dedicated f args = true →
    SliceEntryBelow (ElabV3.weightedRank C p) (ElabV3.weightedRank C p (.hoist (.call f args)) sc)
      k f args sc st memo

/-- **The slice route with a count in front**: the statement of `RankCompose.OpenRoutes.slices`.
`charges` is `codings_charges` or `settled_codings_charges`. Who discharges the rest:

* `structural`: `et3r-rank-closed-builtin-codings` for `d`, lifted by `et3r-rank-closed-lex-lift`.
  It fails for `d` at `codingCost`: `ecrecover` requests an `abi.encode`, which counts more
  (`requests_raise`), so `w` must charge `ecrecover` for it;
* `B`, at the final `q`: `et3r-rank-closed-builtin-routes`. `et3r-rank-closed-slice-decode-costs`
  has the inequalities at the landed potential, but for the statements that open a view. For a
  `#sliceRaw` that part is a strict bound on what `sliceNode` returns: like `raw`, it has no step;
* `out` and `sub`: `outputsWithin_count`, whose relation also keeps the weight, which `B` needs
  at the held index. For `codings` it is `outputsWithin_codings_weight`
  (`et3r-rank-closed-output-codings`);
* `raw`: no step yet. It needs `sliceOpen` and `sliceNode` with equations the kernel can use. -/
theorem count_slices (counts : Counts w d) (charges : ∀ sc, Charges (w sc))
    (raw : ∀ sc, RawOpens (w sc)) (sub : ∀ e a, R e a → ∀ sc, count (w sc) a ≤ count (w sc) e)
    (structural : BuiltinBoundsV2 (MemberRequest C) (Generated R) (CallLexLift.pair d q))
    (B : BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) q) {k : DecodeKnot C}
    (out : OutputsWithin R k) : SlicesBelow C (CallLexLift.pair d q) k :=
  fun f args sc st memo selected dedicated => sliceEntry_below pair_transitive structural
    (count_bounds counts charges raw sub B) out f args sc st memo selected dedicated

/-- **The slice route with `codings` in front**, under the hypotheses of `count_slices`. As `codings`
stands they cannot all be met: `raw` asks for every scope, and `codings_raise` refutes it, given
`DecodeArm`, in one that declares `abi.decode`; `structural` fails at `ecrecover`
(`requests_raise`). The form to use is `count_slices`, at charges corrected by `settled` and for
`ecrecover`. -/
theorem codings_slices (counts : Counts codingCost d) (raw : ∀ sc, RawOpens (codingCost sc))
    (sub : ∀ e a, R e a → CodingsWithin e a)
    (structural : BuiltinBoundsV2 (MemberRequest C) (Generated R) (CallLexLift.pair d q))
    (B : BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) q) {k : DecodeKnot C}
    (out : OutputsWithin R k) : SlicesBelow C (CallLexLift.pair d q) k :=
  count_slices counts codings_charges raw sub structural B out

end Pair

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.codings_request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codings_request
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.statement_count_or_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement_count_or_raw
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.codings_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codings_raise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceCodings.count_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms count_slices

end Solidity.ElabKnotLaws.RankClosed.SliceCodings
