import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementTupleDecode
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTupleLast
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementCore

/-!
# A last component that drops at the tuple statements that decode

`EntryStatementTupleDecode` has `refined C` last, which need not drop where a target is costly (`write_ties` there).
Here the last component is that of `EntryTupleLast`: its turn, then any `t`. It is stated there for right sides that do
not decode; it drops here too, so nothing new is defined. **The order of the layers** is `rank (front a b) t`: leading,
payment, turn, `t`.

* **The requests** are in `Reached`: the capture of the data, the declarations, the writes. `Reached` also has those of
  a decoding with another number of types than the tuple has places, which production refuses. None assigns a tuple
  (`emitted_free`), so its turn is zero, and that of a tuple statement is positive. So `reached_lower` holds for every
  `t`, with `Ready` alone.
* `tupleDecode` is the arm of `abi.decode` for a declaration and an assignment, at `Ready` charges, where the scope does
  not declare it and the types are `Types`. It asks for neither `Light` nor `Steady`. `Types` stays a premise, though
  the proof does not use it: its removal is left to the work on the sites of these statements.
* `tupleSlice` is the arm of `#sliceDecode`, at `Ready` charges, `Types` and under `Opens`. The scope is assumed not to
  declare `abi.decode` nor to settle `#sliceDecode`. Of `t` it asks that what is below it at the resumed statement is below it
  at the slice form; for `refined C` that is `refined_last`.
* **Where a drop of `t` stays one.** `EntryTupleLast.transfer_iff`: exactly where the turn does not rise. It ties from a
  hoist to a statement that it generates (`requests_tie` there). `resumed_stays` is the exact condition from
  `#sliceDecode` to the statement that it resumes with, where `abi.decode` is not settled, and `unchecked_stays` the
  step to the rewritten body of `unchecked`.
* `ties`: if `refined C` alone does not drop at a request, then that is in one of three families. `steady_fails`:
  `Steady` is false at a view that the opener returns, where the passes raise `abi.encode(this.g)`. This view has a
  length that is no number, so that a Solidity program gets there is not claimed.

**Open**: `Opens`, scopes that declare `abi.decode` or `#sliceDecode`, and lowered loops. An inlined body can raise the
turn; the scope part has to pay there. **`Solidity.Goals.elabKernelTotal` is not proved here.**
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryDecodeTupleLast
open Semantics ElabV2 ElabV3 ElabAgree RankPotential
open StatementAbiDecodeTuples (decodeDecls decodeAssigns) open FreshCallValue (refined)
open StatementSliceTuplesGeneralOrder (PreludeDecrease ResumeDecrease resumed)
open EntryStatementTupleDecode (val same Meets Ready Opens Types decoding raised)
open EntryTupleLast (turn deep deep_le deep_flat source? forks forksList kind settledName rank rank_falls free_falls)
open Correctness.Lowering.Total.FunctionTypeParserLaws (fnParts?_fnTyStr)
open DispatchReserve (Part Scheme value roots scheme_call) open LoopCodings (most most_le)
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt) open StatementLexLift (Stays)

variable {C : Contract} {funs : List (Name × FunDecl)} {sc sc' : ElabScope} {a b : ElabScope → String → Nat}
  {s u v : RawStmt} {d e : RawExpr} {x : String} {Ts : List RawExpr}
  {tuple : RawExpr → RawStmt} {view : RawExpr} {rest : List RawExpr} {i : Call} {n : Nat} {Γ : ECtx}
  {β : Type} [WellFoundedRelation β] [DecidableRel (WellFoundedRelation.rel (α := β))] {t : Call → ElabScope → β}

/-! ## What a decoding tuple emits -/
/-- The request for the component `i` of data `d` that is captured in `x`, or is a view. -/
abbrev request (C : Contract) (x : String) (d : RawExpr) (Ts : List RawExpr) (i : Nat) : RawExpr :=
  (abiDecodeHeads C x Ts (if d.isSliceView then d else .name x)).2 i
/-- **What `decodeDecls` and `decodeAssigns` give** at the tuple statement `s`, as it is after the two passes. Production
asks for them only if the numbers of places and types agree, which is not required here. -/
def Emits (C : Contract) (s u : RawStmt) (d : RawExpr) (Ts : List RawExpr) (x : String) : Prop :=
  (∃ vs, s = .tupleDecl vs (decoding d Ts) ∧ u ∈ decodeDecls C x vs d Ts) ∨
    ∃ ls, s = .tupleAssign ls (decoding d Ts) ∧ u ∈ decodeAssigns C x ls d Ts
/-- A tuple declaration or a tuple assignment, as a function of its right side. -/
def Tuple (tuple : RawExpr → RawStmt) : Prop := (∃ vs, tuple = .tupleDecl vs) ∨ ∃ ls, tuple = .tupleAssign ls
/-- The four shapes that are emitted, `ls` being the targets. -/
private inductive Shape (C : Contract) (x : String) (d : RawExpr) (Ts ls : List RawExpr) : RawStmt → Prop
  | capture : Shape C x d Ts ls (.declMemory (.named "bytes") x (some d))
  | decl (T y i) : Shape C x d Ts ls (.decl T y (some (request C x d Ts i)))
  | memory (T y i) : Shape C x d Ts ls (.declMemory T y (some (request C x d Ts i)))
  | write (l i) : l ∈ ls → Shape C x d Ts ls (.assign l (request C x d Ts i))
private theorem Emits.shape (h : Emits C s u d Ts x) : ∃ ls, s.exprs = ls ++ [decoding d Ts] ∧ Shape C x d Ts ls u := by
  have start {ls} (h : u ∈ if d.isSliceView then [] else [RawStmt.declMemory (.named "bytes") x (some d)]) :
      Shape C x d Ts ls u := by split at h <;> cases h <;> first | exact .capture | contradiction
  rcases h with ⟨vs, rfl, h⟩ | ⟨ls, rfl, h⟩ <;> first | refine ⟨[], rfl, ?_⟩ | refine ⟨_, rfl, ?_⟩
  all_goals
    refine (List.mem_append.mp h).elim start fun h => ?_
    obtain ⟨⟨v, i⟩, mem, eq⟩ := List.mem_filterMap.mp h
  · obtain ⟨⟨T, y⟩, _, rfl⟩ := Option.map_eq_some_iff.mp eq
    have value T := Shape.decl (C := C) (x := x) (d := d) (Ts := Ts) (ls := []) T y i
    have memory T := Shape.memory (C := C) (x := x) (d := d) (Ts := Ts) (ls := []) T y i
    revert value memory; dsimp only [request]; generalize (abiDecodeHeads C x Ts _).2 i = q; intro value memory
    cases T <;> dsimp only <;> (repeat' split) <;> first | exact memory _ | exact value _
  · obtain ⟨l, rfl, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact .write _ i (List.mem_filterMap.mpr ⟨some l, List.fst_mem_of_mem_zipIdx mem, rfl⟩)
/-- A bound of `g` on the expressions of `s` holds on an emitted statement, if a request costs no more than the decoding. -/
private theorem Emits.low {g : RawExpr → Nat} (out : Emits C s u d Ts x) (all : ∀ y ∈ s.exprs, g y ≤ n)
    (data : g d ≤ g (decoding d Ts)) (ask : ∀ i, g (request C x d Ts i) ≤ g (decoding d Ts)) : ∀ y ∈ u.exprs, g y ≤ n := by
  obtain ⟨ls, eq, shape⟩ := out.shape; rw [eq] at all; have call := all _ (List.mem_append_right _ (.head _))
  cases shape <;> simp only [RawStmt.exprs, Option.toList, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  case capture => exact Nat.le_trans data call
  case write i mem => exact ⟨all _ (List.mem_append_left _ mem), Nat.le_trans (ask i) call⟩
  all_goals exact Nat.le_trans (ask _) call
/-- **All requests of a tuple statement whose right side decodes**, after a success of both passes, are among these. -/
def Reached [FreshNames] (C : Contract) (sc : ElabScope) (s u : RawStmt) : Prop :=
  ∃ Γ s₁ s₂ d Ts x, s.mapExprsM (·.orderNamed sc.funs) = .ok s₁ ∧ s₁.mapExprsM (fnPure C Γ) = .ok s₂ ∧ Emits C s₂ u d Ts x
private abbrev Flat (s : RawStmt) : Prop := ElabLoopMeasure.stmtCount s = 0 ∧ roots s = [] ∧ s.blocks = []
private theorem Tuple.exprs (F : Tuple tuple) : ∃ ls, ∀ e, (tuple e).exprs = ls ++ [e] ∧ source? (tuple e) = some e ∧ Flat (tuple e) := by
  obtain ⟨_, rfl⟩ | ⟨ls, rfl⟩ := F
  · exact ⟨[], fun e => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨_, fun e => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
/-- **No emitted statement assigns a tuple**, so its turn is zero. -/
theorem emitted_free (out : Emits C s u d Ts x) : turn (.stmt u) sc = (0, 0) := by
  obtain ⟨_, _, shape⟩ := out.shape; cases shape <;> simp [turn, deep_flat, RawStmt.blocks, source?]

/-! ## The two arms -/
variable {c : ElabScope → String → Nat} {p : Part}
/-- The leading and the payment component, at the charges `a` and `b`. -/
abbrev front (a b : ElabScope → String → Nat) : Call → ElabScope → Nat × Nat :=
  StatementLexLift.pair (value (same a .leading)) (value (same b .payment))
local notation "Pot" => exprPotential (Scheme.w (same c p sc))
/-- An entry of a list of types costs at most what the list does, or the default. -/
private theorem type_le {g : RawExpr → Nat} {gs : List RawExpr → Nat} (eq : ∀ a as, gs (a :: as) = max (g a) (gs as))
    (i : Nat) : g Ts[i]! ≤ max (g default) (gs Ts) := by
  induction Ts generalizing i with
  | nil => exact Nat.le_max_left _ _
  | cons T Ts ih =>
    rw [eq]; cases i <;> simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]; · omega
    have := ih ‹_›; omega
private theorem flat_iff (h : Flat s) : val c p s sc ≤ n ↔ ∀ e ∈ s.exprs, Pot e ≤ n := by
  obtain ⟨one, two, three⟩ := h; simp only [val, value, one]; exact DispatchReserve.weight_le.trans (by simp [two, three, most])
private theorem request_le (m : Meets (c sc)) (i : Nat) : Pot (request C x d Ts i) ≤ Pot (decoding d Ts) := by
  have := m.component
  have := type_le (Ts := Ts) (g := Pot) (gs := exprPotentials (same c p sc).w) (fun _ _ => by rw [exprPotentials]) i
  have atom n x : Pot (.num n) = 0 ∧ Pot (.name x) = 0 ∧ Pot default = 0 := by cases p <;> exact ⟨rfl, rfl, rfl⟩
  have := (atom 0 x).2
  simp only [request, abiDecodeHeads, decoding, exprPotential.eq_def _ (.call _ _), exprPotential.eq_def _ (.tuple _),
    exprPotentials, scheme_call, (atom _ x).1]
  split <;> omega
private theorem reached_front [FreshNames] (r : Ready a b sc) (F : Tuple tuple) (out : Reached C sc (tuple e) u) :
    value (same a .leading) (.stmt u) sc ≤ value (same a .leading) (.stmt (tuple e)) sc ∧
      value (same b .payment) (.stmt u) sc ≤ value (same b .payment) (.stmt (tuple e)) sc := by
  obtain ⟨Γ, s₁, s₂, d, Ts, x, one, two, out⟩ := out
  have low {c p} (m : Meets (c sc)) : val c p u sc ≤ val c p (tuple e) sc := by
    obtain ⟨_, _, shape⟩ := out.shape; obtain ⟨_, same⟩ := F.exprs
    have small : Flat u := by cases shape <;> exact ⟨rfl, rfl, rfl⟩
    have flat : Flat s₂ := by obtain ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ := out <;> exact ⟨rfl, rfl, rfl⟩
    exact Nat.le_trans ((flat_iff small).mpr (out.low ((flat_iff flat).mp (Nat.le_refl _))
      (by simp only [exprPotential, exprPotentials]; omega) (request_le m)))
      (EntryStatementTupleDecode.passes_le m.written (same e).2.2 flat one two)
  exact ⟨low r.lead, low r.pay⟩
omit [DecidableRel (WellFoundedRelation.rel (α := β))] in
private theorem falls [FreshNames] (F : Tuple tuple) (out : Reached C sc s u)
    (lead : value (same a .leading) (.stmt u) sc ≤ value (same a .leading) (.stmt (tuple e)) sc)
    (pay : value (same b .payment) (.stmt u) sc ≤ value (same b .payment) (.stmt (tuple e)) sc) :
    WellFoundedRelation.rel (rank (front a b) t (.stmt u) sc) (rank (front a b) t (.stmt (tuple e)) sc) := by
  obtain ⟨_, _, _, _, _, _, _, _, out⟩ := out; obtain ⟨_, same⟩ := F.exprs
  exact rank_falls (NestedOrdinaryOutside.stays_pair_iff.mpr (.inr ⟨lead, pay⟩)) (free_falls (same e).2.1 (emitted_free out))
omit [DecidableRel (WellFoundedRelation.rel (α := β))] in
/-- **Every request is lower**, for every `t`: leading and payment do not rise, and the turn drops. -/
theorem reached_lower [FreshNames] (r : Ready a b sc) (F : Tuple tuple) (out : Reached C sc (tuple e) u) :
    WellFoundedRelation.rel (rank (front a b) t (.stmt u) sc) (rank (front a b) t (.stmt (tuple e)) sc) :=
  falls F out (reached_front r F out).1 (reached_front r F out).2
/-- **The passes keep the form** `abi.decode(d, (T, …))`, for all types. -/
private theorem decoding_passes [FreshNames] {d₀ r₁ r₂ : RawExpr} (one : (decoding d₀ Ts).orderNamed funs = .ok r₁)
    (two : fnPure C Γ r₁ = .ok r₂) : ∃ d ts, r₂ = decoding d ts := by
  obtain ⟨d₁, ts, rfl⟩ : ∃ d₁ ts, r₁ = decoding d₁ ts := by
    obtain ⟨k, fuel⟩ : ∃ k, RawExpr.mapMSlack + (decoding d₀ Ts).fuel = k + 1 + 1 + 1 :=
      Nat.exists_eq_add_of_le' (show 3 ≤ _ from Nat.le_trans (by decide) (Nat.le_add_right _ _))
    unfold RawExpr.orderNamed RawExpr.mapM at one; rw [fuel, RawExpr.mapMFuel_succ] at one
    simp only [show ModOp.ofName? "abi.decode" = none by decide, ite_self, pure_bind, List.mapM_cons, List.mapM_nil] at one
    rw [RawExpr.mapMFuel_succ (e := .tuple _)] at one; simp only [pure_bind] at one
    obtain ⟨_, args, eq⟩ := bind_ok one; obtain ⟨d₁, _, args⟩ := bind_ok args; obtain ⟨_, ht, eq'⟩ := bind_ok args
    obtain ⟨_, all, eq''⟩ := bind_ok ht; obtain ⟨_, _, eq₃⟩ := bind_ok all
    cases eq₃; cases eq''; cases eq'; cases eq; exact ⟨_, _, rfl⟩
  rw [fnPure_call_cons C Γ _ _ _ (by decide)
    (by rw [show encodeBuiltin "abi.decode" = false by decide]; simp) (by decide)] at two
  obtain ⟨d, _, two⟩ := bind_ok two; simp only [List.mapM_cons, List.mapM_nil, pure_bind, fnPure_tuple] at two
  obtain ⟨_, two, eq⟩ := bind_ok two; obtain ⟨_, all, eq'⟩ := bind_ok two
  obtain ⟨_, _, eq₂⟩ := bind_ok all; cases eq₂; cases eq'; cases eq; exact ⟨_, _, rfl⟩
/-- **The arm of `abi.decode`**, for a tuple declaration and a tuple assignment: no condition on the targets, on
views or on `t`. The scope must not declare `abi.decode`, and the types are `Types` (kept as a premise, not used). -/
theorem tupleDecode [FreshNames] (F : Tuple tuple) (r : Ready a b sc) (free : sc.funs.all (·.1 != "abi.decode") = true)
    (_types : Types Ts) (st : ECtx × Nat) (memo : CallMemo) :
    StmtSelectedDecreasesAt C (rank (front a b) t) (tuple (decoding d Ts)) sc st memo := by
  have low {u} := reached_lower (C := C) (t := t) (e := decoding d Ts) (u := u) r F
  obtain ⟨vs, rfl⟩ | ⟨ls, rfl⟩ := F
  · exact StatementAbiDecodeTuples.tupleDecl vs _ sc st memo (by simp) free (fun _ _ => decoding_passes)
      fun Γ r₁ d ts one two _ x u hu => low ⟨Γ, .tupleDecl vs r₁, .tupleDecl vs (decoding d ts), d, ts, x,
        by simp only [RawStmt.mapExprsM, one]; rfl, by simp only [RawStmt.mapExprsM, two]; rfl, .inl ⟨vs, rfl, hu⟩⟩
  · exact StatementAbiDecodeTuples.tupleAssign ls _ sc st memo (by simp) free (fun _ _ => decoding_passes)
      fun Γ r₁ ls₁ ls₂ d ts one two _ x u hu => low ⟨Γ, _, _, d, ts, x, one, two, .inr ⟨ls₂, rfl, hu⟩⟩

/-! ## The arm of `#sliceDecode` -/
/-- **From `#sliceDecode` to the statement it resumes with**, where `abi.decode` is not declared, the turn stays exactly
where the scope does not settle `#sliceDecode` or conditionals nest less deep in the right side of the resumed statement. -/
theorem resumed_stays (F : Tuple tuple) (free : settledName sc "abi.decode" = false) {v : SliceView} {pre : List RawStmt}
    (run : inlineSliceOpen x view = .ok (v, pre)) :
    Stays turn (.stmt (resumed tuple rest v)) sc (turn (.stmt (tuple (.call "#sliceDecode" (view :: rest)))) sc) ↔
      settledName sc "#sliceDecode" = false ∨ forks (.call "abi.decode" (.call sliceViewName [.name v.base, v.off, v.len] :: rest)) <
        forks (.call "#sliceDecode" (view :: rest)) := by
  obtain ⟨_, same⟩ := F.exprs
  have own e : turn (.stmt (tuple e)) sc = (forks e + 1, kind sc e) := by
    show (deep _ _, deep _ _) = _; rw [deep_flat (same e).2.2.2.2, deep_flat (same e).2.2.2.2, (same e).2.1]; rfl
  have low : forks v.off ≤ forks view ∧ forks v.len ≤ forks view := by
    have len : forks v.len ≤ max (forks v.off) (forks v.fin) := by
      unfold SliceView.len sliceSub; split <;> (try simp only [forks]) <;> omega
    rcases ElabCallHeight.inlineSliceOpen_cases x view v pre run with ⟨rfl, _⟩ | ⟨b, i, j, rfl⟩
    · simp only [forks, forksList]; omega
    · have atom (e : RawExpr) (h : ElabSliceOpen.BoundAtom e) : forks e = 0 := by
        unfold ElabSliceOpen.BoundAtom at h; split at h <;> simp_all only [forks]
      obtain ⟨ho, hf⟩ := ElabSliceOpen.inlineSliceOpen_raw_atoms x b i j v pre run
      have := atom _ ho; have := atom _ hf; omega
  have le : forks (.call "abi.decode" (.call sliceViewName [.name v.base, v.off, v.len] :: rest)) ≤
      forks (.call "#sliceDecode" (view :: rest)) := by simp only [forks, forksList]; omega
  unfold resumed Stays; rw [own, own, show ∀ x y : Nat × Nat, WellFoundedRelation.rel x y ↔ x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 from
    fun _ _ => Prod.lex_def, Prod.mk.injEq]
  have kinds : kind sc (.call "abi.decode" (.call sliceViewName [.name v.base, v.off, v.len] :: rest)) = 1 := if_neg (by simp [free])
  rw [kinds]
  generalize forks _ = m at *; generalize forks _ = n at *
  cases h : settledName sc "#sliceDecode" <;> simp only [kind, h] <;> simp <;> omega
omit [DecidableRel (WellFoundedRelation.rel (α := β))] in
private theorem chain {x y z : (Nat × Nat) × (Nat × Nat) × β} (low : WellFoundedRelation.rel x y)
    (first : y.1 = z.1 ∨ WellFoundedRelation.rel y.1 z.1) (turn : y.2.1 = z.2.1 ∨ WellFoundedRelation.rel y.2.1 z.2.1)
    (last : WellFoundedRelation.rel x.2.2 y.2.2 → WellFoundedRelation.rel x.2.2 z.2.2) : WellFoundedRelation.rel x z := by
  have trans {x y z : Nat × Nat} (h : WellFoundedRelation.rel x y) (h' : y = z ∨ WellFoundedRelation.rel y z) :
      WellFoundedRelation.rel x z := by
    rcases h' with rfl | h'; · exact h
    have lex {x y : Nat × Nat} : WellFoundedRelation.rel x y ↔ x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 := Prod.lex_def
    rw [lex] at *; omega
  rcases Prod.lex_def.mp low with h | ⟨h, low⟩; · exact Prod.lex_def.mpr (.inl (trans h first))
  rcases first with first | first
  · refine Prod.lex_def.mpr (.inr ⟨h.trans first, ?_⟩)
    rcases Prod.lex_def.mp low with h | ⟨h, low⟩; · exact Prod.lex_def.mpr (.inl (trans h turn))
    rcases turn with turn | turn
    · exact Prod.lex_def.mpr (.inr ⟨h.trans turn, last low⟩)
    · exact Prod.lex_def.mpr (.inl (h ▸ turn))
  · exact Prod.lex_def.mpr (.inl (h ▸ first))
/-- **The arm of `#sliceDecode`**, at any targets: both premises of `tupleDeclSlice` and `tupleAssignSlice` at the scope.
The scope must not declare `abi.decode`, the charges are `Ready` and the types `Types`. The statements that open the view drop in the leading
count, under `Opens`. For the resumed statement the scope is assumed not to settle `#sliceDecode` (`slice`), and what is below `t` there must be below `t` at the slice form (`last`). -/
theorem tupleSlice [FreshNames] (F : Tuple tuple) (r : Ready a b sc) (free : sc.funs.all (·.1 != "abi.decode") = true)
    (types : Types Ts) (opens : Opens a sc .leading view) (slice : settledName sc "#sliceDecode" = false)
    (last : ∀ x v pre, inlineSliceOpen x view = .ok (v, pre) → ∀ i sc', WellFoundedRelation.rel (t i sc')
      (t (.stmt (resumed tuple [.tuple Ts] v)) sc) → WellFoundedRelation.rel (t i sc')
        (t (.stmt (tuple (.call "#sliceDecode" [view, .tuple Ts]))) sc)) (st : ECtx × Nat) (memo : CallMemo) :
    PreludeDecrease C (rank (front a b) t) (tuple (.call "#sliceDecode" [view, .tuple Ts])) view sc st memo ∧
      ResumeDecrease C (rank (front a b) t) tuple view [.tuple Ts] sc st memo := by
  obtain ⟨ls, same⟩ := F.exprs
  have split {c p n} (e) : val c p (tuple e) sc ≤ n ↔ (∀ y ∈ ls, exprPotential (EntryStatementTupleDecode.same c p sc).w y ≤ n) ∧
      exprPotential (EntryStatementTupleDecode.same c p sc).w e ≤ n := by
    rw [flat_iff (same e).2.2, (same e).1]; simp [or_imp, forall_and]
  have lone {c p n} (e) : val c p (.tupleDecl [] e) sc ≤ n ↔ exprPotential (EntryStatementTupleDecode.same c p sc).w e ≤ n := by
    rw [flat_iff ⟨rfl, rfl, rfl⟩]; simp [RawStmt.exprs]
  have wider {c p} (e) : val c p (.tupleDecl [] e) sc ≤ val c p (tuple e) sc := (lone e).mpr ((split e).mp (Nat.le_refl _)).2
  constructor <;> intro opened _ _ run <;> obtain ⟨_, _, eq⟩ := sliceDecodeOpen_origin sc view opened ⟨_, _, _, _, run⟩
  · intro s _ _ hs
    have drop := EntryStatementTupleDecode.prelude_le (rest := [.tuple Ts]) (.decl []) opens eq
      (HoistBuiltinDecreases.decodeStmt_mem hs)
    have := r.lead.resume; have := r.pos
    exact Prod.Lex.right _ (Prod.Lex.left _ _ (Prod.Lex.left _ _
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by omega)) (Nat.le_trans drop (wider _)))))
  · intro P next nm _
    have le {c p} (m : Meets (c sc)) : val c p (resumed tuple [.tuple Ts] opened.1) sc ≤
        val c p (tuple (.call "#sliceDecode" [view, .tuple Ts])) sc := (split _).mpr ⟨((split _).mp (Nat.le_refl _)).1,
      (lone _).mp (Nat.le_trans (EntryStatementTupleDecode.resumed_le (C := C) (p := p) (.decl []) m eq).1 (wider _))⟩
    obtain ⟨sites, trace, low⟩ := tupleDecode (t := t) (d := .call sliceViewName [.name opened.1.base, opened.1.off, opened.1.len])
      (Ts := Ts) F r free types next nm
    have lead := le (p := .leading) r.lead; have pay := le (p := .payment) r.pay
    have front : Stays (front a b) _ _ _ :=
      NestedOrdinaryOutside.stays_pair_iff (i := .stmt (resumed tuple [.tuple Ts] opened.1)) (sc := sc).mpr (.inr ⟨lead, pay⟩)
    have undeclared : settledName sc "abi.decode" = false := by
      simp only [settledName, List.any_eq_false, Bool.and_eq_false_iff]; left; simpa using free
    exact ⟨sites, trace, fun site mem => (Prod.lex_def.mp (low site mem)).elim (fun h => Prod.lex_def.mpr (.inl h))
      fun h => Prod.lex_def.mpr (.inr ⟨h.1, chain h.2 front.symm ((resumed_stays F undeclared eq).mpr (.inl slice)).symm
        (last _ _ _ eq _ _)⟩)⟩
/-- **`refined C` is such a `t`** in the slice arm. -/
theorem refined_last (F : Tuple tuple) {v : SliceView} {pre : List RawStmt} (run : inlineSliceOpen x view = .ok (v, pre))
    (low : WellFoundedRelation.rel (refined C i sc') (refined C (.stmt (resumed tuple rest v)) sc)) :
    WellFoundedRelation.rel (refined C i sc') (refined C (.stmt (tuple (.call "#sliceDecode" (view :: rest)))) sc) := by
  have cost := SliceDecodeCosts.sliceDecode_decode (C := C) rest run
  refine Nat.lt_of_lt_of_le low (?_ : refined C _ sc ≤ refined C _ sc)
  obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := F <;> simp only [refined, FreshCallValue.selfCall?, stmtCost, own, direct,
    RankPotential.nested, statementCallExprs, RawStmt.exprs, charges_append, charges, RankPotential.charge] <;> omega

/-! ## The rewrite of `unchecked` -/
private theorem uncheck_keep {g : RawExpr → Nat} (L : LoopPreparationPeak.Constructors g)
    (ops : ∀ op op' a b, g (.binop op' a b) ≤ g (.binop op a b) ∧ g (.opAssign op' a b) ≤ g (.opAssign op a b))
    (lit : ∀ e out, e.foldConst = .ok out → g out ≤ g e) (e out : RawExpr) (run : e.uncheck = .ok out) : g out ≤ g e := by
  have walk {F : RawExpr → Except String RawExpr} (keep : ∀ a b, F a = .ok b → g b ≤ g a) (fuel : Nat) :
      ∀ e out, e.mapMFuel F fuel = .ok out → g out ≤ g e := by
    induction fuel with
    | zero => intro _ _ run; cases run
    | succ fuel ih =>
      intro e out run; rw [RawExpr.mapMFuel_succ] at run; obtain ⟨mid, hm, run⟩ := RankPotential.bind_ok run
      have args {as bs : List RawExpr} (run : as.mapM (RawExpr.mapMFuel F fuel) = .ok bs) : LoopPreparationPeak.ArgsLE g bs as := by
        induction as generalizing bs with
        | nil => cases run; exact .nil
        | cons a as next =>
          rw [List.mapM_cons] at run; obtain ⟨_, one, run⟩ := RankPotential.bind_ok run
          obtain ⟨_, all, run⟩ := RankPotential.bind_ok run; cases run; exact .cons (ih _ _ one) (next all)
      refine Nat.le_trans ?_ (keep _ _ hm)
      cases mid <;> simp only [] at run
      all_goals
        repeat' first
          | (obtain ⟨b, hb, run⟩ := RankPotential.bind_ok run; have := ih _ _ hb)
          | (obtain ⟨bs, hs, run⟩ := RankPotential.bind_ok run; have := args hs)
        cases run
        solve_by_elim only [*, Nat.le_refl, L.field', L.index, L.binop, L.unop, L.ternary, L.incDec, L.newArr, L.modular,
          L.call, L.named, L.tuple, L.assign, L.opAssign]
  refine walk (fun a b h => ?_) _ e out run
  obtain ⟨mid, hm, h⟩ := bind_ok h; refine Nat.le_trans ?_ (lit a mid hm)
  cases mid <;> simp only [] at h <;> cases h <;> first | exact (ops ..).1 | exact (ops ..).2 | exact Nat.le_refl _
private theorem lex_iff {x y : Nat × Nat} : WellFoundedRelation.rel x y ↔ x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 := Prod.lex_def
private theorem forks_constructors : LoopPreparationPeak.Constructors forks := by
  have args {as bs} (h : LoopPreparationPeak.ArgsLE forks bs as) : forksList bs ≤ forksList as := by
    induction h <;> simp only [forksList] <;> omega
  constructor
  case call | named | tuple => intros; exact args ‹_›
  all_goals intros; simp only [forks] at *; omega
/-- What a tuple statement assigns, as a list. -/
private abbrev right (s : RawStmt) : List RawExpr := (source? s).toList
private theorem deep_right {h : RawExpr → Nat} (k : Nat) : ∀ s, CalleeKernel.stmtWeight s = k →
    (deep h s ≤ n ↔ most h (s.flatMapDeep right) ≤ n) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rintro s rfl
    have below {b : List RawStmt} (hb : b ∈ s.blocks) {u : RawStmt} (hu : u ∈ b) :
        CalleeKernel.stmtWeight u < CalleeKernel.stmtWeight s :=
      Nat.lt_of_le_of_lt (mem_le hu).2.2 (block_le hb).2.2
    rw [deep_le, RawStmt.flatMapDeep_eq, most_le]; simp only [List.forall_mem_append, List.mem_flatMap]
    refine and_congr (by unfold right; cases source? s <;> simp) ⟨fun low e ⟨b, hb, u, hu, he⟩ => ?_, fun low b hb u hu => ?_⟩
    · exact most_le.mp ((ih _ (below hb hu) u rfl).mp (low b hb u hu)) e he
    · exact (ih _ (below hb hu) u rfl).mpr (most_le.mpr fun e he => low e ⟨b, hb, u, hu, he⟩)
/-- **From an `unchecked` block to a statement of its rewritten body** the turn does not rise, if the functions in scope are the same. -/
theorem unchecked_stays (same : sc'.funs = sc.funs) (ss out : List RawStmt) (run : uncheckStmts ss = .ok out) (mem : v ∈ out) :
    Stays turn (.stmt v) sc' (turn (.stmt (.unchecked ss)) sc) := by
  have low {h : RawExpr → Nat} (keep : ∀ a b : RawExpr, a.uncheck = .ok b → h b ≤ h a) :
      deep h v ≤ deep h (.unchecked ss) := by
    refine (deep_right _ v rfl).mpr (RaisedStatementCore.uncheck_deep ?_ ss out run (fun s hs =>
      (deep_right _ s rfl).mp ((deep_le.mp (Nat.le_refl _)).2 ss (List.mem_singleton.mpr rfl) s hs)) v mem)
    intro s s' run; rw [uncheckStmts.eq_def] at run
    cases s
    case tupleDecl | tupleAssign =>
      obtain ⟨_, h, run⟩ := bind_ok run; obtain ⟨_, _, eq⟩ := bind_ok run; cases eq
      simp only [RawStmt.mapExprsM] at h; repeat' (obtain ⟨_, _, h⟩ := bind_ok h)
      cases h; simp only [right, source?, Option.toList, most]; have := keep _ _ ‹RawExpr.uncheck _ = _›; omega
    all_goals
      try cases ‹OFMode›
      all_goals
        simp only [RawStmt.mapExprsM, bind_assoc, pure_bind] at run
        first | (cases run; done) | (repeat' (obtain ⟨_, _, run⟩ := bind_ok run)); cases run; exact Nat.zero_le _
  have nest := low (h := (forks · + 1)) fun a b run => Nat.succ_le_succ (uncheck_keep forks_constructors
    (fun _ _ _ _ => ⟨Nat.zero_le _, by simp only [EntryTupleLast.forks]; omega⟩) (fun e out run => ?_) a b run)
  have kinds := low (h := kind sc) (uncheck_keep (g := kind sc) (by constructor <;> intros <;> exact Nat.le_refl _)
    (fun _ _ _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩) fun e out run => ?_)
  · have kind_eq : kind sc' = kind sc := by funext r; unfold kind settledName; rw [same]
    unfold Stays; rw [lex_iff, show turn (.stmt v) sc' = (deep (forks · + 1) v, deep (kind sc) v) by rw [← kind_eq]; rfl,
      show turn (.stmt (.unchecked ss)) sc = (deep (forks · + 1) (.unchecked ss), deep (kind sc) (.unchecked ss)) from rfl, Prod.mk.injEq]
    dsimp only; omega
  · rcases ElabHoist.foldConst_same_or_lit e out run with rfl | lit; · exact Nat.le_refl _
    have one : kind sc out ≤ 1 := by unfold kind; split <;> (try split) <;> decide
    cases e
    case call => cases run; exact Nat.le_refl _
    all_goals exact one
  · rcases ElabHoist.foldConst_same_or_lit e out run with rfl | lit; · exact Nat.le_refl _
    unfold RawExpr.isLit at lit; split at lit <;> first | exact Nat.zero_le _ | cases lit

/-! ## Where the old component does not drop -/
/-- **The families**: if `refined C` does not drop from a tuple statement with right side `e` to an emitted one, then that is the
capture of the data, or a write whose target costs what the tuple owes, or its own request costs that much. `s` is the tuple
statement after the passes. With `e` the slice form this covers what the resumed statement emits. -/
theorem ties (F : Tuple tuple) (out : Emits C s u d Ts x)
    (high : refined C (.stmt (tuple e)) sc ≤ refined C (.stmt u) sc) : u = .declMemory (.named "bytes") x (some d) ∨
      (∃ l i, l ∈ s.exprs ∧ u = .assign l (request C x d Ts i) ∧ own C sc (tuple e) ≤ RankPotential.charge C sc true l) ∨
      ∃ i, request C x d Ts i ∈ u.exprs ∧ own C sc (tuple e) ≤ weight C (request C x d Ts i) := by
  obtain ⟨ls, eq, shape⟩ := out.shape
  have high := Nat.le_trans high (FreshCallValue.refined_le _ _)
  have low : refined C (.stmt (tuple e)) sc = 4 * (1 + max (own C sc (tuple e)) 0) := by
    obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := F <;> rfl
  have le b i := charge_le (C := C) (sc := sc) (d := b) (request C x d Ts i)
  generalize own C sc (tuple e) = o at *
  cases shape <;> try simp only [potential, stmtCost, own, direct, RankPotential.nested, statementCallExprs, RawStmt.exprs,
    Option.toList, charges] at high
  case capture => exact .inl rfl
  case decl i _ | memory i _ => exact .inr (.inr ⟨i, by simp [RawStmt.exprs], by have := le false i; omega⟩)
  case write l i mem _ =>
    by_cases h : o ≤ RankPotential.charge C sc true l
    · exact .inr (.inl ⟨l, i, by rw [eq]; exact List.mem_append_left _ mem, rfl, h⟩)
    · exact .inr (.inr ⟨i, by simp [RawStmt.exprs], by have := le true i; omega⟩)
variable {e' : RawExpr} {g y : String}
private theorem encoded [FreshNames] (free : lookupBy "abi.encode" C.funs = none) (run : fnPure C Γ e = .ok e')
    (ty : rawFnTyOfExpr? C Γ e = some y) (parts : fnParts? y = some ([], [], true)) :
    fnPure C Γ (.call "abi.encode" [e]) = .ok (.call "abi.encode" [.call "bytes24" [e']]) := by
  rw [fnPure_encodeBuiltin C Γ _ _ _ (by decide) (by rw [free]; rfl), List.mapM_cons, List.mapM_nil, run, ty,
    show ("abi.encode" == "bytes.concat" || "abi.encode" == "string.concat") = false by decide]
  dsimp only [bind, Except.bind]; rw [parts]; rfl
private theorem viewed [FreshNames] (run : fnPure C Γ e = .ok e') :
    fnPure C Γ (decoding (.call sliceViewName [.name x, .num 0, e]) [.name g]) =
      .ok (decoding (.call sliceViewName [.name x, .num 0, e']) [.name g]) := by
  have no {f : String} (h : encodeBuiltin f = false) : ¬(encodeBuiltin f && (lookupBy f C.funs).isNone) = true := by simp [h]
  rw [decoding, fnPure_call_cons C Γ _ _ _ (by decide) (no (by decide)) (by decide),
    fnPure_call_cons C Γ _ _ _ (by decide) (no (by decide)) (by decide)]
  simp only [List.mapM_cons, List.mapM_nil, fnPure_tuple, fnPure_other C Γ, run]; rfl
/-- `contract C { function g() public {} }`, and the view of `b` from 0 with length `abi.encode(this.g)`. -/
def one : Contract := { vars := [], funs := [("g", { params := [], body := [] })] }
@[inherit_doc one] def gaining : RawExpr := .call sliceViewName [.name "b", .num 0, .call "abi.encode" [.field (.name "this") "g"]]
/-- **`Steady` fails at a view**: `fnPure` writes `bytes24` and the function value into the length. The leading and the
payment component tie at the declaration of `y` for the charge `raised`, and `refined C` rises. The opener returns the view as it stands. -/
theorem steady_fails [FreshNames] : let types := [RawExpr.name "uint"]; let vs := [some (RawTy.named "uint", "y")]
    let s := decoding gaining types; let sc : ElabScope := { funs := [] }
    (∃ v, inlineSliceOpen "x" (.call "#sliceDesc" [.name "b", .num 0, .call "abi.encode" [.field (.name "this") "g"]]) = .ok (v, []) ∧
      gaining = .call sliceViewName [.name v.base, v.off, v.len]) ∧ ¬ EntryStatementTupleDecode.Steady one sc types gaining ∧
    ∃ d, s.orderNamed [] = .ok s ∧ fnPure one [] s = .ok (decoding d types) ∧ ∃ u ∈ decodeDecls one "x" vs d types,
      (∀ p, val raised p u sc = val raised p (.tupleDecl vs s) sc) ∧
        refined one (.stmt (.tupleDecl vs s)) sc < refined one (.stmt u) sc := by
  obtain ⟨sel, hash⟩ : ∃ sel, fnSelector? one "g" = some sel := ⟨_, rfl⟩
  have ext : extMember? one [] (.field (.name "this") "g") = some (.env .selfAddress, "g") := rfl
  have member : fnPure one [] (.field (.name "this") "g") =
      .ok (.binop .add (.binop .mul (.env .selfAddress) (.num selShift)) (.num sel)) := by
    rw [fnPure_field_old, if_neg (by decide), ext]; simp only [hash, (fnPure_other one []).2.2.2]; rfl
  have ty : rawFnTyOfExpr? one [] (.field (.name "this") "g") = some (fnTyStr [] [] true) := by simp only [rawFnTyOfExpr?, ext]; rfl
  have flat {p} {s : RawStmt} {e : RawExpr} {sc : ElabScope} (h : Flat s) (eq : s.exprs = [e]) :
      val raised p s sc = exprPotential (same raised p sc).w e :=
    Nat.le_antisymm ((flat_iff h).mpr (by simp [eq])) ((flat_iff h).mp (Nat.le_refl _) e (by simp [eq]))
  have two := viewed (x := "b") (g := "uint") (encoded rfl member ty (fnParts?_fnTyStr true (by simp) (by simp)))
  refine ⟨⟨_, rfl, rfl⟩, fun h => ?_, _, by rfl, two, _, .head _, fun p => ?_, ?_⟩
  · have := h [] _ _ (by rfl) two rfl; revert this
    simp only [gaining, weight, weights, List.length_cons, List.length_nil]; decide
  · rw [flat ⟨rfl, rfl, rfl⟩ rfl, flat ⟨rfl, rfl, rfl⟩ rfl]; cases p <;> rfl
  · change refined one _ _ < refined one (.stmt (.decl _ _ (some _))) _
    simp only [refined, FreshCallValue.selfCall?, stmtCost, own, direct, RankPotential.nested, statementCallExprs, RawStmt.exprs,
      charges, RankPotential.charge, Option.toList, abiDecodeHeads, decoding, gaining, RawExpr.isSliceView, beq_self_eq_true, if_true]
    rw [SliceDecodeCosts.call_cost (k := 2) rfl (by decide) (by decide) (by decide),
      SliceDecodeCosts.call_cost (k := 1) rfl (by decide) (by decide) (by decide)]
    simp only [weights, weight, List.getElem!_cons_zero, List.length_cons, List.length_nil]; decide

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDecodeTupleLast.tupleDecode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tupleDecode
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDecodeTupleLast.tupleSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tupleSlice
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDecodeTupleLast.unchecked_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unchecked_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDecodeTupleLast.steady_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms steady_fails
end Solidity.ElabKnotLaws.RankClosed.EntryDecodeTupleLast
