import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRawPrelude
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementTupleDecode
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedEntry
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleCallTernary

/-!
# The side conditions of the decoding tuple statements

`tupleDecl` and `tupleAssign` certify `(…) = abi.decode(v, (T, …))` and `(…) = #sliceDecode(view, (T, …))` in every scope, at the rank
`counted`: the count `d` stands **first**, before the leading count `a` and the payment `b`. Of the charges they use `Fit` only.
* **Types**: `typed_of_read`: what `abiTyExpr?` reads is `Typed`. Not every type in an emitted request is: `unread` (`true`). So the
  comparison is for all types, under `Held`, which `Typed` types meet at `Steady` data (`held_typed`).
* **Scopes that declare `abi.decode`**: production may refuse first, as where a declaration reads its own variable or at a check of the
  targets. Otherwise it goes on to the ordinary call, also from the resumed statement. `Asks` lists what that call asks.
* **`Opens`** fails at the leading charge raised from `leadV2`: `opens_fails`, at the view `crossed` where the scope declares none of
  its names. With the count first the prelude drops at both forms and every view (`prelude`). Both take `RawOpenAgrees`.
* **Targets and tails of the slice arm** are arbitrary in `prelude`, `resumed_le` and `resume`, which takes a certificate of the resumed
  statement. The two theorems supply it for the tail `(T, …)` only.
* **The names raised by `RaisedEntry.entry`** satisfy `Raises` where one of the two decoders is undeclared, and only there
  (`raises_iff`); `entry_fit` gives `Fit` in every scope. `EntryRank.frontRank` nests the same components otherwise.

**What is left**: `RawOpenAgrees`, the output relation `WithinV2`, and at the data and at each view that the opener returns `Left`
(`Held`, `Asks`) and for an assignment `Targets` (`Light`; where `abi.decode` is declared, the writes). `Held` is not decided here at
types that are not `Typed`. `Solidity.Goals.elabKernelTotal` is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryDecodeTupleSites
open Semantics ElabV2 ElabV3 ElabAgree RankPotential
open AnyHoistV2 (WithinV2) open DecodeDeclaredSlice (leadV2 leadV2_le_one leadV2_other)
open DispatchReserve (Part Scheme scheme scheme_call value weight_le) open ElabAgree.HoistCallTailDecreases (Requests)
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt) open ElabAgree.StmtDecreases (Prepared)
open EntryRawPrelude (ahead ahead_iff nesting viewNames crossed_first crossedAt)
open EntryStatementTupleDecode (val rank same Meets Ready Raises Typed Types decoding Steady Light passes_le)
open FreshCallValue (refined selfCall?) open RaisedEntry (Raised Undeclared unwritten) open TryPushCodings (Written)
open SliceDecodeCosts (call_cost) open SliceRawBoundsReserved (crossed nodeNames) open SliceRawOpenTransfer (RawOpenAgrees)
open StatementAbiDecodeTuples (decodeDecls decodeAssigns) open StatementCasesV2 (Always) open StatementLexLift (rel_iff falls_nat_iff)
open StatementSliceTuplesGeneralOrder (PreludeDecrease ResumeDecrease resumed)

variable {C : Contract} {sc : ElabScope} {a b c d : ElabScope → String → Nat} {p : Part} {s s₂ t : RawStmt}
  {T e e₀ v v₀ view : RawExpr} {Ts Ts' args rest : List RawExpr} {x f : String} {n : Nat} {sv : SliceView} {pre : List RawStmt}
  {vs : List (Option (RawTy × String))} {tuple : RawExpr → RawStmt} {R : RawExpr → RawExpr → Prop} {Γ : ECtx}
/-- **The rank used here**: the count `d` stands first, before the leading count `a` and the payment `b`. -/
abbrev counted (C : Contract) (d a b : ElabScope → String → Nat) : Call → ElabScope → Nat × ((Nat × Nat) × Nat) :=
  ahead (value (same d .leading)) (rank a b (refined C))
/-- The call `i` is below the statement `s` in that rank, both in the scope `sc`. -/
abbrev Lower (C : Contract) (d a b : ElabScope → String → Nat) (sc : ElabScope) (s : RawStmt) (i : Call) : Prop :=
  WellFoundedRelation.rel (counted C d a b i sc) (counted C d a b (.stmt s) sc)

/-! ## The types -/
private theorem nums_typed : ∀ {as : List RawExpr} {bs : List Nat},
    (as.mapM fun | RawExpr.num n => some n | _ => none) = some bs → ∀ e ∈ as, Typed e
  | [], _, _ => nofun
  | a :: as, _, h => by
    rw [List.mapM_cons] at h; obtain ⟨_, one, h⟩ := Option.bind_eq_some_iff.mp h; obtain ⟨_, all, _⟩ := Option.bind_eq_some_iff.mp h
    cases a <;> cases one; exact List.forall_mem_cons.mpr ⟨.num _, nums_typed all⟩
private theorem pairs_typed {es : List RawExpr} : ∀ {ps}, abiEnumBelow?.pairs es = some ps → ∀ e ∈ es, Typed e := by
  fun_induction abiEnumBelow?.pairs es with
  | case1 => exact fun _ => nofun
  | case2 k n more ih =>
    intro ps h; obtain ⟨_, lit, h⟩ := Option.bind_eq_some_iff.mp h; obtain ⟨_, all, _⟩ := Option.bind_eq_some_iff.mp h
    refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨.num n, ih all⟩⟩
    unfold RawExpr.bytesLit? at lit; repeat' split at lit
    · next eq => exact .call (by simp [eq_of_beq eq]) (nums_typed lit)
    all_goals cases lit
  | case3 => nofun
/-- **A type that `abiTyExpr?` reads is `Typed`.** -/
theorem typed_of_read (T : RawExpr) (h : (abiTyExpr? T).isSome = true) : Typed T := by
  fun_induction abiTyExpr? T
  case case1 | case2 => exact .name _
  case case3 ih => rw [Option.isSome_map] at h; exact .index (ih h) (.num _)
  case case4 ih => rw [Option.isSome_map] at h; exact .call (by decide) (by simpa using ih h)
  case case5 f as _ t ps read ih =>
    unfold abiEnumBelow? at read; split at read <;> try cases read
    next f t' rest eq =>
    obtain ⟨_, enum, read⟩ := Option.bind_eq_some_iff.mp read; obtain ⟨_, all, eq'⟩ := Option.bind_eq_some_iff.mp read
    cases eq; cases eq'; unfold guard at enum; split at enum <;> cases enum
    next enum => exact .call (by simp [eq_of_beq enum]) (List.forall_mem_cons.mpr ⟨ih h, pairs_typed all⟩)
  all_goals cases h
/-- The names whose calls both passes keep. -/
private abbrev Kept (f : String) : Prop := f ∈ ["#abiArrayType", abiEnumBelowName, bytesLitName, "abi.decode"]
/-- What the two passes share, with the fuel left: they keep atoms, and enter only the parts of an index, a tuple or a `Kept` call. -/
private structure Enters (F : Nat → RawExpr → Except String RawExpr) : Prop where
  name : ∀ k x y, F k (.name x) = .ok y → y = .name x
  num : ∀ k n y, F k (.num n) = .ok y → y = .num n
  index : ∀ k a b y, F k (.index a b) = .ok y → ∃ j a' b', F j a = .ok a' ∧ F j b = .ok b' ∧ y = .index a' b'
  call : ∀ k f as y, Kept f → F k (.call f as) = .ok y → ∃ j as', as.mapM (F j) = .ok as' ∧ y = .call f as'
  tuple : ∀ k as y, F k (.tuple as) = .ok y → ∃ j as', as.mapM (F j) = .ok as' ∧ y = .tuple as'
private theorem fixed_list {F : RawExpr → Except String RawExpr} : ∀ {xs ys : List RawExpr},
    (∀ e ∈ xs, ∀ y, F e = .ok y → y = e) → xs.mapM F = .ok ys → ys = xs
  | [], _, _, h => by cases h; rfl
  | x :: xs, _, all, h => by
    rw [List.mapM_cons] at h; obtain ⟨y, one, h⟩ := bind_ok h; obtain ⟨_, two, eq⟩ := bind_ok h; cases eq
    rw [all x (.head _) y one, fixed_list (fun e he => all e (.tail _ he)) two]
private theorem Enters.typed {F} (E : Enters F) (T : Typed e) : ∀ k y, F k e = .ok y → y = e := by
  induction T with
  | name x => exact fun k => E.name k x
  | num n => exact fun k => E.num k n
  | index _ _ iha ihb =>
    intro k y h; obtain ⟨j, _, _, one, two, rfl⟩ := E.index _ _ _ _ h; rw [iha _ _ one, ihb _ _ two]
  | call mark _ ih =>
    intro k y h; obtain ⟨j, _, all, rfl⟩ := E.call _ _ _ _ (List.mem_append_left ["abi.decode"] mark) h
    rw [fixed_list (fun e he => ih e he j) all]
/-- **They keep the form of a decoding**, whatever its types are, and types that are `Typed`. -/
private theorem Enters.decoding {F} (E : Enters F) {k} (h : F k (decoding v Ts) = .ok e) :
    ∃ v' Ts', e = decoding v' Ts' ∧ (Types Ts → Ts' = Ts) := by
  obtain ⟨j, _, all, rfl⟩ := E.call _ _ _ _ (by decide) h; simp only [List.mapM_cons, List.mapM_nil] at all
  obtain ⟨v', _, all⟩ := bind_ok all; obtain ⟨_, all, eq⟩ := bind_ok all
  obtain ⟨_, two, eq'⟩ := bind_ok all; cases eq'; cases eq; obtain ⟨i, Ts', types, rfl⟩ := E.tuple _ _ _ two
  exact ⟨v', Ts', rfl, fun typed => fixed_list (fun T hT => E.typed (typed T hT) i) types⟩
private theorem order_enters (funs : List (Name × FunDecl)) :
    ∃ F, (∀ e, RawExpr.orderNamed funs e = F (RawExpr.mapMSlack + e.fuel) e) ∧ Enters F := by
  refine ⟨_, fun e => by unfold RawExpr.orderNamed RawExpr.mapM; rfl, ?_⟩
  constructor <;> intro k <;> cases k with | zero => intros; contradiction | succ k => ?_
  iterate 2 · intro _ _ h; cases h; rfl
  · intro a b y h; rw [RawExpr.mapMFuel_succ, pure_bind] at h
    obtain ⟨_, one, h⟩ := bind_ok h; obtain ⟨_, two, eq⟩ := bind_ok h; cases eq; exact ⟨k, _, _, one, two, rfl⟩
  · intro f as y kept h; have none : ModOp.ofName? f = none := by clear h; revert f; decide
    rw [RawExpr.mapMFuel_succ] at h; simp only [none, ite_self, pure_bind] at h
    obtain ⟨_, all, eq⟩ := bind_ok h; cases eq; exact ⟨k, _, all, rfl⟩
  · intro as y h; rw [RawExpr.mapMFuel_succ, pure_bind] at h; obtain ⟨_, all, eq⟩ := bind_ok h; cases eq; exact ⟨k, _, all, rfl⟩
private abbrev Flat (s : RawStmt) : Prop := ElabLoopMeasure.stmtCount s = 0 ∧ DispatchReserve.roots s = [] ∧ s.blocks = []
local notation:max "pot" c:max p:max sc:max => exprPotential (Scheme.w (same c p sc))
private theorem flat_iff (h : Flat s) : val c p s sc ≤ n ↔ ∀ e ∈ s.exprs, pot c p sc e ≤ n := by
  rw [val, value, h.1, Nat.mul_zero, Nat.add_zero, weight_le, h.2.1, h.2.2]; exact ⟨(·.1), fun h => ⟨h, Nat.zero_le _, nofun⟩⟩
private theorem atom_free : (∀ x, pot c p sc (.name x) = 0) ∧ ∀ n, pot c p sc (.num n) = 0 := by cases p <;> exact ⟨fun _ => rfl, fun _ => rfl⟩
/-- Three components that do not rise, and the last one drops, for a statement `s` that is not a call of `#callValue`. -/
private theorem lower_last (plain : selfCall? s = none) (plain' : selfCall? t = none)
    (low : ∀ c p, (c, p) ∈ [(d, Part.leading), (a, .leading), (b, .payment)] → val c p t sc ≤ val c p s sc)
    (last : stmtCost C sc t < 1 + own C sc s) : Lower C d a b sc s (.stmt t) :=
  (ahead_iff (rel_iff.mpr (.of_stays (NestedOrdinaryOutside.stays_pair_iff.mpr (.inr ⟨low a _ (by simp), low b _ (by simp)⟩))
    (by simp only [refined, plain, plain', stmtCost] at last ⊢; omega)))).mpr (low d _ (by simp))
/-- What is below a statement is below one that no component puts lower. -/
private theorem under {i : Call} {sc' : ElabScope} (h : WellFoundedRelation.rel (counted C d a b i sc') (counted C d a b (.stmt t) sc))
    (count : val d .leading t sc ≤ val d .leading s sc) (first : val a .leading t sc ≤ val a .leading s sc)
    (second : val b .payment t sc ≤ val b .payment s sc) (last : refined C (.stmt t) sc ≤ refined C (.stmt s) sc) :
    WellFoundedRelation.rel (counted C d a b i sc') (counted C d a b (.stmt s) sc) := by
  rcases Prod.lex_def.mp h with h | ⟨eq, h⟩
  · exact Prod.lex_def.mpr (.inl (Nat.lt_of_lt_of_le h count))
  · refine (ahead_iff ?_).mpr (Nat.le_trans (Nat.le_of_eq eq) count)
    simp only [val] at *; rw [rel_iff, StatementLexLift.Falls, rel_iff, falls_nat_iff, Prod.mk.injEq] at h ⊢; omega
private theorem own_cost {ls : List (Option RawExpr)} :
    hoistCost C e ≤ own C sc (.tupleDecl vs e) ∧ hoistCost C e ≤ own C sc (.tupleAssign ls e) := by
  simp only [own, direct, statementCallExprs, RawStmt.exprs, charges_append, charges, RankPotential.charge]; omega

/-! ## What the decoding arm emits, and the two tuple forms -/
/-- The request for the component `i`. -/
private abbrev request (C : Contract) (x : String) (v : RawExpr) (Ts : List RawExpr) (i : Nat) : RawExpr :=
  (abiDecodeHeads C x Ts (if v.isSliceView then v else .name x)).2 i
/-- What the arm emits: the capture, a request in a declaration, or its write to a target. -/
private inductive Emits (C : Contract) (x : String) (v : RawExpr) (Ts ls : List RawExpr) : RawStmt → Prop
  | capture : Emits C x v Ts ls (.declMemory (.named "bytes") x (some v))
  | one {t T y} (i) (h : t = .decl T y (some (request C x v Ts i)) ∨ t = .declMemory T y (some (request C x v Ts i))) :
    Emits C x v Ts ls t
  | write (l i) (h : l ∈ ls) : Emits C x v Ts ls (.assign l (request C x v Ts i))
private theorem emits {ls : List (Option RawExpr)}
    (h : t ∈ decodeDecls C x vs v Ts ∨ t ∈ decodeAssigns C x ls v Ts) : Emits C x v Ts (ls.filterMap id) t := by
  have capture (h : t ∈ if v.isSliceView then [] else [RawStmt.declMemory (.named "bytes") x (some v)]) :
      Emits C x v Ts (ls.filterMap id) t := by split at h <;> cases h <;> first | exact .capture | contradiction
  rcases h with h | h <;> rcases List.mem_append.mp h with h | h <;> try exact capture h
  · obtain ⟨⟨v', i⟩, _, eq⟩ := List.mem_filterMap.mp h; obtain ⟨⟨T, y⟩, _, eq⟩ := Option.map_eq_some_iff.mp eq
    have form (q) : (match T with
        | .named t => if dynBytesTy t || (C.structName? t).isSome then RawStmt.declMemory T y (some q) else .decl T y (some q)
        | _ => .declMemory T y (some q)) ∈ [.decl T y (some q), .declMemory T y (some q)] := by (repeat' split) <;> simp
    exact .one (T := T) (y := y) i (by simpa [← eq] using form (request C x v Ts i))
  · obtain ⟨⟨l, i⟩, mem, eq⟩ := List.mem_filterMap.mp h; obtain ⟨l, rfl, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact .write l i (List.mem_filterMap.mpr ⟨some l, List.fst_mem_of_mem_zipIdx mem, rfl⟩)
private theorem type_low (i : Nat) :
    pot c p sc Ts[i]! ≤ exprPotentials (same c p sc).w Ts ∧ weight C Ts[i]! ≤ max 1 (weights C Ts) := by
  rcases Nat.lt_or_ge i Ts.length with lt | ge
  · rw [getElem!_pos Ts i lt]
    exact ⟨argument_le _ (List.getElem_mem lt), Nat.le_trans (weight_le_weights (List.getElem_mem lt)) (Nat.le_max_right _ _)⟩
  · rw [getElem!_neg Ts i (Nat.not_lt.mpr ge)]; exact ⟨Nat.le_trans (Nat.le_of_eq (atom_free.2 _)) (Nat.zero_le _), Nat.le_max_left _ _⟩
/-- **A request costs no more than the decoding.** -/
private theorem request_low (m : Meets (c sc)) (i : Nat) : pot c p sc (request C x v Ts i) ≤ pot c p sc (decoding v Ts) := by
  have := m.component; have := (type_low (C := C) (c := c) (p := p) (sc := sc) (Ts := Ts) i).1
  simp only [request, abiDecodeHeads, decoding, exprPotential.eq_def _ (.call _ _), exprPotential.eq_def _ (.tuple _),
    exprPotentials, scheme_call, atom_free.2]
  split <;> (try rw [atom_free.1]) <;> omega
/-- What a request needs: neither the types nor a view weighs one `unit` more than `n`. -/
abbrev Low (C : Contract) (n : Nat) (v : RawExpr) (Ts : List RawExpr) : Prop :=
  weights C Ts < unit C + n ∧ (v.isSliceView = true → weight C v < unit C + n)
/-- **It weighs less** than one unit more than what bounds the types and a view. -/
private theorem request_weight (low : Low C n v Ts) (i : Nat) :
    hoistCost C (request C x v Ts i) = weight C (request C x v Ts i) ∧ weight C (request C x v Ts i) < unit C * 2 + n := by
  have := (type_low (C := C) (c := fun _ _ => 0) (p := .payment) (sc := {funs := []}) (Ts := Ts) i).2
  have := sixteen_le_unit (C := C); simp only [request, abiDecodeHeads]
  rw [call_cost (k := 1) rfl (by decide) (by decide) (by decide), call_weight_of_cost (n := 1) rfl (by decide)]
  refine ⟨rfl, ?_⟩; simp only [weights]
  split <;> simp only [weight] <;> first | (have := low.2 ‹_›; omega) | (have := low.1; omega)
/-- A tuple declaration, or an assignment to any targets. -/
inductive Form : (RawExpr → RawStmt) → Prop
  | decl (vs) : Form (.tupleDecl vs)
  | assign (ls) : Form (.tupleAssign ls)
private theorem Form.mapped {F : RawExpr → Except String RawExpr} (form : Form tuple) (run : (tuple e).mapExprsM F = .ok t) :
    ∃ tuple' e', Form tuple' ∧ t = tuple' e' ∧ F e = .ok e' := by
  cases form
  · obtain ⟨_, one, eq⟩ := bind_ok run; cases eq; exact ⟨_, _, .decl _, rfl, one⟩
  · obtain ⟨_, _, run⟩ := bind_ok run; obtain ⟨_, one, eq⟩ := bind_ok run; cases eq; exact ⟨_, _, .assign _, rfl, one⟩
/-- Statements whose own expressions are names are below every statement with that call. -/
private theorem names_lower (flat : Flat t) (names : ∀ e ∈ t.exprs, ∃ y, e = .name y) (light : stmtCost C sc t ≤ 2)
    (plain : selfCall? s = none) (plain' : selfCall? t = none) (cost : hoistCost C (decoding v Ts) ≤ own C sc s) :
    Lower C d a b sc s (.stmt t) := by
  refine lower_last plain plain' (fun c p _ => (flat_iff flat).mpr fun e he => ?_) ?_
  · obtain ⟨y, rfl⟩ := names e he; rw [atom_free.1]; exact Nat.zero_le _
  · rw [call_cost (k := 2) rfl (by decide) (by decide) (by decide), unit] at cost; omega
/-- The inequality that the resumption uses. -/
abbrev Pays (u : String → Nat) : Prop := u "abi.decode" + u sliceViewName ≤ u "#sliceDecode"
/-- **The resumed statement raises no component** where the charge `Pays`, whatever its targets and arguments are. -/
theorem resumed_le (F : Form tuple) (opened : inlineSliceOpen x view = .ok (sv, pre)) :
    (∀ c p, Pays (c sc) → val c p (resumed tuple rest sv) sc ≤ val c p (tuple (.call "#sliceDecode" (view :: rest))) sc) ∧
      refined C (.stmt (resumed tuple rest sv)) sc ≤ refined C (.stmt (tuple (.call "#sliceDecode" (view :: rest)))) sc := by
  constructor
  · intro c p pays
    have ends : pot c p sc sv.off ≤ pot c p sc view ∧ pot c p sc sv.len ≤ pot c p sc view := by
      cases p <;> first | exact SlicePayment.open_cost opened | exact SliceCodings.open_count opened
    have call : pot c p sc (.call "abi.decode" (.call sliceViewName [.name sv.base, sv.off, sv.len] :: rest)) ≤
        pot c p sc (.call "#sliceDecode" (view :: rest)) := by
      simp only [Pays, exprPotential.eq_def _ (.call _ _), exprPotentials, scheme_call, atom_free.1] at pays ⊢; omega
    have flat (e) : Flat (tuple e) := by cases F <;> exact ⟨rfl, rfl, rfl⟩
    have all := (flat_iff (c := c) (p := p) (sc := sc) (flat (.call "#sliceDecode" (view :: rest)))).mp (Nat.le_refl _)
    refine (flat_iff (flat _)).mpr ?_
    cases F <;> simp only [RawStmt.exprs, List.forall_mem_append, List.forall_mem_singleton] at all ⊢
    all_goals first | exact Nat.le_trans call all | exact ⟨all.1, Nat.le_trans call all.2⟩
  · have := SliceDecodeCosts.sliceDecode_decode (C := C) rest opened
    cases F <;> simp only [refined, selfCall?, stmtCost, own, direct, nested, statementCallExprs, RawStmt.exprs,
      charges_append, charges, RankPotential.charge] <;> omega

/-! ## The charges, and the names that `RaisedEntry.entry` raises -/
/-- The leading charge and the payment charge at these names. -/
noncomputable abbrev lead : ElabScope → String → Nat := fun sc => DispatchReserve.charge (Raised sc) 1 (leadV2 sc)
noncomputable abbrev pay : ElabScope → String → Nat :=
  fun sc => DispatchReserve.charge (Raised sc) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call)
/-- **`Raises` holds at `Raised sc` exactly where one of the two decoders is undeclared.** -/
theorem raises_iff : Raises (Raised sc) ↔ Undeclared sc "abi.decode" ∨ Undeclared sc "#sliceDecode" := by
  have coder : ¬ Written "abi.decode" ∧ ¬ Written "#sliceDecode" := ⟨unwritten rfl (by decide), unwritten rfl (by decide)⟩
  refine ⟨fun h => ?_, fun h => ⟨fun _ => RaisedEntry.raised_written, .inr ⟨?_, coder.1, by decide⟩, .inr ⟨?_, coder.2, by decide⟩,
    fun h => h.elim (by decide) (·.2.2 rfl)⟩⟩
  · simpa [Raised, RaisedEntry.partners, show "abi.decode" ≠ callValueName by decide, coder,
      show "abi.decode" ≠ sliceViewName by decide] using h.decode
  all_goals simpa [RaisedEntry.partners, or_comm] using h
/-- **`Opens` fails at `Raised sc`** for `crossed`, whose names are undeclared: what the opener declares first costs three, `crossed` two. -/
theorem opens_fails (agrees : RawOpenAgrees) (names : ∀ f ∈ viewNames, Undeclared sc f) :
    ¬ EntryStatementTupleDecode.Opens lead sc .leading crossed := by
  have one : ∀ f ∈ viewNames, lead sc f = 1 := fun f hf => by
    refine (if_pos (.inr ⟨⟨f, .head _, names f hf⟩, ?_, by revert f; decide⟩)).trans (Nat.max_eq_right (leadV2_le_one sc f))
    simp only [viewNames, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact unwritten rfl (by decide)
  simp only [viewNames, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at one
  intro all; obtain ⟨_, _, run⟩ := crossed_first agrees "t"
  have low := (flat_iff (s := crossedAt "t") ⟨rfl, rfl, rfl⟩).mp (all _ _ _ run _ (.head _)) _ (.head _); generalize lead = u at one low
  simp [value, same, scheme, crossed, SlicePayment.startAt, exprPotential, exprPotentials, OutputCodings.callWeights, one] at low
/-- **All that the theorems for both forms use of the charges**: `d` is the count, `a` the leading and `b` the payment. -/
structure Fit (d a b : ElabScope → String → Nat) : Prop where
  count : ∀ sc, EntryRawPrelude.Opens (d sc)
  ready : ∀ sc, Undeclared sc "abi.decode" → Ready a b sc ∧ Meets (d sc)
  pays : ∀ sc, ∀ u ∈ [d, a, b], Pays (u sc)
/-- **The charges fit** at the count `nesting` before the two components raised at `Raised sc`, in every scope. -/
theorem entry_fit : Fit (fun _ => nesting) lead pay where
  count _ := EntryRawPrelude.nesting_opens
  ready sc free := ⟨(raises_iff.mpr (.inl free)).ready, EntryRawPrelude.nesting_routes.2.1, by decide, by decide⟩
  pays sc u mem := by
    have zero {f} (h : f ∉ ["abi.decode", abiDecodeName, "#sliceDecode"]) (h' : f ∉ CallCodings.coders) : leadV2 sc f = 0 :=
      (leadV2_other h).trans (LeadingCount.lead_other h')
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem; rcases mem with rfl | rfl | rfl
    · show nesting _ + nesting _ ≤ nesting _; decide
    · refine (RaisedEntry.entry_slices (leadV2_le_one sc) (zero (by decide) (by decide)) ⟨?_, ?_⟩).decode
      · rw [zero (by decide) (by decide)]; exact Nat.zero_le _
      · rw [zero (f := sliceViewName) (by decide) (by decide)]; exact Nat.le_refl _
    · exact (RaisedEntry.final_conditions sc).2.2.2.1.decode

/-! ## The passes, and a type that production does not read -/
private theorem bind_run {α β : Type} {x : ElabM α} {f : α → ElabM β} {st : ECtx × Nat} {memo : CallMemo} {o}
    (h : x sc st memo = .ok o) : (x >>= f) sc st memo = f o.1.1 sc o.1.2 o.2 := by
  show (x sc st memo >>= _) = _; rw [h]; rfl
variable [FreshNames]
private theorem pure_enters (C : Contract) (Γ : ECtx) : Enters fun _ => fnPure C Γ where
  name _ x y h := by rw [(fnPure_other C Γ).2.1] at h; cases h; rfl
  num _ n y h := by rw [(fnPure_other C Γ).1] at h; cases h; rfl
  index _ a b y h := by
    rw [fnPure] at h; obtain ⟨_, one, h⟩ := bind_ok h; obtain ⟨_, two, eq⟩ := bind_ok h; cases eq; exact ⟨0, _, _, one, two, rfl⟩
  call _ f as y kept h := by
    have marks : f ≠ "abi.encodeCall" ∧ encodeBuiltin f = false ∧ f ≠ callValueName := by clear h; revert f; decide
    have h : (do pure (RawExpr.call f (← as.mapM (fnPure C Γ)))) = Except.ok y := by
      cases as; · rw [fnPure] at h <;> simp_all
      simpa [fnPure_call_cons C Γ f _ _ (by simp [marks]) (by simp [marks]) (by simp [marks])] using h
    obtain ⟨_, all, eq⟩ := bind_ok h; cases eq; exact ⟨0, _, all, rfl⟩
  tuple _ as y h := by rw [fnPure_tuple] at h; obtain ⟨_, all, eq⟩ := bind_ok h; cases eq; exact ⟨0, _, all, rfl⟩
/-- **The two passes before the decoding arm keep `abi.decode(v, (T, …))`**, and `Typed` types. -/
private theorem passes_decoding (one : (decoding v₀ Ts).orderNamed sc.funs = .ok e₀) (two : fnPure C Γ e₀ = .ok e) :
    ∃ v Ts', e = decoding v Ts' ∧ (Types Ts → Ts' = Ts) := by
  obtain ⟨F, runs, E⟩ := order_enters sc.funs; rw [runs] at one; obtain ⟨v, Ts₁, rfl, same⟩ := E.decoding one
  obtain ⟨w, Ts₂, rfl, same'⟩ := (pure_enters C Γ).decoding (k := 0) two
  exact ⟨w, Ts₂, rfl, fun types => by obtain rfl := same types; exact same' types⟩
private theorem bytes_call (h : bytesPure C Γ (.call "abi.decode" args) = .ok e) : ∃ args', e = .call "abi.decode" args' := by
  have pre : ("abi.decode".startsWith "#bytesPrefix") = false := by decide +kernel
  have ty : bytesTy? "abi.decode" = none := by
    unfold bytesTy?; rw [HoistConditional.prefix_first_ne_export _ "bytes" (by decide) (by decide)]; rfl
  have dyn : dynBytesTy "abi.decode" = false ∧ encodeBuiltin "abi.decode" = false := by decide +kernel
  rw [bytesPure_call C Γ _ _ (by decide)] at h
  simp only [pre, ty, dyn, show ("abi.decode" == "string.concat") = false by decide,
    show ("abi.decode" == "bytes.concat") = false by decide, show ("abi.decode" == "erc7201") = false by decide,
    Bool.false_and, Bool.false_eq_true, if_false, pure_bind] at h
  obtain ⟨as', _, h⟩ := bind_ok h
  (repeat' split at h) <;> first | (cases h; exact ⟨_, rfl⟩) | (obtain ⟨_, _, eq⟩ := bind_ok h; cases eq; exact ⟨_, rfl⟩)
/-- **All four passes keep the call.** -/
private theorem Form.prepared {tuple' : RawExpr → RawStmt} (F : Form tuple) (F' : Form tuple')
    (run : Prepared C sc Γ (tuple (decoding v₀ Ts)) (tuple' e)) : ∃ args, e = .call "abi.decode" args := by
  obtain ⟨_, _, _, one, two, three, four⟩ := run; obtain ⟨_, _, F, rfl, one'⟩ := F.mapped one; obtain ⟨_, _, F, rfl, two'⟩ := F.mapped two
  obtain ⟨_, _, rfl, _⟩ := passes_decoding one' two'
  obtain ⟨_, all, eq⟩ := bind_ok three; obtain ⟨_, _, F₃, rfl, three⟩ := F.mapped all; obtain ⟨_, rfl⟩ := bytes_call three
  cases F <;> cases F₃ <;> cases eq; all_goals
    obtain ⟨_, _, F₄, eq, four⟩ := Form.mapped (by constructor) four
    rw [narrowPure_call] at four; obtain ⟨_, _, eq'⟩ := bind_ok four; cases eq'
    cases F' <;> cases F₄ <;> cases eq <;> exact ⟨_, rfl⟩
private abbrev bad (T : RawTy) (x y : String) : RawStmt := .tupleDecl [some (T, y)] (decoding (.name x) [.bool true])
/-- **Production runs a list that holds a request for a type that it has not read**, over every knot `K`: at `(T y) = abi.decode(x, (true))`,
where the scope does not declare `abi.decode`. The capture of `x` comes first. `abiTyExpr?` refuses `true`, which is not `Typed`. -/
theorem unread (K : DecodeKnot C) (T : RawTy) (x y : String) (st : ECtx × Nat) (memo : CallMemo) (free : Undeclared sc "abi.decode") :
    abiTyExpr? (.bool true) = none ∧ ¬ Typed (.bool true) ∧ knotF C K (.stmt (bad T x y)) sc st memo =
      elabStmtsPWith C (fun s => K (.stmt s)) (decodeDecls C (toString (Var.fresh "mv" st.2)) [some (T, y)] (.name x) [.bool true])
        sc (st.1, st.2 + 1) memo := by
  refine ⟨abiTyExpr?_other _ nofun nofun nofun, nofun, ?_⟩
  obtain ⟨k, fuel⟩ : ∃ k, RawExpr.mapMSlack + (decoding (.name x) [.bool true]).fuel = k + 3 :=
    ⟨_, (Nat.sub_add_cancel (by simp only [RawExpr.mapMSlack]; omega)).symm⟩
  have one : (bad T x y).mapExprsM (·.orderNamed sc.funs) = .ok (bad T x y) := by
    simp only [RawStmt.mapExprsM]; unfold RawExpr.orderNamed RawExpr.mapM; rw [fuel, RawExpr.mapMFuel_succ]
    simp only [show ModOp.ofName? "abi.decode" = none by decide, ite_self, pure_bind]; rfl
  have two : (bad T x y).mapExprsM (fnPure C st.1) = .ok (bad T x y) := by
    rw [RawStmt.mapExprsM, fnPure_call_cons C _ _ _ _ (by decide) (by simp [show encodeBuiltin "abi.decode" = false by decide]) (by decide)]
    simp [fnPure_other C st.1, fnPure_tuple]; rfl
  have lift {α} {x : Except String α} {y} (h : x = .ok y) (st memo) : (ElabM.lift x) sc st memo = .ok ((y, st), memo) := by rw [h]; rfl
  have branch {q : Prop} [Decidable q] {x y : ElabM (SProg C)} {st memo} (h : q) : (if q then x else y) sc st memo = x sc st memo := by rw [if_pos h]
  have last (x : ElabM (SProg C)) (st memo) : (x >>= fun a => pure a) sc st memo = x sc st memo := by
    show (x sc st memo >>= _) = _; cases x sc st memo <;> rfl
  refine (elabStmtPClosedWith_fallback C (callBodyRec C K) sc _ (by simp) rfl st memo).trans ?_
  unfold elabStmtPWith; iterate 4 refine (bind_run (o := ((_, st), memo)) rfl).trans ?_
  refine (bind_run (lift one st memo)).trans ?_; iterate 5 refine (bind_run (o := ((_, st), memo)) rfl).trans ?_
  refine (bind_run (lift two st memo)).trans ((bind_run (o := ((_, st), memo)) rfl).trans ((branch free).trans ?_))
  refine (bind_run (o := ((Var.fresh "mv" st.2, (st.1, st.2 + 1)), memo)) rfl).trans ((branch (by simp)).trans ?_)
  iterate 2 refine (bind_run (o := ((_, (st.1, st.2 + 1)), memo)) rfl).trans ?_
  exact last _ _ _

/-! ## The decoding arm, where the scope does not declare `abi.decode` -/
/-- **What is left of the types and of a view**: after both passes they are `Low` for the written arguments. The types are arbitrary. -/
def Held (C : Contract) (sc : ElabScope) (Ts : List RawExpr) (v₀ : RawExpr) : Prop :=
  ∀ Γ r₁ v Ts', (decoding v₀ Ts).orderNamed sc.funs = .ok r₁ → fnPure C Γ r₁ = .ok (decoding v Ts') → Low C (weights C [v₀, .tuple Ts]) v Ts'
/-- **`Typed` types need `Steady` data only**, because the passes keep them. -/
theorem held_typed (types : Types Ts) (steady : Steady C sc Ts v₀) : Held C sc Ts v₀ := by
  intro Γ r₁ v Ts' one two; obtain ⟨_, _, eq, same⟩ := passes_decoding one two
  cases eq; obtain rfl := same types; refine ⟨by simp only [weights, weight, unit]; omega, fun view => ?_⟩
  have := steady Γ r₁ v one two view; simp only [weights]; omega
/-- **Every emitted statement is lower**, for `Held` arguments and targets that cost less than the statement. -/
private theorem emitted_lower {ls : List RawExpr} (r : Ready a b sc) (m : Meets (d sc)) (flat : Flat s) (flat₂ : Flat s₂)
    (plain : selfCall? s = none) (one : s.mapExprsM (·.orderNamed sc.funs) = .ok t) (two : t.mapExprsM (fnPure C Γ) = .ok s₂)
    (rhs : s₂.exprs = ls ++ [decoding v Ts']) (cost : hoistCost C (decoding v₀ Ts) ≤ own C sc s)
    (held : Low C (weights C [v₀, .tuple Ts]) v Ts') (light : ∀ l ∈ ls, charge C sc true l < own C sc s)
    {q : RawStmt} (h : Emits C x v Ts' ls q) : Lower C d a b sc s (.stmt q) := by
  have parts {c p} : ∀ e ∈ ls ++ [decoding v Ts'], pot c p sc e ≤ val c p s₂ sc := by rw [← rhs]; exact (flat_iff flat₂).mp (Nat.le_refl _)
  have call {c p} : pot c p sc (decoding v Ts') ≤ val c p s₂ sc := parts _ (by simp)
  have back {c p} (m : Meets (c sc)) : val c p s₂ sc ≤ val c p s sc := passes_le m.written flat flat₂ one two
  have meets {c p} (h : (c, p) ∈ [(d, Part.leading), (a, .leading), (b, .payment)]) : Meets (c sc) := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact m | exact r.lead | exact r.pay
  have cheap (i) := request_weight (x := x) held i
  rw [← call_cost (f := "abi.decode") (k := 2) rfl (by decide) (by decide) (by decide)] at cheap
  cases h with
  | capture =>
    have low {c p} : c sc "abi.decode" + val c p (.declMemory (.named "bytes") x (some v)) sc ≤ val c p s₂ sc := by
      have := (flat_iff (s := .declMemory (.named "bytes") x (some v)) ⟨rfl, rfl, rfl⟩).mpr
        (List.forall_mem_singleton.mpr (Nat.le_refl (pot c p sc v)))
      refine Nat.le_trans ?_ call; simp only [exprPotential.eq_def _ (.call _ _), exprPotentials, scheme_call]; omega
    have first : val a .leading (.declMemory (.named "bytes") x (some v)) sc < val a .leading s sc := by
      have := r.pos; have := Nat.le_trans low (back (p := .leading) r.lead); omega
    exact (ahead_iff (rel_iff.mpr (.inl (rel_iff.mpr (.inl first))))).mpr
      (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) low) (back m))
  | one i h =>
    have ⟨eq, lt⟩ := cheap i; rw [← eq] at lt; have lt := Nat.lt_of_lt_of_le lt cost
    rcases h with rfl | rfl <;> refine lower_last plain rfl (fun c p mem => Nat.le_trans ((flat_iff ⟨rfl, rfl, rfl⟩).mpr
      (List.forall_mem_singleton.mpr (Nat.le_trans (request_low (meets mem) i) call))) (back (meets mem))) ?_ <;>
      (generalize own C sc s = o at lt ⊢; simp only [stmtCost, own, direct, charges, RankPotential.charge, nested,
        statementCallExprs, RawStmt.exprs, Option.toList] at lt ⊢; omega)
  | write l i mem =>
    have none : selfCall? (.assign l (request C x v Ts' i)) = none := by
      cases l <;> simp [selfCall?, request, abiDecodeHeads, show abiDecodeName ≠ callValueName by decide]
    refine lower_last plain none (fun c p meet => Nat.le_trans ((flat_iff ⟨rfl, rfl, rfl⟩).mpr (List.forall_mem_cons.mpr
      ⟨parts l (by simp [mem]), List.forall_mem_singleton.mpr (Nat.le_trans (request_low (meets meet) i) call)⟩)) (back (meets meet))) ?_
    have := light l mem; have := Nat.lt_of_le_of_lt (charge_le (sc := sc) (C := C) (d := true) _) (Nat.lt_of_lt_of_le (cheap i).2 cost)
    generalize own C sc s = o at *; simp only [stmtCost, own, direct, charges, nested, statementCallExprs, RawStmt.exprs]; omega

/-! ## The ordinary call, where the scope declares `abi.decode` -/
/-- **What is left there** at the arguments that the passes give: those that are hoisted, with the outputs `R`, and the call. -/
structure Asks (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) (args : List RawExpr) (P : Call → Prop) : Prop where
  argument : ∀ e ∈ args, ∀ i, Requests C R e i → P i
  result : ∀ as, HoistCallTailDecreases.Prepared R args as → as.length ≤ args.length →
    P (.callRet "abi.decode" as none 256 true false false false)
/-- Bounds for the ordinary call: neither the decoding arm nor a dispatch through a function value applies. Production may refuse before. -/
private theorem call_bounds {ts : List (Option RawExpr)} (declared : ¬ Undeclared sc "abi.decode") (plain : selfCall? s = none)
    (cost : hoistCost C (decoding v Ts) ≤ own C sc s) (asks : Asks C R sc args (Lower C d a b sc s))
    (write : ∀ rs : List (Var × LocalTy), rs.length = ts.length →
      ∀ t r u, (some t, (r, u)) ∈ ts.zip rs → Lower C d a b sc s (.stmt (.assign t (.name (toString r))))) :
    StatementTupleCallTernary.ArmBounds C R sc ts (counted C d a b) (counted C d a b (.stmt s) sc) (.call "abi.decode" args) :=
  .call ⟨fun _ _ _ => ⟨asks.argument, fun _ _ T y x => names_lower ⟨rfl, rfl, rfl⟩ (by simp [RawStmt.exprs]) (by simp [stmtCost, own,
      direct, nested, statementCallExprs, RawStmt.exprs, charges, RankPotential.charge, hoistCost, weight]) plain rfl cost,
      asks.result, write⟩, fun _ _ _ _ eq => absurd eq (by decide), fun _ _ _ free => (declared free).elim⟩

/-! ## The slice arm and both forms -/
/-- **The prelude of both tuple forms drops at the rank with the count**, at any targets, view and arguments. -/
theorem prelude (o : ∀ sc, EntryRawPrelude.Opens (d sc)) (agrees : RawOpenAgrees) (F : Form tuple) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) : PreludeDecrease C (counted C d a b) (tuple (.call "#sliceDecode" (view :: rest))) view sc st memo :=
  have mem : ∀ e, e ∈ (tuple e).exprs := by cases F <;> simp [RawStmt.exprs]
  EntryRawPrelude.prelude_statement (h := d) o agrees (mem _) sc st memo
/-- **The resumption of both tuple forms**, from a certificate of the statement that it resumes with. -/
theorem resume (F : Form tuple) (pays : ∀ u ∈ [d, a, b], Pays (u sc)) (st : ECtx × Nat) (memo : CallMemo)
    (next : ∀ x sv pre, inlineSliceOpen x view = .ok (sv, pre) → ∀ st memo,
      StmtSelectedDecreasesAt C (counted C d a b) (resumed tuple rest sv) sc st memo) :
    ResumeDecrease C (counted C d a b) tuple view rest sc st memo := by
  intro opened mid mm run P next' nm _; obtain ⟨_, _, eq⟩ := sliceDecodeOpen_origin sc view opened ⟨_, _, _, _, run⟩
  obtain ⟨sites, trace, low⟩ := next _ _ _ eq next' nm; have ⟨le, last⟩ := resumed_le (C := C) (sc := sc) (rest := rest) F eq
  exact ⟨sites, trace, fun site mem => (Prod.lex_def.mp (low site mem)).elim (fun h => Prod.lex_def.mpr (.inl h)) fun h =>
    Prod.lex_def.mpr (.inr ⟨h.1, under h.2 (le d _ (pays d (by simp))) (le a _ (pays a (by simp))) (le b _ (pays b (by simp))) last⟩)⟩
/-- **What is left of both forms** that decode `v₀`: `Held` arguments, and `Asks` where `abi.decode` is declared. -/
structure Left (C : Contract) (R : RawExpr → RawExpr → Prop) (d a b : ElabScope → String → Nat) (tuple : RawExpr → RawStmt)
    (Ts : List RawExpr) (v₀ : RawExpr) : Prop where
  held : ∀ sc, Undeclared sc "abi.decode" → Held C sc Ts v₀
  asks : ∀ sc Γ tuple' args, ¬ Undeclared sc "abi.decode" → Form tuple' →
    Prepared C sc Γ (tuple (decoding v₀ Ts)) (tuple' (.call "abi.decode" args)) →
    Asks C R sc args (Lower C d a b sc (tuple (decoding v₀ Ts)))
/-- **What is left of the targets** of an assignment: they are `Light`, or lower as writes where `abi.decode` is declared. -/
structure Targets (C : Contract) (d a b : ElabScope → String → Nat) (ls : List (Option RawExpr)) (r : RawExpr) : Prop where
  light : ∀ sc, Undeclared sc "abi.decode" → Light C sc ls r
  write : ∀ sc Γ ls' r', ¬ Undeclared sc "abi.decode" → Prepared C sc Γ (.tupleAssign ls r) (.tupleAssign ls' r') →
    ∀ l, some l ∈ ls' → ∀ y : Var, Lower C d a b sc (.tupleAssign ls r) (.stmt (.assign l (.name (toString y))))
/-- The right sides, with the data that is decoded: their own, or the view that the opener returns. -/
inductive Decodes (Ts : List RawExpr) : RawExpr → RawExpr → Prop
  | data (v₀) : Decodes Ts (decoding v₀ Ts) v₀
  | slice {x view sv pre} (opened : inlineSliceOpen x view = .ok (sv, pre)) :
    Decodes Ts (.call "#sliceDecode" [view, .tuple Ts]) (.call sliceViewName [.name sv.base, sv.off, sv.len])
private theorem both (F : Form tuple) (fit : Fit d a b) (agrees : RawOpenAgrees)
    (he : (∃ v₀, e = decoding v₀ Ts) ∨ ∃ view, e = .call "#sliceDecode" [view, .tuple Ts])
    (all : ∀ v₀, Decodes Ts e v₀ → Always C (counted C d a b) (tuple (decoding v₀ Ts))) : Always C (counted C d a b) (tuple e) := by
  rcases he with ⟨v₀, rfl⟩ | ⟨view, rfl⟩; · exact all v₀ (.data v₀)
  have pre sc st memo := prelude (C := C) (a := a) (b := b) (view := view) (rest := [.tuple Ts]) fit.count agrees F sc st memo
  have res sc st memo := resume (C := C) (view := view) (rest := [.tuple Ts]) F (fit.pays sc) st memo
    fun _ _ _ opened st memo => all _ (.slice opened) sc st memo
  cases F; · exact StatementSliceTuplesGeneralOrder.tupleDeclSlice _ view _ pre res
  exact StatementSliceTuplesGeneralOrder.tupleAssignSlice _ view _ pre res
/-- **`(T x, …) = abi.decode(v, (T, …))` and `(T x, …) = #sliceDecode(view, (T, …))`** in every scope. -/
theorem tupleDecl (fit : Fit d a b) (agrees : RawOpenAgrees) (out : WithinV2 C R (counted C d a b)) (vs : List (Option (RawTy × String)))
    (he : (∃ v₀, e = decoding v₀ Ts) ∨ ∃ view, e = .call "#sliceDecode" [view, .tuple Ts])
    (left : ∀ v₀, Decodes Ts e v₀ → Left C R d a b (.tupleDecl vs) Ts v₀) : Always C (counted C d a b) (.tupleDecl vs e) := by
  refine both (.decl vs) fit agrees he fun v₀ data sc st memo => ?_
  have left := left v₀ data; have cost := (own_cost (C := C) (sc := sc) (vs := vs) (e := decoding v₀ Ts) (ls := [])).1
  by_cases free : Undeclared sc "abi.decode"
  · refine StatementAbiDecodeTuples.tupleDecl vs _ sc st memo (by simp) free
      (fun r₁ r₂ one two => have ⟨v, Ts', eq, _⟩ := passes_decoding one two; ⟨v, Ts', eq⟩) fun Γ r₁ v Ts' one two _ x t ht => ?_
    exact emitted_lower (Γ := Γ) (t := .tupleDecl vs r₁) (s₂ := .tupleDecl vs (decoding v Ts')) (ls := []) (fit.ready sc free).1
      (fit.ready sc free).2 ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl (by simp only [RawStmt.mapExprsM, one]; rfl)
      (by simp only [RawStmt.mapExprsM, two]; rfl) rfl cost (left.held sc free Γ r₁ v Ts' one two) (by simp) (emits (ls := []) (.inl ht))
  · refine StatementTupleCallTernary.tupleDecl out vs _ st memo rfl (fun h => (free h).elim)
      (fun _ _ T y _ => names_lower ⟨rfl, rfl, rfl⟩ (by simp [RawStmt.exprs]) ?_ rfl rfl cost) fun r' prep => ?_
    · simp [stmtCost, own, direct, nested, statementCallExprs, RawStmt.exprs, charges]
    obtain ⟨args, rfl⟩ := (Form.decl vs).prepared (.decl vs) prep
    refine call_bounds free rfl cost (left.asks sc _ _ args free (.decl vs) prep) fun rs _ t r u mem => ?_
    obtain ⟨_, _, eq⟩ := List.mem_map.mp (List.of_mem_zip mem).1; obtain ⟨⟨_, y⟩, _, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact names_lower ⟨rfl, rfl, rfl⟩ (by simp [RawStmt.exprs]) (by simp [stmtCost, own, direct, nested, statementCallExprs,
      RawStmt.exprs, charges, RankPotential.charge, hoistCost, weight]) rfl rfl cost
/-- **`(l, …) = abi.decode(v, (T, …))` and `(l, …) = #sliceDecode(view, (T, …))`** in every scope, at any targets. -/
theorem tupleAssign (fit : Fit d a b) (agrees : RawOpenAgrees) (out : WithinV2 C R (counted C d a b)) (ls : List (Option RawExpr))
    (he : (∃ v₀, e = decoding v₀ Ts) ∨ ∃ view, e = .call "#sliceDecode" [view, .tuple Ts])
    (left : ∀ v₀, Decodes Ts e v₀ → Left C R d a b (.tupleAssign ls) Ts v₀ ∧ Targets C d a b ls (decoding v₀ Ts)) :
    Always C (counted C d a b) (.tupleAssign ls e) := by
  refine both (.assign ls) fit agrees he fun v₀ data sc st memo => ?_
  have ⟨left, targets⟩ := left v₀ data; by_cases free : Undeclared sc "abi.decode"
  · refine StatementAbiDecodeTuples.tupleAssign ls _ sc st memo (by simp) free
      (fun r₁ r₂ one two => have ⟨v, Ts', eq, _⟩ := passes_decoding one two; ⟨v, Ts', eq⟩) fun Γ r₁ ls₁ ls₂ v Ts' one two _ x t ht => ?_
    obtain ⟨_, _, h⟩ := bind_ok one; obtain ⟨_, one', eq⟩ := bind_ok h; cases eq
    obtain ⟨_, _, h⟩ := bind_ok two; obtain ⟨_, two', eq⟩ := bind_ok h; cases eq
    exact emitted_lower (fit.ready sc free).1 (fit.ready sc free).2 ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl one two rfl (own_cost (vs := [])).2
      (left.held sc free Γ _ v Ts' one' two') (fun l hl => targets.light sc free Γ _ _ _ one two l (by simpa using hl))
      (emits (vs := []) (.inr ht))
  · refine StatementTupleCallTernary.tupleAssign out ls _ st memo rfl (fun h => (free h).elim) fun ls' r' prep => ?_
    obtain ⟨args, rfl⟩ := (Form.assign ls).prepared (.assign ls') prep
    exact call_bounds free rfl (own_cost (vs := [])).2 (left.asks sc _ _ args free (.assign ls') prep)
      fun rs _ t r u mem => targets.write sc _ ls' _ free prep t (List.of_mem_zip mem).1 r
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDecodeTupleSites.typed_of_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms typed_of_read
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDecodeTupleSites.unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unread
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDecodeTupleSites.held_typed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms held_typed
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDecodeTupleSites.opens_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms opens_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDecodeTupleSites.entry_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_fit
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDecodeTupleSites.tupleDecl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tupleDecl
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDecodeTupleSites.tupleAssign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tupleAssign

end Solidity.ElabKnotLaws.RankClosed.EntryDecodeTupleSites
