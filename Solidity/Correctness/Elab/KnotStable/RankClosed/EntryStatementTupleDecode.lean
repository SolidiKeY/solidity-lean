import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceRawOpenTransfer
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAbiDecodeTuples
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementSliceTuplesGeneralOrder

/-!
# Tuple statements that decode, at a rank with one charge for calls and heads

`Meets` and `Ready` list all that the comparisons use of a leading and a payment charge, which may read the scope;
`Raises.ready` gives them for `DecodeDeclaredSlice.leadV2` and the sliced loop payment, raised at the names `K`.
The last component is `refined C`. For types that are `Typed`:

* `tupleDecl`, `tupleAssign`: the arm of `abi.decode` where the scope does not declare it. The capture drops in the
  leading count, a component in `refined C`. They ask `Steady` data, and `Light` targets (`names_light`: names).
* `prelude`, `resume`, `tupleSlice`: the arm of `#sliceDecode`. Under `Opens` the leading count drops at each
  statement of the opener; what the resumed statement asks for is below the slice form (`resumed_le`).
* `emitted_roots`, `prelude_roots`: no emitted statement makes a call of its own, so no head charge enters.

**What is left**: `Steady` data, also at the result of the opener, `Opens` there, `RawOpenAgrees` for `prelude_roots`,
scopes that declare `abi.decode`, types not `Typed`, and targets not `Light` (`write_ties`), in the slice arm not names.
`Solidity.Goals.elabKernelTotal` is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementTupleDecode
open Semantics ElabV2 ElabV3 ElabAgree RankPotential
open StatementAbiDecodeTuples (decodeDecls decodeAssigns) open TryPushCodings (Written)
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt) open FreshCallValue (refined selfCall?)
open DispatchReserve (Part Scheme scheme scheme_call value roots weight_le) open LoopPayment (hoistWeights)
open DecodeDeclaredSlice (leadV2 leadV2_le_one leadV2_other) open SlicePayment (sliced)
open StatementLexLift (rel_iff falls_nat_iff) open StatementSliceTuplesGeneralOrder (PreludeDecrease ResumeDecrease resumed)

variable {C : Contract} {sc : ElabScope} {c a b : ElabScope → String → Nat} {p : Part}
  {s t : RawStmt} {d d₀ : RawExpr} {x : String} {Ts : List RawExpr} {n : Nat}

/-- **One charge for a call and for a head**, which may read the scope. -/
abbrev same (c : ElabScope → String → Nat) (p : Part) : ElabScope → Scheme := fun sc => scheme (c sc) (c sc) p
/-- The rank with a leading charge `a`, a payment charge `b` and a last component `q`. -/
abbrev rank (a b : ElabScope → String → Nat) (q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (value (same a .leading)) (value (same b .payment))) q
/-- The component `p` of a statement at the charge `c`. -/
abbrev val (c : ElabScope → String → Nat) (p : Part) (s : RawStmt) (sc : ElabScope) : Nat :=
  value (same c p) (.stmt s) sc
/-- The statement `t` is below the statement `s` in the rank with `refined C` last. -/
abbrev Below (C : Contract) (a b : ElabScope → String → Nat) (sc : ElabScope) (t s : RawStmt) : Prop :=
  WellFoundedRelation.rel (rank a b (refined C) (.stmt t) sc) (rank a b (refined C) (.stmt s) sc)

/-- **All that the comparisons ask of a charge** at one scope. -/
structure Meets (u : String → Nat) : Prop where
  written : ∀ f, Written f → u f = 0
  component : u abiDecodeName ≤ u "abi.decode"
  resume : u "abi.decode" + u sliceViewName ≤ u "#sliceDecode"
/-- Both charges meet the conditions, and the leading one counts `abi.decode`. -/
structure Ready (a b : ElabScope → String → Nat) (sc : ElabScope) : Prop where
  lead : Meets (a sc)
  pay : Meets (b sc)
  pos : 0 < a sc "abi.decode"
/-- Sufficient conditions on the raised names `K`. `DispatchReserve.Callable` leaves out both decoders. -/
structure Raises (K : String → Prop) : Prop where
  written : ∀ f, Written f → ¬ K f
  decode : K "abi.decode"
  slice : K "#sliceDecode"
  view : ¬ K sliceViewName
theorem Raises.meets {K : String → Prop} (h : Raises K) {r : Nat} {u : String → Nat} (low : ∀ f, u f ≤ r)
    (free : ∀ f, Written f → u f = 0) (view : u sliceViewName = 0) : Meets (DispatchReserve.charge K r u) := by
  have top {f} (k : K f) : DispatchReserve.charge K r u f = r := (if_pos k).trans (Nat.max_eq_right (low f))
  refine ⟨fun f w => (if_neg (h.written f w)).trans (free f w), ?_, ?_⟩
  · have := (DispatchReserve.charge_le (K := K) (r := r) u abiDecodeName).2; have := low abiDecodeName
    rw [top h.decode]; omega
  · rw [top h.decode, top h.slice, DispatchReserve.charge, if_neg h.view, view]; exact Nat.le_refl _

/-- **`leadV2` and the sliced loop payment, raised at `K` to one and to three, are ready**, also where `sc`
declares `#sliceDecode`. -/
theorem Raises.ready {K : ElabScope → String → Prop} (h : Raises (K sc)) :
    Ready (fun sc => DispatchReserve.charge (K sc) 1 (leadV2 sc))
      (fun sc => DispatchReserve.charge (K sc) 3 (sliced hoistWeights.call)) sc := by
  have free {f} (hf : f ∉ CallCodings.coders) : leadV2 sc f = 0 :=
    (leadV2_other fun hf' => hf <| (by decide : ∀ g ∈ ["abi.decode", abiDecodeName, "#sliceDecode"],
      g ∈ CallCodings.coders) f hf').trans (LeadingCount.lead_other hf)
  refine ⟨h.meets (leadV2_le_one sc) (fun f w => free (PassCodings.coding_unwritten w)) (free (by decide)),
    h.meets (fun f => ?_) (fun f w => ?_) (by decide), ?_⟩
  · simp only [sliced, hoistWeights]; repeat' split
    all_goals omega
  · by_cases ne : f = bytesLitName
    · subst ne; decide
    · exact PassPaymentCharges.sliced_free.free f w ne
  · rw [DispatchReserve.charge, if_pos h.decode]; omega

local notation "Pot" => exprPotential (Scheme.w (same c p sc))
local notation "Pots" => exprPotentials (Scheme.w (same c p sc))
/-- A statement without a loop, a call statement or a block. -/
private abbrev Flat (s : RawStmt) : Prop := ElabLoopMeasure.stmtCount s = 0 ∧ roots s = [] ∧ s.blocks = []
/-- **It costs its expressions**, whatever the heads cost. -/
private theorem flat_iff (h : Flat s) : val c p s sc ≤ n ↔ ∀ e ∈ s.exprs, Pot e ≤ n := by
  rw [val, value, h.1, Nat.mul_zero, Nat.add_zero, weight_le, h.2.1, h.2.2]
  exact ⟨(·.1), fun h => ⟨h, Nat.zero_le _, nofun⟩⟩
private theorem flat_eq (h : Flat s) : val c p s sc = Pots s.exprs := by
  have pots {es n} : Pots es ≤ n ↔ ∀ e ∈ es, Pot e ≤ n := by induction es <;> simp_all [exprPotentials, Nat.max_le]
  exact Nat.le_antisymm ((flat_iff h).mpr (pots.mp (Nat.le_refl _))) (pots.mpr ((flat_iff h).mp (Nat.le_refl _)))
private theorem mem_le (h : Flat s) {e : RawExpr} (he : e ∈ s.exprs) :
    Pot e ≤ val c p s sc := (flat_iff h).mp (Nat.le_refl _) e he
private theorem name_free : Pot (.name x) = 0 ∧ Pot (.num n) = 0 := by cases p <;> exact ⟨rfl, rfl⟩

/-! ## What the ordinary arm emits -/

/-- Meant to cover what `abiTyExpr?` reads (not proved), with an enum's keys and bounds: `uint[]` is a name. -/
inductive Typed : RawExpr → Prop
  | name (x) : Typed (.name x)
  | num (n) : Typed (.num n)
  | index {a b} (ha : Typed a) (hb : Typed b) : Typed (.index a b)
  | call {f as} (mark : f ∈ ["#abiArrayType", abiEnumBelowName, bytesLitName]) (all : ∀ e ∈ as, Typed e) :
    Typed (.call f as)
/-- All types of the decoding are such. -/
abbrev Types (Ts : List RawExpr) : Prop := ∀ T ∈ Ts, Typed T
/-- The right side `abi.decode(d, (T, …))`. -/
abbrev decoding (d : RawExpr) (Ts : List RawExpr) : RawExpr := .call "abi.decode" [d, .tuple Ts]

variable {ls : List RawExpr} {i : Nat}
/-- The request for the component `i`: `#abiDecode` of the captured data, or of the view. -/
private abbrev request (C : Contract) (x : String) (d : RawExpr) (Ts : List RawExpr) (i : Nat) : RawExpr :=
  (abiDecodeHeads C x Ts (if d.isSliceView then d else .name x)).2 i
/-- What the arm emits: the capture of the data, a declaration for a component, or a write. -/
private inductive Emits (C : Contract) (x : String) (d : RawExpr) (Ts ls : List RawExpr) : RawStmt → Prop
  | capture (h : d.isSliceView = false) : Emits C x d Ts ls (.declMemory (.named "bytes") x (some d))
  | decl (T y i) : Emits C x d Ts ls (.decl T y (some (request C x d Ts i)))
  | memory (T y i) : Emits C x d Ts ls (.declMemory T y (some (request C x d Ts i)))
  | write (l i) (h : l ∈ ls) : Emits C x d Ts ls (.assign l (request C x d Ts i))
private theorem emits_capture (h : t ∈ if d.isSliceView then [] else [RawStmt.declMemory (.named "bytes") x (some d)]) :
    Emits C x d Ts ls t := by
  split at h <;> cases h; · exact .capture (by simp_all)
  contradiction
private theorem emits_decl {vs : List (Option (RawTy × String))} (h : t ∈ decodeDecls C x vs d Ts) : Emits C x d Ts [] t := by
  rcases List.mem_append.mp h with h | h
  · exact emits_capture h
  · obtain ⟨⟨v, i⟩, _, eq⟩ := List.mem_filterMap.mp h
    obtain ⟨⟨T, y⟩, _, rfl⟩ := Option.map_eq_some_iff.mp eq
    change Emits C x d Ts [] (match (T, y) with | (T, y) => match T with
      | .named t => if dynBytesTy t || (C.structName? t).isSome
          then .declMemory T y (some (request C x d Ts i)) else .decl T y (some (request C x d Ts i))
      | _ => .declMemory T y (some (request C x d Ts i)))
    generalize eq : request C x d Ts i = q
    repeat' split
    all_goals first | exact eq ▸ .memory _ _ i | exact eq ▸ .decl _ _ i
private theorem emits_assign {ls : List (Option RawExpr)} (h : t ∈ decodeAssigns C x ls d Ts) :
    Emits C x d Ts (ls.filterMap id) t := by
  rcases List.mem_append.mp h with h | h
  · exact emits_capture h
  · obtain ⟨⟨l, i⟩, mem, eq⟩ := List.mem_filterMap.mp h
    obtain ⟨l, rfl, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact .write _ i (List.mem_filterMap.mpr ⟨some l, List.fst_mem_of_mem_zipIdx mem, rfl⟩)
private theorem Emits.flat (h : Emits C x d Ts ls t) : Flat t := by cases h <;> exact ⟨rfl, rfl, rfl⟩
/-- **No emitted statement makes a call of its own**, so no head enters a comparison of this arm. -/
theorem emitted_roots {vs : List (Option (RawTy × String))} {ls : List (Option RawExpr)}
    (h : t ∈ decodeDecls C x vs d Ts ∨ t ∈ decodeAssigns C x ls d Ts) : t.flatMapDeep roots = [] := by
  have flat : Flat t := h.elim (fun h => (emits_decl h).flat) fun h => (emits_assign h).flat
  rw [RawStmt.flatMapDeep_eq, flat.2.1, flat.2.2]; rfl
private theorem type_light (i : Nat) : Pot Ts[i]! ≤ Pots Ts ∧ weight C Ts[i]! ≤ 1 + weights C Ts := by
  induction Ts generalizing i with
  | nil => exact ⟨Nat.le_of_eq (name_free (x := "")).2, Nat.le_refl 1⟩
  | cons T Ts ih =>
    cases i with
    | zero => simp only [List.getElem!_cons_zero, exprPotentials, weights]; omega
    | succ i => have := ih i; simp only [List.getElem!_cons_succ, exprPotentials, weights]; omega
/-- **A request costs no more than the decoding.** -/
private theorem request_le (m : Meets (c sc)) : Pot (request C x d Ts i) ≤ Pot (decoding d Ts) := by
  have := m.component; have := (type_light (C := C) (c := c) (p := p) (sc := sc) (Ts := Ts) i).1
  simp only [request, abiDecodeHeads, decoding, exprPotential.eq_def _ (.call _ _), exprPotential.eq_def _ (.tuple _),
    exprPotentials, scheme_call, (name_free (x := "")).2]
  split <;> (try rw [(name_free (n := 0)).1]) <;> omega
/-- **What a request weighs**: at most one `unit`, and its data or type. -/
private theorem request_weight :
    weight C (request C x d Ts i) ≤ unit C + max (if d.isSliceView then weight C d else 1) (1 + weights C Ts) ∧
      hoistCost C (request C x d Ts i) = weight C (request C x d Ts i) := by
  have type := (type_light (C := C) (c := fun _ _ => 0) (p := .payment) (sc := {funs := []}) (Ts := Ts) i).2
  simp only [request, abiDecodeHeads]
  rw [SliceDecodeCosts.call_cost (k := 1) rfl (by decide) (by decide) (by decide),
    call_weight_of_cost (n := 1) rfl (by decide)]
  refine ⟨?_, rfl⟩; simp only [weights]
  split <;> simp only [weight] <;> omega
private theorem own_cost {vs : List (Option (RawTy × String))} {ls : List (Option RawExpr)} {e : RawExpr} :
    hoistCost C e ≤ own C sc (.tupleDecl vs e) ∧ hoistCost C e ≤ own C sc (.tupleAssign ls e) := by
  simp only [own, direct, statementCallExprs, RawStmt.exprs, charges_append, charges, RankPotential.charge]; omega

/-! ## The slice form -/

/-- A tuple declaration, or an assignment to names, as a function of its right side. -/
inductive Form : (RawExpr → RawStmt) → Prop
  | decl (vs) : Form (.tupleDecl vs)
  | assign (ls) (names : ∀ l, some l ∈ ls → ∃ y, l = .name y) : Form (.tupleAssign ls)

variable {tuple : RawExpr → RawStmt} {view e e' : RawExpr} {rest : List RawExpr} {v : SliceView}
  {pre : List RawStmt} {x : String}
private theorem Form.flat (F : Form tuple) (e) : Flat (tuple e) := by cases F <;> exact ⟨rfl, rfl, rfl⟩
private theorem Form.exprs (F : Form tuple) : ∃ ls, ∀ e, (tuple e).exprs = ls ++ [e] := by
  cases F <;> first | exact ⟨[], fun _ => rfl⟩ | exact ⟨_, fun _ => rfl⟩
private theorem Form.value_le (F : Form tuple) (h : Pot e' ≤ Pot e) :
    val c p (tuple e') sc ≤ val c p (tuple e) sc := by
  obtain ⟨ls, eq⟩ := F.exprs
  have all := (flat_iff (c := c) (p := p) (sc := sc) (F.flat e)).mp (Nat.le_refl _)
  refine (flat_iff (F.flat e')).mpr ?_
  simp only [eq, List.forall_mem_append, List.forall_mem_singleton] at all ⊢
  exact ⟨all.1, Nat.le_trans h all.2⟩
private theorem Form.refined_le (F : Form tuple) (h : hoistCost C e' ≤ hoistCost C e) :
    refined C (.stmt (tuple e')) sc ≤ refined C (.stmt (tuple e)) sc := by
  cases F <;> simp only [refined, selfCall?, stmtCost, own, direct, nested, statementCallExprs,
    RawStmt.exprs, charges_append, charges, RankPotential.charge] <;> omega

/-- **The resumed statement raises no component**: the decoder and the view pay for each other. -/
theorem resumed_le (F : Form tuple) (m : Meets (c sc)) (opened : inlineSliceOpen x view = .ok (v, pre)) :
    let s := tuple (.call "#sliceDecode" (view :: rest))
    val c p (resumed tuple rest v) sc ≤ val c p s sc ∧
      refined C (.stmt (resumed tuple rest v)) sc ≤ refined C (.stmt s) sc := by
  refine ⟨F.value_le ?_, F.refined_le (Nat.le_of_lt (SliceDecodeCosts.sliceDecode_decode rest opened))⟩
  have ends : Pot v.off ≤ Pot view ∧ Pot v.len ≤ Pot view := by
    cases p <;> first | exact SlicePayment.open_cost opened | exact SliceCodings.open_count opened
  have := m.resume
  simp only [exprPotential.eq_def _ (.call _ _), exprPotentials, scheme_call, (name_free (n := 0)).1]; omega
/-- What the leading count needs of the statements that open the view, at the result reached. -/
def Opens (c : ElabScope → String → Nat) (sc : ElabScope) (p : Part) (view : RawExpr) : Prop :=
  ∀ x v pre, inlineSliceOpen x view = .ok (v, pre) → ∀ s ∈ pre, val c p s sc ≤ value (same c p) (.hoist view) sc

/-- **The statements that open the view save the charge of `#sliceDecode`**, at a view that `Opens`. -/
theorem prelude_le (F : Form tuple) (low : Opens c sc p view) (opened : inlineSliceOpen x view = .ok (v, pre))
    (hs : s ∈ pre) : val c p s sc + c sc "#sliceDecode" ≤ val c p (tuple (.call "#sliceDecode" (view :: rest))) sc := by
  obtain ⟨ls, eq⟩ := F.exprs
  have call := mem_le (c := c) (p := p) (sc := sc) (F.flat (.call "#sliceDecode" (view :: rest)))
    (e := .call "#sliceDecode" (view :: rest)) (by rw [eq]; simp)
  have : val c p s sc ≤ Pot view := low _ _ _ opened s hs
  simp only [exprPotential, exprPotentials, scheme_call] at call
  omega
/-- **They make no call of their own**, if the partial production opener agrees with the total one. -/
theorem prelude_roots (agrees : SliceRawOpenTransfer.RawOpenAgrees)
    (opened : inlineSliceOpen x view = .ok (v, pre)) (hs : s ∈ pre) : s.flatMapDeep roots = [] := by
  rcases ElabCallHeight.inlineSliceOpen_cases x view v pre opened with ⟨_, rfl⟩ | ⟨b, i, j, rfl⟩
  · cases hs
  cases SliceOpenBoundsV2.open_writes (SliceOpenBoundsV2.flat_count fun _ => 0)
      ⟨rfl, Nat.le_refl _, rfl, Nat.le_refl _, Nat.le_refl _⟩ (.inl ⟨rfl, rfl⟩)
      (agrees _ _ _ _ _ _ opened) s hs <;> rw [RawStmt.flatMapDeep_eq] <;> rfl
/-- What is below a call is below one that no component puts lower. -/
private theorem below {i : Call} {sc' : ElabScope}
    (h : WellFoundedRelation.rel (rank a b (refined C) i sc') (rank a b (refined C) (.stmt t) sc))
    (first : val a .leading t sc ≤ val a .leading s sc) (second : val b .payment t sc ≤ val b .payment s sc)
    (last : refined C (.stmt t) sc ≤ refined C (.stmt s) sc) :
    WellFoundedRelation.rel (rank a b (refined C) i sc') (rank a b (refined C) (.stmt s) sc) := by
  simp only [val] at *
  rw [rel_iff, StatementLexLift.Falls, rel_iff, falls_nat_iff, Prod.mk.injEq] at h ⊢
  omega

/-! ## What fails -/

/-- One at the decoder names, and nothing elsewhere. -/
def raised : ElabScope → String → Nat := fun _ f => if f ∈ ["abi.decode", abiDecodeName, "#sliceDecode"] then 1 else 0
/-- `m[i + 1 + … + 1]`, with sixteen additions. -/
def heavy : RawExpr := .index (.name "m") ((List.range 16).foldl (fun e _ => .binop .add e (.num 1)) (.name "i"))

/-- **A write can tie with its assignment in all three components**: `refined` charges both for the target alone.
`decodeAssigns` is what the `abi.decode` arm of `elabStmtPWith` elaborates, at the targets after both passes. -/
theorem write_ties :
    let ls := [some heavy, some (.name "z")]; let types := [RawExpr.name "uint", .name "uint"]
    let R := rank raised raised (refined { vars := [] })
    ∃ t ∈ decodeAssigns { vars := [] } "x" ls (.name "d") types,
      R (.stmt t) { funs := [] } = R (.stmt (.tupleAssign ls (decoding (.name "d") types))) { funs := [] } := by
  refine ⟨_, .tail _ (.head _), ?_⟩
  simp only [rank, StatementLexLift.pair, flat_eq (s := .assign _ _) ⟨rfl, rfl, rfl⟩,
    flat_eq (s := .tupleAssign _ _) ⟨rfl, rfl, rfl⟩]
  decide +kernel

/-! ## The two arms -/

variable [FreshNames] {Γ : ECtx} {s₁ s₂ : RawStmt}

/-- **The two passes before the decoder arm raise neither component**, where `Written` is free. -/
theorem passes_le (free : ∀ f, Written f → c sc f = 0) (h : Flat s) (h' : Flat s₂)
    (one : s.mapExprsM (·.orderNamed sc.funs) = .ok s₁) (two : s₁.mapExprsM (fnPure C Γ) = .ok s₂) :
    val c p s₂ sc ≤ val c p s sc := by
  have pass (a b) (run : a.orderNamed sc.funs = .ok b ∨ fnPure C Γ a = .ok b) : Pot b ≤ Pot a := by
    cases p
    · have w : PassPaymentCharges.FreeWrites (c sc) := ⟨fun f k _ => free f k⟩
      open PassPaymentCharges LoopPreparationPeak in
      exact run.elim (orderNamed_keep constructors orderTerms _ _ _)
        (fnPure_keep constructors (byteCasts w) (functionTerms w) _ _)
    · have k := TryPushCodings.count_conditions (c := c sc) free
      exact run.elim (TryPushCodings.orderNamed_le k _ _ _) (TryPushCodings.fnPure_le k _ _)
  refine (flat_iff h').mpr fun y hy => ?_
  have first x hx := RawStmt.mapExprsM_own_bound _ _ s₁ one x hx (Pot) 1 0 _ (Nat.le_refl 1)
    ((flat_iff h).mp (Nat.le_refl _)) (fun a b r => by simpa using pass a b (.inl r))
  simpa using RawStmt.mapExprsM_own_bound _ s₁ _ two y hy (Pot) 1 0 _ (Nat.le_refl 1) first
    (fun a b r => by simpa using pass a b (.inr r))
omit [FreshNames] in
private theorem all_same {α : Type} {f : α → Except String α} : ∀ {xs ys : List α},
    (∀ e ∈ xs, ∀ y, f e = .ok y → y = e) → xs.mapM f = .ok ys → ys = xs
  | [], _, _, all => by cases all; rfl
  | x :: xs, _, h, all => by
    rw [List.mapM_cons] at all
    obtain ⟨y, one, rest⟩ := bind_ok all; obtain ⟨_, tail, eq⟩ := bind_ok rest; cases eq
    rw [h x (.head _) y one, all_same (fun e he => h e (.tail _ he)) tail]
omit [FreshNames] in
private theorem order_same {f : RawExpr → Except String RawExpr} (same : ∀ e, Typed e → f e = pure e) :
    ∀ k {e}, Typed e → ∀ y, RawExpr.mapMFuel f k e = .ok y → y = e
  | 0, _, _, _, h => by cases h
  | k + 1, e, T, y, h => by
    rw [RawExpr.mapMFuel_succ, same e T, pure_bind] at h
    cases T with
    | name | num => cases h; rfl
    | index ha hb =>
      obtain ⟨_, one, h⟩ := bind_ok h; obtain ⟨_, two, eq⟩ := bind_ok h; cases eq
      rw [order_same same k ha _ one, order_same same k hb _ two]
    | call _ all =>
      obtain ⟨_, one, eq⟩ := bind_ok h; cases eq; rw [all_same (fun e he => order_same same k (all e he)) one]
private theorem pure_same {e : RawExpr} (T : Typed e) : ∀ y, fnPure C Γ e = .ok y → y = e := by
  induction T with
  | name | num => intro y h; simp only [fnPure_other C Γ] at h; cases h; rfl
  | index _ _ iha ihb =>
    intro y h; rw [fnPure] at h
    obtain ⟨_, one, h⟩ := bind_ok h; obtain ⟨_, two, eq⟩ := bind_ok h; cases eq; rw [iha _ one, ihb _ two]
  | @call f as mark all ih =>
    have marks : f ≠ "abi.encodeCall" ∧ encodeBuiltin f = false ∧ f ≠ callValueName := by clear all ih; revert f; decide
    intro y h
    have h : (do pure (RawExpr.call f (← as.mapM (fnPure C Γ)))) = Except.ok y := by
      cases as; · rw [fnPure] at h <;> simp_all
      simpa [fnPure_call_cons C Γ f _ _ (by simp [marks]) (by simp [marks]) (by simp [marks])] using h
    obtain ⟨_, one, eq⟩ := bind_ok h; cases eq; rw [all_same ih one]
/-- **The passes keep `abi.decode(d, (T, …))`** with its types. -/
private theorem decoding_passes {r₁ r₂ : RawExpr} (types : Types Ts)
    (one : (decoding d₀ Ts).orderNamed sc.funs = .ok r₁) (two : fnPure C Γ r₁ = .ok r₂) : ∃ d, r₂ = decoding d Ts := by
  obtain ⟨d₁, rfl⟩ : ∃ d₁, r₁ = decoding d₁ Ts := by
    obtain ⟨k, fuel⟩ : ∃ k, RawExpr.mapMSlack + (decoding d₀ Ts).fuel = k + 1 + 1 + 1 :=
      Nat.exists_eq_add_of_le' (show 3 ≤ _ from Nat.le_trans (by decide) (Nat.le_add_right _ _))
    unfold RawExpr.orderNamed RawExpr.mapM at one; rw [fuel, RawExpr.mapMFuel_succ] at one
    simp only [show ModOp.ofName? "abi.decode" = none by decide, ite_self, pure_bind, List.mapM_cons, List.mapM_nil] at one
    rw [RawExpr.mapMFuel_succ (e := .tuple _)] at one; simp only [pure_bind] at one
    obtain ⟨_, args, eq⟩ := bind_ok one; obtain ⟨d₁, _, args⟩ := bind_ok args; obtain ⟨_, ht, eq'⟩ := bind_ok args
    obtain ⟨_, all, eq''⟩ := bind_ok ht; obtain ⟨_, last, eq₃⟩ := bind_ok all; cases eq₃; cases eq''; cases eq'; cases eq
    refine ⟨d₁, congrArg (decoding d₁) (all_same (fun T h => order_same ?_ _ (types T h)) last)⟩
    intro e T; cases T with
    | @call f as mark all =>
      have : ModOp.ofName? f = none := by clear all; revert f; decide
      simp only [this, ite_self]
    | _ => rfl
  rw [fnPure_call_cons C Γ _ _ _ (by decide)
    (by rw [show encodeBuiltin "abi.decode" = false by decide]; simp) (by decide)] at two
  obtain ⟨d, _, two⟩ := bind_ok two; simp only [List.mapM_cons, List.mapM_nil, pure_bind, fnPure_tuple] at two
  obtain ⟨_, two, eq⟩ := bind_ok two; obtain ⟨_, all, eq'⟩ := bind_ok two
  obtain ⟨_, last, eq₂⟩ := bind_ok all; cases eq₂; cases eq'; cases eq
  exact ⟨d, by rw [all_same (fun T h => pure_same (types T h)) last]⟩
/-- **Where the passes turn `d₀` into a slice view, they add less than one `unit`**; other data is captured. -/
def Steady (C : Contract) (sc : ElabScope) (Ts : List RawExpr) (d₀ : RawExpr) : Prop :=
  ∀ Γ r₁ d, (decoding d₀ Ts).orderNamed sc.funs = .ok r₁ → fnPure C Γ r₁ = .ok (decoding d Ts) →
    d.isSliceView = true → weight C d < unit C + weight C d₀
/-- **Every emitted statement is lower** than `s`, if `s` and its targets cost what the hypotheses say. -/
private theorem emitted_lower (r : Ready a b sc) (flat : Flat s) (flat₂ : Flat s₂) (plain : selfCall? s = none)
    (one : s.mapExprsM (·.orderNamed sc.funs) = .ok s₁) (two : s₁.mapExprsM (fnPure C Γ) = .ok s₂)
    (rhs : s₂.exprs = ls ++ [decoding d Ts]) (cost : hoistCost C (decoding d₀ Ts) ≤ own C sc s)
    (view : d.isSliceView = true → weight C d < unit C + weight C d₀)
    (light : ∀ l ∈ ls, charge C sc true l < own C sc s) (h : Emits C x d Ts ls t) : Below C a b sc t s := by
  have call : decoding d Ts ∈ s₂.exprs := by rw [rhs]; simp
  have low {c p} (m : Meets (c sc)) : val c p t sc ≤ val c p s sc := by
    refine Nat.le_trans ((flat_iff h.flat).mpr fun e he => ?_) (passes_le m.written flat flat₂ one two)
    have decode := mem_le (c := c) (p := p) (sc := sc) flat₂ call
    cases h with
    | capture =>
      cases List.mem_singleton.mp he
      exact Nat.le_trans (by simp only [exprPotential, exprPotentials]; omega) decode
    | decl | memory => cases List.mem_singleton.mp he; exact Nat.le_trans (request_le m) decode
    | write l i mem =>
      simp only [RawStmt.exprs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact mem_le flat₂ (by rw [rhs]; simp [mem])
      · exact Nat.le_trans (request_le m) decode
  have lower (q : refined C (.stmt t) sc < 4 * (1 + own C sc s)) : Below C a b sc t s := by
    refine rel_iff.mpr (.of_stays (NestedOrdinaryOutside.stays_pair_iff.mpr (.inr ⟨low r.lead, low r.pay⟩))
      (Nat.lt_of_lt_of_le q ?_))
    simp only [refined, plain, stmtCost]; omega
  have light' (i) : weight C (request C x d Ts i) < own C sc s := by
    refine Nat.lt_of_le_of_lt request_weight.1 (Nat.lt_of_lt_of_le ?_ cost)
    have := weight_pos (C := C) d₀; rw [SliceDecodeCosts.call_cost (k := 2) rfl (by decide) (by decide) (by decide)]
    simp only [weights, weight, unit] at view ⊢
    split <;> first | (have := view ‹_›; omega) | omega
  cases h with
  | capture =>
    have decode := mem_le (c := a) (p := .leading) (sc := sc) flat₂ call; have pos := r.pos
    have drop : val a .leading (.declMemory (.named "bytes") x (some d)) sc < val a .leading s₂ sc := by
      rw [flat_eq ⟨rfl, rfl, rfl⟩]
      simp only [RawStmt.exprs, Option.toList, exprPotential, exprPotentials, scheme_call] at decode ⊢; omega
    exact rel_iff.mpr (.inl (rel_iff.mpr (.inl (Nat.lt_of_lt_of_le drop (passes_le r.lead.written flat flat₂ one two)))))
  | decl T y i | memory T y i =>
    refine lower ?_
    have := light' i; rw [← request_weight.2] at this
    simp only [refined, selfCall?, stmtCost, own, direct, charges, RankPotential.charge, nested,
      statementCallExprs, RawStmt.exprs, Option.toList] at this ⊢; omega
  | write l i mem =>
    refine lower ?_
    have none : selfCall? (.assign l (request C x d Ts i)) = none := by
      cases l <;> simp [selfCall?, request, abiDecodeHeads, show abiDecodeName ≠ callValueName by decide]
    have := light l mem
    have := Nat.lt_of_le_of_lt (charge_le (sc := sc) (C := C) (d := true) _) (light' i)
    generalize own C sc s = o at *
    simp only [refined, none, stmtCost, own, direct, charges, nested, statementCallExprs, RawStmt.exprs] at this ⊢; omega

/-- **A tuple declaration that decodes is an arm of the rank**: production elaborates only lower statements. -/
theorem tupleDecl (vs : List (Option (RawTy × String))) (r : Ready a b sc)
    (free : sc.funs.all (·.1 != "abi.decode") = true) (types : Types Ts) (steady : Steady C sc Ts d₀)
    (st : ECtx × Nat) (memo : CallMemo) :
    StmtSelectedDecreasesAt C (rank a b (refined C)) (.tupleDecl vs (decoding d₀ Ts)) sc st memo := by
  refine StatementAbiDecodeTuples.tupleDecl vs _ sc st memo (by simp) free (fun r₁ r₂ one two => ?_)
    fun Γ r₁ d ts one two _ x t ht => ?_ <;> obtain ⟨d', eq⟩ := decoding_passes types one two
  · exact ⟨d', _, eq⟩
  · cases eq
    exact emitted_lower (Γ := Γ) (s₁ := .tupleDecl vs r₁) (s₂ := .tupleDecl vs (decoding d Ts)) (d₀ := d₀) r
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl (by simp only [RawStmt.mapExprsM, one]; rfl)
      (by simp only [RawStmt.mapExprsM, two]; rfl) rfl (own_cost (ls := [])).1 (steady Γ r₁ d one two)
      (by simp) (emits_decl ht)
/-- The targets of an assignment after both passes cost less than the assignment. -/
def Light (C : Contract) (sc : ElabScope) (ls : List (Option RawExpr)) (r : RawExpr) : Prop :=
  ∀ Γ s₁ ls₂ r₂, (RawStmt.tupleAssign ls r).mapExprsM (·.orderNamed sc.funs) = .ok s₁ →
    s₁.mapExprsM (fnPure C Γ) = .ok (.tupleAssign ls₂ r₂) →
    ∀ l, some l ∈ ls₂ → charge C sc true l < own C sc (.tupleAssign ls r)

/-- **A tuple assignment that decodes**, at `Light` targets; `write_ties` shows that the comparison can fail at others. -/
theorem tupleAssign (ls : List (Option RawExpr)) (r : Ready a b sc) (free : sc.funs.all (·.1 != "abi.decode") = true)
    (types : Types Ts) (steady : Steady C sc Ts d₀) (light : Light C sc ls (decoding d₀ Ts))
    (st : ECtx × Nat) (memo : CallMemo) :
    StmtSelectedDecreasesAt C (rank a b (refined C)) (.tupleAssign ls (decoding d₀ Ts)) sc st memo := by
  refine StatementAbiDecodeTuples.tupleAssign ls _ sc st memo (by simp) free (fun r₁ r₂ one two => ?_)
    fun Γ r₁ ls₁ ls₂ d ts one two _ x t ht => ?_
  · obtain ⟨d, rfl⟩ := decoding_passes types one two; exact ⟨d, _, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok one; obtain ⟨_, one', eq⟩ := bind_ok h; cases eq
    obtain ⟨_, _, h⟩ := bind_ok two; obtain ⟨_, two', eq⟩ := bind_ok h; cases eq
    obtain ⟨d', eq⟩ := decoding_passes types one' two'; cases eq
    exact emitted_lower (d₀ := d₀) r ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl one two rfl (own_cost (vs := [])).2
      (steady Γ _ d one' two') (fun l hl => light Γ _ _ _ one two l (by simpa using hl)) (emits_assign ht)
omit [FreshNames] in
private theorem targets_same {f : RawExpr → Except String RawExpr} (name : ∀ y, f (.name y) = .ok (.name y))
    {ys ls' : List (Option RawExpr)} (names : ∀ l, some l ∈ ls' → ∃ y, l = .name y) :
    ls'.mapM (·.mapM f) = .ok ys → ys = ls' :=
  all_same fun l hl y h => by
    cases l; · cases h; rfl
    obtain ⟨z, rfl⟩ := names _ hl; simp only [Option.mapM, name z] at h; cases h; rfl
/-- **Targets that are names are light**: the passes keep them, and they weigh one. -/
theorem names_light {ls : List (Option RawExpr)} (names : ∀ l, some l ∈ ls → ∃ y, l = .name y) :
    Light C sc ls (decoding d₀ Ts) := by
  intro Γ s₁ ls₂ r₂ one two l hl
  obtain ⟨_, all, one⟩ := bind_ok one; obtain ⟨_, _, eq⟩ := bind_ok one; cases eq
  cases targets_same (orderNamed_leaves _).2.1 names all
  obtain ⟨_, all, two⟩ := bind_ok two; obtain ⟨_, _, eq⟩ := bind_ok two; cases eq
  cases targets_same (fnPure_other C Γ).2.1 names all
  obtain ⟨y, rfl⟩ := names l hl
  refine Nat.lt_of_lt_of_le ?_ (own_cost (vs := [])).2; change 1 < hoistCost C (decoding d₀ Ts)
  rw [SliceDecodeCosts.call_cost (k := 2) rfl (by decide) (by decide) (by decide), unit]; omega

/-- **The premise `prelude` of the slice arm**: the leading count drops, whatever comes after it. -/
theorem prelude {q : Call → ElabScope → Nat} (F : Form tuple) (r : Ready a b sc) (low : Opens a sc .leading view)
    (st : ECtx × Nat) (memo : CallMemo) :
    PreludeDecrease C (rank a b q) (tuple (.call "#sliceDecode" (view :: rest))) view sc st memo :=
  fun opened _ _ run s _ _ hs => by
    obtain ⟨_, _, eq⟩ := sliceDecodeOpen_origin sc view opened ⟨_, _, _, _, run⟩
    have drop := prelude_le (rest := rest) F low eq (HoistBuiltinDecreases.decodeStmt_mem hs)
    have := r.lead.resume; have := r.pos
    exact Prod.Lex.right _ (Prod.Lex.left _ _ (Prod.Lex.left _ _
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by omega)) drop)))

/-- **The premise `resume` of the slice arm**, from the ordinary arm at each statement that it resumes with. -/
theorem resume (F : Form tuple) (r : Ready a b sc) (st : ECtx × Nat) (memo : CallMemo)
    (next : ∀ x v pre, inlineSliceOpen x view = .ok (v, pre) → ∀ st memo,
      StmtSelectedDecreasesAt C (rank a b (refined C)) (resumed tuple rest v) sc st memo) :
    ResumeDecrease C (rank a b (refined C)) tuple view rest sc st memo := by
  intro opened mid mm run P next' nm _
  obtain ⟨_, _, eq⟩ := sliceDecodeOpen_origin sc view opened ⟨_, _, _, _, run⟩
  obtain ⟨sites, trace, low⟩ := next _ _ _ eq next' nm
  have first := resumed_le (C := C) (p := .leading) (rest := rest) F r.lead eq
  have second := (resumed_le (C := C) (p := .payment) (rest := rest) F r.pay eq).1
  exact ⟨sites, trace, fun site mem => (Prod.lex_def.mp (low site mem)).elim (fun h => Prod.lex_def.mpr (.inl h))
    fun h => Prod.lex_def.mpr (.inr ⟨h.1, below h.2 first.1 second first.2⟩)⟩

/-- **What the slice arm asks where `abi.decode` is undeclared**: the charges, the types, and two facts about the opener. -/
structure Reached (C : Contract) (a b : ElabScope → String → Nat) (view : RawExpr) (Ts : List RawExpr)
    (sc : ElabScope) : Prop extends Ready a b sc where
  types : Types Ts
  opens : Opens a sc .leading view
  steady : ∀ x v pre, inlineSliceOpen x view = .ok (v, pre) →
    Steady C sc Ts (.call sliceViewName [.name v.base, v.off, v.len])

/-- **`… = #sliceDecode(view, (T, …))`, declared or assigned to names**: the two premises that `tupleDeclSlice` and `tupleAssignSlice` of
`StatementSliceTuplesGeneralOrder` take at each scope, where the scope leaves `abi.decode` to production. -/
theorem tupleSlice (F : Form tuple) (R : Reached C a b view Ts sc) (free : sc.funs.all (·.1 != "abi.decode") = true)
    (st : ECtx × Nat) (memo : CallMemo) :
    let rest := [RawExpr.tuple Ts]
    PreludeDecrease C (rank a b (refined C)) (tuple (.call "#sliceDecode" (view :: rest))) view sc st memo ∧
      ResumeDecrease C (rank a b (refined C)) tuple view rest sc st memo := by
  refine ⟨prelude F R.1 R.opens st memo, resume F R.1 st memo fun x v pre opened st memo => ?_⟩
  cases F with
  | decl vs => exact tupleDecl vs R.1 free R.types (R.steady x v pre opened) st memo
  | assign ls names => exact tupleAssign ls R.1 free R.types (R.steady x v pre opened) (names_light names) st memo

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTupleDecode.Raises.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Raises.ready
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTupleDecode.tupleSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tupleSlice

end Solidity.ElabKnotLaws.RankClosed.EntryStatementTupleDecode
