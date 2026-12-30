import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceRawOpenTransfer
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAbiDecodeTuples
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementSliceTuplesGeneralOrder

/-! The comparisons of tuple statements that decode, at a rank with one charge for calls and heads. Long draft: the
next commit cuts it to the size budget. `Solidity.Goals.elabKernelTotal` is not proved here. -/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementTupleDecode
open Semantics ElabV2 ElabV3 ElabAgree RankPotential
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt)
open DispatchReserve (Part Scheme scheme scheme_call scheme_light value roots weight_le)
open DecodeDeclaredSlice (leadV2 leadV2_le_one leadV2_other)
open FreshCallValue (refined selfCall?)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open StatementAbiDecodeTuples (decodeDecls decodeAssigns)
open StatementLexLift (rel_iff falls_nat_iff)
open StatementSliceTuplesGeneralOrder (PreludeDecrease ResumeDecrease resumed)
open TryPushCodings (Written)

variable {C : Contract} {sc : ElabScope} {c a b : ElabScope → String → Nat} {p : Part}
  {s t : RawStmt} {d d₀ : RawExpr} {x : String} {Ts : List String} {n : Nat}

/-! ## The scheme and its conditions -/

/-- **One charge for a call and for a head**, which may read the scope. -/
abbrev same (c : ElabScope → String → Nat) (p : Part) : ElabScope → Scheme :=
  fun sc => scheme (c sc) (c sc) p

/-- The rank with a leading charge `a`, a payment charge `b` and a last component `q`. -/
abbrev rank (a b : ElabScope → String → Nat) (q : Call → ElabScope → Nat) :
    Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (value (same a .leading)) (value (same b .payment))) q

/-- **All that the comparisons ask of a charge** at one scope. -/
structure Meets (u : String → Nat) : Prop where
  written : ∀ f, Written f → u f = 0
  component : u abiDecodeName ≤ u "abi.decode"
  resume : u "abi.decode" + u sliceViewName ≤ u "#sliceDecode"

/-- What the two arms need of the names that a scope raises. -/
structure Raises (K : String → Prop) : Prop where
  written : ∀ f, Written f → ¬ K f
  decode : K "abi.decode"
  slice : K "#sliceDecode"
  view : ¬ K sliceViewName

/-- **The two charges of the entry form**, `u` raised to `r` at the names of `K`: `leadV2` to one,
and the sliced loop payment to three. -/
noncomputable abbrev leads (K : ElabScope → String → Prop) (sc : ElabScope) : String → Nat :=
  DispatchReserve.charge (K sc) 1 (leadV2 sc)
@[inherit_doc leads]
noncomputable abbrev pays (K : ElabScope → String → Prop) (sc : ElabScope) : String → Nat :=
  DispatchReserve.charge (K sc) 3 (sliced hoistWeights.call)

theorem Raises.meets {K : String → Prop} (h : Raises K) {r : Nat} {u : String → Nat}
    (low : ∀ f, u f ≤ r) (free : ∀ f, Written f → u f = 0) (view : u sliceViewName = 0) :
    Meets (DispatchReserve.charge K r u) := by
  have top {f} (k : K f) : DispatchReserve.charge K r u f = r := (if_pos k).trans (Nat.max_eq_right (low f))
  refine ⟨fun f w => (if_neg (h.written f w)).trans (free f w), ?_, ?_⟩
  · have := (DispatchReserve.charge_le (K := K) (r := r) u abiDecodeName).2; have := low abiDecodeName
    rw [top h.decode]; omega
  · rw [top h.decode, top h.slice, DispatchReserve.charge, if_neg h.view, view]; exact Nat.le_refl _

/-- **Both charges meet the conditions**, also where the scope declares `#sliceDecode`. -/
theorem Raises.both {K : ElabScope → String → Prop} (h : Raises (K sc)) :
    Meets (leads K sc) ∧ Meets (pays K sc) ∧ 0 < leads K sc "abi.decode" := by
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
  · rw [leads, DispatchReserve.charge, if_pos h.decode]; omega

/-! ## Values -/

local notation "Pot" => exprPotential (Scheme.w (same c p sc))
local notation "Pots" => exprPotentials (Scheme.w (same c p sc))

/-- A statement without a loop, a call statement or a block. -/
private abbrev Flat (s : RawStmt) : Prop :=
  ElabLoopMeasure.stmtCount s = 0 ∧ roots s = [] ∧ s.blocks = []

/-- **It costs its expressions**, whatever the heads cost. -/
private theorem flat_iff (h : Flat s) :
    value (same c p) (.stmt s) sc ≤ n ↔ ∀ e ∈ s.exprs, Pot e ≤ n := by
  rw [value, h.1, Nat.mul_zero, Nat.add_zero, weight_le, h.2.1, h.2.2]
  exact ⟨(·.1), fun h => ⟨h, Nat.zero_le _, nofun⟩⟩

private theorem mem_le (h : Flat s) {e : RawExpr} (he : e ∈ s.exprs) :
    Pot e ≤ value (same c p) (.stmt s) sc := (flat_iff h).mp (Nat.le_refl _) e he

private theorem name_free : Pot (.name x) = 0 ∧ Pot (.num n) = 0 := by cases p <;> exact ⟨rfl, rfl⟩
private theorem names_free : Pot (.tuple (Ts.map .name)) = 0 := by
  have : Pots (Ts.map .name) = 0 := by
    induction Ts with
    | nil => rfl
    | cons T Ts ih => rw [List.map_cons, exprPotentials, ih, (name_free (n := 0)).1]; rfl
  rw [exprPotential, this]; cases p <;> rfl

variable [FreshNames] {Γ : ECtx} {s₁ s₂ : RawStmt}

/-- **The two passes before the decoder arm raise neither component**, where `Written` is free. -/
theorem passes_le (free : ∀ f, Written f → c sc f = 0) (h : Flat s) (h' : Flat s₂)
    (one : s.mapExprsM (·.orderNamed sc.funs) = .ok s₁)
    (two : s₁.mapExprsM (fnPure C Γ) = .ok s₂) :
    value (same c p) (.stmt s₂) sc ≤ value (same c p) (.stmt s) sc := by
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

/-! ## What the passes leave -/

/-- Neither pass that names arguments has anything to rewrite in `e`. -/
inductive Still : RawExpr → Prop
  | num (n) : Still (.num n)
  | name (x) : Still (.name x)
  | field {e} (f) (h : Still e) : Still (.field e f)
  | index {e i} (h : Still e) (hi : Still i) : Still (.index e i)
  | binop {e i} (op) (h : Still e) (hi : Still i) : Still (.binop op e i)
  | call {f as} (mod : ModOp.ofName? f = none) (h : ∀ a ∈ as, Still a) : Still (.call f as)
  | tuple {as} (h : ∀ a ∈ as, Still a) : Still (.tuple as)

omit [FreshNames] in
private theorem mapM_same {f : RawExpr → Except String RawExpr} {as : List RawExpr}
    (h : ∀ a ∈ as, f a = .ok a) : as.mapM f = .ok as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.mapM_cons, h a (.head _), ih fun b hb => h b (.tail _ hb)]; rfl

omit [FreshNames] in
/-- **`orderNamed` leaves a `Still` expression as it is.** -/
theorem Still.order {e : RawExpr} (h : Still e) (funs : List (Name × FunDecl)) :
    e.orderNamed funs = .ok e := by
  suffices ∀ F : RawExpr → Except String RawExpr, (∀ e, Still e → F e = .ok e) →
      ∀ k, e.nodes < k → e.mapMFuel F k = .ok e from
    this _ (fun e h => by cases h <;> first | rfl | (rename_i mod _; simp only [mod, ite_self]; rfl))
      _ (RawExpr.measure_nodes.fuel e)
  intro F node k fuel
  have sub {e a : RawExpr} (k) (h : a ∈ e.parts) : a.nodes < e.nodes + k :=
    Nat.lt_add_right k (RawExpr.measure_nodes.part _ _ h)
  induction h generalizing k <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt fuel
  case num | name => rw [RawExpr.mapMFuel_succ, node _ (by constructor)]; rfl
  case field e f h ih =>
    rw [RawExpr.mapMFuel_succ, node _ (.field f h)]
    simp only [bind, Except.bind, pure, Except.pure, ih _ (sub (e := .field e f) k (.head _))]
  case index e i h h' ih ih' =>
    rw [RawExpr.mapMFuel_succ, node _ (.index h h')]
    simp only [bind, Except.bind, pure, Except.pure, ih _ (sub (e := .index e i) k (.head _)),
      ih' _ (sub (e := .index e i) k (.tail _ (.head _)))]
  case binop e i op h h' ih ih' =>
    rw [RawExpr.mapMFuel_succ, node _ (.binop op h h')]
    simp only [bind, Except.bind, pure, Except.pure, ih _ (sub (e := .binop op e i) k (.head _)),
      ih' _ (sub (e := .binop op e i) k (.tail _ (.head _)))]
  case call f as mod h ih =>
    rw [RawExpr.mapMFuel_succ, node _ (.call mod h)]
    simp only [bind, Except.bind, pure, Except.pure]
    rw [mapM_same fun a ha => ih a ha _ (sub (e := .call f as) k ha)]
  case tuple as h ih =>
    rw [RawExpr.mapMFuel_succ, node _ (.tuple h)]
    simp only [bind, Except.bind, pure, Except.pure]
    rw [mapM_same fun a ha => ih a ha _ (sub (e := .tuple as) k ha)]

/-- The right side `abi.decode(d, (T, …))`, at types that are names. -/
abbrev decoding (d : RawExpr) (Ts : List String) : RawExpr :=
  .call "abi.decode" [d, .tuple (Ts.map .name)]

/-- **The passes keep `abi.decode(d, (T, …))`** with its types, and rewrite `d` alone. -/
theorem decoding_passes {r₁ r₂ : RawExpr} (one : (decoding d₀ Ts).orderNamed sc.funs = .ok r₁)
    (two : fnPure C Γ r₁ = .ok r₂) : ∃ d₁ d, r₁ = decoding d₁ Ts ∧ r₂ = decoding d Ts ∧
      fnPure C Γ d₁ = .ok d ∧ (Still d₀ → d₁ = d₀) := by
  have still (h : Still d₀) : r₁ = decoding d₀ Ts := by
    have := Still.order (.call (f := "abi.decode") (as := [d₀, .tuple (Ts.map .name)]) (by decide)
      fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact h
        · exact .tuple fun a ha => by obtain ⟨T, _, rfl⟩ := List.mem_map.mp ha; exact .name T) sc.funs
    rw [this] at one; cases one; rfl
  obtain ⟨d₁, rfl⟩ : ∃ d₁, r₁ = decoding d₁ Ts := by
    obtain ⟨k, fuel⟩ : ∃ k, RawExpr.mapMSlack + (decoding d₀ Ts).fuel = k + 1 + 1 + 1 :=
      Nat.exists_eq_add_of_le' (show 3 ≤ _ from Nat.le_trans (by decide) (Nat.le_add_right _ _))
    unfold RawExpr.orderNamed RawExpr.mapM at one
    rw [fuel, RawExpr.mapMFuel_succ] at one
    simp only [show ModOp.ofName? "abi.decode" = none by decide, ite_self, pure_bind,
      List.mapM_cons, List.mapM_nil] at one
    rw [RawExpr.mapMFuel_succ (e := .tuple _)] at one
    simp only [pure_bind] at one
    rw [mapM_same (as := Ts.map .name) fun a ha => by
      obtain ⟨T, _, rfl⟩ := List.mem_map.mp ha; rw [RawExpr.mapMFuel_succ]; rfl] at one
    obtain ⟨_, args, eq⟩ := bind_ok one
    obtain ⟨d₁, _, args⟩ := bind_ok args
    cases args; cases eq; exact ⟨d₁, rfl⟩
  rw [fnPure_call_cons C Γ _ _ _ (by decide)
    (by rw [show encodeBuiltin "abi.decode" = false by decide]; simp) (by decide)] at two
  obtain ⟨d, hd, two⟩ := bind_ok two
  simp only [List.mapM_cons, List.mapM_nil, pure_bind, fnPure_tuple] at two
  rw [mapM_same (as := Ts.map .name) fun a ha => by
    obtain ⟨T, _, rfl⟩ := List.mem_map.mp ha; exact (fnPure_other C Γ).2.1 T] at two
  cases two
  exact ⟨d₁, d, rfl, rfl, hd, fun h => by have := still h; injection this with _ h; injection h⟩

/-! ## The data that is not captured -/

/-- **Where the passes turn `d₀` into a slice view, they add less than one `unit` to its weight.**
Nothing is asked of other data, which the arm captures. -/
def Steady (C : Contract) (sc : ElabScope) (Ts : List String) (d₀ : RawExpr) : Prop :=
  ∀ Γ r₁ d, (decoding d₀ Ts).orderNamed sc.funs = .ok r₁ → fnPure C Γ r₁ = .ok (decoding d Ts) →
    d.isSliceView = true → weight C d < unit C + weight C d₀

omit [FreshNames] in
private theorem atom_still {e : RawExpr} (h : ElabSliceOpen.BoundAtom e) : Still e := by
  unfold ElabSliceOpen.BoundAtom at h
  split at h <;> first | exact .num _ | exact .name _ | exact .field _ (.name _) | cases h

/-- What `fnPure` makes of a bound of an opened slice weighs less than one `unit`. -/
private theorem atom_pure {e e' : RawExpr} (h : ElabSliceOpen.BoundAtom e)
    (run : fnPure C Γ e = .ok e') : weight C e' ≤ 13 := by
  have name (x) : fnPure C Γ (.name x) = .ok (.name x) := (fnPure_other C Γ).2.1 x
  unfold ElabSliceOpen.BoundAtom at h
  split at h
  · rw [(fnPure_other C Γ).1] at run; cases run; simp [weight]
  · rw [name] at run; cases run; simp [weight]
  · rename_i x f
    have recv {r g} (h : extMember? C Γ (.field (.name x) f) = some (r, g)) {r' : RawExpr}
        (out : fnPure C Γ r = .ok r') : weight C r' = 1 := by
      unfold extMember? extRecv? at h
      repeat' split at h
      all_goals simp only [Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq,
        reduceCtorEq] at h
      all_goals
        obtain ⟨rfl, _⟩ := h
        first | cases ‹RawExpr.field _ _ = RawExpr.field _ _› | skip
        all_goals first | rw [name] at out | rw [(fnPure_other C Γ).2.2.2] at out
        all_goals cases out; rfl
    rw [fnPure_field_old] at run
    have no : extMember? C Γ (.name x) = none := rfl
    simp only [no, name, pure_bind] at run
    repeat' split at run
    all_goals first
      | (cases run; done)
      | (obtain ⟨r', hr, run⟩ := bind_ok run
         cases run
         simp [weight, binary, BinOp.shortCircuits, recv ‹_› hr]; done)
      | (cases run; simp [weight, binary, BinOp.shortCircuits]; done)
      | skip
  · cases h

/-- **The view that the slice form resumes with is steady**, if its two bounds are atoms: opening
`#sliceRaw` guarantees that (`ElabSliceOpen.inlineSliceOpen_raw_atoms`). -/
theorem steady_view {v : SliceView} (off : ElabSliceOpen.BoundAtom v.off)
    (fin : ElabSliceOpen.BoundAtom v.fin) :
    Steady C sc Ts (.call sliceViewName [.name v.base, v.off, v.len]) := by
  intro Γ r₁ d one two _
  obtain ⟨d₁, d', rfl, eq, run, same⟩ := decoding_passes one two
  cases eq
  have len {e'} (run : fnPure C Γ v.len = .ok e') :
      weight C e' < unit C + weight C v.len := by
    unfold SliceView.len sliceSub at run ⊢
    split at run
    · have := atom_pure fin run; unfold unit; omega
    · rw [(fnPure_other C Γ).1] at run; cases run; simp [weight, unit]
    · rw [fnPure_binop] at run
      obtain ⟨f, hf, run⟩ := bind_ok run
      obtain ⟨o, ho, run⟩ := bind_ok run
      cases run
      have := atom_pure fin hf
      have := atom_pure off ho
      simp only [weight, binary, BinOp.shortCircuits, unit]; simp; omega
  have (run : fnPure C Γ (.call sliceViewName [.name v.base, v.off, v.len]) = .ok d) : ∃ o l,
      fnPure C Γ v.off = .ok o ∧ fnPure C Γ v.len = .ok l ∧
        d = .call sliceViewName [.name v.base, o, l] := by
    rw [fnPure_call_cons C Γ _ _ _ (by decide)
      (by rw [show encodeBuiltin sliceViewName = false by decide]; simp) (by decide),
      (fnPure_other C Γ).2.1] at run
    obtain ⟨_, hb, run⟩ := bind_ok run
    cases hb
    simp only [List.mapM_cons, List.mapM_nil, pure_bind] at run
    obtain ⟨_, args, eq⟩ := bind_ok run
    obtain ⟨o, ho, args⟩ := bind_ok args
    obtain ⟨_, args, eq'⟩ := bind_ok args
    obtain ⟨l, hl, args⟩ := bind_ok args
    cases args; cases eq'; cases eq; exact ⟨o, l, ho, hl, rfl⟩
  have still : Still (.call sliceViewName [.name v.base, v.off, v.len]) := by
    refine .call (by decide) fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact .name _
    · exact atom_still off
    · unfold SliceView.len sliceSub
      split <;> first
        | exact atom_still fin | exact .num _ | exact .binop _ (atom_still fin) (atom_still off)
  rw [same still] at run
  obtain ⟨o, l, ho, hl, rfl⟩ := this run
  have := atom_pure off ho
  have := len hl
  rw [call_weight_of_cost (n := 1) rfl (by decide), call_weight_of_cost (n := 1) rfl (by decide)]
  simp only [weights, weight, unit] at *
  omega

/-! ## The ordinary arm -/

section Emitted
variable {ls : List RawExpr} {i : Nat}

/-- The request for the component `i`: `#abiDecode` of the captured data, or of the view. -/
private abbrev request (C : Contract) (x : String) (d : RawExpr) (Ts : List String) (i : Nat) :
    RawExpr :=
  (abiDecodeHeads C x (Ts.map .name) (if d.isSliceView then d else .name x)).2 i

/-- What the arm emits: the capture of the data, a declaration for a component, or a write. -/
private inductive Emits (C : Contract) (x : String) (d : RawExpr) (Ts : List String)
    (ls : List RawExpr) : RawStmt → Prop
  | capture (h : d.isSliceView = false) : Emits C x d Ts ls (.declMemory (.named "bytes") x (some d))
  | decl (T y i) : Emits C x d Ts ls (.decl T y (some (request C x d Ts i)))
  | memory (T y i) : Emits C x d Ts ls (.declMemory T y (some (request C x d Ts i)))
  | write (l i) (h : l ∈ ls) : Emits C x d Ts ls (.assign l (request C x d Ts i))

omit [FreshNames] in
private theorem emits_decl {vs : List (Option (RawTy × String))}
    (h : t ∈ decodeDecls C x vs d (Ts.map .name)) : Emits C x d Ts [] t := by
  rcases List.mem_append.mp h with h | h
  · change t ∈ (if d.isSliceView then _ else _) at h
    split at h
    · cases h
    · cases List.mem_singleton.mp h; exact .capture (by simp_all)
  · obtain ⟨⟨v, i⟩, _, eq⟩ := List.mem_filterMap.mp h
    obtain ⟨⟨T, y⟩, _, rfl⟩ := Option.map_eq_some_iff.mp eq
    change Emits C x d Ts [] (match (T, y) with | (T, y) => match T with
      | .named t => if dynBytesTy t || (C.structName? t).isSome
          then .declMemory T y (some (request C x d Ts i)) else .decl T y (some (request C x d Ts i))
      | _ => .declMemory T y (some (request C x d Ts i)))
    generalize eq : request C x d Ts i = q
    repeat' split
    all_goals first | exact eq ▸ .memory _ _ i | exact eq ▸ .decl _ _ i

omit [FreshNames] in
private theorem emits_assign {ls : List (Option RawExpr)}
    (h : t ∈ decodeAssigns C x ls d (Ts.map .name)) : Emits C x d Ts (ls.filterMap id) t := by
  rcases List.mem_append.mp h with h | h
  · change t ∈ (if d.isSliceView then _ else _) at h
    split at h
    · cases h
    · cases List.mem_singleton.mp h; exact .capture (by simp_all)
  · obtain ⟨⟨l, i⟩, mem, eq⟩ := List.mem_filterMap.mp h
    obtain ⟨l, rfl, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact .write _ i (List.mem_filterMap.mpr ⟨some l, List.fst_mem_of_mem_zipIdx mem, rfl⟩)

omit [FreshNames] in
private theorem Emits.flat (h : Emits C x d Ts ls t) : Flat t := by cases h <;> exact ⟨rfl, rfl, rfl⟩

omit [FreshNames] in
/-- **No emitted statement makes a call of its own**, so no head enters a comparison of this arm. -/
theorem emitted_roots {vs : List (Option (RawTy × String))} {ls : List (Option RawExpr)}
    (h : t ∈ decodeDecls C x vs d (Ts.map .name) ∨ t ∈ decodeAssigns C x ls d (Ts.map .name)) :
    t.flatMapDeep roots = [] := by
  have flat : Flat t := h.elim (fun h => (emits_decl h).flat) fun h => (emits_assign h).flat
  rw [RawStmt.flatMapDeep_eq, flat.2.1, flat.2.2]; rfl

omit [FreshNames] in
private theorem type_light (i : Nat) : Pot (Ts.map RawExpr.name)[i]! = 0 ∧
    weight C (Ts.map RawExpr.name)[i]! = 1 := by
  by_cases h : i < (Ts.map RawExpr.name).length
  · rw [getElem!_pos _ i h, List.getElem_map]; exact ⟨(name_free (n := 0)).1, rfl⟩
  · rw [getElem!_neg _ i h]; exact ⟨(name_free (x := "")).2, rfl⟩

omit [FreshNames] in
/-- **A request costs no more than the decoding.** -/
private theorem request_le (m : Meets (c sc)) : Pot (request C x d Ts i) ≤ Pot (decoding d Ts) := by
  have type := (type_light (C := C) (c := c) (p := p) (sc := sc) (Ts := Ts) i).1
  have := m.component
  have types := names_free (c := c) (p := p) (sc := sc) (Ts := Ts)
  have free (n) := name_free (c := c) (p := p) (sc := sc) (x := x) (n := n)
  simp only [request, abiDecodeHeads, decoding, exprPotential.eq_def _ (.call _ _), exprPotentials,
    scheme_call, type, types, fun n => (free n).2]
  split <;> (try rw [(free 0).1]) <;> omega

omit [FreshNames] in
/-- **What a request weighs**: one `unit`, and the view if the data is one. -/
private theorem request_weight : weight C (request C x d Ts i) =
      unit C + max (if d.isSliceView then weight C d else 1) 1 ∧
    hoistCost C (request C x d Ts i) = weight C (request C x d Ts i) := by
  have type := (type_light (C := C) (c := fun _ _ => 0) (p := .payment) (sc := {funs := []}) (Ts := Ts) i).2
  simp only [request, abiDecodeHeads]
  rw [SliceDecodeCosts.call_cost (k := 1) rfl (by decide) (by decide) (by decide),
    call_weight_of_cost (n := 1) rfl (by decide)]
  refine ⟨?_, rfl⟩
  simp only [weights, type]
  split <;> simp only [weight] <;> omega

/-- **Every emitted statement is lower**, from a statement `s` that costs at least the decoding, if
each target after the passes costs less than `s`. -/
private theorem emitted_lower (m : Meets (a sc)) (m' : Meets (b sc)) (pos : 0 < a sc "abi.decode")
    (flat : Flat s) (flat₂ : Flat s₂) (plain : selfCall? s = none)
    (one : s.mapExprsM (·.orderNamed sc.funs) = .ok s₁) (two : s₁.mapExprsM (fnPure C Γ) = .ok s₂)
    (rhs : s₂.exprs = ls ++ [decoding d Ts]) (cost : hoistCost C (decoding d₀ Ts) ≤ own C sc s)
    (view : d.isSliceView = true → weight C d < unit C + weight C d₀)
    (light : ∀ l ∈ ls, charge C sc true l < own C sc s) (h : Emits C x d Ts ls t) :
    WellFoundedRelation.rel (rank a b (refined C) (.stmt t) sc) (rank a b (refined C) (.stmt s) sc) := by
  have call : decoding d Ts ∈ s₂.exprs := by rw [rhs]; simp
  have low {c p} (m : Meets (c sc)) :
      value (same c p) (.stmt t) sc ≤ value (same c p) (.stmt s₂) sc := by
    refine (flat_iff h.flat).mpr fun e he => ?_
    have decode := mem_le (c := c) (p := p) (sc := sc) flat₂ call
    cases h with
    | capture =>
      cases List.mem_singleton.mp he
      refine Nat.le_trans ?_ decode
      simp only [exprPotential, exprPotentials]; omega
    | decl | memory => cases List.mem_singleton.mp he; exact Nat.le_trans (request_le m) decode
    | write l i mem =>
      simp only [RawStmt.exprs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact mem_le flat₂ (by rw [rhs]; simp [mem])
      · exact Nat.le_trans (request_le m) decode
  have first := passes_le (c := a) (p := .leading) m.written flat flat₂ one two
  have second := passes_le (c := b) (p := .payment) m'.written flat flat₂ one two
  have lower (q : refined C (.stmt t) sc < refined C (.stmt s) sc) :
      WellFoundedRelation.rel (rank a b (refined C) (.stmt t) sc)
        (rank a b (refined C) (.stmt s) sc) :=
    rel_iff.mpr (.of_stays (NestedOrdinaryOutside.stays_pair_iff.mpr
      (.inr ⟨Nat.le_trans (low m) first, Nat.le_trans (low m') second⟩)) q)
  have top : 4 * (1 + own C sc s) ≤ refined C (.stmt s) sc := by
    simp only [refined, plain, stmtCost]; omega
  have light' (i) : weight C (request C x d Ts i) < own C sc s ∧
      hoistCost C (request C x d Ts i) < own C sc s := by
    rw [request_weight.2, request_weight.1]
    refine (and_self_iff).mpr (Nat.lt_of_lt_of_le ?_ cost)
    rw [SliceDecodeCosts.call_cost (k := 2) rfl (by decide) (by decide) (by decide)]
    have := weight_pos (C := C) d₀
    simp only [weights, weight, unit] at view ⊢
    split <;> first | (have := view ‹_›; omega) | omega
  generalize own C sc s = o at *
  cases h with
  | capture =>
    refine rel_iff.mpr (.inl (rel_iff.mpr (.inl (Nat.lt_of_lt_of_le ?_ first))))
    have decode := mem_le (c := a) (p := .leading) (sc := sc) flat₂ call
    have := (flat_iff (c := a) (p := .leading) (sc := sc) (s := .declMemory (.named "bytes") x (some d))
      (n := exprPotential (same a .leading sc).w d) ⟨rfl, rfl, rfl⟩).mpr
      fun e he => by cases List.mem_singleton.mp he; exact Nat.le_refl _
    simp only [exprPotential, exprPotentials, scheme_call] at decode
    exact Nat.lt_of_le_of_lt this (by omega)
  | decl T y i | memory T y i =>
    refine lower (Nat.lt_of_lt_of_le ?_ top)
    have := (light' i).2
    simp only [refined, selfCall?, stmtCost, own, direct, charges, RankPotential.charge, nested,
      statementCallExprs, RawStmt.exprs, Option.toList] at this ⊢
    omega
  | write l i mem =>
    refine lower (Nat.lt_of_lt_of_le ?_ top)
    have none : selfCall? (.assign l (request C x d Ts i)) = none := by
      cases l <;> simp [selfCall?, request, abiDecodeHeads, show abiDecodeName ≠ callValueName by decide]
    have := light l mem
    have := Nat.lt_of_le_of_lt (charge_le (sc := sc) (C := C) (d := true) _) (light' i).1
    simp only [refined, none, stmtCost, own, direct, charges, nested, statementCallExprs, RawStmt.exprs] at this ⊢
    omega

end Emitted

omit [FreshNames] in
private theorem own_cost {vs : List (Option (RawTy × String))} {ls : List (Option RawExpr)}
    {e : RawExpr} : hoistCost C e ≤ own C sc (.tupleDecl vs e) ∧
      hoistCost C e ≤ own C sc (.tupleAssign ls e) := by
  simp only [own, direct, statementCallExprs, RawStmt.exprs, charges_append, charges,
    RankPotential.charge]
  omega

/-- **A tuple declaration that decodes is an arm of the rank**: it drops from
`(T y, …) = abi.decode(d₀, (T, …))` to every statement that production elaborates for it. -/
theorem tupleDecl (vs : List (Option (RawTy × String))) (m : Meets (a sc)) (m' : Meets (b sc))
    (pos : 0 < a sc "abi.decode") (free : sc.funs.all (·.1 != "abi.decode") = true)
    (steady : Steady C sc Ts d₀) (st : ECtx × Nat) (memo : CallMemo) :
    StmtSelectedDecreasesAt C (rank a b (refined C)) (.tupleDecl vs (decoding d₀ Ts)) sc st memo := by
  refine StatementAbiDecodeTuples.tupleDecl vs _ sc st memo (by simp) free
    (fun r₁ r₂ one two => ?_) fun Γ r₁ d ts one two _ x t ht => ?_
  · obtain ⟨_, d, _, rfl, _⟩ := decoding_passes one two; exact ⟨d, _, rfl⟩
  · obtain ⟨_, d', _, eq, _⟩ := decoding_passes one two
    cases eq
    refine emitted_lower (Γ := Γ) (s₁ := .tupleDecl vs r₁) (s₂ := .tupleDecl vs (decoding d Ts))
      (d₀ := d₀) m m' pos ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ?_ ?_ rfl ?_ (steady Γ r₁ d one two)
      (by simp) (emits_decl ht)
    · simp only [RawStmt.mapExprsM, one]; rfl
    · simp only [RawStmt.mapExprsM, two]; rfl
    · exact (own_cost (ls := [])).1

/-- The targets of an assignment after both passes cost less than the assignment. -/
def Light (C : Contract) (sc : ElabScope) (ls : List (Option RawExpr)) (r : RawExpr) : Prop :=
  ∀ Γ s₁ ls₂ r₂, (RawStmt.tupleAssign ls r).mapExprsM (·.orderNamed sc.funs) = .ok s₁ →
    s₁.mapExprsM (fnPure C Γ) = .ok (.tupleAssign ls₂ r₂) →
    ∀ l, some l ∈ ls₂ → charge C sc true l < own C sc (.tupleAssign ls r)

/-- **A tuple assignment that decodes**, where the targets are `Light`: `write_ties` shows that this
premise cannot be dropped. -/
theorem tupleAssign (ls : List (Option RawExpr)) (m : Meets (a sc)) (m' : Meets (b sc))
    (pos : 0 < a sc "abi.decode") (free : sc.funs.all (·.1 != "abi.decode") = true)
    (steady : Steady C sc Ts d₀) (light : Light C sc ls (decoding d₀ Ts)) (st : ECtx × Nat)
    (memo : CallMemo) : StmtSelectedDecreasesAt C (rank a b (refined C))
      (.tupleAssign ls (decoding d₀ Ts)) sc st memo := by
  refine StatementAbiDecodeTuples.tupleAssign ls _ sc st memo (by simp) free
    (fun r₁ r₂ one two => ?_) fun Γ r₁ ls₁ ls₂ d ts one two _ x t ht => ?_
  · obtain ⟨_, d, _, rfl, _⟩ := decoding_passes one two; exact ⟨d, _, rfl⟩
  · have right {f} {ls ls' : List (Option RawExpr)} {r r'}
        (h : (RawStmt.tupleAssign ls r).mapExprsM f = Except.ok (ε := String) (.tupleAssign ls' r')) :
        f r = .ok r' := by
      obtain ⟨_, _, h⟩ := bind_ok h; obtain ⟨_, h', eq⟩ := bind_ok h; cases eq; exact h'
    obtain ⟨_, d', _, eq, _⟩ := decoding_passes (right one) (right two)
    cases eq
    exact emitted_lower (d₀ := d₀) m m' pos ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl one two rfl (own_cost (vs := [])).2
      (steady Γ r₁ d (right one) (right two))
      (fun l hl => light Γ _ _ _ one two l (by simpa using hl)) (emits_assign ht)

/-- **Targets that are names are light**: the passes keep them, and they weigh one. -/
theorem names_light {ls : List (Option RawExpr)} (names : ∀ l, some l ∈ ls → ∃ y, l = .name y) :
    Light C sc ls (decoding d₀ Ts) := by
  have keep {f : RawExpr → Except String RawExpr} (name : ∀ y, f (.name y) = .ok (.name y))
      {r ls' r'} (h : (RawStmt.tupleAssign ls r).mapExprsM f = .ok (.tupleAssign ls' r')) :
      ls' = ls := by
    obtain ⟨_, all, h⟩ := bind_ok h
    obtain ⟨_, _, eq⟩ := bind_ok h
    cases eq
    have same : ∀ {xs : List (Option RawExpr)}, (∀ l, some l ∈ xs → ∃ y, l = .name y) →
        xs.mapM (·.mapM f) = .ok xs := by
      intro xs h
      induction xs with
      | nil => rfl
      | cons o xs ih =>
        rw [List.mapM_cons, ih fun l hl => h l (.tail _ hl)]
        cases o with
        | none => rfl
        | some l => obtain ⟨y, rfl⟩ := h l (.head _); simp only [Option.mapM, name y]; rfl
    rw [same names] at all; cases all; rfl
  intro Γ s₁ ls₂ r₂ one two l hl
  obtain ⟨ls₁, r₁, rfl⟩ : ∃ ls₁ r₁, s₁ = .tupleAssign ls₁ r₁ := by
    obtain ⟨_, _, h⟩ := bind_ok one; obtain ⟨_, _, eq⟩ := bind_ok h; cases eq; exact ⟨_, _, rfl⟩
  obtain rfl := keep (fun y => Still.order (.name y) _) one
  obtain rfl := keep (fun y => (fnPure_other C Γ).2.1 y) two
  obtain ⟨y, rfl⟩ := names l hl
  refine Nat.lt_of_lt_of_le ?_ (own_cost (vs := [])).2
  change 1 < hoistCost C (decoding d₀ Ts)
  rw [SliceDecodeCosts.call_cost (k := 2) rfl (by decide) (by decide) (by decide), unit]
  omega

/-! ## The slice arm -/

/-- A tuple declaration or assignment, as a function of its right side. -/
inductive Form : (RawExpr → RawStmt) → Prop
  | decl (vs) : Form (.tupleDecl vs)
  | assign (ls) : Form (.tupleAssign ls)

variable {tuple : RawExpr → RawStmt} {view e e' : RawExpr} {rest : List RawExpr} {v : SliceView}
  {pre : List RawStmt} {x : String}

omit [FreshNames] in
private theorem Form.flat (F : Form tuple) (e) : Flat (tuple e) := by cases F <;> exact ⟨rfl, rfl, rfl⟩

omit [FreshNames] in
private theorem Form.exprs (F : Form tuple) : ∃ ls, ∀ e, (tuple e).exprs = ls ++ [e] := by
  cases F <;> first | exact ⟨[], fun _ => rfl⟩ | exact ⟨_, fun _ => rfl⟩

omit [FreshNames] in
private theorem Form.value_le (F : Form tuple) (h : Pot e' ≤ Pot e) :
    value (same c p) (.stmt (tuple e')) sc ≤ value (same c p) (.stmt (tuple e)) sc := by
  obtain ⟨ls, eq⟩ := F.exprs
  refine (flat_iff (F.flat e')).mpr fun y hy => ?_
  rw [eq] at hy
  rcases List.mem_append.mp hy with hy | hy
  · exact mem_le (F.flat e) (by rw [eq]; exact List.mem_append_left _ hy)
  · cases List.mem_singleton.mp hy
    exact Nat.le_trans h (mem_le (F.flat e) (by rw [eq]; simp))

omit [FreshNames] in
private theorem Form.refined_le (F : Form tuple) (h : hoistCost C e' ≤ hoistCost C e) :
    refined C (.stmt (tuple e')) sc ≤ refined C (.stmt (tuple e)) sc := by
  cases F <;> simp only [refined, selfCall?, stmtCost, own, direct, nested, statementCallExprs,
    RawStmt.exprs, charges_append, charges, RankPotential.charge] <;> omega

omit [FreshNames] in
/-- **The resumed statement raises no component**: the decoder and the view pay for each other, and
the two bounds of the view cost at most the view. -/
theorem resumed_le (F : Form tuple) (m : Meets (c sc)) (opened : inlineSliceOpen x view = .ok (v, pre)) :
    value (same c p) (.stmt (resumed tuple rest v)) sc ≤
        value (same c p) (.stmt (tuple (.call "#sliceDecode" (view :: rest)))) sc ∧
      refined C (.stmt (resumed tuple rest v)) sc ≤
        refined C (.stmt (tuple (.call "#sliceDecode" (view :: rest)))) sc := by
  refine ⟨F.value_le ?_, F.refined_le (Nat.le_of_lt (SliceDecodeCosts.sliceDecode_decode rest opened))⟩
  have ends : Pot v.off ≤ Pot view ∧ Pot v.len ≤ Pot view := by
    cases p <;> first | exact SlicePayment.open_cost opened | exact SliceCodings.open_count opened
  have := m.resume
  simp only [exprPotential.eq_def _ (.call _ _), exprPotentials, scheme_call,
    (name_free (n := 0)).1]
  omega

/-- What the leading count needs of the statements that open the view, at the result reached. -/
def Opens (c : ElabScope → String → Nat) (sc : ElabScope) (p : Part) (view : RawExpr) : Prop :=
  ∀ x v pre, inlineSliceOpen x view = .ok (v, pre) → ∀ s ∈ pre,
    value (same c p) (.stmt s) sc ≤ value (same c p) (.hoist view) sc

omit [FreshNames] in
/-- **The statements that open the view save the charge of `#sliceDecode`**, at a view that `Opens`. -/
theorem prelude_le (F : Form tuple) (low : Opens c sc p view)
    (opened : inlineSliceOpen x view = .ok (v, pre)) (hs : s ∈ pre) :
    value (same c p) (.stmt s) sc + c sc "#sliceDecode" ≤
      value (same c p) (.stmt (tuple (.call "#sliceDecode" (view :: rest)))) sc := by
  obtain ⟨ls, eq⟩ := F.exprs
  have call := mem_le (c := c) (p := p) (sc := sc) (F.flat (.call "#sliceDecode" (view :: rest)))
    (e := .call "#sliceDecode" (view :: rest)) (by rw [eq]; simp)
  have : value (same c p) (.stmt s) sc ≤ Pot view := low _ _ _ opened s hs
  simp only [exprPotential, exprPotentials, scheme_call] at call
  omega

omit [FreshNames] in
/-- **They make no call of their own**, so no head enters these comparisons, if the partial
production opener agrees with the total one. -/
theorem prelude_roots (agrees : SliceRawOpenTransfer.RawOpenAgrees)
    (opened : inlineSliceOpen x view = .ok (v, pre)) (hs : s ∈ pre) : s.flatMapDeep roots = [] := by
  rcases ElabCallHeight.inlineSliceOpen_cases x view v pre opened with ⟨_, rfl⟩ | ⟨b, i, j, rfl⟩
  · cases hs
  cases SliceOpenBoundsV2.open_writes (SliceOpenBoundsV2.flat_count fun _ => 0)
      ⟨rfl, Nat.le_refl _, rfl, Nat.le_refl _, Nat.le_refl _⟩ (.inl ⟨rfl, rfl⟩)
      (agrees _ _ _ _ _ _ opened) s hs <;> rw [RawStmt.flatMapDeep_eq] <;> rfl

/-- **The premise `prelude` of the slice arm**: the leading count drops, whatever comes after it. -/
theorem prelude {q : Call → ElabScope → Nat} (F : Form tuple) (m : Meets (a sc))
    (pos : 0 < a sc "abi.decode") (low : Opens a sc .leading view) (st : ECtx × Nat) (memo : CallMemo) :
    PreludeDecrease C (rank a b q) (tuple (.call "#sliceDecode" (view :: rest))) view sc st memo :=
  fun opened _ _ run s _ _ hs => by
    obtain ⟨_, _, eq⟩ := sliceDecodeOpen_origin sc view opened ⟨_, _, _, _, run⟩
    have drop := prelude_le (rest := rest) F low eq (HoistBuiltinDecreases.decodeStmt_mem hs)
    have := m.resume
    exact Prod.Lex.right _ (Prod.Lex.left _ _ (Prod.Lex.left _ _
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by omega)) drop)))

omit [FreshNames] in
/-- What is below a call is below one that no component puts lower. -/
private theorem below {q : Call → ElabScope → Nat} {i j k : Call} {sc' : ElabScope}
    (h : WellFoundedRelation.rel (rank a b q i sc') (rank a b q j sc))
    (first : value (same a .leading) j sc ≤ value (same a .leading) k sc)
    (second : value (same b .payment) j sc ≤ value (same b .payment) k sc) (last : q j sc ≤ q k sc) :
    WellFoundedRelation.rel (rank a b q i sc') (rank a b q k sc) := by
  rw [rel_iff, StatementLexLift.Falls, rel_iff, falls_nat_iff, Prod.mk.injEq] at h ⊢
  omega

/-- **The premise `resume` of the slice arm**, from the ordinary arm at each statement that it
resumes with: what is below that statement is below the slice form. -/
theorem resume (F : Form tuple) (m : Meets (a sc)) (m' : Meets (b sc)) (st : ECtx × Nat)
    (memo : CallMemo) (next : ∀ x v pre, inlineSliceOpen x view = .ok (v, pre) → ∀ st memo,
      StmtSelectedDecreasesAt C (rank a b (refined C)) (resumed tuple rest v) sc st memo) :
    ResumeDecrease C (rank a b (refined C)) tuple view rest sc st memo := by
  intro opened mid mm run P next' nm _
  obtain ⟨_, _, eq⟩ := sliceDecodeOpen_origin sc view opened ⟨_, _, _, _, run⟩
  obtain ⟨sites, trace, low⟩ := next _ _ _ eq next' nm
  refine ⟨sites, trace, fun site mem => ?_⟩
  have first := (resumed_le (C := C) (c := a) (p := .leading) (rest := rest) F m eq)
  have second := (resumed_le (C := C) (c := b) (p := .payment) (rest := rest) F m' eq).1
  refine (Prod.lex_def.mp (low site mem)).elim (fun h => Prod.lex_def.mpr (.inl h)) fun h => ?_
  exact Prod.lex_def.mpr (.inr ⟨h.1, below h.2 first.1 second first.2⟩)

/-- **The view that opening `#sliceRaw` leaves is steady**, whatever its base and bounds are. -/
theorem raw_steady {i j : RawExpr} (opened : inlineSliceOpen x (.call "#sliceRaw" [e, i, j]) = .ok (v, pre)) :
    Steady C sc Ts (.call sliceViewName [.name v.base, v.off, v.len]) :=
  have atoms := ElabSliceOpen.inlineSliceOpen_raw_atoms _ _ _ _ _ _ opened
  steady_view atoms.1 atoms.2

/-- What the slice arm needs of a scope: the charges, and a view that `Opens`. -/
structure Ready (a b : ElabScope → String → Nat) (view : RawExpr) (sc : ElabScope) : Prop where
  lead : Meets (a sc)
  pay : Meets (b sc)
  pos : 0 < a sc "abi.decode"
  opens : Opens a sc .leading view

/-- The residual where the scope declares `abi.decode`: the resumed statement is then a call. -/
def Declared (C : Contract) (a b : ElabScope → String → Nat) (tuple : RawExpr → RawStmt)
    (view : RawExpr) (rest : List RawExpr) : Prop :=
  ∀ sc, sc.funs.all (·.1 != "abi.decode") = false → ∀ st memo,
    PreludeDecrease C (rank a b (refined C)) (tuple (.call "#sliceDecode" (view :: rest))) view sc
      st memo ∧ ResumeDecrease C (rank a b (refined C)) tuple view rest sc st memo

section Always
variable {i j : RawExpr} (ready : ∀ sc : ElabScope, sc.funs.all (·.1 != "abi.decode") = true →
  Ready a b (.call "#sliceRaw" [e, i, j]) sc)
include ready

/-- **The field `tupleDeclSlice`** at `T y, … = #sliceDecode(#sliceRaw(e, i, j), (T, …))`. -/
theorem tupleDeclSlice (vs : List (Option (RawTy × String)))
    (declared : Declared C a b (.tupleDecl vs) (.call "#sliceRaw" [e, i, j]) [.tuple (Ts.map .name)]) :
    StatementCasesV2.Always C (rank a b (refined C))
      (.tupleDecl vs (.call "#sliceDecode" [.call "#sliceRaw" [e, i, j], .tuple (Ts.map .name)])) := by
  refine StatementSliceTuplesGeneralOrder.tupleDeclSlice vs _ _ (fun sc st memo => ?_)
    fun sc st memo => ?_ <;> cases free : sc.funs.all (·.1 != "abi.decode")
  · exact (declared sc free st memo).1
  · exact prelude (.decl vs) (ready sc free).lead (ready sc free).pos (ready sc free).opens st memo
  · exact (declared sc free st memo).2
  · have r := ready sc free
    exact resume (.decl vs) r.lead r.pay st memo fun x v pre opened st memo =>
      tupleDecl vs r.lead r.pay r.pos free (raw_steady opened) st memo

/-- **The field `tupleAssignSlice`** at such a view, where the targets are names. -/
theorem tupleAssignSlice (ls : List (Option RawExpr)) (names : ∀ l, some l ∈ ls → ∃ y, l = .name y)
    (declared : Declared C a b (.tupleAssign ls) (.call "#sliceRaw" [e, i, j])
      [.tuple (Ts.map .name)]) :
    StatementCasesV2.Always C (rank a b (refined C))
      (.tupleAssign ls (.call "#sliceDecode" [.call "#sliceRaw" [e, i, j], .tuple (Ts.map .name)])) := by
  refine StatementSliceTuplesGeneralOrder.tupleAssignSlice ls _ _ (fun sc st memo => ?_)
    fun sc st memo => ?_ <;> cases free : sc.funs.all (·.1 != "abi.decode")
  · exact (declared sc free st memo).1
  · exact prelude (.assign ls) (ready sc free).lead (ready sc free).pos (ready sc free).opens st memo
  · exact (declared sc free st memo).2
  · have r := ready sc free
    exact resume (.assign ls) r.lead r.pay st memo fun x v pre opened st memo =>
      tupleAssign ls r.lead r.pay r.pos free (raw_steady opened) (names_light names) st memo

end Always

/-! ## What fails -/

/-- `m[i + 1 + 1 + …]`, with `n` additions. -/
def deep : Nat → RawExpr
  | 0 => .name "i"
  | n + 1 => .binop .add (deep n) (.num 1)

/-- `(m[i + 1 + …], ) = abi.decode(d, (uint, uint))`, with `unit C` additions. -/
def heavy (C : Contract) : List (Option RawExpr) := [some (.index (.name "m") (deep (unit C))), none]

omit [FreshNames] in
private theorem deep_still : ∀ n, Still (deep n)
  | 0 => .name _
  | n + 1 => .binop _ (deep_still n) (.num 1)

private theorem deep_pure : ∀ n, fnPure C Γ (deep n) = .ok (deep n)
  | 0 => (fnPure_other C Γ).2.1 _
  | n + 1 => by rw [deep, fnPure_binop, deep_pure n, (fnPure_other C Γ).1]; rfl

omit [FreshNames] in
private theorem pots (tie : c sc abiDecodeName = c sc "abi.decode") :
    Pot (request C x (.name "d") ["uint", "uint"] 0) = Pot (decoding (.name "d") ["uint", "uint"]) := by
  have name (x) := (name_free (c := c) (p := p) (sc := sc) (x := x) (n := 0)).1
  have num (n) := (name_free (c := c) (p := p) (sc := sc) (x := x) (n := n)).2
  have types := names_free (c := c) (p := p) (sc := sc) (Ts := ["uint", "uint"])
  change (same c p sc).w.call _ + max (Pot (.name x)) (max (Pot (.name "uint"))
    (max (Pot (.num _)) (max (Pot (.num _)) 0))) =
    (same c p sc).w.call _ + max (Pot (.name "d")) (max (Pot (.tuple _)) 0)
  rw [name, name, num, num, types, name, (scheme_call _).1, (scheme_call _).1, tie]
  simp

/-- **A write can tie with its assignment in all three components**, in every contract and scope,
where `#abiDecode` costs what `abi.decode` does. The passes keep this statement, and the arm of
`abi.decode` in `elabStmtPWith` emits the write; `refined C` charges both for the target alone. So
`tupleAssign` needs a premise such as `Light`. -/
theorem write_ties (tie : a sc abiDecodeName = a sc "abi.decode")
    (tie' : b sc abiDecodeName = b sc "abi.decode") (Γ : ECtx) (x : String) :
    let s := RawStmt.tupleAssign (heavy C) (decoding (.name "d") ["uint", "uint"])
    s.mapExprsM (·.orderNamed sc.funs) = .ok s ∧ s.mapExprsM (fnPure C Γ) = .ok s ∧
      ∃ t ∈ decodeAssigns C x (heavy C) (.name "d") (["uint", "uint"].map .name),
        ¬ WellFoundedRelation.rel (rank a b (refined C) (.stmt t) sc)
          (rank a b (refined C) (.stmt s) sc) := by
  intro s
  refine ⟨?_, ?_, .assign (.index (.name "m") (deep (unit C)))
    (request C x (.name "d") ["uint", "uint"] 0), ?_, ?_⟩
  · have target := (Still.index (.name "m") (deep_still (unit C))).order sc.funs
    have right : (decoding (.name "d") ["uint", "uint"]).orderNamed sc.funs = .ok _ :=
      Still.order (.call (by decide) (by
        simp only [List.forall_mem_cons]
        exact ⟨.name _, .tuple (List.forall_mem_cons.mpr ⟨.name _, List.forall_mem_cons.mpr
          ⟨.name _, nofun⟩⟩), nofun⟩)) _
    simp only [s, heavy, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, Option.mapM, target, right]
    rfl
  · have name := (fnPure_other C Γ).2.1
    have right : fnPure C Γ (decoding (.name "d") ["uint", "uint"]) =
        .ok (decoding (.name "d") ["uint", "uint"]) := by
      rw [fnPure_call_cons C Γ _ _ _ (by decide)
        (by rw [show encodeBuiltin "abi.decode" = false by decide]; simp) (by decide)]
      simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, fnPure_tuple, name,
        pure_bind]
      rfl
    simp only [s, heavy, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, Option.mapM, fnPure_index,
      name, deep_pure, right]
    rfl
  · exact .tail _ (.head _)
  · have flat (e) : Flat (RawStmt.assign (.index (.name "m") (deep (unit C))) e) := ⟨rfl, rfl, rfl⟩
    have same {c p} (tie : c sc abiDecodeName = c sc "abi.decode") : value (same c p)
        (.stmt (.assign (.index (.name "m") (deep (unit C))) (request C x (.name "d") ["uint", "uint"] 0)))
          sc = value (same c p) (.stmt s) sc := by
      have eq := pots (C := C) (x := x) (p := p) tie
      refine Nat.le_antisymm ((flat_iff (flat _)).mpr fun e he => ?_)
        ((flat_iff ⟨rfl, rfl, rfl⟩).mpr fun e he => ?_) <;>
      simp only [s, heavy, RawStmt.exprs, List.filterMap_cons, List.filterMap_nil, id, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he <;>
      rcases he with rfl | rfl
      · exact mem_le (s := s) ⟨rfl, rfl, rfl⟩ (.head _)
      · exact Nat.le_trans (Nat.le_of_eq eq) (mem_le (s := s) ⟨rfl, rfl, rfl⟩ (.tail _ (.head _)))
      · exact mem_le (flat _) (.head _)
      · exact Nat.le_trans (Nat.le_of_eq eq.symm) (mem_le (flat _) (.tail _ (.head _)))
    have deep_weight : ∀ n, weight C (deep n) = 4 * n + 1 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simp only [deep, weight, ih, binary, BinOp.shortCircuits]; simp; omega
    have last : refined C (.stmt s) sc ≤ refined C (.stmt (.assign (.index (.name "m") (deep (unit C)))
        (request C x (.name "d") ["uint", "uint"] 0))) sc := by
      have right : hoistCost C (decoding (.name "d") ["uint", "uint"]) = unit C * 2 + 3 := by
        rw [SliceDecodeCosts.call_cost (k := 2) rfl (by decide) (by decide) (by decide)]; rfl
      have left : hoistCost C (.index (.name "m") (deep (unit C))) = 4 * unit C + 2 := by
        simp only [hoistCost, weight, deep_weight]; omega
      have : 16 ≤ unit C := by unfold unit; omega
      simp only [s, heavy, refined, selfCall?, stmtCost, own, direct, charges, nested,
        statementCallExprs, RawStmt.exprs, List.filterMap_cons, List.filterMap_nil, id,
        List.cons_append, List.nil_append, RankPotential.charge, right, left]
      omega
    intro low
    rw [rel_iff, StatementLexLift.Falls, rel_iff, falls_nat_iff] at low
    have one := same (c := a) (p := .leading) tie
    have two := same (c := b) (p := .payment) tie'
    rcases low with low | low
    · omega
    · exact absurd low.2 (Nat.not_lt.mpr last)

/-- `uint(uint(d[0:uint(uint(d[0:…]))]))`: a bound with `n` slices, each read inside the next. -/
def reads : Nat → RawExpr
  | 0 => .num 1
  | n + 1 => .call "uint" [.call "uint" [.call "#slice" [.name "d", .num 0, reads n]]]

/-- The view `d[0:reads 3]`. -/
def nestedView : RawExpr := .call "#sliceRaw" [.name "d", .num 0, reads 3]

/-- What opening makes of `reads n`: each slice becomes `#sliceCopy(#sliceRaw(…))`. -/
def copied : Nat → RawExpr
  | 0 => .num 1
  | n + 1 => .call "uint" [.call "uint"
      [.call "#sliceCopy" [.call "#sliceRaw" [.name "d", .num 0, copied n]]]]

omit [FreshNames] in
/-- **The prelude can rise in the leading count**, where the three slice names below are raised: `Opens`
fails at `nestedView` for the total opener, and no component behind the leading one can repair it. The
statement declares the upper bound, in which each of the three slices costs two instead of one. -/
theorem prelude_rises {K : ElabScope → String → Prop} (h : Raises (K sc))
    (raised : ∀ f ∈ ["#slice", "#sliceRaw", "#sliceCopy"], K sc f) (vs : List (Option (RawTy × String))) :
    ∃ v pre, SliceOpenDepth.inlineSliceOpenV2 "t" nestedView = .ok (v, pre) ∧ ∃ s ∈ pre,
      value (same (leads K) .leading) (.stmt (.tupleDecl vs
          (.call "#sliceDecode" [nestedView, .tuple (Ts.map .name)]))) sc <
        value (same (leads K) .leading) (.stmt s) sc := by
  have one {f} (k : K sc f) : leads K sc f = 1 :=
    (if_pos k).trans (Nat.max_eq_right (leadV2_le_one sc f))
  have cast {f} (w : Written f) : leads K sc f = 0 := h.both.1.written f w
  have uint := cast (.fixed (f := "uint") (by decide))
  have name (x) := (name_free (c := leads K) (p := .leading) (sc := sc) (x := x) (n := 0)).1
  have num (n) := (name_free (c := leads K) (p := .leading) (sc := sc) (x := "") (n := n)).2
  have types := names_free (c := leads K) (p := .leading) (sc := sc) (Ts := Ts)
  have low : ∀ n, exprPotential (same (leads K) .leading sc).w (reads n) = n := fun n => by
    induction n with
    | zero => exact num 1
    | succ n ih =>
      simp only [reads, exprPotential.eq_def _ (.call _ _), exprPotentials, scheme_call, uint, ih,
        one (raised "#slice" (by decide)), name, num]
      omega
  have high : ∀ n, exprPotential (same (leads K) .leading sc).w (copied n) = 2 * n := fun n => by
    induction n with
    | zero => exact num 1
    | succ n ih =>
      simp only [copied, exprPotential.eq_def _ (.call _ _), exprPotentials, scheme_call, uint, ih,
        one (raised "#sliceCopy" (by decide)), one (raised "#sliceRaw" (by decide)), name, num]
      omega
  refine ⟨_, _, rfl, .decl (.named "uint") _ (some (copied 3)), .tail _ (.head _), ?_⟩
  refine Nat.lt_of_le_of_lt (m := 5) ((flat_iff ⟨rfl, rfl, rfl⟩).mpr fun e he => ?_)
    (Nat.lt_of_lt_of_le (m := 6) (by decide) (Nat.le_trans (Nat.le_of_eq (high 3).symm)
      (mem_le ⟨rfl, rfl, rfl⟩ (.head _))))
  cases List.mem_singleton.mp he
  simp only [nestedView, exprPotential.eq_def _ (.call _ _), exprPotentials, scheme_call, one h.slice,
    one (raised "#sliceRaw" (by decide)), name, num, types, low]
  omega

-- The production opener, which is `partial`, writes the same statements here.
#guard match inlineSliceOpen "t" nestedView, SliceOpenDepth.inlineSliceOpenV2 "t" nestedView with
  | .ok (_, pre), .ok (_, pre') => toString (repr pre) == toString (repr pre')
  | _, _ => false

end Solidity.ElabKnotLaws.RankClosed.EntryStatementTupleDecode
