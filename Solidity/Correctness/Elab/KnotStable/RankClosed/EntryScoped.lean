import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedEntry
import Solidity.Correctness.Elab.KnotStable.RankClosed.ScopedEntryRoute

/-!
# The scoped member and early bounds where a head costs what the call costs

`rank K C` is the leading count at `leadV2` and the payment at `sliced hoistWeights.call`, with reserves
1 and 3 at the names of `K sc`, before `refined C`. A head costs what the call costs, and `K` may read
the scope, so the payment does too. `rank_member` and `rank_early` are the two scoped fields of
`ScopedEntryRoute` there, for a `K` that meets `Names` and outputs that keep three named bounds.

* `Meets A sc` is all that one scheme `A` is asked for: free atoms, conditionals, operators other than a
  power and names of `Written`; a power that pays for the source loop in its body; and `ecrecover` and
  `erc7201` that pay for `abi.encode`, each only where `sc` does not declare it. Nothing is asked of heads.
* **Requests**, `member_le` and `early_le`: operands and named arguments have no guard on the scope.
  Where one built-in replaces another, `recover_iff` and `slot_value` compare the charges. The word of a
  byte prefix has width at most 32 in `EarlyRequest`.
* **Statements**, `statement_le`: every constructor of `ScopedGenerated R` and `EarlyGenerated R`, if
  outputs do not cost more. No such statement has a dispatch root, nested blocks included (`rootless`),
  so it costs its expressions and its loops.
* `member` and `early` put two such schemes before any last component with the landed bounds, which
  decides a double tie.
* `guard_needed`: the guard on `ecrecover` cannot be dropped where `K sc` holds `abi.encode` and leaves
  out a declared `ecrecover`.
* `raised_names` and `entry_fields`: `RaisedEntry.Raised` meets `Names`, so both fields hold at
  `RaisedEntry.entry`, for the same outputs.

The leading charge is `leadV2`, not `LeadingCount.lead`, at which the decoder bounds can fail
(`DecodeDeclaredSlice.landed_fails`); the two agree where the scope does not declare `#sliceDecode` (`leadV2_outside`).
The bounds on outputs (`within`, `count`, `payment`) are hypotheses; the relation of
`OutputRelation.outputsWithin_scoped` has them by projection. `Solidity.Goals.elabKernelTotal` is not
proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryScoped
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases ElabCaptureProof
open DispatchReserve (Light Part Scheme charge roots scheme scheme_call scheme_light value)
open DecodeDeclaredSlice (leadV2 leadV2_other)
open ElabLoopMeasure (stmtCount listCount)
open LoopCodings (most peak peaks)
open LoopPayment (hoistWeights)
open NestedOrdinaryOutside (stays_pair_iff)
open RankPotential (Within)
open RankPotential.LexLift (bounds_narrow early_narrow)
open ScopedEntryRoute (EarlyScoped MemberScoped ScopedGenerated ScopedRequest Undeclared)
open SlicePayment (sliced)
open StatementLexLift (rel_iff)
open TryPushCodings (Written)

local notation "pair" => StatementLexLift.pair

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope} {e a : RawExpr}
  {s : RawStmt} {S T : ElabScope → Scheme} {q : Call → ElabScope → Nat}

/-- **What the requests and generated statements ask of a scheme** in one scope. The last two fields
are the comparisons of two built-ins that a request replaces by one another. -/
structure Meets (A : Scheme) (sc : ElabScope) : Prop where
  light : Light A
  unary : A.w.unary = 0
  ternary : A.w.ternary = 0
  power : A.unit ≤ A.w.binary .pow
  free : ∀ f, Written f → A.w.call f = 0
  recover : sc.funs.all (·.1 != "ecrecover") = true → A.w.call "abi.encode" ≤ A.w.call "ecrecover"
  slot : sc.funs.all (·.1 != "erc7201") = true → A.w.call "abi.encode" ≤ A.w.call "erc7201"

private theorem written_word : Written "uint256" :=
  .primitive (.inr (.inl (by unfold castTy?; cases narrowTy? "uint256" <;> rfl)))

/-! ## Requests -/

/-- `ecrecover(as)` pays for `abi.encode(as)` exactly where its name does. -/
theorem recover_iff (as : List RawExpr) : value S (.hoist (.call "abi.encode" as)) sc ≤
    value S (.hoist (.call "ecrecover" as)) sc ↔
      (S sc).w.call "abi.encode" ≤ (S sc).w.call "ecrecover" := by
  simp only [value, exprPotential]; omega

/-- The masking expression of `erc7201(a)` costs its five calls and `a`. -/
theorem slot_value (L : Light (S sc)) (a : RawExpr) : value S (.hoist (erc7201Synth a)) sc =
    2 * (S sc).w.call "uint256" + 2 * (S sc).w.call "keccak256" + (S sc).w.call "abi.encode" +
      exprPotential (S sc).w a := by
  simp only [value, erc7201Synth, exprPotential, exprPotentials, L.atom, L.binary .band nofun,
    L.binary .subW nofun]
  omega

/-- **A member request does not rise.** Only `ecrecover` has a guard on the scope. -/
theorem member_le (L : Light (S sc)) (recover : sc.funs.all (·.1 != "ecrecover") = true →
      (S sc).w.call "abi.encode" ≤ (S sc).w.call "ecrecover") (h : ScopedRequest C sc e a) :
    value S (.hoist a) sc ≤ value S (.hoist e) sc := by
  cases h with
  | operand h => exact part_potential_le _ _ _ (BuiltinCodings.operand_part h)
  | named f ns args =>
    have := named_selection_potential (S sc).w ((C.structFields f).map (·.1)) ns args
    have := L.atom
    simp only [namedCall, value, exprPotential]; omega
  | ecrecover args free => exact (recover_iff args).mpr (recover free)

/-- **An early request does not rise.** -/
theorem early_le (M : Meets (S sc) sc) (free : Undeclared (fun _ => true) sc e)
    (h : EarlyRequest e a) : value S (.hoist a) sc ≤ value S (.hoist e) sc := by
  cases h with
  | erc7201 a =>
    have := M.slot (free rfl)
    rw [slot_value M.light, M.free _ written_word, M.free _ (.fixed (by decide))]
    simp only [value, exprPotential, exprPotentials]; omega
  | prefixWord a w hf hn =>
    simp only [value, exprPotential, exprPotentials, M.free _ (.type _ _), M.light.atom]; omega

/-! ## Statements -/

/-- **No scoped or early statement has a dispatch root**, at any depth. -/
private theorem rootless (h : Generated R e s ∨ EarlyGenerated R e s) : s.flatMapDeep roots = [] := by
  rcases h with h | h <;> cases h
  case inl.power body hs =>
    cases body
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [RawStmt.flatMapDeep, roots]
  case inl.conditional body hs =>
    cases body <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    all_goals first
      | (rcases hs with rfl | rfl <;> simp [RawStmt.flatMapDeep, roots])
      | (subst hs; simp [RawStmt.flatMapDeep, roots])
  case inl.array hs | inl.bytes hs =>
    simp only [inlineArrayBody, bytesLiteralBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨_, _, rfl⟩ <;> simp [RawStmt.flatMapDeep, roots]
  case inr.prefixStep hs =>
    simp only [HoistBytesPrefix.stmts, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨_, _, rfl⟩ <;> simp [HoistBytesPrefix.step, RawStmt.flatMapDeep, roots]
  all_goals simp [RawStmt.flatMapDeep, roots]

private theorem atom_free (M : Meets (S sc) sc) {x : RawExpr} (h : CaptureAtom x) :
    exprPotential (S sc).w x = 0 := by
  have := captureAtom_potential_le (S sc).w x h
  have := M.light.atom; have := M.unary; have := M.free bytesLitName (.fixed (by decide))
  omega

/-- The value of a concrete statement without a dispatch root, its free nodes removed. -/
local macro "cost" M:ident : tactic => `(tactic| (
  simp only [peak, peaks, most, RawStmt.exprs, RawLoopSpec.exprs, Option.toList, stmtCount,
    listCount, exprPotential, exprPotentials, List.nil_append, List.flatMap_nil, ($M).light.atom,
    ($M).unary, ($M).ternary, ($M).light.binary .le nofun, ($M).light.binary .lt nofun,
    ($M).light.binary .eqB nofun, ($M).light.binary .mul nofun, ($M).light.binary .add nofun,
    ($M).free "uint8" (.fixed (by decide)), Nat.zero_add, Nat.add_zero, Nat.zero_max, Nat.max_zero,
    Nat.max_self] at *
  try omega))

/-- **A generated statement does not rise**, whatever heads cost, if outputs do not cost more. -/
theorem statement_le (M : Meets (S sc) sc)
    (keep : ∀ e a, R e a → exprPotential (S sc).w a ≤ exprPotential (S sc).w e)
    (h : ScopedGenerated R sc e s ∨ EarlyGenerated R e s) :
    value S (.stmt s) sc ≤ value S (.hoist e) sc := by
  have none := rootless (h.imp_left And.right)
  simp only [value, Scheme.weight, none, most, Nat.max_zero]
  rcases h with ⟨free, h⟩ | h
  · cases h with
    | power hx hy body hs =>
      have hx := atom_free M hx
      have hy := atom_free M hy
      have lit : exprPotential (S sc).w (.bytesLit ((encodePanic 0x11).map UInt8.toNat)) = 0 :=
        Nat.le_zero.mp <| Nat.le_trans (bytesLit_potential_le _ _) <| Nat.le_of_eq (by
          rw [M.free _ (.fixed (by decide)), M.light.atom])
      have := M.power
      cases body
      generalize RawExpr.bytesLit ((encodePanic 0x11).map UInt8.toNat) = panic at hs lit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      clear keep
      rcases hs with rfl | rfl <;> cost M
    | shortLeft b x short h => have := keep _ _ h; clear keep; cost M
    | shortRight a b x short => clear keep; split <;> cost M
    | conditional h body hs =>
      have := keep _ _ h
      clear keep
      cases body <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      all_goals first | (rcases hs with rfl | rfl <;> cost M) | (subst hs; cost M)
    | assign l h held =>
      have := keep _ _ h
      clear keep
      rcases held with rfl | atom
      · cost M
      · have := atom_free M atom; cost M
    | opAssign => clear keep; cost M
    | array hs =>
      clear keep
      simp only [inlineArrayBody, List.mem_cons, List.mem_map] at hs
      rcases hs with rfl | ⟨⟨a, i⟩, hm, rfl⟩
      · cost M
      · have := argument_le (S sc).w (List.fst_mem_of_mem_zipIdx hm); cost M
    | bytes _ hs =>
      clear keep
      simp only [bytesLiteralBody, List.mem_cons, List.mem_map] at hs
      rcases hs with rfl | ⟨⟨a, i⟩, _, rfl⟩ <;> cost M
    | hashBytes _ _ h => have := keep _ _ h; clear keep; cost M
    | recoverBytes _ h =>
      have := keep _ _ h; have := M.recover (free (by decide)); clear keep; cost M
    | hashWord => clear keep; cost M
  · cases h with
    | @prefixBytes _ a _ _ _ h =>
      have := keep _ _ h
      have : exprPotential (S sc).w (HoistBytesPrefix.operand a) ≤ exprPotential (S sc).w a := by
        unfold HoistBytesPrefix.operand
        split
        · exact part_potential_le _ _ _ (by simp [RawExpr.parts])
        · exact Nat.le_refl _
      clear keep; cost M
    | prefixStep a _ _ hs =>
      clear keep
      simp only [HoistBytesPrefix.stmts, List.mem_cons, List.mem_map] at hs
      rcases hs with rfl | ⟨i, _, rfl⟩
      · cost M
      · unfold HoistBytesPrefix.step; cost M

/-! ## The two fields -/

private theorem drop {i j : Call} (first : value S i sc ≤ value S j sc)
    (second : value T i sc ≤ value T j sc) (last : q i sc < q j sc) : WellFoundedRelation.rel
      (pair (pair (value S) (value T)) q i sc) (pair (pair (value S) (value T)) q j sc) :=
  rel_iff.mpr (.of_stays (stays_pair_iff.mpr (.inr ⟨first, second⟩)) last)

/-- **`MemberScoped` at two schemes that may read the scope**, before any last component that meets
the landed bounds, if outputs raise neither component. -/
theorem member (first : ∀ sc, Meets (S sc) sc) (second : ∀ sc, Meets (T sc) sc)
    (count : ∀ sc e a, R e a → exprPotential (S sc).w a ≤ exprPotential (S sc).w e)
    (payment : ∀ sc e a, R e a → exprPotential (T sc).w a ≤ exprPotential (T sc).w e)
    (last : BuiltinBoundsV2 (MemberRequest C) (Generated R) q) :
    MemberScoped C R (pair (pair (value S) (value T)) q) where
  request sc e a h := drop (member_le (first sc).light (first sc).recover h)
    (member_le (second sc).light (second sc).recover h) <| last.request sc e a <| match h with
      | .operand h => .operand h
      | .named f ns args => .named f ns args
      | .ecrecover args _ => .ecrecover args
  statement sc e s h := drop (statement_le (first sc) (count sc) (.inl h))
    (statement_le (second sc) (payment sc) (.inl h)) (last.statement sc e s h.2)

/-- **`EarlyScoped`**, likewise. -/
theorem early (first : ∀ sc, Meets (S sc) sc) (second : ∀ sc, Meets (T sc) sc)
    (count : ∀ sc e a, R e a → exprPotential (S sc).w a ≤ exprPotential (S sc).w e)
    (payment : ∀ sc e a, R e a → exprPotential (T sc).w a ≤ exprPotential (T sc).w e)
    (last : BuiltinBoundsV2 EarlyRequest (EarlyGenerated R) q) :
    EarlyScoped R (pair (pair (value S) (value T)) q) where
  request sc e a h := drop (early_le (first sc) h.1 h.2) (early_le (second sc) h.1 h.2)
    (last.request sc e a h.2)
  statement sc e s h := drop (statement_le (first sc) (count sc) (.inr h.2))
    (statement_le (second sc) (payment sc) (.inr h.2)) (last.statement sc e s h.2)

/-! ## Where a head costs what the call costs -/

/-- **A call and a head of `f` cost the same**: `u sc f`, and at least `r` where `K sc f`. -/
noncomputable abbrev level (K : ElabScope → String → Prop) (r : Nat) (u : ElabScope → String → Nat)
    (p : Part) (sc : ElabScope) : Scheme :=
  scheme (charge (K sc) r (u sc)) (charge (K sc) r (u sc)) p

/-- **What the raised names owe**: none is written by the passes, and where the scope does not declare
`ecrecover` or `erc7201`, that name is raised if `abi.encode` is. -/
structure Names (K : ElabScope → String → Prop) : Prop where
  written : ∀ sc f, K sc f → ¬ Written f
  recover : ∀ sc : ElabScope, sc.funs.all (·.1 != "ecrecover") = true →
    K sc "abi.encode" → K sc "ecrecover"
  slot : ∀ sc : ElabScope, sc.funs.all (·.1 != "erc7201") = true →
    K sc "abi.encode" → K sc "erc7201"

variable {K : ElabScope → String → Prop} {r : Nat} {u : ElabScope → String → Nat} {p : Part}

/-- The conditions at `level`, from those on the charge below the reserve. -/
theorem Names.meets (names : Names K) (free : ∀ f, Written f → u sc f = 0)
    (recover : sc.funs.all (·.1 != "ecrecover") = true → u sc "abi.encode" ≤ u sc "ecrecover")
    (slot : sc.funs.all (·.1 != "erc7201") = true → u sc "abi.encode" ≤ u sc "erc7201") :
    Meets (level K r u p sc) sc := by
  have mono {f g} (low : u sc f ≤ u sc g) (mem : K sc f → K sc g) :
      charge (K sc) r (u sc) f ≤ charge (K sc) r (u sc) g := by
    unfold charge; split <;> split <;> first | omega | (rename_i hf hg; exact (hg (mem hf)).elim)
  refine ⟨scheme_light .., by cases p <;> rfl, by cases p <;> rfl,
    by cases p <;> first | exact Nat.le_refl 1 | exact Nat.le_refl 0, fun f h => ?_,
    fun h => ?_, fun h => ?_⟩ <;> simp only [scheme_call]
  · exact (if_neg fun k => names.written sc f k h).trans (free f h)
  · exact mono (recover h) (names.recover sc h)
  · exact mono (slot h) (names.slot sc h)

/-- The leading scheme at `leadV2` meets the conditions. -/
theorem leading_meets (names : Names K) (sc : ElabScope) :
    Meets (level K 1 leadV2 .leading sc) sc :=
  have same {f} (h : f ∉ ["abi.decode", abiDecodeName, "#sliceDecode"]) := leadV2_other (sc := sc) h
  names.meets
    (fun f h => (same fun d => PassCodings.coding_unwritten h
      ((by decide : ∀ g ∈ ["abi.decode", abiDecodeName, "#sliceDecode"], g ∈ CallCodings.coders) f d)).trans
      (LeadingCount.lead_other (PassCodings.coding_unwritten h)))
    (fun h => by rw [same (by decide), same (by decide)]; exact LeadingCount.recover h)
    (fun h => by
      rw [same (by decide), same (by decide)]
      exact Nat.le_trans (Nat.le_add_left _ _) (LeadingCount.slot h))

/-- So does the payment scheme. -/
theorem payment_meets (names : Names K) (sc : ElabScope) :
    Meets (level K 3 (fun _ => sliced hoistWeights.call) .payment sc) sc :=
  names.meets (fun f h => by
    by_cases e : f = bytesLitName
    · subst e; decide
    · exact PassPaymentCharges.sliced_free.free f h e) (fun _ => by decide) (fun _ => by decide)

/-- **The rank**: leading count with reserve 1, payment with reserve 3, then `refined C`. -/
noncomputable abbrev rank (K : ElabScope → String → Prop) (C : Contract) :
    Call → ElabScope → (Nat × Nat) × Nat :=
  pair (pair (value (level K 1 leadV2 .leading))
    (value (level K 3 (fun _ => sliced hoistWeights.call) .payment))) (FreshCallValue.refined C)

/-- **`MemberScoped` at the rank**, for outputs that keep the weight, the count and the payment. -/
theorem rank_member (names : Names K) (within : ∀ e a, R e a → Within C e a)
    (count : ∀ sc e a, R e a → OutputCodings.count (charge (K sc) 1 (leadV2 sc)) a ≤
      OutputCodings.count (charge (K sc) 1 (leadV2 sc)) e)
    (payment : ∀ sc e a, R e a → SlicePayment.cost (charge (K sc) 3 (sliced hoistWeights.call)) a ≤
      SlicePayment.cost (charge (K sc) 3 (sliced hoistWeights.call)) e) :
    MemberScoped C R (rank K C) :=
  member (leading_meets names) (payment_meets names) count payment
    (bounds_narrow within (RefinedPotential.refined_bounds C))

/-- **`EarlyScoped` at the rank**, for the same outputs. -/
theorem rank_early (names : Names K) (within : ∀ e a, R e a → Within C e a)
    (count : ∀ sc e a, R e a → OutputCodings.count (charge (K sc) 1 (leadV2 sc)) a ≤
      OutputCodings.count (charge (K sc) 1 (leadV2 sc)) e)
    (payment : ∀ sc e a, R e a → SlicePayment.cost (charge (K sc) 3 (sliced hoistWeights.call)) a ≤
      SlicePayment.cost (charge (K sc) 3 (sliced hoistWeights.call)) e) :
    EarlyScoped R (rank K C) :=
  early (leading_meets names) (payment_meets names) count payment
    (early_narrow within (RefinedPotential.refined_early C))

/-- The relation of `OutputRelation.outputsWithin_scoped` at the charges of the rank has the three
bounds. -/
example (names : Names K) :
    let R := fun e a => Within C e a ∧ ∀ sc,
      OutputCodings.count (charge (K sc) 1 (leadV2 sc)) a ≤
        OutputCodings.count (charge (K sc) 1 (leadV2 sc)) e ∧
      SlicePayment.cost (charge (K sc) 3 (sliced hoistWeights.call)) a ≤
        SlicePayment.cost (charge (K sc) 3 (sliced hoistWeights.call)) e
    MemberScoped C R (rank K C) ∧ EarlyScoped R (rank K C) :=
  ⟨rank_member names (fun _ _ h => h.1) (fun sc _ _ h => (h.2 sc).1) fun sc _ _ h => (h.2 sc).2,
    rank_early names (fun _ _ h => h.1) (fun sc _ _ h => (h.2 sc).1) fun sc _ _ h => (h.2 sc).2⟩

/-- **The guard on `ecrecover` is needed**: the unscoped bounds fail at the rank if some scope raises
`abi.encode` and declares `ecrecover` without raising it. -/
theorem guard_needed {G : RawExpr → RawStmt → Prop} (encode : K sc "abi.encode")
    (out : ¬ K sc "ecrecover") (declared : sc.funs.any (·.1 == "ecrecover") = true) :
    ¬ BuiltinBoundsV2 (MemberRequest C) G (rank K C) := fun B => by
  have low := stays_pair_iff.mp (StatementLexLift.Falls.stays
    (rel_iff.mp (B.request sc _ _ (.ecrecover []))))
  have first : value (level K 1 leadV2 .leading) (.hoist (.call "abi.encode" [])) sc ≤
      value (level K 1 leadV2 .leading) (.hoist (.call "ecrecover" [])) sc := by
    unfold NestedOrdinaryOutside.NestedLow at low; omega
  have := (recover_iff []).mp first
  simp only [scheme_call] at this
  rw [charge, if_pos encode, charge, if_neg out, leadV2_other (f := "ecrecover") (by decide),
    LeadingCount.lead_declared declared] at this
  omega

/-! ## At `RaisedEntry.entry` -/

/-- The names raised by `RaisedEntry` meet `Names`. -/
theorem raised_names : Names RaisedEntry.Raised where
  written _ _ h w := RaisedEntry.raised_written w h
  recover _ free _ := (RaisedEntry.raised_undeclared free).resolve_right
    (·.elim (RaisedEntry.unwritten rfl (by decide)) (by decide))
  slot _ free _ := (RaisedEntry.raised_undeclared free).resolve_right
    (·.elim (RaisedEntry.unwritten rfl (by decide)) (by decide))

/-- **Both scoped fields at `RaisedEntry.entry`**, for outputs that keep the weight, the count and the
payment. -/
theorem entry_fields (within : ∀ e a, R e a → Within C e a)
    (count : ∀ sc e a, R e a → exprPotential (RaisedEntry.entry 1 leadV2 .leading sc).w a ≤
      exprPotential (RaisedEntry.entry 1 leadV2 .leading sc).w e)
    (payment : ∀ sc e a, R e a →
      exprPotential (RaisedEntry.payment sc).w a ≤ exprPotential (RaisedEntry.payment sc).w e) :
    let p := pair (pair (value (RaisedEntry.entry 1 leadV2 .leading)) (value RaisedEntry.payment))
      (FreshCallValue.refined C)
    MemberScoped C R p ∧ EarlyScoped R p :=
  ⟨rank_member raised_names within count payment, rank_early raised_names within count payment⟩

/-- The unscoped bounds fail at that rank: a scope that declares `ecrecover` alone. -/
example {G : RawExpr → RawStmt → Prop} :
    ¬ BuiltinBoundsV2 (MemberRequest C) G (rank RaisedEntry.Raised C) :=
  guard_needed (sc := { funs := [("ecrecover", { params := [], body := [] })] })
    ((RaisedEntry.raised_undeclared (by decide)).resolve_right
      (·.elim (RaisedEntry.unwritten rfl (by decide)) (by decide)))
    (fun h => h.elim (by decide) fun h => absurd h.1 (by simp [RaisedEntry.partners, RaisedEntry.Undeclared])) rfl

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryScoped.member_le' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryScoped.early_le' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms early_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryScoped.statement_le' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryScoped.member' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryScoped.early' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms early
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryScoped.rank_member' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rank_member
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryScoped.rank_early' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rank_early
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryScoped.guard_needed' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms guard_needed
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryScoped.raised_names' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_names
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryScoped.entry_fields' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_fields

end Solidity.ElabKnotLaws.RankClosed.EntryScoped
