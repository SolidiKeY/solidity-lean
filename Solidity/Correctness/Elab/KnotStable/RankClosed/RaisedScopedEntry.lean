import Solidity.Correctness.Elab.KnotStable.RankClosed.BuiltinLoopPaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.ScopedEntryAssembly

/-!
# The scoped member and early entry bounds at the raised rank

`rank K u C` is the leading count and the payment of `DispatchReserve.raised`, with reserves 1 and 3
at the names in `K`, before `refined C`; `u` is the leading charge, `LeadingCount.lead` in use. This
file proves both fields of `ScopedEntryRoute.MemberScoped` and `EarlyScoped` there. The parent of
each comparison is a hoist, so what a component charges heads matters only in a call statement.

* `generated_rootless`, `early_rootless`: no statement of `Generated R` or `EarlyGenerated R`, and so
  none of the scoped relations, has a dispatch root (`DispatchReserve.roots`), at any depth. Such
  a statement costs its expressions and its loops, whatever the heads (`rootless_value`).
* `operand_below`, `named_below`: an operand, and the positional call of a call with named arguments,
  are below their parent in every scope, whatever calls and heads cost. Nothing is asked of `K`; the
  second asks that atoms are free (`DispatchReserve.Light`), as they are in each `scheme`.
* `member`, `early`: the fields at any charges that meet `Charges`, any heads and any last component
  that meets the landed bounds. `Charges` asks for `ecrecover` and `erc7201` only where the scope does
  not declare them. The three bounds on outputs are hypotheses: `within` (in `raised_member` and
  `raised_early`), `count` and `payment`.
* `member_requests`, `early_requests`: the field `request` alone, without a premise on outputs. They
  cover operands, named arguments, `ecrecover`, `erc7201` and the word of a byte prefix, the last at
  widths up to 32.
* `raised_member`, `raised_early`: the fields at `rank K u C`, if `K` meets `Names`. `callable_member`
  and `callable_early` are those at `K = DispatchReserve.Callable` and `u = LeadingCount.lead`.

`Names K` leaves out byte literals, the conversions `uint0`, `uint8`, …, `uint248`, `uint`, and
`uint256` and `keccak256`; and `K` may hold `abi.encode` only with `ecrecover` and `erc7201`. At
`LeadingCount.lead` **these conditions are also necessary** for the two fields together
(`names_of_scoped`, `raised_iff`): the byte literal and `ecrecover` for the member field, the others for
the early one. This is shown if `K` leaves out some name that starts with `#bytesPrefix`; a `K` that
holds all of those is not treated.

The bounds on outputs are not discharged here, and `Solidity.Goals.elabKernelTotal` is not proved.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedScopedEntry
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases
open DispatchReserve (Callable Light Scheme charge charge_le raised roots scheme scheme_light value)
open ElabLoopMeasure (stmtCount)
open LoopCodings (most peak)
open LoopPayment (hoistWeights)
open NestedOrdinaryOutside (stays_pair_iff)
open OutputCodings (callWeights count)
open RankPotential (Within)
open RankPotential.LexLift (bounds_narrow early_narrow)
open ScopedEntryRoute (EarlyScoped MemberScoped ScopedGenerated ScopedRequest Undeclared)
open SlicePayment (cost paymentAt sliced)
open StatementLexLift (pair rel_iff)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope} {e a : RawExpr}
  {s : RawStmt} {S T : ElabScope → Scheme}

/-! ## No generated statement has a dispatch root -/

/-- **`Generated R`**: neither the statement nor one in its blocks has a dispatch root. -/
theorem generated_rootless (h : Generated R e s) : s.flatMapDeep roots = [] := by
  cases h with
  | power _ _ body hs =>
    cases body
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [RawStmt.flatMapDeep, roots]
  | conditional _ body hs =>
    cases body <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    all_goals first
      | (rcases hs with rfl | rfl <;> simp [RawStmt.flatMapDeep, roots])
      | (subst hs; simp [RawStmt.flatMapDeep, roots])
  | array hs | bytes _ hs =>
    simp only [inlineArrayBody, bytesLiteralBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨_, _, rfl⟩ <;> simp [RawStmt.flatMapDeep, roots]
  | _ => simp [RawStmt.flatMapDeep, roots]

/-- **`EarlyGenerated R`**, likewise. -/
theorem early_rootless (h : EarlyGenerated R e s) : s.flatMapDeep roots = [] := by
  cases h with
  | prefixBytes => simp [RawStmt.flatMapDeep, roots]
  | prefixStep _ _ _ hs =>
    simp only [HoistBytesPrefix.stmts, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨_, _, rfl⟩ <;> simp [HoistBytesPrefix.step, RawStmt.flatMapDeep, roots]

/-- **Such a statement costs its expressions and its source loops**, whatever a head costs. -/
theorem rootless_value (h : s.flatMapDeep roots = []) : value S (.stmt s) sc =
    peak (exprPotential (S sc).w) s + (S sc).unit * stmtCount s := by
  simp only [value, Scheme.weight, h, most, Nat.max_zero]

/-! ## Operands and named arguments, at any charges -/

/-- Two components that do not rise and a last one that drops. -/
private theorem below {d p q : Call → ElabScope → Nat} {i j : Call} (first : d i sc ≤ d j sc)
    (second : p i sc ≤ p j sc) (last : q i sc < q j sc) : WellFoundedRelation.rel
      (pair (pair d p) q i sc) (pair (pair d p) q j sc) :=
  rel_iff.mpr (.of_stays (stays_pair_iff.mpr (.inr ⟨first, second⟩)) last)

/-- **An operand is below its parent**, in every scope and at any two schemes. -/
theorem operand_below (h : a ∈ operands e) : WellFoundedRelation.rel
    (pair (pair (value S) (value T)) (FreshCallValue.refined C) (.hoist a) sc)
    (pair (pair (value S) (value T)) (FreshCallValue.refined C) (.hoist e) sc) :=
  have part := BuiltinCodings.operand_part h
  below (part_potential_le _ _ _ part) (part_potential_le _ _ _ part)
    ((RefinedPotential.refined_bounds C).request _ _ _ (.operand h))

private theorem named_le (L : Light (S sc)) (f : String) (ns : List String) (args : List RawExpr) :
    value S (.hoist (namedCall C f ns args)) sc ≤ value S (.hoist (.named f ns args)) sc := by
  have := named_selection_potential (S sc).w ((C.structFields f).map (·.1)) ns args
  have := L.atom
  simp only [namedCall, value, exprPotential]; omega

/-- **The positional call built from named arguments is below its source**, in every scope and at any
two light schemes. -/
theorem named_below (L : Light (S sc)) (M : Light (T sc)) (f : String) (ns : List String)
    (args : List RawExpr) : WellFoundedRelation.rel
      (pair (pair (value S) (value T)) (FreshCallValue.refined C) (.hoist (namedCall C f ns args)) sc)
      (pair (pair (value S) (value T)) (FreshCallValue.refined C) (.hoist (.named f ns args)) sc) :=
  below (named_le L f ns args) (named_le M f ns args)
    ((RefinedPotential.refined_bounds C).request _ _ _ (.named f ns args))

/-! ## The fields at any charges that meet the conditions -/

/-- **The conditions on a charge of calls that may read the scope.** The names that the generated
statements and the masking expression of `erc7201` write are free, and `ecrecover` and `erc7201` pay
for `abi.encode` where the scope does not declare them. -/
structure Charges (c : ElabScope → String → Nat) : Prop where
  bytes : ∀ sc, c sc bytesLitName = 0
  cast : ∀ sc n, n ≤ 32 → c sc (tyName .uint (8 * n)) = 0
  masks : ∀ sc, c sc "uint256" = 0 ∧ c sc "keccak256" = 0
  recover : ∀ sc : ElabScope, sc.funs.all (·.1 != "ecrecover") = true →
    c sc "abi.encode" ≤ c sc "ecrecover"
  slot : ∀ sc : ElabScope, sc.funs.all (·.1 != "erc7201") = true →
    c sc "abi.encode" ≤ c sc "erc7201"

variable {c k l u : ElabScope → String → Nat} {d : String → Nat} {q : Call → ElabScope → Nat}

/-- The count of calls along a path meets the scoped conditions of `ScopedEntryAssembly`. Compare
`BuiltinCodings.depth_conditions`, which asks for `ecrecover` and `erc7201` in every scope. -/
theorem Charges.conditions (h : Charges c) :
    ScopedEntryAssembly.Conditions fun sc => count (c sc) where
  part _ _ _ := part_potential_le _ _ _
  quiet sc e st hz := by
    cases e <;> first
      | cases st; done
      | exact Nat.le_zero.mp (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _))
          (potentials_le _ _ _ fun a ha => Nat.le_of_eq (hz a ha)))
      | simp_all [RawExpr.parts, count, exprPotential, callWeights]
  bytes sc bs := Nat.le_zero.mp <| Nat.le_trans (bytesLit_potential_le _ bs) (Nat.le_of_eq (h.bytes sc))
  cast sc n a hn ha := by
    have := h.cast sc n hn
    simp_all [count, exprPotential, exprPotentials, callWeights]
  named sc f gs ns args _ := by
    have := named_selection_potential (callWeights (c sc)) gs ns args
    simp only [count, exprPotential, callWeights, BuiltinCodings.ordered] at this ⊢; omega
  recover sc args free := Nat.add_le_add_right (h.recover sc free) _
  slot sc a free := by
    have := h.slot sc free
    have := h.masks sc
    simp only [erc7201Synth, count, exprPotential, exprPotentials, callWeights]; omega

/-- A charge that does not read the scope meets the unscoped conditions. -/
theorem Charges.builtin (h : Charges fun _ => d) : BuiltinCodings.Charges d where
  bytes := h.bytes { funs := [] }
  cast := h.cast { funs := [] }
  recover := h.recover { funs := [] } rfl
  slot := by have := h.slot { funs := [] } rfl; have := h.masks { funs := [] }; omega

/-- The leading count at the charge `c`, a head costing what `k` says. -/
abbrev leading (c k : ElabScope → String → Nat) : Call → ElabScope → Nat :=
  value fun sc => scheme (c sc) (k sc) .leading

/-- The payment at the charge `d`, a head costing what `l` says. -/
abbrev payment (d : String → Nat) (l : ElabScope → String → Nat) : Call → ElabScope → Nat :=
  value fun sc => scheme d (l sc) .payment

private theorem leading_peak (h : s.flatMapDeep roots = []) :
    leading c k (.stmt s) sc ≤ peak (count (c sc)) s :=
  Nat.le_of_eq ((rootless_value h).trans (congrArg (_ + ·) (Nat.zero_mul _)))

private theorem payment_eq (h : s.flatMapDeep roots = []) :
    payment d l (.stmt s) sc = paymentAt d (.stmt s) sc :=
  (rootless_value h).trans (congrArg (_ + ·) (Nat.one_mul _))

/-- **`MemberScoped`** at any charges that meet `Charges`, whatever heads cost. -/
theorem member (first : Charges c) (second : Charges fun _ => d)
    (count : ∀ sc e a, R e a → count (c sc) a ≤ count (c sc) e)
    (payment : ∀ e a, R e a → cost d a ≤ cost d e)
    (last : BuiltinBoundsV2 (MemberRequest C) (Generated R) q) :
    MemberScoped C R (pair (pair (leading c k) (RaisedScopedEntry.payment d l)) q) :=
  have N := (BuiltinLoopPaymentCharges.noRise_of_charges (C := C) second.builtin payment).1
  have ask {sc e a} (h : MemberRequest C e a) : ScopedEntryAssembly.PaymentAt (leading c k)
      (RaisedScopedEntry.payment d l) q sc (.hoist e) (.hoist a) := fun _ =>
    ⟨N.request sc e a h, fun _ => last.request sc e a h⟩
  ScopedEntryAssembly.member_scoped first.conditions count (fun _ _ => rfl)
    (fun _ _ _ h => leading_peak (generated_rootless h.2))
    { operand := fun _ _ _ h => ask (.operand h)
      named := fun _ f ns args => ask (.named f ns args)
      recover := fun _ args _ => ask (.ecrecover args)
      statement := fun sc e s h _ => ⟨by
        rw [payment_eq (generated_rootless h.2)]; exact N.statement sc e s h.2,
        fun _ => last.statement sc e s h.2⟩ }

/-- **`EarlyScoped`** at any charges that meet `Charges`, whatever heads cost. -/
theorem early (first : Charges c) (second : Charges fun _ => d)
    (count : ∀ sc e a, R e a → count (c sc) a ≤ count (c sc) e)
    (payment : ∀ e a, R e a → cost d a ≤ cost d e)
    (last : BuiltinBoundsV2 EarlyRequest (EarlyGenerated R) q) :
    EarlyScoped R (pair (pair (leading c k) (RaisedScopedEntry.payment d l)) q) :=
  have N := (BuiltinLoopPaymentCharges.noRise_of_charges (C := default) second.builtin payment).2
  have ask {sc e a} (h : EarlyRequest e a) : ScopedEntryAssembly.PaymentAt (leading c k)
      (RaisedScopedEntry.payment d l) q sc (.hoist e) (.hoist a) := fun _ =>
    ⟨N.request sc e a h, fun _ => last.request sc e a h⟩
  ScopedEntryAssembly.early_scoped first.conditions count (fun _ _ => rfl)
    (fun _ _ _ _ h => leading_peak (early_rootless h))
    { slot := fun _ a _ => ask (.erc7201 a)
      prefixWord := fun _ _ a _ w _ hf hn => ask (.prefixWord a w hf hn)
      statement := fun sc e s _ h _ => ⟨by
        rw [payment_eq (early_rootless h)]; exact N.statement sc e s h,
        fun _ => last.statement sc e s h⟩ }

/-! ## At the raised rank -/

variable {K : String → Prop} {r : Nat}

/-- **The raised rank**, at the leading charge `u`. -/
noncomputable abbrev rank (K : String → Prop) (u : ElabScope → String → Nat) (C : Contract) :
    Call → ElabScope → (Nat × Nat) × Nat :=
  pair (pair (value (raised K 1 u .leading))
    (value (raised K 3 (fun _ => sliced hoistWeights.call) .payment))) (FreshCallValue.refined C)

/-- **What `K` owes the names that these requests and statements write.** -/
structure Names (K : String → Prop) : Prop where
  bytes : ¬ K bytesLitName
  cast : ∀ n, n ≤ 32 → ¬ K (tyName .uint (8 * n))
  masks : ¬ K "uint256" ∧ ¬ K "keccak256"
  recover : K "abi.encode" → K "ecrecover"
  slot : K "abi.encode" → K "erc7201"

/-- **`Callable` meets them**: it holds none of the names that have to be free, nor `abi.encode`. -/
theorem callable_names : Names Callable :=
  have cast : (castTy? "uint256").isSome := by
    unfold castTy?; cases narrowTy? "uint256" <;> rfl
  have encode : ¬ Callable "abi.encode" := (·.elim (by decide) fun h => absurd h.2.1 (by decide))
  { bytes := DispatchReserve.callable_written _ (.fixed (by decide))
    cast := fun _ _ => DispatchReserve.callable_written _ (.type _ _)
    masks := ⟨DispatchReserve.callable_written _ (.primitive (.inr (.inl cast))),
      DispatchReserve.callable_written _ (.fixed (by decide))⟩
    recover := fun h => (encode h).elim
    slot := fun h => (encode h).elim }

/-- **A reserve at such a `K` keeps the conditions.** -/
theorem Charges.raise (h : Charges u) (names : Names K) (r : Nat) :
    Charges fun sc => charge K r (u sc) := by
  have mono {sc f g} (low : u sc f ≤ u sc g) (mem : K f → K g) :
      charge K r (u sc) f ≤ charge K r (u sc) g := by
    unfold charge; split <;> split <;> first | omega | (rename_i hf hg; exact (hg (mem hf)).elim)
  exact {
    bytes := fun sc => (if_neg names.bytes).trans (h.bytes sc)
    cast := fun sc n hn => (if_neg (names.cast n hn)).trans (h.cast sc n hn)
    masks := fun sc => ⟨(if_neg names.masks.1).trans (h.masks sc).1,
      (if_neg names.masks.2).trans (h.masks sc).2⟩
    recover := fun sc free => mono (h.recover sc free) names.recover
    slot := fun sc free => mono (h.slot sc free) names.slot }

/-- The leading charge in use meets the conditions. -/
theorem lead_charges : Charges LeadingCount.lead where
  bytes _ := LeadingCount.lead_other (by decide)
  cast _ _ _ := LeadingCount.lead_other (PassCodings.coding_unwritten (.type _ _))
  masks _ := ⟨LeadingCount.lead_other (by decide), LeadingCount.lead_other (by decide)⟩
  recover _ := LeadingCount.recover
  slot _ free := Nat.le_trans (Nat.le_add_left _ _) (LeadingCount.slot free)

/-- So does the charge of the payment. -/
theorem sliced_charges : Charges fun _ => sliced hoistWeights.call where
  bytes _ := BuiltinLoopPaymentCharges.charges_sliced.bytes
  cast _ := BuiltinLoopPaymentCharges.charges_sliced.cast
  masks _ := by decide
  recover _ _ := by decide
  slot _ _ := by decide

/-- **`MemberScoped` at the raised rank**, for outputs that keep the weight, the count and the
payment. -/
theorem raised_member (names : Names K) (first : Charges u) (within : ∀ e a, R e a → Within C e a)
    (count : ∀ sc e a, R e a → count (charge K 1 (u sc)) a ≤ count (charge K 1 (u sc)) e)
    (payment : ∀ e a, R e a → cost (charge K 3 (sliced hoistWeights.call)) a ≤
      cost (charge K 3 (sliced hoistWeights.call)) e) : MemberScoped C R (rank K u C) :=
  member (first.raise names 1) (sliced_charges.raise names 3) count payment
    (bounds_narrow within (RefinedPotential.refined_bounds C))

/-- **`EarlyScoped` at the raised rank**, for the same outputs. -/
theorem raised_early (names : Names K) (first : Charges u) (within : ∀ e a, R e a → Within C e a)
    (count : ∀ sc e a, R e a → count (charge K 1 (u sc)) a ≤ count (charge K 1 (u sc)) e)
    (payment : ∀ e a, R e a → cost (charge K 3 (sliced hoistWeights.call)) a ≤
      cost (charge K 3 (sliced hoistWeights.call)) e) : EarlyScoped R (rank K u C) :=
  early (first.raise names 1) (sliced_charges.raise names 3) count payment
    (early_narrow within (RefinedPotential.refined_early C))

/-- **Every member request is below its parent**, `ecrecover` where the scope does not declare it. -/
theorem member_requests (names : Names K) (first : Charges u) (h : ScopedRequest C sc e a) :
    WellFoundedRelation.rel (rank K u C (.hoist a) sc) (rank K u C (.hoist e) sc) :=
  (raised_member (R := fun _ _ => False) names first nofun nofun nofun).request sc e a h

/-- **Every early request is below its parent**, where the scope does not declare the called name. -/
theorem early_requests (names : Names K) (first : Charges u)
    (free : Undeclared (fun _ => true) sc e) (h : EarlyRequest e a) :
    WellFoundedRelation.rel (rank K u C (.hoist a) sc) (rank K u C (.hoist e) sc) :=
  (raised_early (R := fun _ _ => False) names first nofun nofun nofun).request sc e a ⟨free, h⟩

/-- **`MemberScoped` at `Callable`** and the leading count in use. -/
theorem callable_member (within : ∀ e a, R e a → Within C e a)
    (count : ∀ sc e a, R e a → count (charge Callable 1 (LeadingCount.lead sc)) a ≤
      count (charge Callable 1 (LeadingCount.lead sc)) e)
    (payment : ∀ e a, R e a → cost (charge Callable 3 (sliced hoistWeights.call)) a ≤
      cost (charge Callable 3 (sliced hoistWeights.call)) e) :
    MemberScoped C R (rank Callable LeadingCount.lead C) :=
  raised_member callable_names lead_charges within count payment

/-- **`EarlyScoped` at `Callable`** and the leading count in use. -/
theorem callable_early (within : ∀ e a, R e a → Within C e a)
    (count : ∀ sc e a, R e a → count (charge Callable 1 (LeadingCount.lead sc)) a ≤
      count (charge Callable 1 (LeadingCount.lead sc)) e)
    (payment : ∀ e a, R e a → cost (charge Callable 3 (sliced hoistWeights.call)) a ≤
      cost (charge Callable 3 (sliced hoistWeights.call)) e) :
    EarlyScoped R (rank Callable LeadingCount.lead C) :=
  raised_early callable_names lead_charges within count payment

/-! ## The conditions on `K` are needed -/

private theorem not_above {i j : Call} (low : WellFoundedRelation.rel
    (pair (pair (value S) (value T)) q i sc) (pair (pair (value S) (value T)) q j sc)) :
    value S i sc ≤ value S j sc ∧ (value S i sc = value S j sc → value T i sc ≤ value T j sc) := by
  have := stays_pair_iff.mp (StatementLexLift.Falls.stays (rel_iff.mp low))
  unfold NestedOrdinaryOutside.NestedLow at this; omega

/-- The two raised components in use before any last component `q`. -/
private noncomputable abbrev before (K : String → Prop) (q : Call → ElabScope → Nat) :
    Call → ElabScope → (Nat × Nat) × Nat :=
  pair (pair (value (raised K 1 LeadingCount.lead .leading))
    (value (raised K 3 (fun _ => sliced hoistWeights.call) .payment))) q

private theorem charge_in {f : String} {v : String → Nat} (h : K f) : charge K r v f = max (v f) r :=
  if_pos h

private theorem charge_out {f : String} {v : String → Nat} (h : ¬ K f) : charge K r v f = v f :=
  if_neg h

private theorem leads : LeadingCount.lead { funs := [] } "abi.encode" = 1 ∧
    LeadingCount.lead { funs := [] } "ecrecover" = 1 ∧
    LeadingCount.lead { funs := [] } "erc7201" = 1 := by decide

private theorem bytes_needed (M : MemberScoped C R (before K q)) : ¬ K bytesLitName := fun h => by
  have shape : Generated R (.binop .pow (.num 0) (.num 0)) _ :=
    .power (x := .num 0) (y := .num 0) (.inl rfl) (.inl rfl) (.intro 256 "r" "i") (.tail _ (.head _))
  have low := (not_above (M.statement { funs := [] } (.binop .pow (.num 0) (.num 0)) _
    ⟨True.intro, shape⟩)).1
  rw [rootless_value (generated_rootless shape)] at low
  have lit : charge K 1 (LeadingCount.lead { funs := [] }) bytesLitName ≤ 0 := by
    refine Nat.le_trans ?_ low
    simp only [raised, scheme, callWeights, exprPotential, peak, LoopCodings.peaks, most,
      RawStmt.exprs, RawLoopSpec.exprs, RawExpr.bytesLit]
    omega
  rw [charge_in h] at lit; omega

private theorem recover_needed (M : MemberScoped C R (before K q)) (h : K "abi.encode") :
    K "ecrecover" := Classical.byContradiction fun no => by
  have low : charge K 1 (LeadingCount.lead { funs := [] }) "abi.encode" + 0 =
      charge K 1 (LeadingCount.lead { funs := [] }) "ecrecover" + 0 →
      charge K 3 (sliced hoistWeights.call) "abi.encode" + 0 ≤
        charge K 3 (sliced hoistWeights.call) "ecrecover" + 0 :=
    (not_above (M.request { funs := [] } _ _ (.ecrecover [] rfl))).2
  rw [charge_in h, charge_in h, charge_out no, charge_out no, leads.1, leads.2.1,
    show sliced hoistWeights.call "ecrecover" = 0 by decide] at low
  have := low rfl; omega

private theorem slot_eval (p : DispatchReserve.Part) (u : ElabScope → String → Nat) :
    value (raised K r u p) (.hoist (erc7201Synth (.num 0))) sc =
      2 * charge K r (u sc) "uint256" + 2 * charge K r (u sc) "keccak256" +
        charge K r (u sc) "abi.encode" := by
  cases p <;> simp only [erc7201Synth, value, raised, scheme, SlicePayment.withCalls, hoistWeights,
    callWeights, exprPotential, exprPotentials] <;> omega

private theorem slot_needed (E : EarlyScoped R (before K q)) :
    (¬ K "uint256" ∧ ¬ K "keccak256") ∧ (K "abi.encode" → K "erc7201") := by
  have low := not_above (E.request { funs := [] } (.call "erc7201" [.num 0]) _
    ⟨fun _ => rfl, .erc7201 (.num 0)⟩)
  rw [slot_eval, slot_eval,
    show value (raised K 1 LeadingCount.lead .leading) (.hoist (.call "erc7201" [.num 0]))
      { funs := [] } = charge K 1 (LeadingCount.lead { funs := [] }) "erc7201" from rfl,
    show value (raised K 3 (fun _ => sliced hoistWeights.call) .payment)
      (.hoist (.call "erc7201" [.num 0])) { funs := [] } =
        charge K 3 (sliced hoistWeights.call) "erc7201" from rfl] at low
  have encode := (charge_le (K := K) (r := 1) (LeadingCount.lead { funs := [] }) "abi.encode").1
  have bound := (charge_le (K := K) (r := 1) (LeadingCount.lead { funs := [] }) "erc7201").2
  rw [leads.1] at encode
  rw [leads.2.2] at bound
  have masks : ¬ K "uint256" ∧ ¬ K "keccak256" := by
    constructor <;> intro h <;>
      have := charge_in (r := 1) (v := LeadingCount.lead { funs := [] }) h <;> omega
  refine ⟨masks, fun h => Classical.byContradiction fun no => ?_⟩
  have free := lead_charges.masks { funs := [] }
  have paid : sliced hoistWeights.call "erc7201" = 0 := by decide
  have first := low.2
  rw [charge_out masks.1, charge_out masks.2, charge_in h, charge_in h, charge_out no,
    charge_out no, leads.1, leads.2.2, free.1, free.2, paid] at first
  have := first rfl; omega

private theorem cast_needed {f : String} (hf : f.startsWith "#bytesPrefix" = true) (out : ¬ K f)
    (E : EarlyScoped R (before K q)) (n : Nat) (hn : n ≤ 32) : ¬ K (tyName .uint (8 * n)) :=
  fun h => by
  have low : charge K 1 (LeadingCount.lead { funs := [] }) (tyName .uint (8 * n)) + 0 ≤
      charge K 1 (LeadingCount.lead { funs := [] }) f + 0 :=
    (not_above (E.request { funs := [] } (.call f [.num 0]) _
      ⟨fun _ => rfl, .prefixWord (.num 0) "w" hf hn⟩)).1
  have free : f ∉ CallCodings.coders := fun hc => by
    have other : ∀ g ∈ CallCodings.coders, g.data.take 12 ≠ "#bytesPrefix".data := by decide
    have := (Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk f.data
      "#bytesPrefix".data).symm.trans hf
    exact other f hc (of_decide_eq_true this)
  rw [charge_in h, charge_out out, LeadingCount.lead_other free] at low
  omega

/-- **Both scoped fields imply `Names K`**, whatever follows the two components. The witnesses, in
the scope without functions, are `0 ** 0` for the byte literal, `ecrecover()`, `erc7201(0)`, and the
word of the byte prefix `f` that `K` leaves out. -/
theorem names_of_scoped {f : String} (hf : f.startsWith "#bytesPrefix" = true) (out : ¬ K f)
    (M : MemberScoped C R (pair (pair (value (raised K 1 LeadingCount.lead .leading))
      (value (raised K 3 (fun _ => sliced hoistWeights.call) .payment))) q))
    (E : EarlyScoped R (pair (pair (value (raised K 1 LeadingCount.lead .leading))
      (value (raised K 3 (fun _ => sliced hoistWeights.call) .payment))) q)) : Names K where
  bytes := bytes_needed M
  cast := cast_needed hf out E
  masks := (slot_needed E).1
  recover := recover_needed M
  slot := (slot_needed E).2

/-- **`Names K` is exact at the raised rank** for the two fields together, at outputs that keep the three bounds and a `K` that
leaves out a name of a byte prefix. -/
theorem raised_iff {f : String} (hf : f.startsWith "#bytesPrefix" = true) (out : ¬ K f)
    (within : ∀ e a, R e a → Within C e a)
    (count : ∀ sc e a, R e a → count (charge K 1 (LeadingCount.lead sc)) a ≤
      count (charge K 1 (LeadingCount.lead sc)) e)
    (payment : ∀ e a, R e a → cost (charge K 3 (sliced hoistWeights.call)) a ≤
      cost (charge K 3 (sliced hoistWeights.call)) e) :
    MemberScoped C R (rank K LeadingCount.lead C) ∧ EarlyScoped R (rank K LeadingCount.lead C) ↔
      Names K :=
  ⟨fun ⟨M, E⟩ => names_of_scoped hf out M E, fun names =>
    ⟨raised_member names lead_charges within count payment,
      raised_early names lead_charges within count payment⟩⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedScopedEntry.generated_rootless' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms generated_rootless
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedScopedEntry.early_rootless' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms early_rootless
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedScopedEntry.operand_below' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms operand_below
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedScopedEntry.named_below' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms named_below
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedScopedEntry.member' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedScopedEntry.early' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms early
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedScopedEntry.member_requests' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member_requests
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedScopedEntry.early_requests' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms early_requests
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedScopedEntry.callable_member' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callable_member
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedScopedEntry.callable_early' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callable_early
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedScopedEntry.raised_iff' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_iff

end Solidity.ElabKnotLaws.RankClosed.RaisedScopedEntry
