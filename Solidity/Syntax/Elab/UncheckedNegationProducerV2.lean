import Solidity.Syntax.Elab.Arms
import Solidity.Syntax.Elab.ValuesV2
import Solidity.Syntax.Elab.UncheckedQuotRemProducerV2.CaptureLaws
import Solidity.Syntax.Elab.UncheckedNegationComputationV2

/-!
# Unchecked negation producer v2: candidate API

Additive production helper for unchecked negation. The public elaborator does not yet
select this helper. The consumer owns receipt binding and Source simulation.
The allocator conservatively reserves indices reported by the naming scheme.
The shared reader treats noncanonical spellings such as default `se01` as
ordinary caller bindings.

The helper computation and placement retain both actual captures and writeback.
Runtime controls reuse the retained transport. The original candidate hooks
remain intact; `statementRaw` proves actual preprocessing and raw writeback.
Public installation and consumer acceptance remain separate; this API is unfrozen.

The raw computation API forwards to `UncheckedNegationComputationV2`, whose
imports stay below `Stmt`. This module retains the original producer signatures
and proof contracts. `statementRaw` remains the guarded production hook;
`withRawHook` alone is not an installation endpoint. The computation equations
cover errors and both state layers, and placement reuses actual `SProg.chain`.
-/
namespace Solidity.UncheckedNegationProducerV2

variable [FreshNames]

/-- Reserve caller locals, roots, enum/function names, reader names and the
raw hook's two names. Raw caller spellings and all metadata stay unchanged. -/
def occupied (C : Contract) (Γ : ECtx) (sc : ElabScope) (dest operand : String) :
    List String :=
  UncheckedNegationComputationV2.occupied C Γ sc dest operand

/-- Reuse the existing allocator, which reserves every candidate index from
`FreshNames.parse`. This function never rejects an input. -/
def start (C : Contract) (Γ : ECtx) (sc : ElabScope) (d a : String) (k : Nat) : Nat :=
  UncheckedNegationComputationV2.start C Γ sc d a k

/-- Reservation never moves the caller's counter backwards. -/
theorem counter_le_start (C : Contract) (Γ : ECtx) (sc : ElabScope)
    (d a : String) (k : Nat) : k ≤ start C Γ sc d a k :=
  ValuesV2.le_nextIndex _ _

/-- Every allocation at or above the reserved counter avoids every interpreted
protected name, without requiring caller names to be distinct. -/
theorem allocation_ne (C : Contract) (Γ : ECtx) (sc : ElabScope)
    (d a x base : String) (k j : Nat) (hx : x ∈ occupied C Γ sc d a)
    (hj : start C Γ sc d a k ≤ j) : Var.fresh base j ≠ Var.ofName x := by
  cases hp : FreshNames.parse x with
  | none => simp only [Var.ofName, hp, ne_eq, reduceCtorEq, not_false_eq_true]
  | some id =>
    rcases id with ⟨b, i⟩
    by_cases hname : (x == FreshNames.name b i) = true
    · have hi := ValuesV2.parsed_lt_nextIndex (occupied C Γ sc d a) k x (b, i) hx hp
      intro h
      have he := congrArg Var.idx h
      simp only [Var.ofName, hp, hname, ↓reduceIte, Var.idx] at he
      change i < start C Γ sc d a k at hi
      omega
    · simp only [Var.ofName, hp, hname, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true]

/-- The selected `se` declaration is interpreted as the allocated variable
for every lawful production naming instance. -/
theorem se_identity (j : Nat) :
    Var.ofName (toString (Var.fresh "se" j)) = Var.fresh "se" j :=
  Var.ofName_toString_fresh "se" (by simp) j

/-- The selected spelling passes the original declaration freshness check.
This derives raw-name freshness from semantic reservation, rather than adding
freshness as an input restriction. -/
theorem checkFresh_reserved (C : Contract) (Γ : ECtx) (sc : ElabScope)
    (d a : String) (k j : Nat) (hj : start C Γ sc d a k ≤ j) :
    checkFresh C Γ (toString (Var.fresh "se" j)) = .ok () := by
  let x := toString (Var.fresh "se" j)
  have absent : x ∉ occupied C Γ sc d a := by
    intro hx
    exact allocation_ne C Γ sc d a x "se" k j hx hj (se_identity j).symm
  have noLookup {α : Type} (rows : List (String × α))
      (incl : ∀ name, name ∈ rows.map Prod.fst → name ∈ occupied C Γ sc d a) :
      Semantics.lookupBy x rows = none := by
    cases h : Semantics.lookupBy x rows with
    | none => rfl
    | some value =>
      have hm : x ∈ rows.map Prod.fst := List.mem_map.mpr
        ⟨(x, value), Semantics.lookupBy_eq_some_mem h, rfl⟩
      exact False.elim (absent (incl x hm))
  have localsNone := noLookup Γ (by
    intro name hm
    simp only [occupied,UncheckedNegationComputationV2.occupied, List.mem_append, hm, or_true, true_or])
  have rootsNone := noLookup C.vars (by
    intro name hm
    simp only [occupied,UncheckedNegationComputationV2.occupied, List.mem_append, hm, or_true, true_or])
  change checkFresh C Γ x = .ok ()
  simpa only [checkFresh, Contract.rootType, localsNone, rootsNone,
    Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]

/-- Reservation changes only the fresh counter before invoking the action.
Reader, complete local metadata, and both memo fields remain available. -/
def reserved {α : Type} (C : Contract) (d a : String) (action : ElabM α) : ElabM α :=
  UncheckedNegationComputationV2.reserved C d a action

/-- Exact state-transformer contract, on both success and failure. -/
theorem reserved_run {α : Type} (C : Contract) (d a : String) (action : ElabM α)
    (sc : ElabScope) (Γ : ECtx) (k : Nat) (memo : CallMemo) :
    reserved C d a action sc (Γ, k) memo =
      action sc (Γ, start C Γ sc d a k) memo := rfl

/-- Candidate inner hook for the normalized local unchecked negation route.
These are the actual production cast and assignment helpers, in their original
order. The enclosing unchecked scope must restore locals as `elabBranchWith`
does, retaining the final counter and memo. `bits` must be bound to the operand's
negation width, not the destination width. Prior narrowing and conversion
selection (including enum-before-cast precedence) are not yet bound to this
candidate. No public selector is changed. -/
def produce (C : Contract) (rc : ElabRec C) (bits : Nat) (d a : String) :
    ElabM (SProg C) := reserved C d a do
  let (P, u) ← castCapture C "uint" (.name a)
  let (Q, z) ← castCapture C (tyName .int bits) (.binop .subW (.num 0) u)
  let R ← elabStmt1With C rc (.assign (.name d) z)
  pure (P ++ Q ++ R)

/-- Full candidate hook computation. A failed stage stops before the next;
all successful state and memo outputs feed the next stage without projection.
This equation is not yet a theorem identifying the resulting typed program. -/
theorem produce_run (C : Contract) (rc : ElabRec C) (bits : Nat) (d a : String)
    (sc : ElabScope) (Γ : ECtx) (k : Nat) (memo : CallMemo) :
    produce C rc bits d a sc (Γ, k) memo = (do
      let (((P, u), st₁), m₁) ←
        castCapture C "uint" (.name a) sc (Γ, start C Γ sc d a k) memo
      let (((Q, z), st₂), m₂) ←
        castCapture C (tyName .int bits) (.binop .subW (.num 0) u) sc st₁ m₁
      let ((R, st₃), m₃) ← elabStmt1With C rc (.assign (.name d) z) sc st₂ m₂
      pure ((P ++ Q ++ R, st₃), m₃)) := by
  have run_three (f : ElabM (SProg C × RawExpr))
      (g : RawExpr → ElabM (SProg C × RawExpr))
      (h : RawExpr → ElabM (SProg C)) (st : ECtx × Nat) :
      (do let (P, u) ← f
          let (Q, z) ← g u
          let R ← h z
          pure (P ++ Q ++ R) : ElabM (SProg C)) sc st memo = (do
        let (((P, u), st₁), m₁) ← f sc st memo
        let (((Q, z), st₂), m₂) ← g u sc st₁ m₁
        let ((R, st₃), m₃) ← h z sc st₂ m₂
        pure ((P ++ Q ++ R, st₃), m₃)) := rfl
  rw [produce, reserved_run]
  exact run_three (castCapture C "uint" (.name a))
    (fun u => castCapture C (tyName .int bits) (.binop .subW (.num 0) u))
    (fun z => elabStmt1With C rc (.assign (.name d) z)) _

/-- The actual first cast emits its checked operand and declaration, retaining
raw metadata and intrinsic resolution as separate local facts. Freshness stays
an executed check here; `uint_capture_reserved` derives it from allocation. -/
theorem uint_capture (C : Contract) (Γ : ECtx) (a : String) (n k : Nat)
    (rows : List (String × Nat))
    (ha : Semantics.lookupBy a Γ = some (.val .int n rows))
    (ia : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) :
    castCapture C "uint" (.name a) sc (Γ, k) memo = (do
      checkFresh C Γ (toString (Var.fresh "se" k))
      pure ((([SStmt.of Γ.toNCtx (.declLocal .uint (.fresh "se" k)
        (some (.unop .toUint rfl rfl (.simple (.local ia)))))],
        .name (toString (Var.fresh "se" k))),
        ((toString (Var.fresh "se" k), .val .uint 256) :: Γ, k + 1)), memo)) := by
  have hc : castTy? "uint" = some (.uint, 256) := by
    unfold castTy? narrowTy?
    rw [Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk
      "uint".data "uint".data]
    simp only [show decide ("uint".data.take "uint".data.length = "uint".data) = true from rfl,
      ↓reduceIte]
    rw [Correctness.Lowering.Total.FunctionTypeParserLaws.Str.drop_mk "uint".data 4]
    rfl
  have ht := UncheckedQuotRemProducerV2.raw_name_type C Γ a .int n rows ha
  have hs := UncheckedQuotRemProducerV2.name_synth C Γ.toNCtx a .int ia hta hia
  have us := UncheckedQuotRemProducerV2.synth_unary C Γ.toNCtx .toUint .int
    (.name a) (.simple (.local ia)) (by decide) rfl hs
  have uc := UncheckedQuotRemProducerV2.check_unary_value C Γ.toNCtx .uint .toUint
    (.name a) _ (by decide) us
  rw [UncheckedQuotRemProducerV2.castCapture_run]
  simp only [hc, ht, RawExpr.litVal?, lowBits,
    show (PrimTy.int == PrimTy.uint) = false from rfl,
    show (PrimTy.uint == PrimTy.int) = false from rfl,
    show (PrimTy.int == PrimTy.int) = true from rfl,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.le_refl, uc,
    bind, Except.bind, pure, Except.pure]

/-- Reservation discharges the first production declaration's freshness check;
its name, typed value, full local context, next counter and memo are computed. -/
theorem uint_capture_reserved (C : Contract) (Γ : ECtx) (d a : String) (n k : Nat)
    (rows : List (String × Nat))
    (ha : Semantics.lookupBy a Γ = some (.val .int n rows))
    (ia : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) :
    let j := start C Γ sc d a k
    reserved C d a (castCapture C "uint" (.name a)) sc (Γ, k) memo =
      .ok ((([SStmt.of Γ.toNCtx (.declLocal .uint (.fresh "se" j)
        (some (.unop .toUint rfl rfl (.simple (.local ia)))))],
        .name (toString (Var.fresh "se" j))),
        ((toString (Var.fresh "se" j), .val .uint 256) :: Γ, j + 1)), memo) := by
  dsimp only
  rw [reserved_run, uint_capture C Γ a n _ rows ha ia hta hia,
    checkFresh_reserved C Γ sc d a k _ (Nat.le_refl _)]
  rfl

/-- The second capture is fresh in the actual context left by the first. -/
theorem second_fresh (C : Contract) (Γ : ECtx) (sc : ElabScope) (d a : String) (k : Nat) :
    let j := start C Γ sc d a k
    checkFresh C ((toString (Var.fresh "se" j), .val .uint 256) :: Γ)
      (toString (Var.fresh "se" (j + 1))) = .ok () := by
  dsimp only
  have different : toString (Var.fresh "se" (start C Γ sc d a k + 1)) ≠
      toString (Var.fresh "se" (start C Γ sc d a k)) := by
    intro same
    have indices := congrArg (fun x => (Var.ofName x).idx) same
    simp only [se_identity, Var.idx] at indices
    omega
  have old := checkFresh_reserved C Γ sc d a k _ (Nat.le_succ _)
  simpa only [checkFresh, Semantics.lookupBy, different, ↓reduceIte] using old

open UncheckedQuotRemProducerV2 in
/-- The raw signed cast checks to the existing typed `signedWord`, so its
execution can reuse NegationCastTransport. This is checker computation only. -/
theorem signedAt_check (C : Contract) (Γ : NCtx) (n : Nat)
    (w : RawExpr) (v : Val C Γ.ctx .uint)
    (nonlit : w.isLit = false) (nonconst : w.constRat? = none)
    (ws : synth C Γ w = .ok (.val .uint v))
    (wc : check C Γ .uint w = .ok v) :
    check C Γ .int (signedAt n w) = .ok (UncheckedEntryV2.signedWord n v) := by
  by_cases narrow : n < 256
  · have halfRange := PrimTy.inRange_uint_of_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : n-1 < 256))
    have modRange := PrimTy.inRange_uint_of_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) narrow)
    have ps := synth_uint_literal_op C Γ .addW w _ (2^(n-1)) halfRange
      rfl (Or.inl rfl) nonlit nonconst ws wc
    have pc := check_binary_value C Γ .uint .addW w (.num (2^(n-1))) _ nonlit nonconst ps
    let plus : RawExpr := .binop .addW w (.num (2^(n-1)))
    have plusConst : plus.constRat? = none := by simp [plus, RawExpr.constRat?, nonconst]
    have ms := synth_uint_literal_op C Γ .mod plus _ (2^n) modRange
      rfl (Or.inr (Or.inl rfl)) rfl plusConst ps pc
    have mc := check_binary_value C Γ .uint .mod plus (.num (2^n)) _ rfl plusConst ms
    let cut : RawExpr := .binop .mod plus (.num (2^n))
    have cutConst : cut.constRat? = none := by simp [cut, RawExpr.constRat?, plusConst]
    have ss := synth_uint_literal_op C Γ .subW cut _ (2^(n-1)) halfRange
      rfl (Or.inr (Or.inr rfl)) rfl cutConst ms mc
    have out := synth_unary C Γ .toInt .uint (.binop .subW cut (.num (2^(n-1)))) _
      (by decide) rfl ss
    have final := check_unary_value C Γ .int .toInt _ _ (by decide) out
    simpa only [signedAt, UncheckedEntryV2.signedWord, UncheckedEntryV2.lowWord,
      narrow, show ¬256 ≤ n by omega, ↓reduceIte, ↓reduceDIte, plus, cut] using final
  · have out := synth_unary C Γ .toInt .uint w v (by decide) rfl ws
    have final := check_unary_value C Γ .int .toInt w _ (by decide) out
    simpa only [signedAt, UncheckedEntryV2.signedWord, narrow,
      show 256 ≤ n by omega, ↓reduceIte, ↓reduceDIte] using final

open UncheckedQuotRemProducerV2 in
/-- The actual literal-left word subtraction reads the unsigned capture once.
Both synthesis and checking return the expression used by the retained transport. -/
theorem neg_word_checks (C : Contract) (Γ : NCtx) (u : String)
    (i : Idx Γ.ctx (.val .uint))
    (ht : Γ.lookupTy (Var.ofName u) = some (.val .uint))
    (hi : Γ.idx (Var.ofName u) (.val .uint) = .ok i) :
    let v : Val C Γ.ctx .uint := .binop .subW rfl rfl
      (.simple (.lit 0 (by decide))) (.simple (.local i))
    synth C Γ (.binop .subW (.num 0) (.name u)) = .ok (.val .uint v) ∧
      check C Γ .uint (.binop .subW (.num 0) (.name u)) = .ok v := by
  have ns := name_synth C Γ u .uint i ht hi
  have nc := name_check C Γ u .uint i ht hi
  have zero := literal_check C Γ .uint 0 (by decide)
  have word : synth C Γ (.binop .subW (.num 0) (.name u)) =
      .ok (.val .uint (.binop .subW rfl rfl
        (.simple (.lit 0 (by decide))) (.simple (.local i)))) := by
    rw [synth]
    simp [RawExpr.constRat?, RawExpr.isLit, ns, nc, zero,
      bind, Option.bind, Except.bind, TExpr.toVal?, pure, Except.pure,
      BinOp.accepts, BinOp.ret, BinOp.isArith,
      show (PrimTy.uint == PrimTy.uint) = true from rfl]
    all_goals first | rfl | (intro h; cases h)
  refine ⟨word, ?_⟩
  rw [check]
  simp [RawExpr.constRat?, RawExpr.isLit, checkVia, word,
    bind, Option.bind, Except.bind, TExpr.toVal?, pure, Except.pure]

/-- The raw word subtraction keeps the generated unsigned binding's width. -/
theorem neg_word_type (C : Contract) (Γ : ECtx) (u : String)
    (hu : Semantics.lookupBy u Γ = some (.val .uint 256)) :
    intTyOf C Γ (.binop .subW (.num 0) (.name u)) = some (.uint, 256) := by
  change joinIT none (intTyOf C Γ (.name u)) = _
  rw [UncheckedQuotRemProducerV2.raw_name_type C Γ u .uint 256 [] hu]
  rfl

open UncheckedQuotRemProducerV2 in
/-- The actual second cast emits the retained signed-word expression. Its
freshness check remains in execution order after type and expression checking. -/
theorem int_capture (C : Contract) (Γ : ECtx) (u : String) (n k : Nat)
    (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256)
    (hu : Semantics.lookupBy u Γ = some (.val .uint 256))
    (iu : Idx Γ.toNCtx.ctx (.val .uint))
    (htu : Γ.toNCtx.lookupTy (Var.ofName u) = some (.val .uint))
    (hiu : Γ.toNCtx.idx (Var.ofName u) (.val .uint) = .ok iu)
    (sc : ElabScope) (memo : CallMemo) :
    let word : Val C Γ.toNCtx.ctx .uint := .binop .subW rfl rfl
      (.simple (.lit 0 (by decide))) (.simple (.local iu))
    castCapture C (tyName .int n) (.binop .subW (.num 0) (.name u)) sc (Γ, k) memo = (do
      checkFresh C Γ (toString (Var.fresh "se" k))
      pure ((([SStmt.of Γ.toNCtx (.declLocal .int (.fresh "se" k)
        (some (UncheckedEntryV2.signedWord n word)))],
        .name (toString (Var.fresh "se" k))),
        ((toString (Var.fresh "se" k), .val .int n) :: Γ, k + 1)), memo)) := by
  dsimp only
  have ht := neg_word_type C Γ u hu
  obtain ⟨ws, wc⟩ := neg_word_checks C Γ.toNCtx u iu htu hiu
  have checked := signedAt_check C Γ.toNCtx n (.binop .subW (.num 0) (.name u)) _
    rfl rfl ws wc
  rw [castCapture_run]
  simp only [signed_cast_type n valid, ht, RawExpr.litVal?,
    show (PrimTy.uint == PrimTy.int) = false from rfl,
    show (PrimTy.int == PrimTy.int) = true from rfl,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, checked,
    bind, Except.bind, pure, Except.pure]

open UncheckedQuotRemProducerV2 in
/-- In the actual first-capture context the second cast reads that head and
passes freshness without additional caller assumptions. -/
theorem int_capture_after_uint (C : Contract) (Γ : ECtx) (sc : ElabScope)
    (d a : String) (n k : Nat) (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256)
    (memo : CallMemo) :
    let j := start C Γ sc d a k
    let x := toString (Var.fresh "se" j)
    let after : ECtx := (x, LocalTy.val .uint 256) :: Γ
    let word : Val C after.toNCtx.ctx .uint := .binop .subW rfl rfl
      (.simple (.lit 0 (by decide))) (.simple (.local .here))
    castCapture C (tyName .int n) (.binop .subW (.num 0) (.name x)) sc (after, j+1) memo =
      .ok ((([SStmt.of after.toNCtx (.declLocal .int (.fresh "se" (j+1))
        (some (UncheckedEntryV2.signedWord n word)))],
        .name (toString (Var.fresh "se" (j+1)))),
        ((toString (Var.fresh "se" (j+1)), .val .int n) :: after, j+1+1)), memo) := by
  dsimp only
  rw [int_capture C ((toString (Var.fresh "se" (start C Γ sc d a k)), .val .uint 256)::Γ) _ n _ valid (by simp [Semantics.lookupBy]) .here
    (by rw [scalar_capture_lookup]; simp only [↓reduceIte])
    (scalar_capture_idx_same _ _ _ _ _ rfl), second_fresh]
  rfl

open UncheckedQuotRemProducerV2 in
/-- Named assignment postprocessing retains the actual width refusal, at every
width, before synthesis/checking or destination writeback. -/
theorem narrowPost_names (C : Contract) (Γ : ECtx) (d r : String)
    (p q : PrimTy) (nd nr k : Nat) (rd rr : List (String × Nat))
    (hd : Semantics.lookupBy d Γ = some (.val p nd rd))
    (hr : Semantics.lookupBy r Γ = some (.val q nr rr)) (sc : ElabScope) (memo : CallMemo) :
    narrowPost C (.name d) (.name r) sc (Γ,k) memo = (do
      fitCheck C Γ p nd (.name r)
      pure (([],(Γ,k)),memo)) := by
  have cn : checkedNarrow? C Γ (.name r) = none := rfl
  have hc {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ,k) memo = f Γ sc (Γ,k) memo := rfl
  unfold narrowPost
  simp only [hc,raw_name_type C Γ d p nd rd hd,cn,raw_name_type C Γ r q nr rr hr]
  cases fitCheck C Γ p nd (.name r) <;> rfl

open UncheckedQuotRemProducerV2 in
/-- Actual named assignment at arbitrary raw widths. The executed fit check is
retained, not replaced by a width premise; raw and intrinsic facts stay separate. -/
theorem name_assignment_run (C : Contract) (Γ : ECtx) (d r : String)
    (pd pr p : PrimTy) (nd nr k : Nat) (rd rr : List (String × Nat))
    (hd : Semantics.lookupBy d Γ = some (.val pd nd rd))
    (hr : Semantics.lookupBy r Γ = some (.val pr nr rr))
    (id : Idx Γ.toNCtx.ctx (.val p))
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val p))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val p) = .ok id)
    (rc : ElabRec C) (sc : ElabScope) (memo : CallMemo) :
    elabStmt1With C rc (.assign (.name d) (.name r)) sc (Γ,k) memo = (do
      fitCheck C Γ pd nd (.name r)
      let v ← check C Γ.toNCtx p (.name r)
      pure (([SStmt.of Γ.toNCtx (.assignLocal id v)],(Γ,k)),memo)) := by
  have run_bind {α β : Type} (x : ElabM α) (f : α → ElabM β) :
      (x >>= f) sc (Γ,k) memo = (do let ((v,st),m) ← x sc (Γ,k) memo; f v sc st m) := rfl
  have bind_ok {α β : Type} (x : α) (f : α → Except String β) :
      (Except.ok x >>= f) = f x := rfl
  have hg : (get : ElabM (ECtx × Nat)) sc (Γ,k) memo = .ok (((Γ,k),(Γ,k)),memo) := rfl
  have hp {α : Type} (x : α) :
      (pure x : ElabM α) sc (Γ,k) memo = .ok ((x,(Γ,k)),memo) := rfl
  have lift_ok {α : Type} (x : α) : ElabM.lift (.ok x) = (pure x : ElabM α) := rfl
  have post := narrowPost_names C Γ d r pd pr nd nr k rd rr hd hr sc memo
  have hs := name_synth C Γ.toNCtx d p id htd hid
  unfold elabStmt1With
  cases hf : fitCheck C Γ pd nd (.name r)
  all_goals simp only [hf,bind,Except.bind,pure,Except.pure] at post
  all_goals simp only [run_bind,post,hf,bind_ok]
  case error => rfl
  case ok =>
    simp only [synthM,nctx,pure_bind,run_bind,hg,bind_ok,hs,lift_ok,hp,checkIn]
    cases check C Γ.toNCtx p (.name r) <;> rfl

/-- Nonaliasing capture heads preserve every existing typed lookup, including
its original error. This is the slot operation needed for destination writeback. -/
theorem idx_under_capture (Γ : NCtx) (x capture : Var) (t u : LTy)
    (fresh : capture ≠ x) :
    NCtx.idx ((capture, u) :: Γ) x t = (Γ.idx x t).map Idx.there := by
  simp only [NCtx.idx, NCtx.find, fresh, ↓reduceDIte]
  cases Γ.find x t with
  | error e => rfl
  | ok i => rfl

/-- The selected two capture heads cannot redirect the destination lookup.
No freshness or destination/operand distinctness premise is needed. The old
lookup error is preserved if the original destination was unavailable. -/
theorem destination_idx (C : Contract) (Γ : ECtx) (sc : ElabScope)
    (d a : String) (k : Nat) :
    let j := start C Γ sc d a k
    NCtx.idx ((Var.fresh "se" (j + 1), .val .int) ::
      (Var.fresh "se" j, .val .uint) :: Γ.toNCtx) (Var.ofName d) (.val .int) =
      (Γ.toNCtx.idx (Var.ofName d) (.val .int)).map (fun i => .there (.there i)) := by
  dsimp only
  have member : d ∈ occupied C Γ sc d a := by simp [occupied,UncheckedNegationComputationV2.occupied]
  have first := allocation_ne C Γ sc d a d "se" k (start C Γ sc d a k)
    member (Nat.le_refl _)
  have second := allocation_ne C Γ sc d a d "se" k (start C Γ sc d a k + 1)
    member (Nat.le_succ _)
  rw [idx_under_capture _ _ _ _ _ second, idx_under_capture _ _ _ _ _ first]
  cases Γ.toNCtx.idx (Var.ofName d) (.val .int) <;> rfl

open UncheckedQuotRemProducerV2 in
/-- The selected captures preserve the caller destination and supply the newest
signed RHS. The actual width refusal is retained, with no width-order premise. -/
theorem assignment_after_captures (C : Contract) (Γ : ECtx) (sc : ElabScope)
    (d a : String) (m n k : Nat) (rows : List (String × Nat))
    (hd : Semantics.lookupBy d Γ = some (.val .int m rows))
    (id : Idx Γ.toNCtx.ctx (.val .int))
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .int))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val .int) = .ok id)
    (rc : ElabRec C) (memo : CallMemo) :
    let j := start C Γ sc d a k
    let x := toString (Var.fresh "se" j)
    let y := toString (Var.fresh "se" (j+1))
    let after : ECtx := (y,.val .int n)::(x,.val .uint 256)::Γ
    elabStmt1With C rc (.assign (.name d) (.name y)) sc (after,j+2) memo = (do
      fitCheck C after .int m (.name y)
      pure (([SStmt.of after.toNCtx
        (.assignLocal (.there (.there id)) (.simple (.local .here)))],
        (after,j+2)),memo)) := by
  dsimp only
  let j := start C Γ sc d a k
  let x := toString (Var.fresh "se" j)
  let y := toString (Var.fresh "se" (j+1))
  let after : ECtx := (y,.val .int n)::(x,.val .uint 256)::Γ
  have fx : checkFresh C Γ x = .ok () := checkFresh_reserved C Γ sc d a k j (Nat.le_refl _)
  have fy : checkFresh C ((x,.val .uint 256)::Γ) y = .ok () := second_fresh C Γ sc d a k
  have member : d ∈ occupied C Γ sc d a := by simp [occupied,UncheckedNegationComputationV2.occupied]
  have hx : Var.ofName x ≠ Var.ofName d := by
    simpa only [x,se_identity] using allocation_ne C Γ sc d a d "se" k j member (Nat.le_refl _)
  have hy : Var.ofName y ≠ Var.ofName d := by
    simpa only [y,se_identity] using allocation_ne C Γ sc d a d "se" k (j+1) member (Nat.le_succ _)
  have hd' : Semantics.lookupBy d after = some (.val .int m rows) :=
    lookup_after_fresh C _ y d _ _ (lookup_after_fresh C Γ x d _ _ hd fx) fy
  have hr : Semantics.lookupBy y after = some (.val .int n) := by simp [after,Semantics.lookupBy]
  have ht : after.toNCtx.lookupTy (Var.ofName d) = some (.val .int) := by
    simp only [after,scalar_capture_lookup,hy,hx,htd,↓reduceIte]
  have hi : after.toNCtx.idx (Var.ofName d) (.val .int) = .ok (.there (.there id)) := by
    rw [scalar_capture_idx_ne _ y d .int .int n hy,
      scalar_capture_idx_ne Γ x d .uint .int 256 hx,hid]
    rfl
  have hty : after.toNCtx.lookupTy (Var.ofName y) = some (.val .int) := by
    simp only [after,scalar_capture_lookup,↓reduceIte]
  have hiy : after.toNCtx.idx (Var.ofName y) (.val .int) = .ok .here :=
    scalar_capture_idx_same _ y y .int n rfl
  rw [name_assignment_run C after d y .int .int .int m n (j+2) rows [] hd' hr
    (.there (.there id)) ht hi rc sc memo, name_check C after.toNCtx y .int .here hty hiy]
  rfl

/-- The statement list identified by `produce_named_run`, including each
statement's actual input context. This is data for the computation contract. -/
def emitted (C : Contract) (Γ : ECtx) (n j : Nat)
    (ia id : Idx Γ.toNCtx.ctx (.val .int)) : SProg C :=
  let Γ₁ : ECtx := (toString (Var.fresh "se" j),.val .uint 256)::Γ
  let Γ₂ : ECtx := (toString (Var.fresh "se" (j+1)),.val .int n)::Γ₁
  let word : Val C Γ₁.toNCtx.ctx .uint := .binop .subW rfl rfl
    (.simple (.lit 0 (by decide))) (.simple (.local .here))
  [SStmt.of Γ.toNCtx (.declLocal .uint (.fresh "se" j)
      (some (.unop .toUint rfl rfl (.simple (.local ia))))),
    SStmt.of Γ₁.toNCtx (.declLocal .int (.fresh "se" (j+1))
      (some (UncheckedEntryV2.signedWord n word))),
    SStmt.of Γ₂.toNCtx (.assignLocal (.there (.there id)) (.simple (.local .here)))]

/-- Exact output of the repaired computation: both actual declarations and the
caller writeback, with complete local metadata, counter and memo. Operand width
controls negation; destination-width failure remains an executed check. -/
theorem produce_named_run (C : Contract) (rc : ElabRec C)
    (Γ : ECtx) (d a : String) (n m k : Nat)
    (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256)
    (ra rd : List (String × Nat))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra))
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ia id : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .int))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val .int) = .ok id)
    (sc : ElabScope) (memo : CallMemo) :
    let j := start C Γ sc d a k
    let x := toString (Var.fresh "se" j)
    let y := toString (Var.fresh "se" (j+1))
    let Γ₁ : ECtx := (x,.val .uint 256)::Γ
    let Γ₂ : ECtx := (y,.val .int n)::Γ₁
    produce C rc n d a sc (Γ,k) memo = (do
      fitCheck C Γ₂ .int m (.name y)
      pure ((emitted C Γ n j ia id,(Γ₂,j+2)),memo)) := by
  dsimp only [emitted]
  rw [produce_run, uint_capture C Γ a n _ ra ha ia hta hia,
    checkFresh_reserved C Γ sc d a k _ (Nat.le_refl _)]
  simp only [bind,Except.bind,pure,Except.pure]
  rw [int_capture_after_uint C Γ sc d a n k valid memo]
  simp only [bind,Except.bind,pure,Except.pure]
  rw [assignment_after_captures C Γ sc d a m n k rd hd id htd hid rc memo]
  cases fitCheck C
    ((toString (Var.fresh "se" (start C Γ sc d a k + 1)),.val .int n)::
      (toString (Var.fresh "se" (start C Γ sc d a k)),.val .uint 256)::Γ)
    .int m (.name (toString (Var.fresh "se" (start C Γ sc d a k + 1)))) <;> rfl

open UncheckedQuotRemProducerV2 in
/-- Chaining the three computed statements retains both declarations and the
original destination index beneath them. No capture is projected away. -/
theorem chain_captures (C : Contract) (Γ : NCtx) (u v : Var)
    (first : Val C Γ.ctx .uint) (second : Val C (.val .uint::Γ.ctx) .int)
    (id : Idx Γ.ctx (.val .int)) :
    let Γ₁ : NCtx := (u,.val .uint)::Γ
    let Γ₂ : NCtx := (v,.val .int)::Γ₁
    SProg.chain Γ.names Γ.ctx [
      SStmt.of Γ (.declLocal .uint u (some first)),
      SStmt.of Γ₁ (.declLocal .int v (some second)),
      SStmt.of Γ₂ (.assignLocal (.there (.there id)) (.simple (.local .here)))] =
      .ok ⟨.val .int::.val .uint::Γ.ctx,
        .cons (.declLocal .uint u (some first))
          (.cons (.declLocal .int v (some second))
            (.cons (.assignLocal (.there (.there id)) (.simple (.local .here))) .nil))⟩ := by
  dsimp only
  have h2 := chain_decl_prefix C ((u,.val .uint)::Γ) .int v second
    [SStmt.of ((v,.val .int)::(u,.val .uint)::Γ)
      (.assignLocal (.there (.there id)) (.simple (.local .here)))]
  dsimp only [NCtx.names,NCtx.ctx,List.map_cons] at h2
  rw [chain_decl_prefix]
  erw [h2]
  simp only [SProg.chain,SStmt.place,SStmt.of,NCtx.ctx,NCtx.names,List.map_cons]
  rfl

open UncheckedQuotRemProducerV2 in
/-- The exact emitted list chains to the capture-preserving program. Combined
with `produce_named_run`, this binds placement to the actual helper computation. -/
theorem chain_emitted (C : Contract) (Γ : ECtx) (n j : Nat)
    (ia id : Idx Γ.toNCtx.ctx (.val .int)) :
    SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx (emitted C Γ n j ia id) =
      .ok ⟨.val .int::.val .uint::Γ.toNCtx.ctx,
        .cons (.declLocal .uint (.fresh "se" j)
          (some (.unop .toUint rfl rfl (.simple (.local ia)))))
          (.cons (.declLocal .int (.fresh "se" (j+1))
            (some (UncheckedEntryV2.signedWord n (.binop .subW rfl rfl
              (.simple (.lit 0 (by decide))) (.simple (.local .here))))))
            (.cons (.assignLocal (.there (.there id)) (.simple (.local .here))) .nil))⟩ := by
  unfold emitted
  simp only [ECtx.toNCtx,List.map_cons,LocalTy.toLTy]
  erw [se_identity j,se_identity (j+1)]
  exact chain_captures C Γ.toNCtx (.fresh "se" j) (.fresh "se" (j+1)) _ _ id

/-- Execute the actual helper and place its returned statements. Keep the
complete elaboration state and memo alongside the typed program. -/
def placed (C : Contract) (rc : ElabRec C) (n : Nat) (d a : String)
    (sc : ElabScope) (Γ : ECtx) (k : Nat) (memo : CallMemo) :
    Except String ((Blk C Γ.toNCtx.ctx × (ECtx × Nat)) × CallMemo) := do
  let ((ss,st),memo') ← produce C rc n d a sc (Γ,k) memo
  let program ← SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx ss
  pure ((program,st),memo')

/-- Placement is bound to the actual repaired producer, not an independently
constructed program. Both temporary slots and all elaboration outputs remain. -/
theorem placed_named_run (C : Contract) (rc : ElabRec C)
    (Γ : ECtx) (d a : String) (n m k : Nat)
    (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256)
    (ra rd : List (String × Nat))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra))
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ia id : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .int))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val .int) = .ok id)
    (sc : ElabScope) (memo : CallMemo) :
    let j := start C Γ sc d a k
    let y := toString (Var.fresh "se" (j+1))
    let after : ECtx := (y,.val .int n)::
      (toString (Var.fresh "se" j),.val .uint 256)::Γ
    placed C rc n d a sc Γ k memo = (do
      fitCheck C after .int m (.name y)
      pure ((⟨.val .int::.val .uint::Γ.toNCtx.ctx,
        .cons (.declLocal .uint (.fresh "se" j)
          (some (.unop .toUint rfl rfl (.simple (.local ia)))))
          (.cons (.declLocal .int (.fresh "se" (j+1))
            (some (UncheckedEntryV2.signedWord n (.binop .subW rfl rfl
              (.simple (.lit 0 (by decide))) (.simple (.local .here))))))
            (.cons (.assignLocal (.there (.there id)) (.simple (.local .here))) .nil))⟩,
        (after,j+2)),memo)) := by
  dsimp only
  rw [placed,produce_named_run C rc Γ d a n m k valid ra rd ha hd ia id hta hia htd hid sc memo]
  cases fitCheck C
    ((toString (Var.fresh "se" (start C Γ sc d a k + 1)),.val .int n)::
      (toString (Var.fresh "se" (start C Γ sc d a k)),.val .uint 256)::Γ)
    .int m (.name (toString (Var.fresh "se" (start C Γ sc d a k + 1))))
  all_goals simp only [bind,Except.bind,pure,Except.pure]
  rw [chain_emitted]

/-- Hoisting counterpart of `produce`: emit both actual casts and return the
residual assignment for the original statement continuation to execute once. -/
def hoistPrefix (C : Contract) (n : Nat) (d a : String) : ElabM (SProg C × RawStmt) :=
  reserved C d a do
    let (P,u) ← castCapture C "uint" (.name a)
    let (Q,z) ← castCapture C (tyName .int n) (.binop .subW (.num 0) u)
    pure (P++Q,.assign (.name d) z)

/-- Hoisting followed by the actual primitive assignment is exactly `produce`.
The residual assignment is executed once, after the two captures. -/
theorem produce_hoistPrefix (C : Contract) (rc : ElabRec C) (n : Nat) (d a : String) :
    produce C rc n d a = (do
      let (P,s) ← hoistPrefix C n d a
      let Q ← elabStmt1With C rc s
      pure (P++Q)) := by
  simp only [produce,hoistPrefix,reserved,UncheckedNegationComputationV2.reserved,bind_assoc,pure_bind,List.append_assoc]

/-- Select only the normalized tree of the original named unchecked negation.
The width comes from the actual operand lookup, independently of destination
width and enum names. Unmatched trees remain on the existing callback. -/
def selectedWidth (C : Contract) (sc : ElabScope) (Γ : ECtx) (d a : String)
    (normalized : RawStmt) : Option Nat :=
  if sc.unchecked then
    match intTyOf C Γ (.name a), normalized with
    | some (.int,n), .assign (.name d')
        (.call f [.binop .subW (.num 0) (.call "uint" [.name a'])]) =>
      if d' == d && a' == a && f == tyName .int n then some n else none
    | _, _ => none
  else none

/-- Origin-sensitive callback. User-written casts are not treated as generated
negation conversions; the original callback handles every unmatched case. -/
def hoistAt (C : Contract) (fallback : RawStmt → ElabM (SProg C × RawStmt))
    (origin normalized : RawStmt) : ElabM (SProg C × RawStmt) := do
  let sc ← read
  let Γ ← ctx
  match origin with
  | .assign (.name d) (.unop .neg (.name a)) =>
    match selectedWidth C sc Γ d a normalized with
    | some n => hoistPrefix C n d a
    | none => fallback normalized
  | _ => fallback normalized

/-- Full selected/fallback computation, including every state and error result.
This equation imposes no admission premise on caller context or syntax. -/
theorem hoistAt_run (C : Contract) (fallback : RawStmt → ElabM (SProg C × RawStmt))
    (origin normalized : RawStmt) (sc : ElabScope) (Γ : ECtx) (k : Nat) (memo : CallMemo) :
    hoistAt C fallback origin normalized sc (Γ,k) memo =
      match origin with
      | .assign (.name d) (.unop .neg (.name a)) =>
        match selectedWidth C sc Γ d a normalized with
        | some n => hoistPrefix C n d a sc (Γ,k) memo
        | none => fallback normalized sc (Γ,k) memo
      | _ => fallback normalized sc (Γ,k) memo := by
  cases origin <;> try rfl
  case assign l r =>
    cases l <;> try rfl
    case name d =>
      cases r <;> try rfl
      case unop op a =>
        cases op <;> try rfl
        case neg =>
          cases a <;> try rfl
          case name a =>
            change ((match selectedWidth C sc Γ d a normalized with
              | some n => hoistPrefix C n d a
              | none => fallback normalized) sc (Γ,k) memo) = _
            dsimp only
            cases h : selectedWidth C sc Γ d a normalized <;> rfl

/-- The expected generated tree is selected at the operand's actual width. -/
theorem selectedWidth_generated (C : Contract) (sc : ElabScope) (Γ : ECtx)
    (d a : String) (n : Nat) (unchecked : sc.unchecked = true)
    (width : intTyOf C Γ (.name a) = some (.int,n)) :
    selectedWidth C sc Γ d a (.assign (.name d)
      (.call (tyName .int n) [.binop .subW (.num 0) (.call "uint" [.name a])])) = some n := by
  simp [selectedWidth,unchecked,width]

/-- Exact selected hook contract; preceding checks belong to the unchanged
statement body, and the residual assignment belongs to its continuation. -/
theorem hoistAt_generated (C : Contract) (fallback : RawStmt → ElabM (SProg C × RawStmt))
    (sc : ElabScope) (Γ : ECtx) (d a : String) (n k : Nat) (memo : CallMemo)
    (unchecked : sc.unchecked = true) (width : intTyOf C Γ (.name a) = some (.int,n)) :
    hoistAt C fallback (.assign (.name d) (.unop .neg (.name a)))
      (.assign (.name d) (.call (tyName .int n)
        [.binop .subW (.num 0) (.call "uint" [.name a])])) sc (Γ,k) memo =
      hoistPrefix C n d a sc (Γ,k) memo := by
  rw [hoistAt_run]
  dsimp only
  rw [selectedWidth_generated C sc Γ d a n unchecked width]

/-- Additive production hook record: only hoisting is replaced. The owning
closed/public producer can install this record without importing that producer
here. Its existing preprocessing, shape checks and final callback remain intact. -/
def withHook (C : Contract) (rc : ElabRec C) (origin : RawStmt) : ElabRec C :=
  {rc with hoistStmt := hoistAt C rc.hoistStmt origin}

/-- Apply the exact existing statement body with the additive callback. This is
not a claim that the public elaborator currently installs the callback. -/
def statementHook (C : Contract) (rc : ElabRec C) (origin : RawStmt) : ElabM (SProg C) :=
  elabStmtPWith C (withHook C rc origin) origin

/-- The final statement callback is preserved, rather than replaced or skipped. -/
theorem withHook_final (C : Contract) (rc : ElabRec C) (origin : RawStmt) :
    (withHook C rc origin).elabStmt1 = rc.elabStmt1 := rfl

/-- Resolve the first exact caller spelling, retaining its physical slot.
Interpreted-name collisions never affect this search; metadata is retained. -/
def rawFind (Γ : ECtx) (x : String) :
    Option ((t : LocalTy) × Idx Γ.toNCtx.ctx t.toLTy) :=
  UncheckedNegationComputationV2.rawFind Γ x

/-- The selected type is precisely the existing raw lookup, including failure
and first-match shadowing; no canonical spelling premise is imposed. -/
theorem rawFind_type (Γ : ECtx) (x : String) :
    (rawFind Γ x).map (fun r => r.1) = Semantics.lookupBy x Γ := by
  simp only [rawFind] at *
  induction Γ with
  | nil => rfl
  | cons row Γ ih =>
    rcases row with ⟨y,t⟩
    by_cases h : x = y
    · simp [rawFind,UncheckedNegationComputationV2.rawFind,Semantics.lookupBy,h]
    · simp only [rawFind,UncheckedNegationComputationV2.rawFind,Semantics.lookupBy,h,↓reduceIte]
      rw [← ih]
      cases UncheckedNegationComputationV2.rawFind Γ x <;> rfl

/-- Exact raw lookup agrees with Source's first-string position, rather than
with the possibly aliased intrinsic name lookup. -/
theorem rawFind_position (Γ : ECtx) (x : String) :
    (rawFind Γ x).map (fun r => r.2.toNat) = (Γ.map Prod.fst).idxOf? x := by
  simp only [rawFind] at *
  induction Γ with
  | nil => rfl
  | cons row Γ ih =>
    rcases row with ⟨y,t⟩
    by_cases h : x = y
    · subst y; simp [rawFind,UncheckedNegationComputationV2.rawFind,Idx.toNat,List.idxOf?_cons]
    · simp only [rawFind,UncheckedNegationComputationV2.rawFind,h,↓reduceIte,List.map_cons,List.idxOf?_cons]
      simp only [show (y == x) = false from beq_eq_false_iff_ne.mpr (Ne.symm h),↓reduceIte]
      rw [← ih]
      cases UncheckedNegationComputationV2.rawFind Γ x <;> rfl

/-- The first conversion reads the exact signed caller slot, then uses the
existing declaration/allocation helper. Other operand forms retain the old cast. -/
def uintCaptureRaw (C : Contract) (a : String) : ElabM (SProg C × RawExpr) :=
  UncheckedNegationComputationV2.uintCaptureRaw C a

/-- Named writeback uses the exact raw destination slot. The original width
postprocessing runs before RHS checking; its checks remain after the write.
Non-scalar/unavailable raw destinations retain the original assignment helper. -/
def assignRaw (C : Contract) (rc : ElabRec C) (d r : String) : ElabM (SProg C) :=
  UncheckedNegationComputationV2.assignRaw C rc d r

/-- Consume the actual returned capture name without using the diagnostic
printer. The non-name fallback retains the primitive statement computation. -/
def assignCapturedRaw (C : Contract) (rc : ElabRec C) (d : String) : RawExpr → ElabM (SProg C) :=
  UncheckedNegationComputationV2.assignCapturedRaw C rc d

/-- Corrected local production: raw caller resolution on both sides, actual
captures, executed width refusal, and the retained signed conversion helper. -/
def produceRaw (C : Contract) (rc : ElabRec C) (n : Nat) (d a : String) : ElabM (SProg C) :=
  UncheckedNegationComputationV2.produceRaw C rc n d a

/-- Actual raw first-capture computation, including executed declaration
freshness, physical operand, full context, counter and memo. -/
theorem uintCaptureRaw_run (C : Contract) (Γ : ECtx) (a : String) (n k : Nat)
    (rows : List (String × Nat)) (ia : Idx Γ.toNCtx.ctx (.val .int))
    (found : rawFind Γ a = some ⟨.val .int n rows,ia⟩)
    (sc : ElabScope) (memo : CallMemo) :
    uintCaptureRaw C a sc (Γ,k) memo = (do
      checkFresh C Γ (toString (Var.fresh "se" k))
      pure ((([SStmt.of Γ.toNCtx (.declLocal .uint (.fresh "se" k)
        (some (.unop .toUint rfl rfl (.simple (.local ia)))))],
        .name (toString (Var.fresh "se" k))),
        ((toString (Var.fresh "se" k),.val .uint 256)::Γ,k+1)),memo)) := by
  have hc {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ,k) memo = f Γ sc (Γ,k) memo := rfl
  unfold uintCaptureRaw UncheckedNegationComputationV2.uintCaptureRaw
  simp only [rawFind] at found
  rw [hc,found]
  dsimp only
  cases hf : checkFresh C Γ (toString (Var.fresh "se" k)) <;>
    simp only [captureAs,freshCapture,declare,bind,pure,get,set,liftM,
      ReaderT.bind,StateT.bind,StateT.get,StateT.set,ReaderT.pure,
      StateT.pure,StateT.lift,Except.bind,Except.pure,getThe,
      MonadStateOf.get,monadLift,MonadLift.monadLift,hf]

/-- Actual raw writeback retains the original width refusal before checking
its RHS. Raw destination lookup alone determines the physical write slot. -/
theorem assignRaw_run (C : Contract) (rc : ElabRec C) (Γ : ECtx) (d r : String)
    (p q : PrimTy) (nd nr k : Nat) (rd rr : List (String × Nat))
    (id : Idx Γ.toNCtx.ctx (.val p))
    (found : rawFind Γ d = some ⟨.val p nd rd,id⟩)
    (hr : Semantics.lookupBy r Γ = some (.val q nr rr))
    (sc : ElabScope) (memo : CallMemo) :
    assignRaw C rc d r sc (Γ,k) memo = (do
      fitCheck C Γ p nd (.name r)
      let v ← check C Γ.toNCtx p (.name r)
      pure (([SStmt.of Γ.toNCtx (.assignLocal id v)],(Γ,k)),memo)) := by
  have hd : Semantics.lookupBy d Γ = some (.val p nd rd) := by
    simpa only [found,Option.map_some] using (rawFind_type Γ d).symm
  have hc {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ,k) memo = f Γ sc (Γ,k) memo := rfl
  have run_bind {α β : Type} (x : ElabM α) (f : α → ElabM β) :
      (x >>= f) sc (Γ,k) memo = (do let ((v,st),m) ← x sc (Γ,k) memo; f v sc st m) := rfl
  unfold assignRaw UncheckedNegationComputationV2.assignRaw
  simp only [rawFind] at found
  rw [hc,found]
  dsimp only
  rw [run_bind,narrowPost_names C Γ d r p q nd nr k rd rr hd hr sc memo]
  cases fitCheck C Γ p nd (.name r) <;> try rfl
  cases hv : check C Γ.toNCtx p (.name r) <;>
    simp only [checkIn,ElabM.lift,bind,ReaderT.bind,StateT.bind,StateT.lift,
      pure,ReaderT.pure,StateT.pure,Except.bind,Except.pure,hv,List.append_nil]

/-- Reservation also protects exact raw-name resolution under both captures.
It neither coalesces nor rejects original caller spellings. -/
theorem rawFind_after_captures (C : Contract) (Γ : ECtx) (sc : ElabScope)
    (d a : String) (k n : Nat) (t : LocalTy) (id : Idx Γ.toNCtx.ctx t.toLTy)
    (found : rawFind Γ d = some ⟨t,id⟩) :
    let j := start C Γ sc d a k
    rawFind ((toString (Var.fresh "se" (j+1)),.val .int n)::
      (toString (Var.fresh "se" j),.val .uint 256)::Γ) d =
      some ⟨t,.there (.there id)⟩ := by
  dsimp only
  have member : d ∈ occupied C Γ sc d a := by simp [occupied,UncheckedNegationComputationV2.occupied]
  have distinct (j : Nat) (hj : start C Γ sc d a k ≤ j) :
      d ≠ toString (Var.fresh "se" j) := by
    intro h
    exact allocation_ne C Γ sc d a d "se" k j member hj (by rw [h,se_identity])
  simp only [rawFind] at found
  simp only [rawFind,UncheckedNegationComputationV2.rawFind,distinct _ (Nat.le_succ _),distinct _ (Nat.le_refl _),
    ↓reduceIte,found,Option.map_some]

/-- A raw binding always supplies its physical index. This derives the
resolver witness from existing raw lookup, without a new admission premise. -/
theorem rawFind_exists (Γ : ECtx) (a : String) (t : LocalTy)
    (ha : Semantics.lookupBy a Γ = some t) :
    ∃ i, rawFind Γ a = some ⟨t,i⟩ := by
  have h := rawFind_type Γ a
  cases hf : rawFind Γ a with
  | none => simp [hf,ha] at h
  | some result =>
    rcases result with ⟨u,i⟩
    simp only [hf,Option.map_some,ha,Option.some.injEq] at h
    subst u
    exact ⟨i,rfl⟩

open UncheckedQuotRemProducerV2 in
/-- After both actual captures, exact raw writeback selects the original slot
and reads the new signed head. Width refusal is still executed. -/
theorem assignRaw_after_captures (C : Contract) (rc : ElabRec C)
    (Γ : ECtx) (sc : ElabScope) (d a : String) (m n k : Nat)
    (rows : List (String × Nat)) (id : Idx Γ.toNCtx.ctx (.val .int))
    (found : rawFind Γ d = some ⟨.val .int m rows,id⟩) (memo : CallMemo) :
    let j := start C Γ sc d a k
    let y := toString (Var.fresh "se" (j+1))
    let after : ECtx := (y,.val .int n)::(toString (Var.fresh "se" j),.val .uint 256)::Γ
    assignRaw C rc d y sc (after,j+2) memo = (do
      fitCheck C after .int m (.name y)
      pure (([SStmt.of after.toNCtx
        (.assignLocal (.there (.there id)) (.simple (.local .here)))],(after,j+2)),memo)) := by
  dsimp only
  let j := start C Γ sc d a k
  let y := toString (Var.fresh "se" (j+1))
  let after : ECtx := (y,.val .int n)::(toString (Var.fresh "se" j),.val .uint 256)::Γ
  have hd := rawFind_after_captures C Γ sc d a k n (.val .int m rows) id found
  have hr : Semantics.lookupBy y after = some (.val .int n) := by simp [after,Semantics.lookupBy]
  have ht : after.toNCtx.lookupTy (Var.ofName y) = some (.val .int) := by
    simp only [after,scalar_capture_lookup,↓reduceIte]
  have hi : after.toNCtx.idx (Var.ofName y) (.val .int) = .ok .here :=
    scalar_capture_idx_same _ y y .int n rfl
  rw [assignRaw_run C rc after d y .int .int m n (j+2) rows [] (.there (.there id)) hd hr sc memo,
    name_check C after.toNCtx y .int .here ht hi]
  rfl

/-- Total stage equation: every actual error stops before subsequent stages;
all successful contexts, counters and complete memos feed the continuation. -/
theorem produceRaw_stages (C : Contract) (rc : ElabRec C) (n : Nat) (d a : String)
    (sc : ElabScope) (Γ : ECtx) (k : Nat) (memo : CallMemo) :
    produceRaw C rc n d a sc (Γ,k) memo = (do
      let (((P,u),st₁),m₁) ← uintCaptureRaw C a sc (Γ,start C Γ sc d a k) memo
      let (((Q,z),st₂),m₂) ← castCapture C (tyName .int n) (.binop .subW (.num 0) u) sc st₁ m₁
      let ((R,st₃),m₃) ← assignCapturedRaw C rc d z sc st₂ m₂
      pure ((P++Q++R,st₃),m₃)) := by
  have run_three (f : ElabM (SProg C × RawExpr))
      (g : RawExpr → ElabM (SProg C × RawExpr)) (h : RawExpr → ElabM (SProg C))
      (st : ECtx × Nat) :
      (do let (P,u) ← f
          let (Q,z) ← g u
          let R ← h z
          pure (P++Q++R) : ElabM (SProg C)) sc st memo = (do
        let (((P,u),st₁),m₁) ← f sc st memo
        let (((Q,z),st₂),m₂) ← g u sc st₁ m₁
        let ((R,st₃),m₃) ← h z sc st₂ m₂
        pure ((P++Q++R,st₃),m₃)) := rfl
  rw [produceRaw,UncheckedNegationComputationV2.produceRaw,← reserved,reserved_run]
  exact run_three (uintCaptureRaw C a)
    (fun u => castCapture C (tyName .int n) (.binop .subW (.num 0) u))
    (fun z => assignCapturedRaw C rc d z) _

/-- Actual helper computation with caller metadata kept distinct from the
selected cast width. Raw caller metadata is unrestricted; validity concerns
only the generated cast spelling. The executed width refusal and all caller
context, counter and memo fields remain in the result. -/
theorem produceRaw_run_atWidth (C : Contract) (rc : ElabRec C) (Γ : ECtx) (d a : String)
    (operandBits n m k : Nat) (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256)
    (ra rd : List (String × Nat)) (ia id : Idx Γ.toNCtx.ctx (.val .int))
    (ha : rawFind Γ a = some ⟨.val .int operandBits ra,ia⟩)
    (hd : rawFind Γ d = some ⟨.val .int m rd,id⟩) (sc : ElabScope) (memo : CallMemo) :
    let j := start C Γ sc d a k
    let y := toString (Var.fresh "se" (j+1))
    let after : ECtx := (y,.val .int n)::(toString (Var.fresh "se" j),.val .uint 256)::Γ
    produceRaw C rc n d a sc (Γ,k) memo = (do
      fitCheck C after .int m (.name y)
      pure ((emitted C Γ n j ia id,(after,j+2)),memo)) := by
  dsimp only [emitted]
  rw [produceRaw_stages,uintCaptureRaw_run C Γ a operandBits _ ra ia ha,
    checkFresh_reserved C Γ sc d a k _ (Nat.le_refl _)]
  simp only [bind,Except.bind,pure,Except.pure]
  rw [int_capture_after_uint C Γ sc d a n k valid memo]
  simp only [bind,Except.bind,pure,Except.pure]
  rw [assignCapturedRaw,UncheckedNegationComputationV2.assignCapturedRaw,← assignRaw,assignRaw_after_captures C rc Γ sc d a m n k rd id hd memo]
  cases fitCheck C
    ((toString (Var.fresh "se" (start C Γ sc d a k + 1)),.val .int n)::
      (toString (Var.fresh "se" (start C Γ sc d a k)),.val .uint 256)::Γ)
    .int m (.name (toString (Var.fresh "se" (start C Γ sc d a k + 1)))) <;> rfl

/-- The actual helper saturates raw metadata at 256 through its cast spelling.
This equality covers the complete action, including errors and state effects. -/
theorem produceRaw_saturated (C : Contract) (rc : ElabRec C)
    (n : Nat) (d a : String) (hn : 256 ≤ n) :
    produceRaw C rc n d a = produceRaw C rc 256 d a := by
  have same : tyName .int n = tyName .int 256 := by
    simp [tyName, Nat.not_lt.mpr hn]
  unfold produceRaw UncheckedNegationComputationV2.produceRaw
  rw [same]

/-- Complete corrected production from actual raw lookups: declarations,
writeback, metadata, counter and memo. No interpreted caller-name lookup is a
premise; `rawFind_position` identifies each input index with Source's position. -/
theorem produceRaw_run (C : Contract) (rc : ElabRec C) (Γ : ECtx) (d a : String)
    (n m k : Nat) (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256)
    (ra rd : List (String × Nat)) (ia id : Idx Γ.toNCtx.ctx (.val .int))
    (ha : rawFind Γ a = some ⟨.val .int n ra,ia⟩)
    (hd : rawFind Γ d = some ⟨.val .int m rd,id⟩) (sc : ElabScope) (memo : CallMemo) :
    let j := start C Γ sc d a k
    let y := toString (Var.fresh "se" (j+1))
    let after : ECtx := (y,.val .int n)::(toString (Var.fresh "se" j),.val .uint 256)::Γ
    produceRaw C rc n d a sc (Γ,k) memo = (do
      fitCheck C after .int m (.name y)
      pure ((emitted C Γ n j ia id,(after,j+2)),memo)) := by
  dsimp only [emitted]
  rw [produceRaw_stages,uintCaptureRaw_run C Γ a n _ ra ia ha,
    checkFresh_reserved C Γ sc d a k _ (Nat.le_refl _)]
  simp only [bind,Except.bind,pure,Except.pure]
  rw [int_capture_after_uint C Γ sc d a n k valid memo]
  simp only [bind,Except.bind,pure,Except.pure]
  rw [assignCapturedRaw,UncheckedNegationComputationV2.assignCapturedRaw,← assignRaw,assignRaw_after_captures C rc Γ sc d a m n k rd id hd memo]
  cases fitCheck C
    ((toString (Var.fresh "se" (start C Γ sc d a k + 1)),.val .int n)::
      (toString (Var.fresh "se" (start C Γ sc d a k)),.val .uint 256)::Γ)
    .int m (.name (toString (Var.fresh "se" (start C Γ sc d a k + 1)))) <;> rfl

/-- Place the actual raw-resolving helper and retain every elaboration output. -/
def placedRaw (C : Contract) (rc : ElabRec C) (n : Nat) (d a : String)
    (sc : ElabScope) (Γ : ECtx) (k : Nat) (memo : CallMemo) :
    Except String ((Blk C Γ.toNCtx.ctx × (ECtx × Nat)) × CallMemo) := do
  let ((ss,st),memo') ← produceRaw C rc n d a sc (Γ,k) memo
  let program ← SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx ss
  pure ((program,st),memo')

/-- Placement is bound to the actual repaired producer, not an independently
constructed program. Both temporary slots and all elaboration outputs remain. -/
theorem placedRaw_run (C : Contract) (rc : ElabRec C)
    (Γ : ECtx) (d a : String) (n m k : Nat)
    (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256)
    (ra rd : List (String × Nat))
    (ia id : Idx Γ.toNCtx.ctx (.val .int))
    (ha : rawFind Γ a = some ⟨.val .int n ra,ia⟩)
    (hd : rawFind Γ d = some ⟨.val .int m rd,id⟩)
    (sc : ElabScope) (memo : CallMemo) :
    let j := start C Γ sc d a k
    let y := toString (Var.fresh "se" (j+1))
    let after : ECtx := (y,.val .int n)::
      (toString (Var.fresh "se" j),.val .uint 256)::Γ
    placedRaw C rc n d a sc Γ k memo = (do
      fitCheck C after .int m (.name y)
      pure ((⟨.val .int::.val .uint::Γ.toNCtx.ctx,
        .cons (.declLocal .uint (.fresh "se" j)
          (some (.unop .toUint rfl rfl (.simple (.local ia)))))
          (.cons (.declLocal .int (.fresh "se" (j+1))
            (some (UncheckedEntryV2.signedWord n (.binop .subW rfl rfl
              (.simple (.lit 0 (by decide))) (.simple (.local .here))))))
            (.cons (.assignLocal (.there (.there id)) (.simple (.local .here))) .nil))⟩,
        (after,j+2)),memo)) := by
  dsimp only
  rw [placedRaw,produceRaw_run C rc Γ d a n m k valid ra rd ia id ha hd sc memo]
  cases fitCheck C
    ((toString (Var.fresh "se" (start C Γ sc d a k + 1)),.val .int n)::
      (toString (Var.fresh "se" (start C Γ sc d a k)),.val .uint 256)::Γ)
    .int m (.name (toString (Var.fresh "se" (start C Γ sc d a k + 1))))
  all_goals simp only [bind,Except.bind,pure,Except.pure]
  rw [chain_emitted]

/-- Actual unchecked unary normalization uses the operand width, for every
caller metadata table and contract, including enum-name collisions. -/
theorem narrow_neg_name (C : Contract) (Γ : ECtx) (a : String) (n : Nat)
    (rows : List (String × Nat))
    (ha : Semantics.lookupBy a Γ = some (.val .int n rows)) :
    narrowPure C true Γ (.unop .neg (.name a)) =
      .ok (.call (tyName .int n) [.binop .subW (.num 0) (.call "uint" [.name a])]) := by
  have ht : intTyOf C Γ (.unop .neg (.name a)) = some (.int,n) :=
    UncheckedQuotRemProducerV2.raw_name_type C Γ a .int n rows ha
  rw [narrowPure_unop, (narrowPure_other C true Γ).2.1]
  change narrowWrapNode C true Γ (.unop .neg (.name a)) = _
  rw [narrowWrapNode,ht]
  rfl

/-- Byte preprocessing leaves named negation intact even with destination
byte metadata; no metadata-emptiness premise is required. -/
theorem bytes_neg_name (C : Contract) (Γ : ECtx) (d a : String) :
    bytesStmt C Γ (.assign (.name d) (.unop .neg (.name a))) =
      .ok (.assign (.name d) (.unop .neg (.name a))) := by
  simp only [bytesStmt,RawStmt.mapExprsM,bytesPure_unop,bytesPure_other]
  change (do
    let r ← toBytesAt? C Γ (bytesOf? C Γ (.name d))
      (.unop .neg (.name a)) (.unop .neg (.name a))
    pure (RawStmt.assign (.name d) r)) = _
  cases bytesOf? C Γ (.name d) <;> rfl

/-- Actual preprocessing reaches the generated unary tree at the operand width and retains the complete existing
post-hoist continuation. No hoist result, shape-check success or emission is assumed. -/
theorem preprocess_neg_name (C : Contract) (rc : ElabRec C) (Γ : ECtx) (d a : String) (m n : Nat)
    (rd ra : List (String × Nat))
    (k : Nat) (sc : ElabScope) (memo : CallMemo)
    (unc : sc.unchecked = true)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    elabStmtPWith C rc (.assign (.name d) (.unop .neg (.name a))) sc (Γ, k) memo =
      (do
        let (P, s) ← rc.hoistStmt (.assign (.name d)
          (.call (tyName .int n) [.binop .subW (.num 0) (.call "uint" [.name a])]))
        let Γ' ← ctx
        match s with
        | .declStorage T _ (some e) | .declMemory T _ (some e) =>
          ElabM.lift (shapeCheck C Γ' (← ElabM.lift (elabTyW C T)).2 e)
        | .assign l r =>
          if (widthPath? C Γ' l).any (fun (entry : List (String × Nat) × String × Ty) =>
              match entry with | (_,_,t) => t matches .ref _) then
            match synth C Γ'.toNCtx l with
            | .ok (.path (.ref _) (.loc _)) => ElabM.lift (storageCopyShape C Γ' (placeShape C Γ' l) r)
            | _ => ElabM.lift (shapeCheck C Γ' (placeShape C Γ' l) r)
        | _ => pure ()
        let P ← pure (P ++ (← rc.elabStmt1 s))
        match s with
        | .declStorage T x _ | .declMemory T x _ | .declStoragePush T x _ =>
          declareShape x (← ElabM.lift (elabTyW C T)).2
        | _ => pure ()
        pure P) sc (Γ, k) memo := by
  let raw := RawStmt.assign (.name d)
    (.unop .neg (.name a))
  have fuel (e : RawExpr) : ∃ q, RawExpr.mapMSlack + e.fuel = (q + 1) + 1 := by
    refine ⟨RawExpr.mapMSlack + e.fuel - 2, ?_⟩
    unfold RawExpr.mapMSlack
    omega
  have on (fs : List (Name × FunDecl)) (x : String) :
      RawExpr.orderNamed fs (.name x) = .ok (.name x) := by
    unfold RawExpr.orderNamed RawExpr.mapM
    obtain ⟨q, hq⟩ := fuel (.name x)
    rw [hq]; rfl
  have ou (fs : List (Name × FunDecl)) :
      RawExpr.orderNamed fs (.unop .neg (.name a)) = .ok (.unop .neg (.name a)) := by
    unfold RawExpr.orderNamed RawExpr.mapM
    obtain ⟨q,hq⟩ := fuel (.unop .neg (.name a))
    rw [hq]; rfl
  have ordered (fs : List (Name × FunDecl)) : raw.mapExprsM (RawExpr.orderNamed fs) = .ok raw := by
    simp only [raw, RawStmt.mapExprsM, on, ou]
    rfl
  have functions : raw.mapExprsM (fnPure C Γ) = .ok raw := by
    simp [raw, RawStmt.mapExprsM, fnPure_unop, fnPure_other]
    rfl
  have bytes : bytesStmt C Γ raw = .ok raw := bytes_neg_name C Γ d a
  let rewritten := RawStmt.assign (.name d)
    (.call (tyName .int n) [.binop .subW (.num 0) (.call "uint" [.name a])])
  have narrowed : raw.mapExprsM (narrowPure C sc.unchecked Γ) = .ok rewritten := by
    simp only [raw,rewritten,RawStmt.mapExprsM,unc,narrowPure_other,
      narrow_neg_name C Γ a n ra ha,pure_bind]
    rfl
  have wp (x : String) (v : Nat) (rs : List (String × Nat))
      (hx : Semantics.lookupBy x Γ = some (.val .int v rs)) :
      widthPath? C Γ (.name x) = none := by simp [widthPath?, hx]
  have wd := wp d m rd hd
  have ua : narrowWhole C Γ (.name a) = false := by simp [narrowWhole, placeShape, wp a n ra ha]
  have ud : narrowWhole C Γ (.name d) = false := by simp [narrowWhole, placeShape, wd]
  have read_run {α : Type} (f : ElabScope → ElabM α) :
      ((read : ElabM ElabScope) >>= f) sc (Γ, k) memo = f sc sc (Γ, k) memo := rfl
  have ctx_run {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ, k) memo = f Γ sc (Γ, k) memo := rfl
  have lift_ok {α : Type} (x : α) : ElabM.lift (.ok x) = (pure x : ElabM α) := rfl
  change elabStmtPWith C rc raw sc (Γ, k) memo = _
  unfold elabStmtPWith
  simp only [raw, pure_bind, Bool.false_eq_true, ↓reduceIte]
  dsimp only [raw] at ordered functions bytes narrowed
  simp only [read_run, ordered, lift_ok, pure_bind]
  simp only [read_run, ctx_run, pure_bind, functions, bytes, lift_ok, ite_self]
  simp only [Bool.false_eq_true, ↓reduceIte, ctx_run, wd, Option.any]
  simp only [RawStmt.exprs, List.map_cons, List.map_nil, List.forIn_cons,
    List.forIn_nil, Bool.false_eq_true, ↓reduceIte, narrowWholeUse?_name,
    narrowWholeUse?_unop, ud, ua, Option.orElse, pure_bind,
    read_run, ctx_run, narrowed, lift_ok, bind_pure_comp]
  apply congrArg (fun action : ElabM (SProg C) => action sc (Γ,k) memo)
  apply congrArg (fun f => rc.hoistStmt rewritten >>= f)
  funext out
  rcases out with ⟨P,s⟩
  apply congrArg (fun f => ctx >>= f)
  funext next
  cases s <;> try rfl
  case assign l r =>
    dsimp only
    cases h : widthPath? C next l with
    | none => rfl
    | some row =>
      rcases row with ⟨rows,key,t⟩
      cases t <;> try rfl
      case ref R =>
        cases hs : synth C next.toNCtx l with
        | error e => rfl
        | ok e =>
          cases e <;> try rfl
          case path t path =>
            cases t <;> try rfl
            case ref R => cases path <;> rfl
  case declStorage T x init => cases init <;> rfl
  case declMemory T x init => cases init <;> rfl

/-- Recognize only the generated conversion tree at the chosen operand width. -/
def generatedNeg (d a : String) (n : Nat) : RawStmt → Bool :=
  UncheckedNegationComputationV2.generatedNeg d a n

/-- The original unary statement, distinct from a caller-written conversion. -/
def originalNeg (d a : String) : RawStmt → Bool :=
  UncheckedNegationComputationV2.originalNeg d a

/-- Defer only generated negation to a raw-resolving final continuation.
Internal per-origin record; install through `statementRaw`, whose guards
are required. The record needs no memo marker or counter sentinel.
Generated casts are primitive operations, not caller-written enum conversions. -/
def withRawHook (C : Contract) (rc : ElabRec C) (n : Nat) (d a : String) : ElabRec C :=
  UncheckedNegationComputationV2.withRawHook C rc n d a

/-- Actual preprocessing and post-hoist checks reach the repaired helper once.
All widths and metadata are retained, and enums are unrestricted. This is a
repair of generated casts, not equivalence to their old enum dispatch. -/
theorem withRawHook_run (C : Contract) (rc : ElabRec C) (Γ : ECtx)
    (d a : String) (m n k : Nat) (rd ra : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo) (unc : sc.unchecked = true)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    elabStmtPWith C (withRawHook C rc n d a)
      (.assign (.name d) (.unop .neg (.name a))) sc (Γ,k) memo =
      produceRaw C rc n d a sc (Γ,k) memo := by
  rw [preprocess_neg_name C _ Γ d a m n rd ra k sc memo unc hd ha]
  simp only [withRawHook,UncheckedNegationComputationV2.withRawHook,generatedNeg,UncheckedNegationComputationV2.generatedNeg,originalNeg,UncheckedNegationComputationV2.originalNeg,beq_self_eq_true,Bool.and_self,
    ↓reduceIte,pure_bind]
  have hc {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ,k) memo = f Γ sc (Γ,k) memo := rfl
  rw [hc]
  have wd : widthPath? C Γ (.name d) = none := by simp [widthPath?,hd]
  simp only [wd,Option.any,Bool.false_eq_true,↓reduceIte,pure_bind,
    List.nil_append,bind_pure]
  rfl

/-- Additive statement endpoint: install the corrected record for unchecked
signed local negation; every other input retains the existing statement body.
Neither enum names nor caller aliasing are grounds for rejecting an input. -/
def statementRaw (C : Contract) (rc : ElabRec C) (origin : RawStmt) : ElabM (SProg C) :=
  UncheckedNegationComputationV2.statementRaw C rc origin

/-- Exact selected production endpoint, derived through the actual statement
body. No generated-tree, callback-equality or emitted-program premise remains. -/
theorem statementRaw_run (C : Contract) (rc : ElabRec C) (Γ : ECtx)
    (d a : String) (m n k : Nat) (rd ra : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo) (unc : sc.unchecked = true)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    statementRaw C rc (.assign (.name d) (.unop .neg (.name a))) sc (Γ,k) memo =
      produceRaw C rc n d a sc (Γ,k) memo := by
  have hr {α : Type} (f : ElabScope → ElabM α) :
      ((read : ElabM ElabScope) >>= f) sc (Γ,k) memo = f sc sc (Γ,k) memo := rfl
  have hc {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ,k) memo = f Γ sc (Γ,k) memo := rfl
  unfold statementRaw UncheckedNegationComputationV2.statementRaw
  rw [hr,hc]
  simp only [ha,hd,unc,↓reduceIte]
  exact withRawHook_run C rc Γ d a m n k rd ra sc memo unc hd ha

/-- Complete selected endpoint contract from raw caller lookups alone.
The physical slots are derived, not admission premises. The existing width
refusal is executed, and the complete final context, counter and memo remain
observable. This composes the actual preprocessing and helper computations;
it does not install the endpoint in the public elaborator. -/
theorem statementRaw_lookup_run (C : Contract) (rc : ElabRec C) (Γ : ECtx)
    (d a : String) (m n k : Nat) (rd ra : List (String × Nat))
    (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256)
    (sc : ElabScope) (memo : CallMemo) (unc : sc.unchecked = true)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    ∃ (ia id : Idx Γ.toNCtx.ctx (.val .int)),
      rawFind Γ a = some ⟨.val .int n ra,ia⟩ ∧
      rawFind Γ d = some ⟨.val .int m rd,id⟩ ∧
      (let j := start C Γ sc d a k
       let y := toString (Var.fresh "se" (j+1))
       let after : ECtx := (y,.val .int n)::
         (toString (Var.fresh "se" j),.val .uint 256)::Γ
       statementRaw C rc (.assign (.name d) (.unop .neg (.name a))) sc (Γ,k) memo = (do
         fitCheck C after .int m (.name y)
         pure ((emitted C Γ n j ia id,(after,j+2)),memo))) := by
  obtain ⟨ia, foundA⟩ := rawFind_exists Γ a (.val .int n ra) ha
  obtain ⟨id, foundD⟩ := rawFind_exists Γ d (.val .int m rd) hd
  refine ⟨ia,id,foundA,foundD,?_⟩
  rw [statementRaw_run C rc Γ d a m n k rd ra sc memo unc hd ha]
  exact produceRaw_run C rc Γ d a n m k valid ra rd ia id foundA foundD sc memo

/-- Accepted raw metadata at or above 256 selects the bare int cast. Caller
metadata and physical positions remain unchanged; only the generated signed
capture has width 256. This is a case of the existing endpoint computation,
not an additional caller admission rule or a new Source integer width. -/
theorem statementRaw_saturated_run (C : Contract) (rc : ElabRec C) (Γ : ECtx)
    (d a : String) (m n k : Nat) (rd ra : List (String × Nat))
    (hn : 256 ≤ n) (sc : ElabScope) (memo : CallMemo) (unc : sc.unchecked = true)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    ∃ (ia id : Idx Γ.toNCtx.ctx (.val .int)),
      rawFind Γ a = some ⟨.val .int n ra,ia⟩ ∧
      rawFind Γ d = some ⟨.val .int m rd,id⟩ ∧
      (let j := start C Γ sc d a k
       let y := toString (Var.fresh "se" (j+1))
       let after : ECtx := (y,.val .int 256)::
         (toString (Var.fresh "se" j),.val .uint 256)::Γ
       statementRaw C rc (.assign (.name d) (.unop .neg (.name a))) sc (Γ,k) memo = (do
         fitCheck C after .int m (.name y)
         pure ((emitted C Γ 256 j ia id,(after,j+2)),memo))) := by
  obtain ⟨ia, foundA⟩ := rawFind_exists Γ a (.val .int n ra) ha
  obtain ⟨id, foundD⟩ := rawFind_exists Γ d (.val .int m rd) hd
  refine ⟨ia,id,foundA,foundD,?_⟩
  rw [statementRaw_run C rc Γ d a m n k rd ra sc memo unc hd ha,
    produceRaw_saturated C rc n d a hn]
  exact produceRaw_run_atWidth C rc Γ d a n 256 m k (by decide)
    ra rd ia id foundA foundD sc memo

/-- Total dispatch contract, preserving the original statement action on all
unmatched forms or contexts, with their complete effects and errors. -/
theorem statementRaw_dispatch (C : Contract) (rc : ElabRec C) (origin : RawStmt)
    (sc : ElabScope) (Γ : ECtx) (k : Nat) (memo : CallMemo) :
    statementRaw C rc origin sc (Γ,k) memo =
      (match origin with
      | .assign (.name d) (.unop .neg (.name a)) =>
        match Semantics.lookupBy a Γ, Semantics.lookupBy d Γ with
        | some (.val .int n _), some (.val .int _ _) =>
          if sc.unchecked then elabStmtPWith C (withRawHook C rc n d a) origin
          else elabStmtPWith C rc origin
        | _, _ => elabStmtPWith C rc origin
      | _ => elabStmtPWith C rc origin) sc (Γ,k) memo := rfl

/-- Caller-written conversions retain the entire existing body, including
its enum-before-cast dispatch. Generated casts are selected only by origin. -/
theorem statementRaw_cast (C : Contract) (rc : ElabRec C) (l : RawExpr)
    (f : String) (args : List RawExpr) :
    statementRaw C rc (.assign l (.call f args)) =
      elabStmtPWith C rc (.assign l (.call f args)) := by
  cases l <;> rfl

/-- Place statements emitted by the actual corrected statement endpoint. -/
def placedStatement (C : Contract) (rc : ElabRec C) (origin : RawStmt)
    (sc : ElabScope) (Γ : ECtx) (k : Nat) (memo : CallMemo) :
    Except String ((Blk C Γ.toNCtx.ctx × (ECtx × Nat)) × CallMemo) := do
  let ((ss,st),memo'') ← statementRaw C rc origin sc (Γ,k) memo
  let program ← SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx ss
  pure ((program,st),memo'')

/-- The selected statement endpoint inherits the proved actual placement,
including full elaboration outputs, counter, memo and every failure. -/
theorem placedStatement_neg (C : Contract) (rc : ElabRec C) (Γ : ECtx)
    (d a : String) (m n k : Nat) (rd ra : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo) (unc : sc.unchecked = true)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    placedStatement C rc (.assign (.name d) (.unop .neg (.name a))) sc Γ k memo =
      placedRaw C rc n d a sc Γ k memo := by
  rw [placedStatement,statementRaw_run C rc Γ d a m n k rd ra sc memo unc hd ha]
  rfl

/-- Scope exit follows the existing unchecked-branch protocol: restore the
caller locals, retain the final counter, and pass the complete memo through. -/
def uncheckedScope {α : Type} (action : ElabM α) : ElabM α := do
  let (Γ, _) ← get
  let result ← withReader (fun sc => { sc with unchecked := true, top := false }) action
  let (_, k) ← get
  set (Γ, k)
  pure result

omit [FreshNames] in
/-- Complete scoped computation, including error propagation and both memo fields. -/
theorem uncheckedScope_run {α : Type} (action : ElabM α) (sc : ElabScope)
    (Γ : ECtx) (k : Nat) (memo : CallMemo) :
    uncheckedScope action sc (Γ, k) memo = (do
      let ((result, (_, finalCounter)), finalMemo) ←
        action { sc with unchecked := true, top := false } (Γ, k) memo
      pure ((result, (Γ, finalCounter)), finalMemo)) := rfl

#print axioms signedAt_check
#print axioms neg_word_checks
#print axioms uint_capture
#print axioms uint_capture_reserved
#print axioms second_fresh
#print axioms checkFresh_reserved
#print axioms allocation_ne
#print axioms se_identity
#print axioms reserved_run
#print axioms produce_run
#print axioms destination_idx
#print axioms idx_under_capture
#print axioms uncheckedScope_run

end Solidity.UncheckedNegationProducerV2

#print axioms Solidity.UncheckedNegationProducerV2.int_capture

#print axioms Solidity.UncheckedNegationProducerV2.int_capture_after_uint

#print axioms Solidity.UncheckedNegationProducerV2.name_assignment_run

#print axioms Solidity.UncheckedNegationProducerV2.placed_named_run

#print axioms Solidity.UncheckedNegationProducerV2.produceRaw_run_atWidth
#print axioms Solidity.UncheckedNegationProducerV2.statementRaw_saturated_run
