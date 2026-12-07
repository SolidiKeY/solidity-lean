import Solidity.Syntax.Elab.Arms
import Solidity.Syntax.Elab.ValuesV2
import Solidity.Syntax.Elab.UncheckedQuotRemProducerV2.CaptureLaws

/-!
# Unchecked negation producer v2: candidate API

Additive production helper for H8461/H8489. The public elaborator does not yet
select this helper. The consumer owns receipt binding and Source simulation.
The allocator reserves semantic variable indices, including noncanonical
spellings such as `se01`; it does not reject or rename caller bindings.

This first stage proves reservation and exposes the full computation. The
cast/declaration/assignment binding and execution inventory is not yet complete;
this interface is not frozen or approved for adoption.
-/
namespace Solidity.UncheckedNegationProducerV2

variable [FreshNames]

/-- Reserve caller locals, roots, enum/function names, reader names and the
raw hook's two names. Raw caller spellings and all metadata stay unchanged. -/
def occupied (C : Contract) (Γ : ECtx) (sc : ElabScope) (dest operand : String) :
    List String :=
  [dest, operand] ++ Γ.map Prod.fst ++ C.vars.map Prod.fst ++
    C.enums.map Prod.fst ++ C.funs.map Prod.fst ++
    sc.mutableFreshNames ++ sc.funs.map Prod.fst

/-- Reuse the existing alias-aware allocator. Names that do not parse as fresh
variables do not advance the counter. This function never rejects an input. -/
def start (C : Contract) (Γ : ECtx) (sc : ElabScope) (d a : String) (k : Nat) : Nat :=
  ValuesV2.nextIndex (occupied C Γ sc d a) k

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
  | none => simp [Var.ofName, hp]
  | some id =>
    have hi := ValuesV2.parsed_lt_nextIndex (occupied C Γ sc d a) k x id hx hp
    intro h
    have he := congrArg Var.idx h
    simp only [Var.ofName, hp, Var.idx] at he
    change id.2 < start C Γ sc d a k at hi
    omega

/-- The selected `se` declaration is interpreted as the allocated variable
for every lawful production naming instance. -/
theorem se_identity (j : Nat) :
    Var.ofName (toString (Var.fresh "se" j)) = Var.fresh "se" j := by
  change (match FreshNames.parse (FreshNames.name "se" j) with
    | some (b, k) => Var.fresh b k | none => Var.user _) = _
  rw [FreshNames.roundTrip "se" (by simp) j]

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
    simp only [occupied, List.mem_append, hm, or_true, true_or])
  have rootsNone := noLookup C.vars (by
    intro name hm
    simp only [occupied, List.mem_append, hm, or_true, true_or])
  change checkFresh C Γ x = .ok ()
  simpa only [checkFresh, Contract.rootType, localsNone, rootsNone,
    Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]

/-- Reservation changes only the fresh counter before invoking the action.
Reader, complete local metadata, and both memo fields remain available. -/
def reserved {α : Type} (C : Contract) (d a : String) (action : ElabM α) : ElabM α := do
  let (Γ, k) ← get
  let sc ← read
  set (Γ, start C Γ sc d a k)
  action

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
  have member : d ∈ occupied C Γ sc d a := by simp [occupied]
  have first := allocation_ne C Γ sc d a d "se" k (start C Γ sc d a k)
    member (Nat.le_refl _)
  have second := allocation_ne C Γ sc d a d "se" k (start C Γ sc d a k + 1)
    member (Nat.le_succ _)
  rw [idx_under_capture _ _ _ _ _ second, idx_under_capture _ _ _ _ _ first]
  cases Γ.toNCtx.idx (Var.ofName d) (.val .int) <;> rfl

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
