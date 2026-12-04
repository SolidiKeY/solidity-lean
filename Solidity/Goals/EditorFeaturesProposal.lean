/-!
Provisional DP3 accounting vocabulary for the separate H6034 proposal.
Design basis: SHA256 78c3006f0f320fe824d8a7806f69232d35843ea60ab5bd4b9e94b7f40a3ad25d.

This component describes supplied records only. It is not the closed editor
contract: production conformance, ownership, claim separation and authenticated
execution remain additional obligations. In particular, a finite input index
is NOT an authenticated original identity. No declaration here binds a goal.
The canonical editorFeatures statement and pin remain unchanged.
-/

namespace Solidity.Goals.EditorFeaturesProposal

/-- The eight measured features, not the entire normative editor contract. -/
inductive Feature where
  | hover | completion | signatureHelp | definition | codeLens
  | diagnosticsAfterEdit | counterexampleView | verifyFunction
  deriving DecidableEq, BEq, Repr

/-- Exact, fixed feature order for accounting; none may be omitted. -/
def features : List Feature :=
  [.hover, .completion, .signatureHelp, .definition, .codeLens,
   .diagnosticsAfterEdit, .counterexampleView, .verifyFunction]

/-- Strict p95 bound in milliseconds; verify excludes Lean proof time. -/
def p95Limit : Feature → Nat
  | .verifyFunction => 1000
  | _ => 300

/-- Exact rational representation of a recorded finite duration in milliseconds.
A zero denominator, negative value, NaN or infinity is rejected. External
IEEE-754 decoding must preserve the exact value, not round to milliseconds.
This representation does not establish a clock reading or endpoint provenance. -/
inductive Duration where
  | finite (numerator : Int) (denominator : Nat)
  | nan | positiveInfinity | negativeInfinity
  deriving DecidableEq, BEq, Repr

/-- Finite nonnegative values only, with a nonzero denominator. -/
def validDuration : Duration → Bool
  | .finite n d => decide (0 ≤ n ∧ 0 < d)
  | _ => false

/-- Exact comparison, using cross multiplication rather than rounded division. -/
def durationLE : Duration → Duration → Bool
  | .finite a b, .finite c d => decide (a * (d : Int) ≤ c * (b : Int))
  | _, _ => false

/-- Equality of exact rational values; validity is checked separately. -/
def sameDuration (a b : Duration) : Bool := durationLE a b && durationLE b a

/-- Strict bound, including validity; equality to the limit fails. -/
def below (a : Duration) (limit : Nat) : Bool :=
  validDuration a && match a with
    | .finite n d => decide (n < (limit : Int) * (d : Int))
    | _ => false

/-- Supplied raw samples and reported summaries. Warmup execution is not encoded
as a Boolean: an authentic execution relation must separately witness one
unrecorded warmup preceding these twenty measurements and every operation. -/
structure Samples where
  raw : List Duration
  p50 : Duration
  p95 : Duration
  deriving Repr

/-- Exact twenty-sample nearest-rank accounting, indices 9 and 18 (zero based).
An empty/default sample cannot pass, since length and validity are checked.
The summaries must match raw data exactly, including their ordering. -/
def checkSamples (f : Feature) (s : Samples) : Bool :=
  let sorted := s.raw.mergeSort durationLE
  decide (s.raw.length = 20) && s.raw.all validDuration &&
    validDuration s.p50 && validDuration s.p95 &&
    sameDuration s.p50 (sorted[9]?.getD .nan) &&
    sameDuration s.p95 (sorted[18]?.getD .nan) &&
    durationLE s.p50 s.p95 && below s.p95 (p95Limit f)

/-- Accounting positions only. Authentic original keys, bytes, hashes,
membership and dispositions must be bound separately, before selection. -/
abbrev Cell := Fin 153 × Feature

/-- All 153 positions times all eight features, in fixed order. This list is
never permission to substitute a fixture for an original input. -/
def cells : List Cell :=
  (List.finRange 153).flatMap fun i => features.map fun f => (i, f)

/-- Supplied record, not evidence that a compiler, LSP, view or verifier ran. -/
structure AccountingRecord where
  rows : List (Cell × Samples)
  elapsed : Duration

/-- Full finite accounting with exact ordered multiplicity and strict whole-run
budget. Missing/duplicate cells and subset runs fail. Authentic run evidence,
functional checks, cold/first timings, lifecycle, original identity and full
feature conformance are deliberately NOT certified by this checker. -/
def checkAccounting (r : AccountingRecord) : Bool :=
  decide (r.rows.map Prod.fst = cells) &&
    r.rows.all (fun row => checkSamples row.1.2 row.2) &&
    below r.elapsed 120000

/-- The sole proposition supplied by this partial component: accounting of data,
not the proposed broad editorFeatures conjunction or production correctness. -/
def SuppliedAccounting (r : AccountingRecord) : Prop := checkAccounting r = true

end Solidity.Goals.EditorFeaturesProposal
