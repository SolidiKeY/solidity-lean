import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve

/-!
# The raised charge in a form that runs

`DispatchReserve.charge` decides `K f` with `Classical`, so `DispatchReserve.raised` is
noncomputable. Here `charge k r u` and `raised k r u` read a Boolean `k` instead, and are the landed
ones at every `K` that `k` decides (`Decides`): `charge_eq` and `raised_eq`, for every reserve, charge
and part. `form` takes the head function as an argument too; `form_eq` is its equality at every head
function, and `raised` its instance at the landed heads.

`callable` decides `DispatchReserve.Callable` (`callable_iff`), through `written`, which decides every
constructor of `TryPushCodings.Written` (`written_iff`):

* `type`, by `typed` (`typed_iff`): the bare name of a primitive type, or that name and a numeral
  below 256;
* `primitive` and `fixed`: by the tests that the constructors name;
* `bytePrefix` and `mark`, by `numbered` (`numbered_iff`): the prefix and any numeral.

`numbered` reads the numeral behind the prefix and compares the name with the spelling of the number
read. That the number printed is the one read (`read_toString`) is the law of the default fresh
names, `FreshNames.roundTrip`, whose parser it uses. A leading zero is thus refused.

At `Callable` the two schemes are `raisedLeading` (reserve 1, `LeadingCount.lead`) and `raisedPayment`
(reserve 3, `sliced hoistWeights.call`). `leading_eq` and `payment_eq` equate them with
`DispatchReserve.raised Callable`, and `leading_value` and `payment_value` equate `DispatchReserve.value`
on the two sides. `DispatchReserve.leading` and `payment` are other schemes, of the form `held`.

Not here: the choice of the final rank, and any change of production.
`Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.ComputableCharge
open Semantics ElabV2 ElabV3 ElabAgree
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open TryPushCodings (Written fixedNames)
open DispatchReserve (Callable Part Scheme scheme value)

/-! ## A prefix and a numeral -/

/-- The default spelling of fresh names, whatever instance is in scope: its parser reads `se7`. -/
private def digits : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"

/-- The number that a numeral spells. -/
def read (s : String) : Option Nat := (digits.parse ("se" ++ s)).map (·.2)

/-- **A number is recovered from its printed form.** -/
theorem read_toString (n : Nat) : read (toString n) = some n := by
  have spelled : digits.name "se" n = "se" ++ toString n := rfl
  rw [read, ← spelled, digits.roundTrip "se" (by decide) n]; rfl

/-- `f` is `pre` and a numeral of a number that `ok` admits. -/
def numbered (pre : String) (ok : Nat → Bool) (f : String) : Bool :=
  match read ⟨f.data.drop pre.length⟩ with
  | some n => ok n && f == pre ++ toString n
  | none => false

theorem numbered_iff {pre : String} {ok : Nat → Bool} {f : String} :
    numbered pre ok f = true ↔ ∃ n, ok n = true ∧ f = pre ++ toString n := by
  constructor
  · intro h
    unfold numbered at h
    split at h
    · next n _ => exact ⟨n, by simpa using h⟩
    · cases h
  · rintro ⟨n, hn, rfl⟩
    have rest : (⟨(pre ++ toString n).data.drop pre.length⟩ : String) = toString n := by
      apply String.ext; simp [String.length]
    simp only [numbered, rest, read_toString, hn, beq_self_eq_true, Bool.and_self]

/-! ## The names that the passes write -/

/-- `f` is a `tyName`: a primitive type, bare or with a width below 256. -/
def typed (f : String) : Bool :=
  [PrimTy.bool, .uint, .int].any fun p => f == p.toStr || numbered p.toStr (· < 256) f

theorem typed_iff {f : String} : typed f = true ↔ ∃ p n, f = tyName p n := by
  have spelled (p : PrimTy) (n : Nat) (h : n < 256) : tyName p n = p.toStr ++ toString n := if_pos h
  have bare (p : PrimTy) : tyName p 256 = p.toStr := if_neg (Nat.lt_irrefl _)
  simp only [typed, List.any_eq_true, Bool.or_eq_true, beq_iff_eq, numbered_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨p, _, rfl | ⟨n, hn, rfl⟩⟩
    · exact ⟨p, 256, (bare p).symm⟩
    · exact ⟨p, n, (spelled p n hn).symm⟩
  · rintro ⟨p, n, rfl⟩
    refine ⟨p, by cases p <;> decide, ?_⟩
    by_cases h : n < 256
    · exact .inr ⟨n, h, spelled p n h⟩
    · exact .inl (if_neg h)

/-- `TryPushCodings.Written`, decided. -/
def written (f : String) : Bool :=
  typed f || ((bytesTy? f).isSome || (castTy? f).isSome || f == "bool" || f == "address") ||
    fixedNames.contains f || numbered "#bytesPrefix" (fun _ => true) f ||
    numbered "#abiBytes" (fun _ => true) f

/-- **`written` decides `Written`.** -/
theorem written_iff {f : String} : written f = true ↔ Written f := by
  simp only [written, Bool.or_eq_true, typed_iff, numbered_iff, beq_iff_eq, List.contains_iff_mem,
    true_and]
  constructor
  · rintro ((((⟨p, n, rfl⟩ | h) | h) | ⟨n, rfl⟩) | ⟨n, rfl⟩)
    · exact .type p n
    · exact .primitive (by simpa only [or_assoc] using h)
    · exact .fixed h
    · exact .bytePrefix n
    · exact .mark n
  · intro h
    cases h with
    | type p n => exact .inl (.inl (.inl (.inl ⟨p, n, rfl⟩)))
    | primitive h => exact .inl (.inl (.inl (.inr (by simpa only [or_assoc] using h))))
    | fixed h => exact .inl (.inl (.inr h))
    | bytePrefix n => exact .inl (.inr ⟨n, rfl⟩)
    | mark n => exact .inr ⟨n, rfl⟩

/-- `DispatchReserve.Callable`, decided. -/
def callable (f : String) : Bool :=
  f == callValueName || f.get 0 != '#' && !byteBuiltin f && !written f

/-! ## The charge and the scheme at a Boolean predicate -/

/-- `k` is true exactly at the names in `K`. -/
def Decides (k : String → Bool) (K : String → Prop) : Prop := ∀ f, k f = true ↔ K f

/-- **`callable` decides `Callable`.** -/
theorem callable_iff : Decides callable Callable := fun f => by
  simp only [callable, Callable, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    Bool.not_eq_true', ← written_iff, Bool.not_eq_true, and_assoc]

/-- The charges `u`, raised to `r` at the names where `k` is true. -/
def charge (k : String → Bool) (r : Nat) (u : String → Nat) (f : String) : Nat :=
  if k f then max (u f) r else u f

/-- The scheme of a part at the charge `charge k r (u sc)` and the heads `h sc`. -/
def form (k : String → Bool) (r : Nat) (u h : ElabScope → String → Nat) (p : Part)
    (sc : ElabScope) : Scheme := scheme (charge k r (u sc)) (h sc) p

/-- `DispatchReserve.raised` at a Boolean predicate: every head costs at least `r`. -/
def raised (k : String → Bool) (r : Nat) (u : ElabScope → String → Nat) : Part → ElabScope → Scheme :=
  form k r u fun sc f => max (u sc f) r

variable {k : String → Bool} {K : String → Prop}

/-- **The charge is the landed one**, at every reserve and charge. -/
theorem charge_eq (d : Decides k K) (r : Nat) (u : String → Nat) :
    charge k r u = DispatchReserve.charge K r u := by
  funext f
  unfold charge DispatchReserve.charge
  by_cases h : K f
  · rw [if_pos h, if_pos ((d f).mpr h)]
  · rw [if_neg h, if_neg fun t => h ((d f).mp t)]

/-- **The scheme is the landed one at every head function.** -/
theorem form_eq (d : Decides k K) (r : Nat) (u h : ElabScope → String → Nat) (p : Part) :
    form k r u h p = fun sc => scheme (DispatchReserve.charge K r (u sc)) (h sc) p := by
  funext sc
  rw [form, charge_eq d]

/-- **The raised scheme is the landed one**, at every reserve, charge and part. -/
theorem raised_eq (d : Decides k K) (r : Nat) (u : ElabScope → String → Nat) (p : Part) :
    raised k r u p = DispatchReserve.raised K r u p := form_eq d r u _ p

/-! ## At `Callable` -/

/-- The raised leading scheme: reserve one, at the charge `LeadingCount.lead`. -/
abbrev raisedLeading : ElabScope → Scheme := raised callable 1 LeadingCount.lead .leading
/-- The raised payment scheme: reserve three, at the charge `sliced hoistWeights.call`. -/
abbrev raisedPayment : ElabScope → Scheme := raised callable 3 (fun _ => sliced hoistWeights.call) .payment

theorem leading_eq :
    raisedLeading = DispatchReserve.raised Callable 1 LeadingCount.lead .leading :=
  raised_eq callable_iff ..

theorem payment_eq :
    raisedPayment = DispatchReserve.raised Callable 3 (fun _ => sliced hoistWeights.call) .payment :=
  raised_eq callable_iff ..

/-- **The leading component that runs is the landed one.** -/
theorem leading_value :
    value raisedLeading = value (DispatchReserve.raised Callable 1 LeadingCount.lead .leading) :=
  congrArg value leading_eq

/-- **The payment component that runs is the landed one.** -/
theorem payment_value : value raisedPayment =
    value (DispatchReserve.raised Callable 3 (fun _ => sliced hoistWeights.call) .payment) :=
  congrArg value payment_eq

-- Both forms with a numeral, their near misses, and the two components, run.
#guard ["uint", "int", "bool", "uint7", "bool0", "int255", "uint256", "bytes32", "address", "#bytes",
  "keccak256", "#bytesPrefix0", "#bytesPrefix123456789", "#abiBytes33"].all written
#guard ["uint257", "uint07", "int999", "bytes33", "string", "#bytesPrefix", "#bytesPrefix04",
  "#abiBytesx", "f", "", callValueName].all (!written ·)
#guard ["f", "", "uint257", callValueName].all callable
#guard ["uint8", "abi.encode", "#sliceCopy", "keccak256"].all (!callable ·)
#guard value raisedLeading (.hoist (.call "f" [.call "abi.encode" []])) { funs := [] } == 2
#guard value raisedPayment (.hoist (.call "f" [.call "uint8" [.call "#slice" []]])) { funs := [] } == 6

/-- info: 'Solidity.ElabKnotLaws.RankClosed.ComputableCharge.read_toString' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms read_toString
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ComputableCharge.written_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms written_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ComputableCharge.callable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callable_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ComputableCharge.charge_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms charge_eq
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ComputableCharge.form_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms form_eq
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ComputableCharge.raised_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_eq
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ComputableCharge.leading_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leading_value
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ComputableCharge.payment_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms payment_value

end Solidity.ElabKnotLaws.RankClosed.ComputableCharge
