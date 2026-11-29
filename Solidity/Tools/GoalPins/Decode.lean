import Solidity.Tools.GoalPins

open Lean Solidity.Goals.GoalPinSpec Solidity.Goals.GoalPinSpecV2 Solidity.GoalPins

namespace Solidity.GoalPins.Decode

def parseDecision (text : String) : Option Nat :=
  match text.toList with
  | 'H' :: digits =>
    if digits.isEmpty || !(digits.all Char.isDigit) then none
    else some (digits.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0)
  | _ => none

private instance (p : Pin) : Decidable p.WellFormed := by
  unfold Pin.WellFormed
  infer_instance

def decodeRow (row : RawPin) : Except Error Pin := do
  let some number := parseDecision row.decisionId
    | throw .malformedPin
  let pin : Pin := ⟨row.goal, row.digest, number⟩
  if row.decisionId = pin.decisionId ∧ pin.WellFormed then pure pin
  else throw .malformedPin

def decode : List RawPin → Except Error (List Pin)
  | [] => .ok []
  | row :: rows => do
    let pin ← decodeRow row
    let rest ← decode rows
    pure (pin :: rest)

theorem decodeRow_sound (row : RawPin) (pin : Pin)
    (h : decodeRow row = .ok pin) : RowOf row pin := by
  cases hs : parseDecision row.decisionId with
  | none =>
    simp only [decodeRow, hs] at h
    change Except.error Error.malformedPin = Except.ok pin at h
    cases h
  | some number =>
    simp only [decodeRow, hs] at h
    split at h
    · rename_i valid
      have eq : (⟨row.goal, row.digest, number⟩ : Pin) = pin := by
        simpa [Pure.pure, Except.pure] using h
      subst pin
      exact ⟨rfl, rfl, valid.1, valid.2⟩
    · change Except.error Error.malformedPin = Except.ok pin at h
      cases h

theorem decode_sound : ∀ rows pins,
    decode rows = .ok pins → Pointwise RowOf rows pins := by
  intro rows
  induction rows with
  | nil =>
    intro pins h
    simp [decode] at h
    subst pins
    exact .nil
  | cons row rows ih =>
    intro pins h
    cases hr : decodeRow row with
    | error err => simp [decode, hr, bind, Except.bind] at h
    | ok pin =>
      cases hs : decode rows with
      | error err => simp [decode, hr, hs, bind, Except.bind] at h
      | ok rest =>
        have eq : pin :: rest = pins := by
          simpa [decode, hr, hs, bind, Except.bind, Pure.pure, Except.pure] using h
        subst pins
        exact .cons (decodeRow_sound row pin hr) (ih rest hs)

/-- Upstream decimal parser property required to finish decoder completeness. -/
def DecisionRoundTrip : Prop := ∀ number : Nat,
  parseDecision ("H" ++ toString number) = some number

theorem decodeRow_complete (roundtrip : DecisionRoundTrip) {row : RawPin} {pin : Pin}
    (h : RowOf row pin) : decodeRow row = .ok pin := by
  cases row with
  | mk goal digest decisionId =>
    cases pin with
    | mk pinGoal pinDigest number =>
      simp only [RowOf] at h
      obtain ⟨hgoal, hdigest, hid, hwell⟩ := h
      cases hgoal
      cases hdigest
      cases hid
      simp [decodeRow, Pin.decisionId, roundtrip number, hwell, Pure.pure, Except.pure]



theorem digit_properties (n : Nat) (h : n < 10) :
    (Nat.digitChar n).isDigit = true ∧ (Nat.digitChar n).toNat - '0'.toNat = n := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
      n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases cases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 <;> subst n <;> decide

def digitsValue : List Char → Nat
  | [] => 0
  | c :: cs => (c.toNat - '0'.toNat) * 10 ^ cs.length + digitsValue cs

theorem digitsCore_value : ∀ fuel n digits, n < fuel →
    digitsValue (Nat.toDigitsCore 10 fuel n digits) = n * 10 ^ digits.length + digitsValue digits := by
  intro fuel
  induction fuel with
  | zero =>
    intro n digits h
    omega
  | succ fuel ih =>
    intro n digits h
    have hmod : n % 10 < 10 := Nat.mod_lt _ (by decide)
    have digit := (digit_properties (n % 10) hmod).2
    simp only [Nat.toDigitsCore]
    by_cases hz : n / 10 = 0
    · simp only [hz, ↓reduceIte, digitsValue, digit]
      have hn : n % 10 = n := Nat.mod_eq_of_lt (by omega)
      rw [hn]
    · simp only [hz, ↓reduceIte]
      have hn : n / 10 < fuel := by
        have positive : 0 < n := by omega
        have smaller := Nat.div_lt_self positive (by decide : 1 < 10)
        omega
      rw [ih (n / 10) (Nat.digitChar (n % 10) :: digits) hn]
      simp only [List.length_cons, digitsValue, digit, Nat.pow_succ]
      calc
        n / 10 * (10 ^ digits.length * 10) +
            (n % 10 * 10 ^ digits.length + digitsValue digits) =
          (10 * (n / 10) + n % 10) * 10 ^ digits.length + digitsValue digits := by
            simp [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]
        _ = n * 10 ^ digits.length + digitsValue digits := by rw [Nat.div_add_mod]

theorem digitsCore_valid : ∀ fuel n digits, n < fuel →
    (∀ c ∈ digits, c.isDigit = true) →
    ∀ c ∈ Nat.toDigitsCore 10 fuel n digits, c.isDigit = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro n digits h
    omega
  | succ fuel ih =>
    intro n digits h valid
    have digit := (digit_properties (n % 10) (Nat.mod_lt _ (by decide))).1
    simp only [Nat.toDigitsCore]
    by_cases hz : n / 10 = 0
    · simp only [hz, ↓reduceIte, List.mem_cons]
      intro c hc
      rcases hc with rfl | hc
      · exact digit
      · exact valid c hc
    · simp only [hz, ↓reduceIte]
      have hn : n / 10 < fuel := by
        have positive : 0 < n := by omega
        have smaller := Nat.div_lt_self positive (by decide : 1 < 10)
        omega
      apply ih (n / 10) _ hn
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact digit
      · exact valid c hc

theorem digitsCore_nonempty : ∀ fuel n digits, n < fuel →
    Nat.toDigitsCore 10 fuel n digits ≠ [] := by
  intro fuel
  induction fuel with
  | zero => intro n digits h; omega
  | succ fuel ih =>
    intro n digits h
    simp only [Nat.toDigitsCore]
    by_cases hz : n / 10 = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      have hn : n / 10 < fuel := by
        have positive : 0 < n := by omega
        have smaller := Nat.div_lt_self positive (by decide : 1 < 10)
        omega
      exact ih _ _ hn

theorem digitsValue_fold (digits : List Char) (acc : Nat) :
    digits.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) acc =
      acc * 10 ^ digits.length + digitsValue digits := by
  induction digits generalizing acc with
  | nil => simp [digitsValue]
  | cons c rest ih =>
    simp only [List.foldl_cons, ih, List.length_cons, digitsValue, Nat.pow_succ]
    simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.add_assoc]

theorem decimal_digits_properties (n : Nat) :
    Nat.toDigits 10 n ≠ [] ∧
    (∀ c ∈ Nat.toDigits 10 n, c.isDigit = true) ∧
    (Nat.toDigits 10 n).foldl (fun x c => x * 10 + (c.toNat - '0'.toNat)) 0 = n := by
  constructor
  · exact digitsCore_nonempty (n + 1) n [] (by omega)
  constructor
  · exact digitsCore_valid (n + 1) n [] (by omega) (by simp)
  · rw [digitsValue_fold]
    simp only [Nat.zero_mul, Nat.zero_add]
    have h := digitsCore_value (n + 1) n [] (by omega)
    simpa [Nat.toDigits, digitsValue] using h

/-- Every canonical decision identifier parses to its represented number. -/
theorem decision_roundtrip : DecisionRoundTrip := by
  intro number
  obtain ⟨nonempty, valid, value⟩ := decimal_digits_properties number
  have repr : (toString number).data = Nat.toDigits 10 number := rfl
  simpa [parseDecision, repr, nonempty] using And.intro valid value

/-- Every well-formed reference row is accepted by the executable decoder. -/
theorem decode_complete {rows : List RawPin} {pins : List Pin}
    (h : Pointwise RowOf rows pins) : decode rows = .ok pins := by
  induction h with
  | nil => rfl
  | cons first rest ih =>
    simp [decode, decodeRow_complete decision_roundtrip first, ih,
      bind, Except.bind, Pure.pure, Except.pure]

/-- Each reference row has an associated pin. -/
theorem pointwise_row_exists {rows : List RawPin} {pins : List Pin}
    (h : Pointwise RowOf rows pins) : ∀ row ∈ rows, ∃ pin, RowOf row pin := by
  induction h with
  | nil => simp
  | cons first rest ih =>
    intro row member
    simp only [List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨_, first⟩
    · exact ih row member

/-- A row decoder error has the single specified error class. -/
theorem decodeRow_error_kind (row : RawPin) (err : Error)
    (h : decodeRow row = .error err) : err = .malformedPin := by
  cases hp : parseDecision row.decisionId with
  | none =>
    simp only [decodeRow, hp] at h
    change Except.error Error.malformedPin = Except.error err at h
    cases h
    rfl
  | some number =>
    simp only [decodeRow, hp, Except.bind, Pure.pure, Except.pure] at h
    split at h
    · cases h
    · change Except.error Error.malformedPin = Except.error err at h
      cases h
      rfl

/-- A failed row decoder identifies a row with no valid reference pin. -/
theorem decodeRow_error_invalid (row : RawPin) (err : Error)
    (h : decodeRow row = .error err) : ¬ ∃ pin, RowOf row pin := by
  rintro ⟨pin, valid⟩
  have accepted := decodeRow_complete decision_roundtrip valid
  rw [h] at accepted
  cases accepted

/-- Every decoder result is a result in the independent decode graph. -/
theorem decode_graph (rows : List RawPin) : DecodeGraph rows (decode rows) := by
  induction rows with
  | nil => exact .success .nil
  | cons row rows ih =>
    cases hr : decodeRow row with
    | error err =>
      have kind := decodeRow_error_kind row err hr
      subst err
      have invalid := decodeRow_error_invalid row .malformedPin hr
      simpa [decode, hr, bind, Except.bind] using
        (DecodeGraph.malformed (rows := row :: rows) ⟨row, by simp, invalid⟩)
    | ok pin =>
      cases ht : decode rows with
      | error err =>
        rw [ht] at ih
        cases ih with
        | malformed invalid =>
          simpa [decode, hr, ht, bind, Except.bind] using
            (DecodeGraph.malformed (rows := row :: rows) (by
              obtain ⟨bad, member, invalid⟩ := invalid
              exact ⟨bad, by simp [member], invalid⟩))
      | ok pins =>
        rw [ht] at ih
        cases ih with
        | success valid =>
          have first := decodeRow_sound row pin hr
          simpa [decode, hr, ht, bind, Except.bind, Pure.pure, Except.pure] using
            (DecodeGraph.success (.cons first valid))

/-- The decoder is exact for both successful rows and malformed input. -/
theorem decode_exact (rows : List RawPin) (output : Except Error (List Pin)) :
    decode rows = output ↔ DecodeGraph rows output := by
  constructor
  · intro h
    rw [← h]
    exact decode_graph rows
  · intro graph
    cases graph with
    | success valid => exact decode_complete valid
    | malformed invalid =>
      have actual := decode_graph rows
      cases h : decode rows with
      | error err =>
        rw [h] at actual
        cases actual
        rfl
      | ok pins =>
        have valid := decode_sound rows pins h
        obtain ⟨row, member, bad⟩ := invalid
        exact False.elim (bad (pointwise_row_exists valid row member))


end Solidity.GoalPins.Decode
