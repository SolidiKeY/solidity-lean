import Solidity.Correctness.Elab.KnotStable.HoistBytesPrefixConditional
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat

/-! Controls for the conditional `#bytesPrefix<n>` cut: every refusal agrees
at the empty cut with its exact error, the bytes wrapper is removed before
the operand's hoist, an omitted operand decrease changes the result, and a
measure below the cutoff everywhere discharges every premise for an
arbitrary knot, scope and state. -/
namespace Solidity.Examples.ElabTotal.HoistBytesPrefixConditional
open Solidity ElabAgree ElabAgree.HoistBytesPrefix
open Correctness.Lowering.Total.FunctionTypeParserLaws.Str
open Correctness.Lowering.Total.FunctionTypeRoundTrip
variable (C : Contract)

/-- The width the arm parses, by its characters (core's loops do not reduce). -/
private theorem width (l : List Char) :
    ((String.mk l).drop 12).toNat? = natL (l.drop 12) := by
  rw [drop_mk, toNat?_mk]

private theorem isPrefix (l : List Char)
    (h : decide (l.take "#bytesPrefix".data.length = "#bytesPrefix".data) = true) :
    (String.mk l).startsWith "#bytesPrefix" = true :=
  (startsWith_mk l "#bytesPrefix".data).trans h

private theorem prefix0 : "#bytesPrefix0".startsWith "#bytesPrefix" = true :=
  isPrefix _ (by decide)
private theorem prefix4 : "#bytesPrefix4".startsWith "#bytesPrefix" = true :=
  isPrefix _ (by decide)
private theorem prefix33 : "#bytesPrefix33".startsWith "#bytesPrefix" = true :=
  isPrefix _ (by decide)
private theorem prefixX : "#bytesPrefixx".startsWith "#bytesPrefix" = true :=
  isPrefix _ (by decide)

private theorem width0 : ("#bytesPrefix0".drop 12).toNat? = some 0 :=
  (width _).trans (by decide)
private theorem width4 : ("#bytesPrefix4".drop 12).toNat? = some 4 :=
  (width _).trans (by decide)
private theorem width33 : ("#bytesPrefix33".drop 12).toNat? = some 33 :=
  (width _).trans (by decide)
private theorem widthX : ("#bytesPrefixx".drop 12).toNat? = none :=
  (width _).trans (by decide)

variable [FreshNames]

section Refusals
variable (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
  (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (a b : RawExpr)
  (h0 : sc.funs.all (·.1 != "#bytesPrefix0") = true)
  (h4 : sc.funs.all (·.1 != "#bytesPrefix4") = true)
  (h33 : sc.funs.all (·.1 != "#bytesPrefix33") = true)
  (hX : sc.funs.all (·.1 != "#bytesPrefixx") = true)

/-- Width zero is refused: it agrees at the empty cut with no decrease. -/
example : hoistWith C (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 0 k))
      (.call "#bytesPrefix0" [a]) sc st memo =
    hoistWith C (callBodyRec C k) (.call "#bytesPrefix0" [a]) sc st memo := by
  apply bytesPrefixHoist_refusal_cut_run C _ _ k sc st memo _ _ prefix0 h0
  rintro n _ ⟨hn, hw, _, _⟩
  rw [width0] at hn
  cases hn
  cases hw

/-- The range refusal keeps its exact message, before any callback. -/
example : hoistWith C (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 0 k))
      (.call "#bytesPrefix33" [a]) sc st memo =
    .error "a fixed byte prefix needs one through 32 bytes" := by
  change ReaderT.run (hoistWith C _ _) sc st memo = _
  rw [hoistWith_bytesPrefix C _ _ _ sc prefix33 h33]
  unfold armRun
  simp only [width33]
  rfl

/-- An unparsed width keeps its exact message. -/
example : hoistWith C (callBodyRec C k) (.call "#bytesPrefixx" [a]) sc st memo =
    .error "a fixed byte prefix needs its width" := by
  change ReaderT.run (hoistWith C _ _) sc st memo = _
  rw [hoistWith_bytesPrefix C _ _ _ sc prefixX hX]
  unfold armRun
  simp only [widthX]
  rfl

/-- Two arguments are refused after the width checks; no decrease needed. -/
example : hoistWith C (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 0 k))
      (.call "#bytesPrefix4" [a, b]) sc st memo =
    hoistWith C (callBodyRec C k) (.call "#bytesPrefix4" [a, b]) sc st memo := by
  apply bytesPrefixHoist_refusal_cut_run C _ _ k sc st memo _ _ prefix4 h4
  rintro _ _ ⟨_, _, h, _⟩
  cases h

/-- The arity refusal's message, at the empty cut. -/
example : hoistWith C (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 0 k))
      (.call "#bytesPrefix4" [a, b]) sc st memo =
    .error "a fixed byte prefix takes one bytes argument" := by
  change ReaderT.run (hoistWith C _ _) sc st memo = _
  rw [hoistWith_bytesPrefix C _ _ _ sc prefix4 h4]
  unfold armRun
  simp only [width4]
  rfl

/-- An argument that is not dynamic bytes in the actual context is refused,
with no decrease, and that refusal reads the incoming context `st.1`. -/
example (hd : dynamicBytesExpr C st.1 a = false) :
    hoistWith C (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 0 k))
      (.call "#bytesPrefix4" [a]) sc st memo =
    hoistWith C (callBodyRec C k) (.call "#bytesPrefix4" [a]) sc st memo := by
  apply bytesPrefixHoist_refusal_cut_run C _ _ k sc st memo _ _ prefix4 h4
  rintro _ _ ⟨_, _, h, hd'⟩
  cases h
  rw [hd] at hd'
  cases hd'
end Refusals

/-- `bytes(v)` is unwrapped: the arm hoists `v` itself. -/
example (v : RawExpr) : operand (.call "bytes" [v]) = v := rfl

/-- Any other operand is hoisted unchanged. -/
example (g : String) (as : List RawExpr) (h : g ≠ "bytes") :
    operand (.call g as) = .call g as := by
  unfold operand
  split
  · rename_i heq; cases heq; exact absurd rfl h
  · rfl

/-- The generated block: the word's declaration, then one step per byte. -/
example (w b : String) : (stmts w b 2).length = 3 := rfl

section Necessity
variable (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
  (h4 : sc.funs.all (·.1 != "#bytesPrefix4") = true)
  (hd : dynamicBytesExpr C st.1 (.call "g" []) = true)

private def failing : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C) :=
  fun i => (throw "full" : ElabM (ElabV2.Call.Res C i))

include hd in
private theorem accepted4 : Accepted C "#bytesPrefix4" [.call "g" []] st.1 4 (.call "g" []) :=
  ⟨width4, rfl, rfl, hd⟩

/-- Omitting the operand decrease changes the result: at the empty cut the
operand callback is refused with the cut's error, where the full knot's
own error is returned. So the premise is not vacuous for accepted input. -/
example : hoistWith C (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 0 (failing C)))
      (.call "#bytesPrefix4" [.call "g" []]) sc st memo = .error "" ∧
    hoistWith C (callBodyRec C (failing C))
      (.call "#bytesPrefix4" [.call "g" []]) sc st memo = .error "full" := by
  constructor
  · change ReaderT.run (hoistWith C _ _) sc st memo = _
    rw [hoistWith_bytesPrefix C _ _ _ sc prefix4 h4]
    exact armRun_operand_error C _ _ _ _ _ sc st memo 4 _ _ (accepted4 C st hd) rfl
  · change ReaderT.run (hoistWith C _ _) sc st memo = _
    rw [hoistWith_bytesPrefix C _ _ _ sc prefix4 h4]
    exact armRun_operand_error C _ _ _ _ _ sc st memo 4 _ _ (accepted4 C st hd) rfl
end Necessity

omit [FreshNames] in
/-- Every statement below the cutoff: the executed-prefix premise holds. -/
private theorem stmtsBelow_all (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (ss : List RawStmt) (st : ECtx × Nat) (memo : CallMemo) :
    HoistEncodeConditional.StmtsBelow (fun _ _ => (0 : Nat)) 1 k sc ss st memo := by
  induction ss generalizing st memo with
  | nil => trivial
  | cons s ss ih => exact ⟨Nat.zero_lt_one, fun _ st' memo' _ => ih st' memo'⟩

/-- A measure below the cutoff everywhere discharges every premise, for an
arbitrary knot, width, argument list, reader scope and complete state. -/
example (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f : String) (args : List RawExpr)
    (h_prefix : f.startsWith "#bytesPrefix" = true)
    (h_builtin : sc.funs.all (·.1 != f) = true) :
    hoistWith C (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 k)) (.call f args) sc st memo =
      hoistWith C (callBodyRec C k) (.call f args) sc st memo :=
  bytesPrefixHoist_cut_run C _ _ k sc st memo f args h_prefix h_builtin
    (fun _ _ _ _ _ => Nat.zero_lt_one)
    ⟨fun _ _ _ _ _ _ _ _ _ => Nat.zero_lt_one,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => stmtsBelow_all C k sc _ _ _,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_lt_one⟩

/-- A call operand needs only its own entry's decrease. -/
example (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (v : RawExpr)
    (h4 : sc.funs.all (·.1 != "#bytesPrefix4") = true) :
    hoistWith C (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 k))
      (.call "#bytesPrefix4" [.call "bytes" [.call "g" [v]]]) sc st memo =
      hoistWith C (callBodyRec C k)
        (.call "#bytesPrefix4" [.call "bytes" [.call "g" [v]]]) sc st memo :=
  bytesPrefixHoist_callOperand_cut_run C _ _ k sc st memo _ _ prefix4 h4
    (fun _ _ acc => by
      obtain ⟨_, _, h, _⟩ := acc
      cases h
      exact ⟨"g", [v], rfl, Nat.zero_lt_one⟩)
    ⟨fun _ _ _ _ _ _ _ _ _ => Nat.zero_lt_one,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => stmtsBelow_all C k sc _ _ _,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_lt_one⟩

end Solidity.Examples.ElabTotal.HoistBytesPrefixConditional
