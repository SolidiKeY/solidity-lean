import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.ReachedV2

/-!
# Decreases at the early built-ins, in any well-founded order

`EarlyBuiltinBelow` at `ElabV3.weightedRank C p` with the call's own rank as
cutoff. Beside the structural bounds, `erc7201` owes one masking expression, and
`#bytesPrefix<n>` the byte capture, the word's statements and the final
conversion (`EarlyRequest`, `EarlyGenerated`). The order must be transitive and the
knot's hoisted outputs lie in `R` (`OutputsWithin`). This defines no `rankV3` and does
not prove `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases
open Semantics HoistConditional
variable {C : Contract} {R : RawExpr → RawExpr → Prop}
  {α : Type} [WellFoundedRelation α] {p : ElabV2.Call → ElabScope → α}

/-- Expressions an early built-in hoists beside its argument. -/
inductive EarlyRequest : RawExpr → RawExpr → Prop
  | erc7201 (a : RawExpr) : EarlyRequest (.call "erc7201" [a]) (erc7201Synth a)
  | prefixWord {f : String} (a : RawExpr) {n : Nat} (w : String)
      (hf : f.startsWith "#bytesPrefix" = true) (hn : n ≤ 32) :
      EarlyRequest (.call f [a]) (.call (tyName .uint (8 * n)) [.name w])

/-- Statements a byte prefix elaborates. -/
inductive EarlyGenerated (R : RawExpr → RawExpr → Prop) : RawExpr → RawStmt → Prop
  | prefixBytes {f : String} {a a' : RawExpr} (x : String)
      (hf : f.startsWith "#bytesPrefix" = true) (h : R (HoistBytesPrefix.operand a) a') :
      EarlyGenerated R (.call f [a]) (.declMemory (.named "bytes") x (some a'))
  | prefixStep {f w b : String} (a : RawExpr) {n : Nat} {s : RawStmt}
      (hf : f.startsWith "#bytesPrefix" = true) (hn : n ≤ 32)
      (hs : s ∈ HoistBytesPrefix.stmts w b n) : EarlyGenerated R (.call f [a]) s

/-- A generated list whose every statement is lower meets its reached form. -/
theorem stmtsBelow_of_forall {k : DecodeKnot C} {e : RawExpr} {sc : ElabScope} :
    ∀ (ss : List RawStmt),
      (∀ s ∈ ss, WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist e) sc)) → ∀ st memo,
      HoistEncodeConditional.StmtsBelow (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.hoist e) sc) k sc ss st memo
  | [], _, _, _ => trivial
  | _ :: ss, h, _, _ => ⟨lowerV2_stmt (h _ List.mem_cons_self), fun _ _ _ _ =>
      stmtsBelow_of_forall ss (fun s hs => h s (List.mem_cons_of_mem _ hs)) _ _⟩

/-- The unwrapped operand of a byte prefix is lower than the call. -/
theorem prefix_operand (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (f : String) (a : RawExpr) (sc : ElabScope) :
    WellFoundedRelation.rel (p (.hoist (HoistBytesPrefix.operand a)) sc)
        (p (.hoist (.call f [a])) sc) := by
  have arg : MemberRequest C (.call f [a]) a := .operand (by simp [operands])
  unfold HoistBytesPrefix.operand
  split
  · rename_i v
    have inner : MemberRequest C (.call "bytes" [v]) v := .operand (by simp [operands])
    exact trans (B.request _ _ _ inner) (B.request _ _ _ arg)
  · exact B.request _ _ _ arg

variable [FreshNames]

/-- **`#bytesPrefix<n>`**: operand, byte capture, word statements, conversion. -/
theorem bytesPrefix_below (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (E : BuiltinBoundsV2 EarlyRequest (EarlyGenerated R) p)
    {k : DecodeKnot C} (out : OutputsWithin R k)
    (f : String) (hf : f.startsWith "#bytesPrefix" = true) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    BytesPrefixBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
  have width {n a} (acc : HoistBytesPrefix.Accepted C f args st.1 n a) :
      n ≤ 32 ∧ args = [a] := by
    have := acc.2.1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.2, acc.2.2.1⟩
  constructor
  · intro n a acc site h
    obtain ⟨-, rfl⟩ := width acc
    exact hoist_reachedV2 trans B out (prefix_operand trans B f a sc) st memo site h
  constructor
  · intro n a acc v st' m' run _ _
    obtain ⟨-, rfl⟩ := width acc
    exact lowerV2_stmt (E.statement _ _ _
      (.prefixBytes _ hf (out _ sc v ⟨st, memo, st', m', run⟩)))
  · intro n a acc _ _ _ _ _ _ _ _ _
    obtain ⟨hn, rfl⟩ := width acc
    exact stmtsBelow_of_forall _ (fun s hs => E.statement _ _ _ (.prefixStep a hf hn hs)) _ _
  · intro n a acc _ _ _ _ _ _ _ _ _ _ _ _ _
    obtain ⟨hn, rfl⟩ := width acc
    exact lowerV2_hoist (E.request _ _ _ (.prefixWord a _ hf hn))

/-- **The early built-ins**, where dispatch selects one of them. -/
theorem early_below (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (E : BuiltinBoundsV2 EarlyRequest (EarlyGenerated R) p)
    {k : DecodeKnot C} (out : OutputsWithin R k)
    (f : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (builtin : sc.funs.all (·.1 != f) = true)
    (selected : (f.startsWith "#bytesPrefix" || f == "erc7201") = true) :
    EarlyBuiltinBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
  unfold EarlyBuiltinBelow
  rw [builtin, Bool.true_and, Bool.true_and]
  cases pre : f.startsWith "#bytesPrefix" with
  | true => rw [if_pos rfl]; exact bytesPrefix_below trans B E out f pre args sc st memo
  | false =>
    rw [pre, Bool.false_or] at selected
    rw [if_neg Bool.false_ne_true, if_pos selected]
    have name : f = "erc7201" := beq_iff_eq.mp selected
    intro a h _ site reached
    subst h name
    exact hoist_reachedV2 trans B out (E.request _ _ _ (.erc7201 a)) st memo site reached

/-- The generic call obligation at an early built-in. -/
theorem genericCall_early (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (E : BuiltinBoundsV2 EarlyRequest (EarlyGenerated R) p)
    {k : DecodeKnot C} (out : OutputsWithin R k)
    (f : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (builtin : sc.funs.all (·.1 != f) = true)
    (selected : (f.startsWith "#bytesPrefix" || f == "erc7201") = true) :
    GenericCallBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
  unfold GenericCallBelow
  rw [if_pos builtin, if_pos selected]
  exact early_below trans B E out f args sc st memo builtin selected

end Solidity.ElabAgree.HoistBuiltinDecreases
