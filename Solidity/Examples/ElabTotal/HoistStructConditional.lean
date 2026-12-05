import Solidity.Correctness.Elab.KnotStable.HoistStructConditional
import Solidity.Correctness.Panic.Dispatch
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

/-! Controls for the struct literal arm's conditional cut agreement: both
evaluation orders with a value and a reference member, the member-count
refusal, a failing member that stops later callbacks, and the strict cut. -/
namespace Solidity.Examples.ElabTotal.HoistStructConditional
open Solidity Semantics ElabAgree ElabAgree.HoistStructConditional
open Solidity.Correctness.Panic (bind_run)

variable (C : Contract) [FreshNames]

/-- The arm's tests hold of a table struct in the empty contract and scope,
so the helper's reach premise is satisfiable. -/
example : Arm (default : Contract) { funs := [] } "Pair" [.num 1, .num 2] := by
  have hc : (castTy? "Pair").isSome = false := by
    unfold castTy?
    have hu : "Pair".startsWith "uint" = false :=
      Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk "Pair".data "uint".data
    have hi : "Pair".startsWith "int" = false :=
      Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk "Pair".data "int".data
    unfold narrowTy?
    rw [hu, hi]
    rfl
  constructor <;> first | exact hc | decide

omit [FreshNames] in
private theorem pure_run {β : Type} (x : β) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (pure x : ElabM β) sc st memo = .ok ((x, st), memo) := rfl

omit [FreshNames] in
private theorem fresh_run (base : String) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    freshCapture base sc st memo = .ok ((.fresh base st.2, (st.1, st.2 + 1)), memo) := rfl

/-- Runs the arm's operational form at the given facts. -/
local macro "struct_run " "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [structLiteral, fieldCapture, elabStmtsPWith,
      List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right,
      List.forIn_cons, List.forIn_nil, List.map_cons, List.map_nil, bind_run, fresh_run,
      pure_run, BEq.rfl, ↓reduceIte, pure_bind, List.append_nil, List.nil_append,
      List.cons_append, Bool.false_eq_true, $facts,*])

section Members
variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  (μ : ElabV2.Call → ElabScope → α) (level : α)
  (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
  (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (f : String) (a b : RawExpr)
  (structName : Name) (arm : Arm C sc f [a, b])
  (members : C.structFields f = [("balance", .prim .uint), ("token", .ref (.struct "Token"))])

include arm members

/-- Source order: the value member is captured as `se`, the reference
member as `mv` at the counter the first capture returned, each declared at
its `rawTyW` type; then the struct's `mv` and one assignment per member,
of the captured names. These five decreases suffice, and the
complete program, result name, state and memo survive the cut. -/
example (ordered : C.evalOrder.binaryLeftToRight = true)
    (named : C.structName? f = some structName)
    (P₁ P₂ P₃ P₄ P₅ : SProg C) (st₁ st₂ st₃ st₄ st₅ : ECtx × Nat)
    (memo₁ memo₂ memo₃ memo₄ memo₅ : CallMemo)
    (value : k (.stmt (.decl (rawTyW (structWidths structName) (.prim .uint) "balance")
      (toString (Var.fresh "se" st.2)) (some a))) sc (st.1, st.2 + 1) memo =
        .ok ((P₁, st₁), memo₁))
    (reference : k (.stmt (.declMemory
      (rawTyW (structWidths structName) (.ref (.struct "Token")) "token")
      (toString (Var.fresh "mv" st₁.2)) (some b))) sc (st₁.1, st₁.2 + 1) memo₁ =
        .ok ((P₂, st₂), memo₂))
    (allocation : k (.stmt (.declMemory (.named f) (toString (Var.fresh "mv" st₂.2)) none))
      sc (st₂.1, st₂.2 + 1) memo₂ = .ok ((P₃, st₃), memo₃))
    (first : k (.stmt (.assign (.field (.name (toString (Var.fresh "mv" st₂.2))) "balance")
      (.name (toString (Var.fresh "se" st.2))))) sc st₃ memo₃ = .ok ((P₄, st₄), memo₄))
    (second : k (.stmt (.assign (.field (.name (toString (Var.fresh "mv" st₂.2))) "token")
      (.name (toString (Var.fresh "mv" st₁.2))))) sc st₄ memo₄ = .ok ((P₅, st₅), memo₅))
    (value_lt : WellFoundedRelation.rel (μ (.stmt (.decl
      (rawTyW (structWidths structName) (.prim .uint) "balance")
      (toString (Var.fresh "se" st.2)) (some a))) sc) level)
    (reference_lt : WellFoundedRelation.rel (μ (.stmt (.declMemory
      (rawTyW (structWidths structName) (.ref (.struct "Token")) "token")
      (toString (Var.fresh "mv" st₁.2)) (some b))) sc) level)
    (allocation_lt : WellFoundedRelation.rel (μ (.stmt (.declMemory (.named f)
      (toString (Var.fresh "mv" st₂.2)) none)) sc) level)
    (first_lt : WellFoundedRelation.rel (μ (.stmt (.assign
      (.field (.name (toString (Var.fresh "mv" st₂.2))) "balance")
      (.name (toString (Var.fresh "se" st.2))))) sc) level)
    (second_lt : WellFoundedRelation.rel (μ (.stmt (.assign
      (.field (.name (toString (Var.fresh "mv" st₂.2))) "token")
      (.name (toString (Var.fresh "mv" st₁.2))))) sc) level) :
    knotF C (ElabV2.cut μ level k) (.hoist (.call f [a, b])) sc st memo =
      .ok (((P₁ ++ P₂ ++ (P₃ ++ (P₄ ++ P₅)), .name (toString (Var.fresh "mv" st₂.2))), st₅),
        memo₅) := by
  rw [knotF_structLiteral_cut_run C μ level k sc st memo f [a, b] arm]
  · rw [knotF_structLiteral C k sc f [a, b] arm]
    struct_run [members, ordered, named, value, reference, allocation, first, second]
  · intro _
    refine ⟨fun _ sn hs => ?_, fun h => absurd ordered (by simp [h])⟩
    obtain rfl : structName = sn := Option.some.inj (named.symm.trans hs)
    rw [members]
    exact ⟨value_lt, fun Q s m h₁ => by
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Except.ok.inj (value.symm.trans h₁)
      exact ⟨reference_lt, fun Q s m h₂ => by
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Except.ok.inj (reference.symm.trans h₂)
        show HoistEncodeConditional.StmtsBelow μ level k sc (finalStmts C f _ _) _ _
        simp only [finalStmts, members, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
          List.map_nil, List.nil_append, List.cons_append]
        exact ⟨allocation_lt, fun Q s m h₃ => by
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Except.ok.inj (allocation.symm.trans h₃)
          exact ⟨first_lt, fun Q s m h₄ => by
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Except.ok.inj (first.symm.trans h₄)
            exact ⟨second_lt, fun _ _ _ _ => trivial⟩⟩⟩⟩⟩

/-- Legacy order: no member capture; the struct's `mv` is taken at the entry
counter and the assignments write the original arguments. Three decreases. -/
example (legacy : C.evalOrder.binaryLeftToRight = false)
    (P₃ P₄ P₅ : SProg C) (st₃ st₄ st₅ : ECtx × Nat) (memo₃ memo₄ memo₅ : CallMemo)
    (allocation : k (.stmt (.declMemory (.named f) (toString (Var.fresh "mv" st.2)) none))
      sc (st.1, st.2 + 1) memo = .ok ((P₃, st₃), memo₃))
    (first : k (.stmt (.assign (.field (.name (toString (Var.fresh "mv" st.2))) "balance") a))
      sc st₃ memo₃ = .ok ((P₄, st₄), memo₄))
    (second : k (.stmt (.assign (.field (.name (toString (Var.fresh "mv" st.2))) "token") b))
      sc st₄ memo₄ = .ok ((P₅, st₅), memo₅))
    (allocation_lt : WellFoundedRelation.rel (μ (.stmt (.declMemory (.named f)
      (toString (Var.fresh "mv" st.2)) none)) sc) level)
    (first_lt : WellFoundedRelation.rel (μ (.stmt (.assign
      (.field (.name (toString (Var.fresh "mv" st.2))) "balance") a)) sc) level)
    (second_lt : WellFoundedRelation.rel (μ (.stmt (.assign
      (.field (.name (toString (Var.fresh "mv" st.2))) "token") b)) sc) level) :
    knotF C (ElabV2.cut μ level k) (.hoist (.call f [a, b])) sc st memo =
      .ok (((P₃ ++ (P₄ ++ P₅), .name (toString (Var.fresh "mv" st.2))), st₅), memo₅) := by
  rw [knotF_structLiteral_cut_run C μ level k sc st memo f [a, b] arm]
  · rw [knotF_structLiteral C k sc f [a, b] arm]
    struct_run [members, legacy, allocation, first, second]
  · intro _
    refine ⟨fun h => absurd legacy (by simp [h]), fun _ => ?_⟩
    show HoistEncodeConditional.StmtsBelow μ level k sc (finalStmts C f _ _) _ _
    simp only [finalStmts, members, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
      List.map_nil]
    exact ⟨allocation_lt, fun Q s m h₃ => by
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Except.ok.inj (allocation.symm.trans h₃)
      exact ⟨first_lt, fun Q s m h₄ => by
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Except.ok.inj (first.symm.trans h₄)
        exact ⟨second_lt, fun _ _ _ _ => trivial⟩⟩⟩

/-- A failing allocation keeps its own error: neither member assignment is
reached, so neither is asked to decrease. -/
example (legacy : C.evalOrder.binaryLeftToRight = false)
    (allocation : k (.stmt (.declMemory (.named f) (toString (Var.fresh "mv" st.2)) none))
      sc (st.1, st.2 + 1) memo = .error "allocation failed")
    (allocation_lt : WellFoundedRelation.rel (μ (.stmt (.declMemory (.named f)
      (toString (Var.fresh "mv" st.2)) none)) sc) level) :
    knotF C (ElabV2.cut μ level k) (.hoist (.call f [a, b])) sc st memo =
      .error "allocation failed" := by
  rw [knotF_structLiteral_cut_run C μ level k sc st memo f [a, b] arm]
  · rw [knotF_structLiteral C k sc f [a, b] arm]
    struct_run [members, legacy, allocation]
  · intro _
    refine ⟨fun h => absurd legacy (by simp [h]), fun _ => ?_⟩
    show HoistEncodeConditional.StmtsBelow μ level k sc (finalStmts C f _ _) _ _
    exact ⟨allocation_lt, fun Q s m h₃ => by cases allocation.symm.trans h₃⟩

/-- A failing reference member keeps its own error and stops the arm: the
value capture's returned state reaches it, and neither the allocation nor an
assignment is asked to decrease, whatever the measure says of them. -/
example (ordered : C.evalOrder.binaryLeftToRight = true)
    (named : C.structName? f = some structName)
    (P₁ : SProg C) (st₁ : ECtx × Nat) (memo₁ : CallMemo)
    (value : k (.stmt (.decl (rawTyW (structWidths structName) (.prim .uint) "balance")
      (toString (Var.fresh "se" st.2)) (some a))) sc (st.1, st.2 + 1) memo =
        .ok ((P₁, st₁), memo₁))
    (reference : k (.stmt (.declMemory
      (rawTyW (structWidths structName) (.ref (.struct "Token")) "token")
      (toString (Var.fresh "mv" st₁.2)) (some b))) sc (st₁.1, st₁.2 + 1) memo₁ =
        .error "member failed")
    (value_lt : WellFoundedRelation.rel (μ (.stmt (.decl
      (rawTyW (structWidths structName) (.prim .uint) "balance")
      (toString (Var.fresh "se" st.2)) (some a))) sc) level)
    (reference_lt : WellFoundedRelation.rel (μ (.stmt (.declMemory
      (rawTyW (structWidths structName) (.ref (.struct "Token")) "token")
      (toString (Var.fresh "mv" st₁.2)) (some b))) sc) level) :
    knotF C (ElabV2.cut μ level k) (.hoist (.call f [a, b])) sc st memo =
      .error "member failed" := by
  rw [knotF_structLiteral_cut_run C μ level k sc st memo f [a, b] arm]
  · rw [knotF_structLiteral C k sc f [a, b] arm]
    struct_run [members, ordered, named, value, reference]
  · intro _
    refine ⟨fun _ sn hs => ?_, fun h => absurd ordered (by simp [h])⟩
    obtain rfl : structName = sn := Option.some.inj (named.symm.trans hs)
    rw [members]
    exact ⟨value_lt, fun Q s m h₁ => by
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Except.ok.inj (value.symm.trans h₁)
      exact ⟨reference_lt, fun Q s m h₂ => by cases reference.symm.trans h₂⟩⟩

omit [DecidableRel (WellFoundedRelation.rel (α := α))] in
/-- Cutting at the first member's own level refuses its declaration: the
decrease the helper asks for is strict. -/
example (ordered : C.evalOrder.binaryLeftToRight = true)
    (named : C.structName? f = some structName) :
    knotF C (ElabV2.cut (fun _ _ => (0 : Nat)) 0 k) (.hoist (.call f [a, b])) sc st memo =
      .error "" := by
  rw [knotF_structLiteral C _ sc f [a, b] arm]
  struct_run [members, ordered, named]
  rfl

end Members

/-- A member-count mismatch refuses with production's message over any cut:
no decrease, fresh name or callback is involved. -/
example {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (f : String) (a : RawExpr)
    (arm : Arm C sc f [a])
    (members : C.structFields f = [("balance", .prim .uint), ("token", .ref (.struct "Token"))]) :
    knotF C (ElabV2.cut μ level k) (.hoist (.call f [a])) sc st memo =
      .error s!"{f} has {2} members, not {1}" := by
  rw [knotF_structLiteral_cut_run C μ level k sc st memo f [a] arm
    (fun count => by rw [members] at count; cases count)]
  rw [knotF_structLiteral C k sc f [a] arm,
    structLiteral_memberCount_refusal C _ sc st memo f [a] (by rw [members]; rfl), members]
  rfl

end Solidity.Examples.ElabTotal.HoistStructConditional
