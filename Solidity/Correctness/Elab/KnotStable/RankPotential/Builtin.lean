import Solidity.Correctness.Elab.KnotStable.StmtDecreases
import Solidity.Correctness.Elab.KnotStable.RankPotential.Conflicts
import Solidity.Correctness.Elab.KnotStable.RankPotential.Statements

/-! The potential, and its inequalities at nested scopes (`ScopeBounds`)
and at built-in calls (`MemberBounds`). -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabV2 ElabAgree ElabCaptureProof

/-- The potential, with (`charge = true`) or without the expressions of statements. -/
def potential (C : Contract) (charge : Bool) : Call → ElabScope → Nat
  | .hoist e, _ => weight C e
  | .stmt s, sc => stmtCharge C sc charge s
  | .callRet _ args .., _ => if charge then 1 + weights C args else 0

/-- The outputs `potential C charge` admits: no heavier than the input, and any
output at all when statements are not charged for expressions. -/
def Within (C : Contract) (charge : Bool) (e e' : RawExpr) : Prop :=
  charge = true → weight C e' ≤ weight C e

variable {C : Contract} {charge : Bool} {sc : ElabScope}

/-- Only the declared names of a scope matter. -/
private theorem stmtCharge_scope (sc sc' : ElabScope) (h : sc'.funs = sc.funs) (s : RawStmt) :
    stmtCharge C sc' charge s = stmtCharge C sc charge s := by
  have (es : List RawExpr) : roots C sc' charge es = roots C sc charge es := by
    induction es with
    | nil => rfl
    | cons e es ih => simp only [roots, root, ih, h]
  simp only [stmtCharge, this]

/-- The fields of `StmtDecreases.StmtBounds` on statements entered in a nested
scope. Its remaining field, `own`, compares a statement with its condition after
three rewriting passes; `potential` does not meet it. -/
structure ScopeBounds (p : Call → ElabScope → Nat) : Prop where
  block : ∀ ss sc, ∀ t ∈ ss, p (.stmt t) {sc with top := false} < p (.stmt (.block ss)) sc
  branch : ∀ c t e sc, ∀ s, s ∈ t ∨ s ∈ e →
    p (.stmt s) {sc with top := false} < p (.stmt (.ite c t e)) sc
  unchecked : ∀ ss body sc, uncheckStmts ss = .ok body → ∀ t ∈ body,
    p (.stmt t) {sc with unchecked := true, top := false} < p (.stmt (.unchecked ss)) sc
  checked : ∀ o ss sc, sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss,
    p (.stmt t) {sc with overflow := some o, top := false} < p (.stmt (.checked o ss)) sc

/-- `StmtBounds` is `ScopeBounds` and its field `own`. -/
theorem stmtBounds_iff [FreshNames] {p : Call → ElabScope → Nat} :
    StmtDecreases.StmtBounds C p ↔ ScopeBounds p ∧
      ∀ s s' Γ sc, (s matches .ite .. | .require _ | .assert _) = true →
        StmtDecreases.Prepared C sc Γ s s' → ∀ e ∈ s'.exprs, StmtDecreases.quiet e = true →
        ∀ r ∈ StmtDecreases.requests C e, p (.hoist r) sc < p (.stmt s) sc :=
  ⟨fun b => ⟨⟨b.block, b.branch, b.unchecked, b.checked⟩, b.own⟩,
    fun ⟨b, own⟩ => ⟨b.block, b.branch, b.unchecked, b.checked, own⟩⟩

/-- **The Stmt arm at `{ … }`, branches, `unchecked { … }` and `ignoringOverflow { … }`.** -/
theorem potential_scopeBounds (C : Contract) (charge : Bool) :
    ScopeBounds (potential C charge) where
  block ss sc t ht :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq (stmtCharge_scope sc { sc with top := false } rfl t)) <| stmtCharge_child (s := .block ss) List.mem_cons_self ht
  branch c t e sc s hs := by
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq (stmtCharge_scope sc { sc with top := false } rfl s)) ?_
    rcases hs with h | h
    · exact stmtCharge_child (s := .ite c t e) (b := t) (by simp [RawStmt.blocks]) h
    · exact stmtCharge_child (s := .ite c t e) (b := e) (by simp [RawStmt.blocks]) h
  unchecked _ _ sc lowered t ht :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq (stmtCharge_scope sc { sc with top := false, unchecked := true } rfl t)) <| stmtCharge_uncheck lowered ht
  checked o ss sc _ t ht :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq (stmtCharge_scope sc { sc with top := false, overflow := some o } rfl t)) <| stmtCharge_child (s := .checked o ss) List.mem_cons_self ht

/-- A hoisted output, or a capture of one, is no heavier than its source. -/
theorem output_weight {a b : RawExpr} (h : HoistCallTailDecreases.Output (Within C charge) a b)
    (c : charge = true) : weight C b ≤ weight C a := by
  rcases h with ⟨x, rfl⟩ | h
  · exact weight_pos a
  · exact h c

private theorem nums_weights (ns : List Nat) : weights C (ns.map .num) ≤ 1 :=
  weights_le.mpr fun a ha => by obtain ⟨n, _, rfl⟩ := List.mem_map.mp ha; simp only [weight]; omega

theorem names_weights (ys : List String) : weights C (ys.map .name) ≤ 1 :=
  weights_le.mpr fun a ha => by obtain ⟨n, _, rfl⟩ := List.mem_map.mp ha; simp only [weight]; omega

theorem bytes_root (bs : List Nat) : root C sc charge (.bytesLit bs) ≤ 3 := by
  have := nums_weights (C := C) bs
  cases charge <;> simp only [root, RawExpr.bytesLit, true_or, if_true, Bool.false_eq_true, if_false]
    <;> omega

private theorem atom_weight {e : RawExpr} (h : ElabCaptureProof.CaptureAtom e) :
    weight C e ≤ unit C + 1 := by
  rcases ElabCaptureProof.captureAtom_cases e h with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨x, rfl⟩ | ⟨bs, rfl⟩
  case inr.inr.inr.inr =>
    have := nums_weights (C := C) bs
    have : weight C (.bytesLit bs) = unit C * 1 + 0 + weights C (bs.map .num) := rfl
    omega
  all_goals simp only [weight, unit]; omega

/-- Charge a statement by its size and, when expressions count, each root. -/
private theorem charge_lt {s : RawStmt} {n : Nat} (size : CalleeKernel.stmtWeight s < n)
    (h : charge = true → ∀ e ∈ s.flatMapDeep ElabV3.statementCallExprs,
      root C sc true e + CalleeKernel.stmtWeight s < n) : stmtCharge C sc charge s < n := by
  have : roots C sc charge (s.flatMapDeep ElabV3.statementCallExprs) ≤
      n - 1 - CalleeKernel.stmtWeight s := roots_le.mpr fun e he => by
    cases charge with
    | false => exact Nat.zero_le _
    | true => have := h rfl e he; omega
  unfold stmtCharge
  omega

/-- Bound each root of a concrete statement by its weight. -/
scoped macro "each_root" : tactic => `(tactic| (
  refine charge_lt (by simp only [CalleeKernel.stmtWeight, CalleeKernel.listWeight]; omega) ?_
  intro charged
  subst charged
  try simp only [Within, true_implies] at *
  simp only [RawStmt.flatMapDeep, RawStmt.exprs, RawLoopSpec.exprs, ElabV3.statementCallExprs,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
    Option.toList, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    CalleeKernel.stmtWeight, CalleeKernel.listWeight]
  try repeat' apply And.intro
  all_goals first
    | (refine Nat.lt_of_le_of_lt (Nat.add_le_add_right (root_le _) _) ?_
       try simp only [weight, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false] at *
       omega)
    | (refine Nat.lt_of_le_of_lt (Nat.add_le_add_right (bytes_root _) _) ?_
       omega)))

theorem short_binary {op : BinOp} (h : op.shortCircuits = true) : binary C op = unit C + 8 := by
  cases op <;> first | rfl | cases h

/-- The power loop, over operands as heavy as `m`. -/
theorem power_lt {a b : RawExpr} {T : RawTy} {r i : String} {s : RawStmt} {m n : Nat}
    (ha : charge = true → weight C a ≤ m) (hb : charge = true → weight C b ≤ m) (hm : 0 < m)
    (hn : unit C + 20 + m < n) (hs : s ∈ HoistCallTailDecreases.powerBlock T r i a b) :
    stmtCharge C sc charge s < n := by
  simp only [HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · each_root
  · each_root

theorem operand_weight {e a : RawExpr} (h : a ∈ HoistCallTailDecreases.operands e) :
    weight C a < weight C e := by
  cases e <;> simp only [HoistCallTailDecreases.operands, List.mem_cons, List.not_mem_nil,
    or_false] at h
  case binop op _ _ =>
    have := four_le_binary (C := C) op
    rcases h with rfl | rfl <;> simp only [weight] <;> omega
  all_goals first
    | (subst h; simp only [weight]; omega)
    | (rcases h with rfl | rfl <;> simp only [weight] <;> omega)
    | (rcases h with rfl | rfl | rfl <;> simp only [weight] <;> omega)

/-- A call over arguments of the source and zeros weighs less than the named construction. -/
theorem named_weight {f : String} {ns : List String} {args args' : List RawExpr}
    (h : ∀ a ∈ args', a ∈ args ∨ a = .num 0) (count : MemberCount C (.named f ns args) (.call f args')) :
    weight C (.call f args') < weight C (.named f ns args) := by
  have : weights C args' ≤ max 1 (weights C args) := weights_le.mpr fun a ha => by
    rcases h a ha with ha | rfl
    · have := weight_le_weights (C := C) ha; omega
    · simp only [weight]; omega
  simp only [weight, callReserve]
  split
  · subst f; have := count _ _ _ rfl rfl; omega
  · omega

/-- **The Hoist arm at built-in calls.** -/
theorem potential_memberBounds (C : Contract) (charge : Bool) :
    MemberBounds C (Within C charge) (potential C charge) where
  request sc e a r count := by
    cases r with
    | @operand e a h =>
      by_cases called : ∃ f args, e = .call f args
      · obtain ⟨f, args, rfl⟩ := called
        have := weight_le_weights (C := C) (show a ∈ args from h)
        have := unit_le_reserve (C := C) f args.length
        simp only [potential, weight, unit] at *; omega
      · refine operand_weight ?_
        cases e <;> first | exact h | exact absurd ⟨_, _, rfl⟩ called
    | named f ns args args' h => exact named_weight h count
    | ecrecover args =>
      have h1 : callReserve C "abi.encode" args.length = unit C * 1 := rfl
      have h2 : callReserve C "ecrecover" args.length = unit C * 2 := rfl
      simp only [potential, weight, h1, h2, unit]; omega
  statement sc e s g := by
    show stmtCharge C sc charge s < weight C e
    cases g with
    | @power a b x y ss s hx hy body hs =>
      cases body with
      | intro n r i =>
        refine power_lt (m := unit C + 1) (T := .named (tyName .uint n)) (r := r) (i := i)
          (fun _ => atom_weight hx) (fun _ => atom_weight hy) (by omega) ?_ hs
        have := weight_pos (C := C) a
        simp only [weight, binary]; omega
    | @shortLeft op a a' b x short h =>
      simp only [weight, short_binary short]
      each_root
    | shortRight a b x short =>
      simp only [weight, short_binary short]
      split <;> each_root
    | @conditional c c' a b ss s h body hs =>
      have pos := weight_pos (C := C) c
      simp only [weight]
      cases body <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      all_goals
        first
          | (rcases hs with rfl | rfl <;> each_root)
          | (subst hs; each_root)
    | @assign r r' v l h held =>
      have hv : charge = true → weight C v ≤ max (weight C r) (unit C + 1) := fun c => by
        rcases held with rfl | atom
        · have := h c; omega
        · have := atom_weight (C := C) atom; omega
      simp only [weight]
      each_root
    | opAssign op l r => simp only [weight]; each_root
    | @array T args x s hs =>
      have := unit_le_reserve (C := C) "#array" args.length
      simp only [inlineArrayBody, List.mem_cons, List.mem_map] at hs
      simp only [weight, unit] at *
      rcases hs with rfl | ⟨⟨a, i⟩, hm, rfl⟩
      · each_root
      · have := weight_le_weights (C := C) (List.mem_zipIdx' hm |>.2 ▸ List.getElem_mem _ : a ∈ args)
        each_root
    | @bytes f x args bs s literal hs =>
      have := unit_le_reserve (C := C) f args.length
      simp only [bytesLiteralBody, List.mem_cons, List.mem_map] at hs
      simp only [weight, unit] at *
      rcases hs with rfl | ⟨⟨a, i⟩, hm, rfl⟩ <;> each_root
    | @hashBytes kind a a' x h =>
      have := unit_le_reserve (C := C) kind.toStr [a].length
      simp only [weight, weights, unit] at *
      each_root
    | @recoverBytes args a' x h =>
      have h1 : callReserve C "abi.encode" args.length = unit C * 1 := rfl
      have h2 : callReserve C "ecrecover" args.length = unit C * 2 := rfl
      have ha : charge = true → weight C a' ≤ unit C * 1 + weights C args := fun c => by
        have := h c; simpa only [weight, h1] using this
      simp only [weight, h2]
      have : 16 ≤ unit C := by unfold unit; omega
      each_root
    | hashWord kind args T x b g =>
      have := unit_le_reserve (C := C) kind.toStr args.length
      simp only [weight, unit] at *
      each_root

end Solidity.ElabKnotLaws.RankPotential
