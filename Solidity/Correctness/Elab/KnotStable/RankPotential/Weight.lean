import Solidity.Syntax.Elab.MeasureV3
import Solidity.Syntax.Elab.MeasureV3.Narrow

/-! A structural weight of expressions, meant for one potential that meets the landed
decrease bounds, and the fact that the wrapping rewrite of `unchecked` never raises it.
No bound is proved here, and nothing here proves `Solidity.Goals.elabKernelTotal`.

`weight` is a maximum expression weight with the call reserves of
`ElabCallHeight.cost`, as `ElabV3.exprPotential`; it also counts the arguments
of `#callValue`, which a maximum cannot (`redirect_growth`). -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics

/-- The unit one call reserves: a dispatch chain has a test per function of `C`. -/
def unit (C : Contract) : Nat := 2 * C.funs.length + 16

/-- The reserve of a binary operator. A checked power writes a loop and a
conditional, `&&` and `||` a declaration and an `if`. -/
def binary (C : Contract) : BinOp → Nat
  | .pow => 2 * unit C + 24
  | op => if op.shortCircuits then unit C + 8 else 4

/-- The reserve of a call of `f`, besides its arguments' maximum. -/
def callReserve (C : Contract) (f : String) (args : Nat) : Nat :=
  unit C * ElabCallHeight.cost f + if f = callValueName then args else 0

mutual
/-- The weight of an expression. -/
def weight (C : Contract) : RawExpr → Nat
  | .num _ | .name _ | .bool _ | .env _ => 1
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => 1 + weight C a
  | .index a b => 1 + max (weight C a) (weight C b)
  | .binop op a b => binary C op + max (weight C a) (weight C b)
  | .assign a b => unit C + 4 + max (weight C a) (weight C b)
  | .opAssign op a b => unit C + 4 + binary C op + max (weight C a) (weight C b)
  | .ternary c a b | .modular _ c a b =>
      unit C + 8 + max (weight C c) (max (weight C a) (weight C b))
  | .call f args => callReserve C f args.length + weights C args
  | .named f _ args => 2 + callReserve C f (C.structFields f).length + weights C args
  | .tuple args => 2 + weights C args
/-- The maximum weight of a list. -/
def weights (C : Contract) : List RawExpr → Nat
  | [] => 0
  | a :: args => max (weight C a) (weights C args)
end

/-- What a statement owes one of its own expressions. A call is charged for its
arguments only when a function of that name is declared, and at a byte literal:
`CallTailBounds.dispatchTree` asks for both (`dispatch_literal_conflict`). For a
declared name that is enough where production hoists the arguments and then calls,
as at a declaration, and too little where it hoists the whole call, as at `require(f(x))`.
With `charge = false` no expression is charged. -/
def root (C : Contract) (sc : ElabScope) (charge : Bool) (e : RawExpr) : Nat :=
  if charge then
    match e with
    | .call g args =>
        if g = bytesLitName ∨ sc.funs.any (·.1 == g) = true then 2 + weights C args else weight C e
    | e => weight C e
  else 0

/-- The maximum charge of a list. -/
def roots (C : Contract) (sc : ElabScope) (charge : Bool) : List RawExpr → Nat
  | [] => 0
  | e :: es => max (root C sc charge e) (roots C sc charge es)

variable {C : Contract} {sc : ElabScope} {charge : Bool}

theorem weights_le {args : List RawExpr} {n : Nat} :
    weights C args ≤ n ↔ ∀ a ∈ args, weight C a ≤ n := by
  induction args with
  | nil => simp [weights]
  | cons a args ih => simp only [weights, Nat.max_le, ih, List.forall_mem_cons]

theorem weight_le_weights {a : RawExpr} {args : List RawExpr} (h : a ∈ args) :
    weight C a ≤ weights C args := weights_le.mp (Nat.le_refl _) a h

theorem roots_le {es : List RawExpr} {n : Nat} :
    roots C sc charge es ≤ n ↔ ∀ e ∈ es, root C sc charge e ≤ n := by
  induction es with
  | nil => simp [roots]
  | cons a args ih => simp only [roots, Nat.max_le, ih, List.forall_mem_cons]

theorem root_le_roots {e : RawExpr} {es : List RawExpr} (h : e ∈ es) :
    root C sc charge e ≤ roots C sc charge es := roots_le.mp (Nat.le_refl _) e h

theorem roots_append (as bs : List RawExpr) :
    roots C sc charge (as ++ bs) = max (roots C sc charge as) (roots C sc charge bs) := by
  induction as with
  | nil => simp [roots]
  | cons a as ih => simp only [List.cons_append, roots, ih, Nat.max_assoc]

theorem unit_le_reserve (f : String) (n : Nat) : unit C ≤ callReserve C f n := by
  have : 0 < ElabCallHeight.cost f := by
    unfold ElabCallHeight.cost; split <;> first | decide | (split <;> decide)
  have := Nat.le_mul_of_pos_right (unit C) this
  unfold callReserve
  omega

theorem four_le_binary (op : BinOp) : 4 ≤ binary C op := by
  unfold binary; split <;> (try split) <;> omega

theorem weight_pos (e : RawExpr) : 0 < weight C e := by
  cases e with
  | call f args => have := unit_le_reserve (C := C) f args.length; simp only [weight, unit] at *; omega
  | binop op => have := four_le_binary (C := C) op; simp only [weight]; omega
  | _ => simp only [weight]; omega

/-- A charge never exceeds the weight. -/
theorem root_le (e : RawExpr) : root C sc charge e ≤ weight C e := by
  unfold root
  split
  · split
    · rename_i g args
      have := unit_le_reserve (C := C) g args.length
      split <;> simp only [weight, unit] at * <;> omega
    · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error err => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem mapM_weights {F : RawExpr → Except String RawExpr}
    (hf : ∀ a b, F a = .ok b → weight C b ≤ weight C a) (args out : List RawExpr)
    (h : args.mapM F = .ok out) :
    weights C out ≤ weights C args ∧ out.length = args.length := by
  induction args generalizing out with
  | nil => cases h; exact ⟨Nat.le_refl _, rfl⟩
  | cons a args ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨bs, hs, h⟩ := bind_ok h
    cases h
    have := hf a b hb
    have := ih bs hs
    simp only [weights, List.length_cons]
    omega

/-- A rewrite of single nodes that never raises the weight keeps that through a traversal. -/
private theorem mapMFuel_weight {F : RawExpr → Except String RawExpr}
    (hf : ∀ a b, F a = .ok b → weight C b ≤ weight C a) (fuel : Nat) (e out : RawExpr)
    (h : e.mapMFuel F fuel = .ok out) : weight C out ≤ weight C e := by
  induction fuel generalizing e out with
  | zero => cases h
  | succ fuel ih =>
    rw [RawExpr.mapMFuel_succ] at h
    obtain ⟨mid, hm, h⟩ := bind_ok h
    apply Nat.le_trans ?_ (hf e mid hm)
    cases mid <;> simp only [] at h
    all_goals
      repeat' first
        | (obtain ⟨b, hb, h⟩ := bind_ok h; have hn := ih _ _ hb)
        | (obtain ⟨bs, hs, h⟩ := bind_ok h; have hn := mapM_weights ih _ _ hs)
      cases h
      simp only [weight]
      first | omega | (rw [hn.2]; omega)

/-- One node of `RawExpr.uncheck`: folded, then its operator wrapping. -/
private def uncheckNode (e : RawExpr) : Except String RawExpr := do
  match ← e.foldConst with
  | .binop op a b =>
    let op' : BinOp := match op with
      | .add => .addW | .sub => .subW | .mul => .mulW | .pow => .powW | op => op
    pure (.binop op' a b)
  | .opAssign op l r =>
    let op' : BinOp := match op with
      | .add => .addW | .sub => .subW | .mul => .mulW | .pow => .powW | op => op
    pure (.opAssign op' l r)
  | .incDec .. => throw "`++` or `−−` inside an expression in `unchecked`"
  | e => pure e

private theorem uncheckNode_weight (e out : RawExpr) (h : uncheckNode e = .ok out) :
    weight C out ≤ weight C e := by
  obtain ⟨mid, hm, h⟩ := bind_ok h
  have fold : weight C mid ≤ weight C e := by
    rcases ElabHoist.foldConst_same_or_lit e mid hm with rfl | lit
    · exact Nat.le_refl _
    · have pos := weight_pos (C := C) e
      have high := ElabCallHeight.foldConst_height_le e mid hm
      unfold RawExpr.isLit at lit
      split at lit
      · simpa only [weight] using pos
      · simp only [ElabCallHeight.height] at high
        cases e <;> simp only [ElabCallHeight.height] at high <;> try omega
        all_goals simp only [weight, binary, unit]
        case call f args =>
          have := unit_le_reserve (C := C) f args.length; simp only [unit] at this; omega
        case binop op _ _ => have := four_le_binary (C := C) op; simp only [binary, unit] at this; omega
        all_goals first
          | omega
          | (have := weight_pos (C := C) ‹RawExpr›; omega)
          | (split <;> (try split) <;> omega)
      · cases lit
  refine Nat.le_trans ?_ fold
  cases mid <;> simp only [] at h <;> cases h
  case binop.refl op a b | opAssign.refl op a b =>
    cases op <;> simp [weight, binary, BinOp.shortCircuits] <;> omega
  all_goals exact Nat.le_refl _

theorem uncheck_weight (e out : RawExpr) (h : e.uncheck = .ok out) :
    weight C out ≤ weight C e :=
  mapMFuel_weight (F := uncheckNode) uncheckNode_weight _ e out h

theorem uncheck_args (args out : List RawExpr) (h : args.mapM RawExpr.uncheck = .ok out) :
    weights C out ≤ weights C args ∧ out.length = args.length :=
  mapM_weights uncheck_weight args out h

/-- Wrapping the arguments of a call never raises what the call is charged. -/
theorem root_call {g : String} {args out : List RawExpr}
    (h : weights C out ≤ weights C args ∧ out.length = args.length) :
    root C sc charge (.call g out) ≤ root C sc charge (.call g args) := by
  cases charge with
  | false => exact Nat.le_refl _
  | true => simp only [root, weight, if_true, h.2]; split <;> omega

theorem uncheck_root (e out : RawExpr) (h : e.uncheck = .ok out) :
    root C sc charge out ≤ root C sc charge e := by
  cases charge with
  | false => exact Nat.le_refl _
  | true =>
  by_cases called : ∃ g args, e = .call g args
  · obtain ⟨g, args, rfl⟩ := called
    change RawExpr.mapMFuel uncheckNode _ _ = _ at h
    generalize RawExpr.mapMSlack + _ = fuel at h
    cases fuel with
    | zero => cases h
    | succ fuel =>
      rw [RawExpr.mapMFuel_succ] at h
      obtain ⟨_, hm, h⟩ := bind_ok h
      cases hm
      obtain ⟨out', hs, h⟩ := bind_ok h
      cases h
      exact root_call (mapM_weights (mapMFuel_weight uncheckNode_weight fuel) _ _ hs)
  · refine Nat.le_trans (root_le out) (Nat.le_trans (uncheck_weight e out h) ?_)
    cases e <;> first | exact Nat.le_refl _ | exact absurd ⟨_, _, rfl⟩ called

end Solidity.ElabKnotLaws.RankPotential
