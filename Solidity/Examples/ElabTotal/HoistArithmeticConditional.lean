import Solidity.Correctness.Elab.HoistCongruence
import Solidity.Correctness.Elab.Total
import Solidity.Correctness.Elab.PowerBody
import Solidity.Correctness.Elab.CallBodyCut

/-! Regression consumers of the reached-state certificate. These use production
`knotF`, with observable context/counter/memo effects at its direct callbacks. -/
namespace Solidity.Examples.ElabTotal.HoistArithmeticConditional
open Solidity Semantics ElabAgree ElabAgree.Arithmetic

section Fold
variable (C : Contract) [FreshNames]
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo)

/-- `1 - 2`: even a cut rejecting every callback preserves a negative fold. -/
example : At sc st m
    (knotF C (ElabV2.cut (fun _ _ => (0 : Nat)) 0 k)
      (.hoist (.binop .sub (.num 1) (.num 2))))
    (knotF C k (.hoist (.binop .sub (.num 1) (.num 2)))) := by
  apply ordinary_cut_at C _ _ _ _ _ _ _ _ _ rfl rfl
  intro impossible
  cases impossible

/-- `1 + 2`: folded constants impose no unreachable operand obligations. -/
example : At sc st m
    (knotF C (ElabV2.cut (fun _ _ => (0 : Nat)) 0 k)
      (.hoist (.binop .add (.num 1) (.num 2))))
    (knotF C k (.hoist (.binop .add (.num 1) (.num 2)))) := by
  apply ordinary_cut_at C _ _ _ _ _ _ _ _ _ rfl rfl
  intro impossible
  cases impossible

/-- `1 / 2`: source refusal also needs no callback premise, for any state. -/
example : At sc st m
    (knotF C (ElabV2.cut (fun _ _ => (0 : Nat)) 0 k)
      (.hoist (.binop .div (.num 1) (.num 2))))
    (knotF C k (.hoist (.binop .div (.num 1) (.num 2)))) := by
  apply ordinary_cut_at C _ _ _ _ _ _ _ _ _ rfl rfl
  intro impossible
  cases impossible
end Fold

private def C (ltr : Bool) : Contract :=
  {vars := [], evalOrder := {binaryLeftToRight := ltr}}

private def full (ltr narrow : Bool) : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res (C ltr)) :=
  fun i => match i with
  | .hoist (.call f []) => do
    let n := (← get).2
    modify fun (Γ, n) => ((f, .val .uint (if narrow then 8 else 256)) :: Γ, n + 1)
    modifyThe CallMemo fun m => {m with starts := (f, n) :: m.starts}
    pure ([], if narrow then .name f else .num (if f == "left" then 11 else 22))
  | _ => throw "unexpected recursive entry"

private def below (ltr narrow : Bool) :=
  ElabV2.cut (fun _ _ => (0 : Nat)) 1 (full ltr narrow)

/-- `left() op right()`: both schedules instantiate actual call decreases,
without assuming equality of the direct callbacks or the binary entry. -/
example (ltr narrow : Bool) (op : BinOp)
    (hp : (op == .pow) = false) (hs : op.shortCircuits = false)
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    At sc st m
      (knotF (C ltr) (below ltr narrow) (.hoist (.binop op (.call "left" []) (.call "right" []))))
      (knotF (C ltr) (full ltr narrow) (.hoist (.binop op (.call "left" []) (.call "right" [])))) := by
  apply ordinary_cut_at (C ltr) _ _ _ _ _ _ _ _ _ hp hs
  intro _
  cases ltr <;> constructor
  all_goals first
    | (change (0 : Nat) < 1; decide)
    | (intros; change (0 : Nat) < 1; decide)

private def run (ltr narrow cut : Bool) (op : BinOp) :=
  knotF (C ltr) (if cut then below ltr narrow else full ltr narrow)
    (.hoist (.binop op (.call "left" []) (.call "right" [])))
    {funs := []} ([], 7) {starts := [("seed", 5)]}

private def numeric (ltr cut : Bool) (op : BinOp) : Bool :=
  match run ltr false cut op with
  | .ok (((P, .binop actual (.num 11) (.num 22)), (Γ, 9)), m) =>
    P.isEmpty && actual == op &&
      decide (Γ = (if ltr then ["right", "left"] else ["left", "right"]).map
        (fun f => (f, LocalTy.val .uint 256))) &&
      m.starts == (if ltr then [("right", 8), ("left", 7), ("seed", 5)]
        else [("left", 8), ("right", 7), ("seed", 5)]) && m.bodies.isEmpty
  | _ => false

-- Noncommutative operand positions, every ordinary operator, both schedules,
-- and both full/cut runs; context, fresh counter and memo markers all survive.
#guard [false, true].all fun ltr => [false, true].all fun cut =>
  [BinOp.add, .sub, .mul, .div, .mod, .lt, .gt, .le, .ge, .eqB, .neB,
    .band, .bor, .bxor, .shl, .shr, .addW, .subW, .mulW, .powW].all (numeric ltr cut)

private def narrowResult (ltr cut : Bool) : Bool :=
  match run ltr true cut .sub with
  | .ok (((P, .name _), (Γ, 11)), m) =>
    P.length == 3 && Γ.length == 4 &&
      m.starts == (if ltr then [("right", 9), ("left", 7), ("seed", 5)]
        else [("left", 9), ("right", 7), ("seed", 5)]) && m.bodies.isEmpty
  | _ => false

-- uint8 left() - right(): production captures the first name before the
-- second effect, then captures/checks the narrow result, allocating two locals.
#guard [false, true].all fun ltr => [false, true].all (narrowResult ltr)

private def refuse : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res (C true)) :=
  fun _ => throw "first failed"
private def onlyFirst : ElabV2.Call → ElabScope → Nat
  | .hoist (.call "first" []), _ => 0
  | _, _ => 1

/-- `first() + unreachable()`: failure of the first call needs no decrease
for the last call, whose rank equals the cutoff rather than lying below it. -/
example (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    At sc st m
      (knotF (C true) (ElabV2.cut onlyFirst 1 refuse)
        (.hoist (.binop .add (.call "first" []) (.call "unreachable" []))))
      (knotF (C true) refuse
        (.hoist (.binop .add (.call "first" []) (.call "unreachable" [])))) := by
  apply ordinary_cut_at (C true) _ _ _ _ _ _ _ _ _ rfl rfl
  intro _
  constructor
  · change (0 : Nat) < 1; decide
  · intro P x s n impossible
    change Except.error "first failed" = Except.ok _ at impossible
    cases impossible

-- Removing the strict decrease is observably wrong: the empty cut refuses
-- the first direct call, whereas the corresponding full run succeeds above.
#guard match knotF (C true) (ElabV2.cut (fun _ _ => (0 : Nat)) 0 (full true false))
    (.hoist (.binop .sub (.call "left" []) (.call "right" []))) {funs := []} ([], 7) {} with
  | .error "" => true
  | _ => false

end Solidity.Examples.ElabTotal.HoistArithmeticConditional
