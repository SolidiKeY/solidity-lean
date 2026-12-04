import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags

/-! Exact local allocation sites in the existing raw loop lowerer.
Recursive site attribution and typed/callee allocation are separate obligations. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-- The selected incoming spelling, including noncanonical spellings. -/
def selected (k : Abrupt) (fl : LoopFlags) : Option String :=
  match k with
  | .brk => fl.brk
  | .cnt => fl.cnt
  | .ret => fl.ret

def base (k : Abrupt) : String :=
  match k with
  | .brk => "brk"
  | .cnt => "cnt"
  | .ret => "ret"

/-- Change only the selected slot. -/
def install (k : Abrupt) (fl : LoopFlags) (x : String) : LoopFlags :=
  match k with
  | .brk => { fl with brk := some x }
  | .cnt => { fl with cnt := some x }
  | .ret => { fl with ret := some x }

/-- Exact execution, retaining both state layers and the incoming loop flags. -/
theorem flag_run [FreshNames] (k : Abrupt) (fl : LoopFlags) (sc : ElabScope)
    (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((LoopFlags.flag k).run fl).run sc).run (locals, counter)).run memo =
      match selected k fl with
      | some x => .ok (((x, fl), (locals, counter)), memo)
      | none => .ok (((FreshNames.name (base k) counter,
          install k fl (FreshNames.name (base k) counter)), (locals, counter + 1)), memo) := by
  rcases fl with ⟨b, c, r, i⟩
  cases k with
  | brk => cases b <;> rfl
  | cnt => cases c <;> rfl
  | ret => cases r <;> rfl

/-- Reuse preserves the supplied spelling, locals, counter, memo and every flag. -/
theorem flag_reuse [FreshNames] (k : Abrupt) (fl : LoopFlags) (x : String)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (reuse : selected k fl = some x) :
    ((((LoopFlags.flag k).run fl).run sc).run (locals, counter)).run memo =
      .ok (((x, fl), (locals, counter)), memo) := by
  rw [flag_run, reuse]

/-- First use advances exactly once and changes only the selected slot. -/
theorem flag_fresh [FreshNames] (k : Abrupt) (fl : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (fresh : selected k fl = none) :
    ((((LoopFlags.flag k).run fl).run sc).run (locals, counter)).run memo =
      .ok (((FreshNames.name (base k) counter,
        install k fl (FreshNames.name (base k) counter)), (locals, counter + 1)), memo) := by
  rw [flag_run, fresh]

/-- The actual singleton guard reads exactly the flag returned by actual execution,
    with precisely the same final state. -/
theorem notAny_singleton [FreshNames] (k : Abrupt) (fl : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((notAny [k]).run fl).run sc).run (locals, counter)).run memo =
      (((((LoopFlags.flag k).run fl).run sc).run (locals, counter)).run memo).map
        (fun (((x, flags), state), memo') =>
          (((RawExpr.unop .not (.name x), flags), state), memo')) := by
  rcases fl with ⟨b, cn, r, i⟩
  cases k with
  | brk => cases b <;> rfl
  | cnt => cases cn <;> rfl
  | ret => cases r <;> rfl

/-- The conditioned singleton uses that same selected read as its left operand. -/
theorem notAny_singleton_condition [FreshNames] (k : Abrupt) (fl : LoopFlags)
    (c : RawExpr) (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((notAny [k] (some c)).run fl).run sc).run (locals, counter)).run memo =
      (((((LoopFlags.flag k).run fl).run sc).run (locals, counter)).run memo).map
        (fun (((x, flags), state), memo') =>
          (((RawExpr.binop .and (.unop .not (.name x)) c, flags), state), memo')) := by
  rcases fl with ⟨b, cn, r, i⟩
  cases k with
  | brk => cases b <;> rfl
  | cnt => cases cn <;> rfl
  | ret => cases r <;> rfl

/-- Both canonical strings and parsed aliases are disjoint above reservation. -/
theorem fresh_disjoint [FreshNames] (k : Abrupt) (names : List String)
    (start counter : Nat) (reserved : ValuesV2.nextIndex names start ≤ counter) :
    FreshNames.parse (FreshNames.name (base k) counter) = some (base k, counter) ∧
      FreshNames.name (base k) counter ∉ names ∧
      ∀ spelling ∈ names, FreshNames.parse spelling ≠ some (base k, counter) := by
  apply LoopFlags.atOrAbove_safe names start counter (base k) reserved
  cases k <;> simp [base]

/-- The do-loop first-iteration capture, including its string conversion and
    unchanged incoming loop flags, before any subsequent lowering effects. -/
theorem first_capture [FreshNames] (fl : LoopFlags) (sc : ElabScope) (locals : ECtx)
    (counter : Nat) (memo : CallMemo) :
    ((((show LowerM String from do
      pure (toString (← freshCapture "first"))).run fl).run sc).run
        (locals, counter)).run memo =
      .ok (((FreshNames.name "first" counter, fl), (locals, counter + 1)), memo) := rfl

/-- Reservation also protects the do-loop's first-iteration flag. -/
theorem first_disjoint [FreshNames] (names : List String) (start counter : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ counter) :
    FreshNames.parse (FreshNames.name "first" counter) = some ("first", counter) ∧
      FreshNames.name "first" counter ∉ names ∧
      ∀ spelling ∈ names, FreshNames.parse spelling ≠ some ("first", counter) := by
  exact LoopFlags.atOrAbove_safe names start counter "first" reserved (by simp)

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites
