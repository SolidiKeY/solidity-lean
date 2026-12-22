import Solidity.Calculus.LoopFrames.Print
import Solidity.Calculus.LoopFrames.Witness

/-!
# Frames of locations, printed

`LoopFrame.show` names a frame's locals; `dl{ … }` prints the premises of
`loopFrameBox` and `loopFrameDiamond` with their schema variables.
-/

namespace Solidity.Examples.LoopFrames.Printing

open Solidity Solidity.LoopFrames

/-- `while (i < n) { bank.balances[i] = 0; i = i + 1; }` writes one entry a turn. -/
def clearNames : List Var := [.user "t", .user "i", .user "n"]

/-- `xs[i] = 0;` with `ys` and `p` beside `xs`. -/
def memNames : List Var := [.user "p", .user "ys", .user "xs", .user "i", .user "n"]

/-- info: "bank.balances[*]" -/
#guard_msgs in #eval balancesF.show clearNames

/-- info: "bank" -/
#guard_msgs in #eval bankF.show clearNames

/-- info: "accounts[0].balance" -/
#guard_msgs in #eval entryF.show [.user "go", .user "a"]

/-- info: "a.balance" -/
#guard_msgs in #eval aliasF.show [.user "go", .user "a"]

/-- info: "xs[*]" -/
#guard_msgs in #eval xsF.show memNames

/-! What `Prog.fineFrame` computes: a write at the key `i`, which the body
moves, is a write at any key; a write through `a` is one at `a`. -/

/-- info: some "bank.balances[*]" -/
#guard_msgs in #eval clearBody.fineFrame.map (·.show clearNames)

/-- info: some "a.balance" -/
#guard_msgs in #eval aliasBody.fineFrame.map (·.show [.user "go", .user "a"])

/-- info: some "xs[*]" -/
#guard_msgs in #eval memBody.fineFrame.map (·.show memNames)

/-! ## The premises

The premises of the two rules, as `whileInvariantBox`'s and
`whileInvariantDiamond`'s print (`Examples/Tactics/Loops.lean`), with
`anon(F; body)` for `anon(body)`. -/

section
variable {C : Contract} {Γ Γ₁ Γ₂ Γ₀ : Ctx} (F : LoopFrame C Γ) (inv cond : Val C Γ .bool)
  (dec : Val C Γ .uint) (body : Prog C Γ Γ₁) (ω : Prog C Γ Γ₂) (κ : Frames C Γ₂ Γ₀)
  (φ : Fml C Γ₀)

/--
info: dl{
  inv = true ; { anon(F; body) } (inv = true → { se1 := cond } (se1 = true ⟹ ⟨[ body ]⟩ inv = true ; se1 = false ⟹ ⟨[
    ]⟩)) } : FrameFml C Γ
-/
#guard_msgs in #check boxPremise F 1 (invFml inv []) none cond body ω κ φ

/--
info: dl{
  inv = true ∧ ¬broke ; { anon(F; body) } (inv = true ∧ ¬broke → { se1 := cond } (se1 = true ⟹ ⟨[ body ]⟩ (¬broke →
    inv = true) ∧ (broke → ⟨[ ]⟩) ; se1 = false ⟹ ⟨[ ]⟩)) } : FrameFml C Γ
-/
#guard_msgs in #check boxPremise F 1 (invFml inv []) (loopBreak true cond) cond body ω κ φ

/--
info: dl{
  inv = true ; { anon(F; body) } (inv = true → { ie1 := dec ‖ se1 := cond } (se1 = true ⟹ ⟨[ body ]⟩
    (inv = true ∧ { se1 := cond } (se1 = true → 0 <= dec ∧ dec < ie1)) ; se1 = false ⟹ ⟨[ ]⟩)) } : FrameFml C Γ
-/
#guard_msgs in #check diamondPremise F 1 inv cond dec [] body ω κ φ
end

end Solidity.Examples.LoopFrames.Printing
