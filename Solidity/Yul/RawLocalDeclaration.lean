import Solidity.Yul.RawSourceVoidReturn

/-! An additive context-indexed local snapshot for an executed Boolean
declaration. Locals reuse the existing context-computed LocalValues product.
Stored clean values and authoritative raw values remain separate; no ordinary
dirty-read policy or restoration into a named frontend context is inferred. -/
namespace Solidity.Yul.RawLocalDeclaration

structure Snapshot (env : Solidity.Source.Env) (types : Solidity.Source.RCtx) where
  clean : Solidity.Source.Locals env.layout types
  values : LocalValues env types
  world : Solidity.Source.St env

def Snapshot.ofFrame {ctx : Solidity.Source.Ctx} (state : RawFrame.State ctx) :
    Snapshot ctx.env ctx.tys :=
  ⟨state.clean,(RawFrame.materialize state).1,state.world⟩

/-- The failure branch retains the input context; success has one new Boolean.
This outcome is specific to a single declaration, not arbitrary sequencing. -/
inductive BoolResult (env : Solidity.Source.Env) (types : Solidity.Source.RCtx) where
  | normal : Snapshot env (.bool :: types) → BoolResult env types
  | halted : Solidity.Source.Halt → Snapshot env types → BoolResult env types

def run {env types} (fuel : Nat) (state : Snapshot env types) : BoolResult env types :=
  match fuel with
  | 0 => .halted .timeout state
  | n+1 => match n with
    | 0 => .halted .timeout state
    | _+1 => .normal ⟨.cons (.bool false) state.clean,(.clean (.bool false),state.values),state.world⟩




end Solidity.Yul.RawLocalDeclaration
