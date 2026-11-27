import Solidity.Backend.CompilerTotalWideCoreSyntax

/-! Source-domain boundary checks for the structural-totality development.
These establish grammar membership, not compiler acceptance or the goal status.
The distinct goal/open guard will be added after all eleven domains are concrete. -/
namespace Solidity.Examples.StructuralTotalWide
open Solidity.Backend.CompilerTotalWide.Structural

variable {C : Contract} {Γ : Ctx} {R : RefTy}

-- Stable aliases permit either mode; indexed aliases permit only ordinary reads.
example (free : Bool) : CorePathSyntax (C := C) (Γ := [.alias R]) [.stable] free
    (.alias .here) := .alias .here (.stable free)
example : CorePathSyntax (C := C) (Γ := [.alias R]) [.indexed] false
    (.alias .here) := .alias .here .indexed
example : ¬ CorePathSyntax (C := C) (Γ := [.alias R]) [.indexed] true (.alias .here) :=
  fun | .alias _ h => nomatch h
example (free : Bool) :
    ¬ CorePathSyntax (C := C) (Γ := [.alias R]) [.unreadable] free (.alias .here) :=
  fun | .alias _ h => nomatch h
example (free : Bool) : ¬ CorePathSyntax (C := C) (Γ := [.alias R]) [] free (.alias .here) :=
  fun | .alias _ h => nomatch h

-- Alias knowledge must not suppress scalar locals or their arithmetic.
example (i : Idx Γ (.val .uint)) : CoreValSyntax (C := C) []
    (.binop .add rfl rfl (.simple (.local i)) (.simple (.local i))) :=
  .binop .add rfl rfl (.simple (.local i)) (.simple (.local i))
example (K : AliasEnv) : ¬ CoreValSyntax (C := C) (Γ := Γ) K
    (.simple (.env .selfBalance rfl)) :=
  fun | .simple (.env _ _ h) => h rfl
example (K : AliasEnv) (l : MLoc C Γ (.prim .uint)) :
    ¬ CoreValSyntax K (.readMem l) := fun h => nomatch h
example (K : AliasEnv) (v : Val C Γ .uint) :
    ¬ CoreValSyntax K (.modular .addmod v v v) := fun h => nomatch h
example (K : AliasEnv) (k : HashKind) (b : MPath C Γ (.ref R)) :
    ¬ CoreValSyntax K (.hash k b rfl) := fun h => nomatch h

-- Array indexing is never a free path, even with a stable base alias.
example (K : AliasEnv) (b : SPath C Γ (.array .uint)) (i : Val C Γ .uint) :
    ¬ CoreLocSyntax K true (.index (.arr .dyn) b i) := fun h => nomatch h
example (K : AliasEnv) (n : Nat) (tooLarge : Evm.W ≤ n)
    (b : SPath C Γ (.ref (.fixed .uint n))) (i : Val C Γ .uint) :
    ¬ CoreLocSyntax K false (.index (.arr .fixed) b i) :=
  fun | .fixed fits _ _ => Nat.not_lt_of_ge tooLarge fits
example (K : AliasEnv) (b : SPath C Γ (.mapping .bool .uint)) (i : Val C Γ .bool) :
    ¬ CoreLocSyntax K false (.index .map b i) := fun h => nomatch h

-- Free mapping paths may still have index expressions that read indexed storage.
example (b : SPath C Γ (.mapping .uint .uint)) (a : SPath C Γ (.array .uint))
    (i : Val C Γ .uint) (K : AliasEnv) (hb : CorePathSyntax K true b)
    (ha : CorePathSyntax K false a) (hi : CoreValSyntax K i) :
    CoreLocSyntax K true (.index .map b (.read (.index (.arr .dyn) a i))) :=
  .map hb (.read (.dyn ha hi))

-- Compound targets retain scalar locals, but exclude memory targets.
example (i : Idx Γ (.val .uint)) : CoreTargetSyntax (C := C) [] (.local i) := .local i
example (K : AliasEnv) (b : MPath C Γ (.array .uint)) (i : Simple C Γ .uint) :
    ¬ CoreTargetSyntax K (.mindex .dyn b i) := fun h => nomatch h
example (K : AliasEnv) (x : Var) : CoreArgsSyntax (C := C) (Γ := Γ) K
    (.snoc .nil .bool x (.simple (.bool true))) :=
  .snoc .bool x .nil (.simple (.bool true))
example (K : AliasEnv) (x : Var) (b : SPath C Γ (.ref R)) :
    ¬ CoreArgsSyntax K (.snocStorage .nil R x b) := fun h => nomatch h

end Solidity.Examples.StructuralTotalWide
