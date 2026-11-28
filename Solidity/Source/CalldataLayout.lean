import Solidity.Source.Types

namespace Solidity.Source

def STy.cdStaticWords (τ : STy) : Nat :=
  if τ.oneWord then 1 else match τ with
    | .array _ σ (some length) => length*σ.cdStaticWords
    | _ => 0

example (τ : STy) (h : τ.oneWord = true) : τ.cdStaticWords = 1 := by
  cases τ <;> first | rfl | cases h

example (loc : DataLoc) (τ : STy) (n : Nat) :
    (STy.array loc τ (some n)).cdStaticWords = n * τ.cdStaticWords := rfl

example (loc : DataLoc) (τ : STy) : (STy.array loc τ none).cdStaticWords = 0 := rfl

example (loc : DataLoc) (d : DeclName) : (STy.struct loc d).cdStaticWords = 0 := rfl

def STy.cdHeadBytes (τ : STy) : Nat := 32*max 1 τ.cdStaticWords

example (τ : STy) (h : τ.cdStaticWords = 0) : τ.cdHeadBytes = 32 :=
  congrArg (fun n : Nat => 32 * max 1 n) h

def STy.cdStride : STy → Nat
  | .bytes _ | .string _ => 1
  | .array _ σ _ => σ.cdHeadBytes
  | _ => 32


end Solidity.Source
