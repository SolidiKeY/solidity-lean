import Solidity.Roadmap.Contracts

/-!
# Certificates listed one per transformation

`CertList π` lists the certificates of the transformations a pass `π` is
composed of. The index is the composed pass itself (`Pass.comp`), so a list
cannot name a pass other than the one it certifies, and `cons` asks for the
closure `Cert.comp` asks for: the rest is defined on every output of the head.
An entry is a `Cert` and nothing else.

`CertList.cert` folds the list with `Cert.comp`, and `CertList.compilation`
builds a `Compilation` whose `cert` is that fold, given that the composed pass
is defined on every world.
-/
namespace Solidity.Roadmap.G49Final

/-- The certificates of the transformations composing a pass, first to last. -/
inductive CertList {E O : Type} : {A B : Lang E O} → Pass A B → Type 1 where
  | one {A B : Lang E O} {π : Pass A B} (cert : Cert π) : CertList π
  | cons {A B C : Lang E O} {π₁ : Pass A B} {π₂ : Pass B C} (head : Cert π₁)
      (tail : CertList π₂) (closed : ∀ p h, π₂.Dom (π₁.run p h)) :
      CertList (π₁.comp π₂ closed)

namespace CertList

variable {E O : Type}

/-- How many transformations the list certifies. -/
def length {A B : Lang E O} {π : Pass A B} : CertList π → Nat
  | .one _ => 1
  | .cons _ tail _ => tail.length + 1

/-- The composed pass's certificate: `Cert.comp` along the list. -/
def cert {A B : Lang E O} {π : Pass A B} : CertList π → Cert π
  | .one c => c
  | .cons head tail closed => head.comp tail.cert closed

/-- **A `Compilation` from its transformations**: the pass is their
composition and the certificate their `Cert.comp` fold. -/
def compilation {I : IntrinsicSpec} {Asm : Lang Event Outcome} {π : Pass I.lang Asm}
    (l : CertList π) (dom : ∀ w, π.Dom (I.ofWorld w)) : Compilation I Asm where
  compile w := π.run (I.ofWorld w) (dom w)
  pass := π
  dom := dom
  agrees _ := rfl
  cert := l.cert

end CertList

end Solidity.Roadmap.G49Final
