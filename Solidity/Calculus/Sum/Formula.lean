import Solidity.Calculus.Correct
import Solidity.Calculus.Sum.Update
import Lean.PrettyPrinter.Delaborator.Builtins

/-! Conservative spec extension. Committed calls preserve storage assertions.
Embed a Spec.box separately to require panic freedom. -/
namespace Solidity.MappingSum
inductive Formula (C : Contract) : Ctx → Type where
  | base {Γ} (φ : Spec C Γ) : Formula C Γ
  | sumEq {Γ} (m : MapSlot C) (p : SRef C (.prim .uint)) : Formula C Γ
  | imp {Γ} (φ ψ : Formula C Γ) : Formula C Γ
  | commit {Γ Δ} (P : Prog C Γ Δ) (φ : Formula C Δ) : Formula C Γ
variable {C : Contract} {Γ Δ : Ctx}
def Formula.sat : {Γ : Ctx} → State C Γ → Formula C Γ → Prop
  | _, s, .base φ => Spec.sat s φ
  | _, s, .sumEq m p => (s.storage.find p).isSome ∧ equals m p s.storage
  | _, s, .imp φ ψ => sat s φ → sat s ψ
  | _, s, .commit P φ => ∀ o, Prog.run s P = .ok o → sat o.st φ
scoped syntax "dl{" &"bsum" term " ; " term " }" : term
scoped syntax "dl{" &"committed" term " ; " term " }" : term
scoped syntax "dl{" &"sumRule" term " ⇝ " term " }" : term
macro_rules
  | `(dl{ bsum $m ; $p }) => `(Solidity.MappingSum.Formula.sumEq $m $p)
  | `(dl{ committed $prog ; $post }) => `(Solidity.MappingSum.Formula.commit $prog $post)
  | `(dl{ sumRule $pre ⇝ $post }) => `(Solidity.MappingSum.Formula.imp $pre $post)
open Lean PrettyPrinter
@[app_unexpander Formula.sumEq] def printSumEq : Unexpander
  | `($_ $m $p) => `(dl{ bsum $m ; $p })
  | _ => throw ()
@[app_unexpander Formula.commit] def printCommit : Unexpander
  | `($_ $prog $post) => `(dl{ committed $prog ; $post })
  | _ => throw ()
@[app_unexpander Formula.imp] def printImp : Unexpander
  | `($_ $pre $post) => `(dl{ sumRule $pre ⇝ $post })
  | _ => throw ()
/-- Backwards rule at `m[k] = v`. The post-state RHS must be defined. -/
theorem sumSave {m : MapSlot C} {p : SRef C (.prim .uint)} {s : Storage C} {t : State C Γ} {k v : Word}
    (hs : s.save (m.cell k) (.prim v) = some t.storage) :
    Formula.sat t dl{ bsum m ; p } ↔ (t.storage.find p).isSome ∧
      m.sum s - readWord s (m.cell k) + v.val = readWord t.storage p := by
  rw [Formula.sat, equals, m.sum_save s t.storage k v hs]
/-- Reduce an invariant sequent at a declared supply root to the continuation calculus. -/
theorem sumInvariant (m : MapSlot C) {name : Solidity.Name} (hp : C.rootType name = some (.prim .uint))
    (P : Prog C Γ Δ) :
    (∀ s, Formula.sat s dl{ sumRule dl{ bsum m ; .ofRoot name hp } ⇝
      dl{ committed P ; dl{ bsum m ; .ofRoot name hp } } }) ↔ Keeps (equals m (.ofRoot name hp)) P := by
  constructor
  · intro h s o hi hr; have hc := h s
    simp only [Formula.sat] at hc
    exact (hc ⟨rfl, hi⟩ o hr).2
  · intro h s; simp only [Formula.sat]; exact fun hi o hr => ⟨rfl, h s o hi.2 hr⟩
end Solidity.MappingSum
