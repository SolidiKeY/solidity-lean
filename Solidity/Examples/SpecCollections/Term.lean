import Solidity.Calculus.SpecCollections.Term
import Solidity.Examples.SpecCollections.Symbols

/-!
# Specification terms and formulas, at a concrete state

Each kind of term and formula once: what terms evaluate to in the initial state of
`Arrays`, some of them undefined, and the lemmas on weakening used at a binder.
-/

namespace Solidity.Examples.SpecCollections.Term

open Solidity.SpecCollections Solidity.Examples.SpecCollections.Symbols

/-- The initial state. -/
def σ : State Arrays [] := State.init Arrays

/-- The literal `n`. -/
def lit {Γ : Ctx} {Δ : List CSrt} (n : Nat) (h : PrimTy.uint.inRange n = true := by decide) :
    CTm Arrays Γ Δ (.val .uint) := .tm (.app0 (.lit (p := .uint) (u n h)))

/-- The integer `n`. -/
def int {Γ : Ctx} {Δ : List CSrt} (n : Int) : CTm Arrays Γ Δ .int := .app0 (.num n)

/-- A closed term's value in the initial state. -/
def val {s : CSrt} (t : CTm Arrays [] [] s) : Option s.Den := t.eval (Δ := []) () σ

/-- `[1, 2, 1]`. -/
def list {Γ : Ctx} {Δ : List CSrt} : CTm Arrays Γ Δ (.seq .uint) := .seqLit [lit 1, lit 2, lit 1]

/-- `xs[..]`. -/
def xs {Γ : Ctx} {Δ : List CSrt} : CTm Arrays Γ Δ (.seq .uint) :=
  .storSeq .dyn (.app0 .storage) (.app0 (.root "xs" rfl))

/-- `x < 2`, `x` the binder. -/
def below2 {Γ : Ctx} {Δ : List CSrt} : CTm Arrays (.val .uint :: Γ) Δ (.val .bool) :=
  .app2 .lt (.app1 .toInt (.tm (.pvV .here))) (int 2)

/-- `list[toInt(x)] == x`: undefined where `x` is no index. -/
def reads {Γ : Ctx} {Δ : List CSrt} : CTm Arrays (.val .uint :: Γ) Δ (.val .bool) :=
  .app2 .eq (.app2 .seqGet list (.app1 .toInt (.tm (.pvV .here)))) (.tm (.pvV .here))

/-! ## Values -/

#guard val list = some s && val (.setLit [lit 1, lit 2, lit 1]) = some S
#guard val xs = some []
#guard val (.app2 .seqGet list (int 1)) = some (u 2)
#guard val (.app2 .seqGet xs (int 0)) = none

#guard val (.app3 .seqUpd list (int 0) (lit 5)) = some [u 5, u 2, u 1]
#guard val (.kint (.app0 (.zlit 3))) = some (3 : Int)

/-- A memory local that names no array has no view. -/
example : (CTm.memSeq .dyn (.app0 .memory) (.pvI .here) :
    CTm Arrays [.mem (.array (.prim .uint))] [] (.seq .uint)).eval (Δ := []) ()
      (σ.push (t := .mem (.array (.prim .uint))) none) = none := rfl

/-! ## Comprehensions -/

#guard val (.filter .seq (.user "x") list below2) = some [u 1, u 1]
#guard val (.image .seq (.user "x") list below2) = some [true, false, true]
#guard val (.mapForeach (.user "x") (.setLit [lit 1]) below2) = some f
#guard val (.all .seq (.user "x") list below2) = some false
#guard val (.ex .seq (.user "x") list below2) = some true
-- a body undefined at one element leaves the comprehension undefined
#guard val (.all .seq (.user "x") (.seqLit [lit 1, lit 3]) reads) = none
#guard val (.filter .seq (.user "x") (.seqLit [lit 1, lit 2]) reads) = some []
-- over an empty domain the body is read nowhere
#guard val (.all .seq (.user "x") xs reads) = some true

/-! ## Conditions read only the operand they need -/

/-- A condition with no value. -/
def undef : CTm Arrays [] [] (.val .bool) := .app2 .eq (.app2 .seqGet xs (int 0)) (lit 0)

#guard val undef = none && val (.not undef) = none
#guard val (.and .ff undef) = some false && val (.and .tt undef) = none
#guard val (.or .tt undef) = some true && val (.or .ff undef) = none
#guard val (.imp .ff undef) = some true && val (.imp .tt undef) = none

/-! ## Weakening -/

/-- Under a binder, `t.up` still has the value `t` had. -/
example {C : Contract} {Γ : Ctx} {Δ : List CSrt} (ρ : CEnv Δ) (τ : State C Γ) (v : PrimTy.uint.Denote)
    (t : CTm C Γ Δ (.seq .uint)) :
    (t.up (u := .val .uint)).eval ρ (τ.push (t := .val .uint) v) = t.eval ρ τ :=
  CTm.eval_up ρ τ v t

/-- Under a logical variable, `t.upL` still has the value `t` had. -/
example {C : Contract} {Γ : Ctx} {Δ : List CSrt} (ρ : CEnv Δ) (τ : State C Γ) (n : Int)
    (t : CTm C Γ Δ (.seq .uint)) :
    (t.upL (u := .int)).eval (Δ := .int :: Δ) (n, ρ) τ = t.eval ρ τ :=
  CTm.eval_upL (u := .int) ρ τ n t

/-! ## Formulas -/

/-- An undefined condition does not hold, nor does its negation as a condition. -/
example : ¬ (CFml.holds undef).sat σ () ∧ ¬ (CFml.holds (.not undef)).sat σ () := by
  have e : val undef = none := by decide +kernel
  have e' : val undef.not = none := by decide +kernel
  exact ⟨fun h => (nomatch e.symm.trans h), fun h => (nomatch e'.symm.trans h)⟩

/-- A named collection keeps its value: `let s := xs[..]; |s| == 0`. -/
example : (CFml.letL xs (.holds (.app2 .eq (.app1 (.card .seq) (.lvar .here)) (int 0)))).sat
    (Δ := []) σ () := ⟨[], (by decide +kernel : val xs = some []), rfl⟩

/-- Some `uint` is below 2. -/
example : (CFml.ex (.user "x") .uint (.holds below2)).sat (Δ := []) σ () := fun h => h (u 1) rfl

/-- `xs[..]` is defined, and `xs[0]` being defined implies any `φ`. -/
example (φ : CFml Arrays [] []) :
    (CFml.and (.wd xs) (.imp (.wd (.app2 .seqGet xs (int 0))) φ)).sat (Δ := []) σ () :=
  ⟨(by decide +kernel : (val xs).isSome = true),
    fun h => absurd (show (val (.app2 .seqGet xs (int 0))).isSome = true from h)
      (by decide +kernel : ¬ (val (.app2 .seqGet xs (int 0))).isSome = true)⟩

/-- The bound variable is defined at every value it takes. -/
example : (CFml.all (.user "x") .uint (.wd (.tm (.pvV .here)))).sat (Δ := []) σ () := fun _ => rfl

/-- `base φ` is `φ`, at the meaning the calculus gives it. -/
example {C : Contract} {Γ : Ctx} (φ : Fml C Γ) (τ : State C Γ) :
    (CFml.base φ).sat (Δ := []) τ () ↔ holds τ φ := Iff.rfl

/-- A logical variable ranges over every integer, negative ones included. -/
example : ¬ (CFml.allL .int (.holds (.app2 .le (int 0) (.lvar .here)))).sat (Δ := []) σ () := by
  intro h
  exact absurd (show some (decide ((0 : Int) ≤ -1)) = some true from h (-1 : Int)) (by decide)

/-- The empty program changes nothing, under both modalities. -/
example {C : Contract} {Γ : Ctx} {Δ : List CSrt} (m : Modality) (φ : CFml C Γ Δ) :
    FRule (.modal m .nil φ) φ := fun _ _ => ⟨fun h => h.1, fun h => ⟨h, fun e => nomatch e⟩⟩

/-- `c ? t : t` is `t`, a term rule; used on a condition it keeps where it holds. -/
example {C : Contract} {Γ : Ctx} {Δ : List CSrt} (c t : CTm C Γ Δ (.val .bool)) {τ : State C Γ}
    {ρ : CEnv Δ} (h : (CFml.wd (.ite c t t)).sat τ ρ) :
    (CFml.holds (.ite c t t)).sat τ ρ ↔ (CFml.holds t).sat τ ρ := by
  refine TRule.holds (fun σ ρ x h => ?_) h
  obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.1 h
  split at h <;> exact h

/-- Two negations are none, a formula rule. -/
example {C : Contract} {Γ : Ctx} {Δ : List CSrt} (φ : CFml C Γ Δ) : FRule (.not (.not φ)) φ :=
  fun _ _ => Classical.not_not

end Solidity.Examples.SpecCollections.Term
