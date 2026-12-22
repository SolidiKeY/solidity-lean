import Solidity.Tools.Common

/-!
# Refute-first: testers of statements

A lane should not spend a day proving a false goal. A `Tester p` draws one random
instance of the proposition `p` and either **refutes** it, with a Lean term of `¬ p`, or
finds that this instance holds, or discards it (a premise failed, or no value was
drawn). Testers compose along the statement: `∀` draws a value (`Arb`), a premise is
decided, a conjunction tests both sides, an equation compares what the two sides
evaluate to, up to how the values print (`Obs`), and a leaf runs its own `Decidable`
instance.

`refuted` carries a proof, so a tester cannot refute a true proposition by a slip in its
own logic: what remains trusted is the compiled evaluation of the instance found. The
counterexample is therefore evidence, not a theorem of the library.
-/

namespace Solidity.Tools.RefuteFirst

/-- What one random instance of `p` shows. -/
inductive Res (p : Prop) where
  /-- `p` is false; the values that show it, outermost first. -/
  | refuted (h : ¬ p) (trace : List String)
  /-- Every part of the instance was tested and nothing was refuted. This proves nothing: an
  equation is compared by what its sides print. -/
  | held
  /-- A part was not tested: a premise failed, or a generator drew nothing. -/
  | discarded

/-- One random instance of `p`, of the given size. -/
def Tester (p : Prop) : Type := Nat → Gen (Res p)

/-- A random value of `α` with its smaller variants and how it is printed. `gen` may
draw nothing, as for a reference into an empty heap. -/
class Arb (α : Type) where
  gen : Nat → Gen (Option α)
  shrink : α → List α := fun _ => []
  text : α → String

/-- What an equation of `α` compares. Values that print differently are different; different
values may print the same, so equal prints refute nothing and do not show equality: a `State`
prints its storage only. -/
class Obs (α : Type) where
  obs : α → String

instance (priority := low) {α : Type} [Repr α] : Obs α := ⟨fun a => (repr a).pretty 200⟩

instance {α β : Type} [Obs α] [Obs β] : Obs (α × β) := ⟨fun (a, b) => s!"({Obs.obs a}, {Obs.obs b})"⟩
instance {α : Type} [Obs α] : Obs (Option α) := ⟨fun | none => "none" | some a => s!"some {Obs.obs a}"⟩
instance {α : Type} [Obs α] : Obs (List α) :=
  ⟨fun as => "[" ++ ", ".intercalate (as.map Obs.obs) ++ "]"⟩
instance {ε α : Type} [Obs ε] [Obs α] : Obs (Except ε α) :=
  ⟨fun | .error e => s!"error: {Obs.obs e}" | .ok a => s!"ok: {Obs.obs a}"⟩

/-- A tester written by hand for a proposition. `gaps` names what it leaves untested. -/
class Probe (p : Prop) where
  test : Tester p
  gaps : List String := []

/-- What one draw of an executable model shows: the lines of a counterexample, or none. -/
inductive ModelRes where
  | hit (trace : List String)
  | held
  | discarded

/-- An executable **model** of a statement no tester can be composed for. Nothing in Lean
ties a `hit` to `¬ p`: the comment of an instance must give the argument. -/
class ModelProbe (p : Prop) where
  run : Nat → Gen ModelRes
  gaps : List String := []

namespace Res

/-- The refutation of `p`, as one of `q`, the trace extended by `line`. -/
def lift {p q : Prop} (f : ¬ p → ¬ q) (line : List String := []) : Res p → Res q
  | .refuted h t => .refuted (f h) (line ++ t)
  | .held => .held
  | .discarded => .discarded

end Res

namespace Tester

variable {p q : Prop} {α : Type}

/-- A leaf: its decision procedure, evaluated. -/
def leaf (p : Prop) [Decidable p] : Tester p := fun _ => pure <|
  if h : p then .held else .refuted h []

/-- A decidable universal: its decision covers every value, and when it fails up to 200
draws of `t` look for a value that shows it. -/
def leafAll (p : Prop) [Decidable p] (t : Tester p) : Tester p := fun n => do
  if h : p then return .held else
  for _ in [0:200] do
    if let .refuted h tr ← t n then return .refuted h tr
  return .refuted h ["its decision procedure says false; no single value was found"]

/-- Along an implication from the tested statement. -/
def mono (f : q → p) (t : Tester p) : Tester q := fun n => do
  return (← t n).lift fun h hq => h (f hq)

/-- Shrink a refuted instance of a universal, by trying the variants of the value at the
same randomness; `fuel` bounds the steps. -/
def shrinkAll [Arb α] {r : α → Prop} (t : ∀ a, Tester (r a)) (size : Nat) (g : StdGen) :
    Nat → (a : α) → Res (r a) → Res (∀ a, r a)
  | 0, a, x => x.lift (fun h hr => h (hr a)) [Arb.text a]
  | fuel + 1, a, x =>
    let next := (Arb.shrink a).findSome? fun b =>
      match (t b size).run g with
      | (.refuted h tr, _) => some (⟨b, .refuted h tr⟩ : (b : α) × Res (r b))
      | _ => none
    match next with
    | some ⟨b, y⟩ => shrinkAll t size g fuel b y
    | none => x.lift (fun h hr => h (hr a)) [Arb.text a]

/-- A universal: one drawn value. -/
def all [Arb α] {r : α → Prop} (t : ∀ a, Tester (r a)) : Tester (∀ a, r a) := fun n => do
  let some a ← Arb.gen n | return .discarded
  let g ← get
  match ← t a n with
  | .refuted h tr => return shrinkAll t n g 64 a (.refuted h tr)
  | .held => return .held
  | .discarded => return .discarded

/-- A universal under a premise no procedure decides: values drawn with a proof of it. -/
def allSub {P : α → Prop} [Arb {a // P a}] {r : (a : α) → P a → Prop}
    (t : ∀ a h, Tester (r a h)) : Tester (∀ a h, r a h) := fun n => do
  let r' : {a // P a} → Prop := fun a => r a.1 a.2
  let x ← all (r := r') (fun a : {a // P a} => t a.1 a.2) n
  return x.lift
    fun h (hr : ∀ a h, r a h) => h fun a : {a // P a} => hr a.1 a.2

/-- A decided premise; an instance that fails it is discarded. -/
def imp [Decidable p] {r : p → Prop} (t : ∀ h, Tester (r h)) : Tester (∀ h, r h) := fun n =>
  if h : p then do return (← t h n).lift fun hn hr => hn (hr h) else pure .discarded

/-- A conjunction: refuted by either side, and held only if both sides held. When one side is
discarded the other is still tested, but the instance is not one of the whole statement. -/
def and (s : Tester p) (t : Tester q) : Tester (p ∧ q) := fun n => do
  match ← s n with
  | .refuted h tr => return .refuted (fun hp => h hp.1) tr
  | .held => return (← t n).lift fun h hp => h hp.2
  | .discarded => return match ← t n with
    | .refuted h tr => .refuted (fun hp => h hp.2) tr
    | _ => .discarded

/-- A disjunction: both sides refuted. -/
def or (s : Tester p) (t : Tester q) : Tester (p ∨ q) := fun n => do
  match ← s n with
  | .refuted h tr => return match ← t n with
    | .refuted h' tr' => .refuted (fun hp => hp.elim h h') (tr ++ tr')
    | .held => .held
    | .discarded => .discarded
  | .held => return .held
  | .discarded => return .discarded

/-- An equation of printable values. -/
def eqObs [Obs α] (a b : α) : Tester (a = b) := fun _ =>
  let x := Obs.obs a; let y := Obs.obs b
  pure <| if h : x = y then .held
    else .refuted (fun e => h (congrArg Obs.obs e)) [s!"left: {x}", s!"right: {y}"]

/-- An equation of functions: at one drawn argument. -/
def eqFun [Arb α] {β : α → Type} {f g : (a : α) → β a} (t : ∀ a, Tester (f a = g a)) :
    Tester (f = g) :=
  mono (fun e a => congrFun e a) (all t)

end Tester

/-! ## Running a tester -/

/-- What `cases` draws showed. -/
structure Tally where
  witness : Option (List String) := none
  tried : Nat := 0
  discarded : Nat := 0
  deriving Inhabited

/-- Run `draw` on at most `cases` draws from `seed`, the size growing to `size`, up to the
first counterexample. One generator runs through all draws: `mkStdGen` of neighbouring seeds
starts with nearly equal numbers, so a generator per draw would repeat its first choice. -/
def tally (draw : Nat → Gen ModelRes) (seed cases size : Nat) : Tally := Id.run do
  let mut out : Tally := {}
  let mut g := mkStdGen seed
  for i in [0:cases] do
    let (r, g') := (draw (1 + i * size / (cases - 1).max 1)).run g
    g := g'
    out := { out with tried := out.tried + 1 }
    match r with
    | .hit tr => return { out with witness := some (s!"case {i}, seed {seed}" :: tr) }
    | .held => pure ()
    | .discarded => out := { out with discarded := out.discarded + 1 }
  return out

/-- A tester's draws, its proofs dropped. -/
def Tester.check {p : Prop} (t : Tester p) : (seed cases size : Nat) → Tally :=
  tally fun n => do
    return match ← t n with
    | .refuted _ tr => .hit tr
    | .held => .held
    | .discarded => .discarded

end Solidity.Tools.RefuteFirst
