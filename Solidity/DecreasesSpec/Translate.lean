import Solidity.DecreasesSpec.Data
import Solidity.Calculus.Recursion

/-!
# `decreases` clauses, checked and translated

`translate C D f` is the measure the declaration `D` gives the function `f` of
`C`, a `LoopMetrics` over its parameters, or the reason `D` is refused.

A component is read by the specification compiler as a `requires` of `f`
would be (`SpecExpr.term`): the parameters, the state variables and the
environment where `f` is entered.  The term is read back as a program value
that lowers to it (`readBack`), so a component means what the same expression
means in a `requires` (`translate_eval`).  Arithmetic is Solidity's: `x - y` is
undefined where it underflows, and `RecGroup.Defined` owes that it does not.
-/

namespace Solidity.DecreasesSpec

open Semantics (lookupBy)
open LoopMetrics (NatTuple)

variable {C : Contract}

/-! ## A term read back as a program value -/

/-- What a program has at a sort: a value or a path. -/
def Source (C : Contract) (Γ : Ctx) : Srt → Type
  | .val p => Val C Γ p
  | .path T => SPath C Γ T
  | .ident R => MPath C Γ (.ref R)
  | .addr T => MLoc C Γ T
  | _ => Empty

def Source.lower {Γ : Ctx} : {s : Srt} → Source C Γ s → Tm C Γ s
  | .val _, v => Val.lower v
  | .path _, p => SPath.lower p
  | .ident _, p => MPath.lower p
  | .addr _, l => MLoc.lower l

/-- The program expression that lowers to a term, for the terms a
specification's reads and arithmetic compile to; `none` for the others. -/
def readBack {Γ : Ctx} : {s : Srt} → (t : Tm C Γ s) → Option {v : Source C Γ s // v.lower = t}
  | _, .pvV i => some ⟨Val.simple (.local i), rfl⟩
  | _, .pvP i => some ⟨SPath.alias i, rfl⟩
  | _, .pvI i => if h : _ then some ⟨MPath.var i h, rfl⟩ else none
  | _, .app0 (@Op0.lit _ .bool b) => some ⟨Val.simple (.bool b), rfl⟩
  | _, .app0 (@Op0.lit _ .uint n) => some ⟨Val.simple (.lit n.1 n.2), rfl⟩
  | _, .app0 (@Op0.lit _ .int n) => some ⟨Val.simple (.lit n.1 n.2), rfl⟩
  | _, .app0 (.env k) => some ⟨Val.simple (.env k rfl), rfl⟩
  | _, .app0 (.root r h) => some ⟨SPath.loc (.root r h), rfl⟩
  | _, .app1 (.unop op h) x => (readBack x).map fun ⟨a, h'⟩ =>
    ⟨Val.unop op h rfl a, congrArg (Tm.app1 (.unop op h)) h'⟩
  | _, .app1 (@Op1.field _ _ f _ h) x => (readBack x).map fun ⟨b, h'⟩ =>
    ⟨SPath.loc (.field b f h), congrArg (Tm.app1 (.field h)) h'⟩
  | _, .app1 (@Op1.mfield _ _ f _ h) x => (readBack x).map fun ⟨b, h'⟩ =>
    ⟨MLoc.field b f h, congrArg (Tm.app1 (.mfield h)) h'⟩
  | _, .app2 (.binop op h) x y => do
    let (⟨a, ha⟩, ⟨b, hb⟩) := (← readBack x, ← readBack y)
    some ⟨Val.binop op h rfl a b, congr (congrArg (Tm.app2 (.binop op h)) ha) hb⟩
  | _, .app2 (.at it) x y => do
    let (⟨a, ha⟩, ⟨b, hb⟩) := (← readBack x, ← readBack y)
    some ⟨SPath.loc (.index it a b), congr (congrArg (Tm.app2 (.at it)) ha) hb⟩
  | _, .app2 (.mat k) x y => do
    let (⟨a, ha⟩, ⟨b, hb⟩) := (← readBack x, ← readBack y)
    some ⟨MLoc.index k a b, congr (congrArg (Tm.app2 (.mat k)) ha) hb⟩
  | _, .app2 .find (.app0 .storage) x => (readBack x).map fun ⟨.loc l, h'⟩ =>
    ⟨Val.read l, congrArg (Tm.app2 .find (.app0 .storage)) h'⟩
  | _, .app2 .len (.app0 .storage) x => (readBack x).map fun ⟨b, h'⟩ =>
    ⟨Val.len b rfl, congrArg (Tm.app2 .len (.app0 .storage)) h'⟩
  | _, .app2 .read (.app0 .memory) x => (readBack x).map fun ⟨l, h'⟩ =>
    ⟨Val.readMem l, congrArg (Tm.app2 .read (.app0 .memory)) h'⟩
  | _, .app2 .mlen (.app0 .memory) x => (readBack x).map fun ⟨b, h'⟩ =>
    ⟨Val.mlen b rfl, congrArg (Tm.app2 .mlen (.app0 .memory)) h'⟩
  | _, .app2 .iread (.app0 .memory) x => (readBack x).map fun ⟨l, h'⟩ =>
    ⟨MPath.loc l, congrArg (Tm.app2 .iread (.app0 .memory)) h'⟩
  | _, _ => none

/-! ## The source meaning -/

/-- Where a `requires` of `d` is read (`recSpecContract`). -/
def entryCtx (C : Contract) (d : FunDecl) (Γ : ECtx) : SpecCtx C where
  storage := .storage
  ensures := false
  locals := d.params.filterMap fun (n, T) => match T with
    | .prim p => some (n, p)
    | _ => none
  refs := Γ.filter fun (_, t) => t matches .alias _ | .mem _
  result := none

variable [FreshNames]

/-- The `uint` term a `requires` of `d` reads `e` as. -/
def entryTerm (C : Contract) (d : FunDecl) (Γ : ECtx) (e : SpecExpr) :
    Except String (Tm C Γ.toNCtx.ctx (.val .uint)) := do
  let (_, t) ← e.term C (entryCtx C d Γ)
  t.check (.val .uint) Γ.toNCtx

/-- The value of `e` where `d` is entered at `σ`. -/
def entryValue (d : FunDecl) (Γ : ECtx) (e : SpecExpr) (σ : State C Γ.toNCtx.ctx) : Option Nat :=
  match entryTerm C d Γ e with
  | .ok t => (t.eval σ).map (·.1.toNat)
  | .error _ => none

/-- The values of a tuple's components there. -/
def entryValues (d : FunDecl) (Γ : ECtx) (σ : State C Γ.toNCtx.ctx) :
    (cs : List Component) → Option (NatTuple cs.length)
  | [] => some ()
  | c :: cs => do return (← entryValue d Γ c.expr σ, ← entryValues d Γ σ cs)

/-! ## The translation -/

/-- The `i`th component `e` of the clause of `f`. -/
def component (C : Contract) (f : String) (d : FunDecl) (Γ : ECtx) (i : Nat) (e : SpecExpr) :
    Except Error (Val C Γ.toNCtx.ctx .uint) :=
  if e.usesOld then .error (.readsOld f i)
  else if e.any (fun | .result => some true | _ => none) then .error (.readsReturn f i "\\result")
  else match d.rets.find? fun r => e.names.contains r.1 with
  | some r => .error (.readsReturn f i r.1)
  | none => match e.term C (entryCtx C d Γ) with
    | .error m => .error (.illFormed f i m)
    | .ok (s, _) =>
      if s ≠ .prim .uint then .error (.notUint f i s.toStr)
      else match entryTerm C d Γ e with
      | .error m => .error (.illFormed f i m)
      | .ok t => match readBack t with
        | some v => .ok v.1
        | none => .error (.illFormed f i "no program expression reads it")

def components (C : Contract) (f : String) (d : FunDecl) (Γ : ECtx) :
    Nat → (cs : List Component) → Except Error (LoopMetrics C Γ.toNCtx.ctx cs.length)
  | _, [] => .ok .nil
  | i, c :: cs => do return .cons (← component C f d Γ i c.expr) (← components C f d Γ (i + 1) cs)

/-- What the clause `c` of `D` is refused for by the call graph `G`, its components apart. -/
def violation (G : Graph) (D : List Clause) (c : Clause) : Option Error :=
  if (lookupBy c.fn G.calls).isNone then some (.unknownFunction c.fn)
  else if 1 < (D.filter (·.fn == c.fn)).length then some (.duplicateClause c.fn)
  else if c.tuple.isEmpty then some (.emptyTuple c.fn)
  else ((c.fn :: reach G.calls c.fn).findSome? fun g =>
      (lookupBy g G.unreadable).map (.unreadableCall g)).or <|
    if (group G.calls c.fn).isEmpty then some (.notRecursive c.fn)
    else (group G.calls c.fn).findSome? fun g => match D.find? (·.fn == g) with
      | none => some (.missingClause c.fn g)
      | some c' => if c.tuple.length = c'.tuple.length then none
        else some (.lengths c.fn c.tuple.length g c'.tuple.length)

/-- A function's clause, with its measure over the function's parameters. -/
structure Measure (C : Contract) where
  clause : Clause
  decl : FunDecl
  ctx : ECtx
  metrics : LoopMetrics C ctx.toNCtx.ctx clause.tuple.length

/-- The measure `D` gives `f`, if no clause of `D` is refused by `violation`,
nor this one by its components. -/
def translate (C : Contract) (D : List Clause) (f : String) : Except Error (Measure C) :=
  match D.findSome? (violation (graph C) D) with
  | some e => .error e
  | none => match D.find? (·.fn == f), lookupBy f C.funs with
    | some c, some d => match d.paramCtx with
      | .error m => .error (.context f m)
      | .ok Γ => (components C f d Γ 1 c.tuple).map (⟨c, d, Γ, ·⟩)
    | none, some _ => .error (.missingClause f f)
    | _, none => .error (.unknownFunction f)

/-- The measure alone, as `RecGroup` has it. -/
def Measure.tuple (M : Measure C) : (ps : Ctx) × (n : Nat) × LoopMetrics C ps n :=
  ⟨_, _, M.metrics⟩

/-- `(m, n)`: the measure as printed over a loop. -/
def Measure.toStr (M : Measure C) : String := M.metrics.toStr M.ctx.toNCtx.names

/-! ## Its meaning -/

theorem component_term {f : String} {d : FunDecl} {Γ : ECtx} {i : Nat} {e : SpecExpr}
    {v : Val C Γ.toNCtx.ctx .uint} (h : component C f d Γ i e = .ok v) :
    entryTerm C d Γ e = .ok v.lower := by
  unfold component at h
  repeat' split at h
  all_goals try cases h
  rename_i ht _ w _
  exact ht.trans (congrArg _ w.2.symm)

theorem components_eval {f : String} {d : FunDecl} {Γ : ECtx} (σ : State C Γ.toNCtx.ctx) :
    {i : Nat} → {cs : List Component} → {m : LoopMetrics C Γ.toNCtx.ctx cs.length} →
    components C f d Γ i cs = .ok m → (LoopMetrics.eval σ m).toOption = entryValues d Γ σ cs
  | _, [], _, h => by cases h; rfl
  | i, c :: cs, m, h => by
    unfold components at h
    cases hv : component C f d Γ i c.expr with
    | error => rw [hv] at h; cases h
    | ok v => cases hm : components C f d Γ (i + 1) cs with
      | error => rw [hv, hm] at h; cases h
      | ok ms =>
        rw [hv, hm] at h
        cases h
        unfold entryValues entryValue
        rw [component_term hv, ← components_eval σ hm]
        cases hx : v.evalT σ with
        | ok x =>
          simp only [LoopMetrics.eval, hx, Val.lower_eval_ok v σ hx]
          cases LoopMetrics.eval σ ms <;> rfl
        | error => simp only [LoopMetrics.eval, hx, Val.lower_eval_error v σ hx]; rfl

/-- **A translated measure is its clause**, component by component: it is
defined where every component is, at their values where `f` is entered. -/
theorem translate_eval {D : List Clause} {f : String} {M : Measure C}
    (h : translate C D f = .ok M) :
    M.clause ∈ D ∧ M.clause.fn = f ∧ lookupBy f C.funs = some M.decl ∧
    M.decl.paramCtx = .ok M.ctx ∧ ∀ σ, (LoopMetrics.eval σ M.metrics).toOption =
      entryValues M.decl M.ctx σ M.clause.tuple := by
  unfold translate at h
  split at h
  · cases h
  split at h
  · rename_i c d hc hd
    split at h
    · cases h
    · rename_i Γ hΓ
      cases hm : components C f d Γ 1 c.tuple with
      | error => rw [hm] at h; cases h
      | ok m =>
        rw [hm] at h
        cases h
        exact ⟨List.mem_of_find?_eq_some hc, by simpa using List.find?_some hc, hd, hΓ,
          fun σ => components_eval σ hm⟩
  all_goals cases h

/-- **An accepted declaration measures whole groups**: a function on a cycle of
calls by name through a declared one is declared, with a tuple of the same length. -/
theorem translate_group {D : List Clause} {f g : String} {M : Measure C}
    (h : translate C D f = .ok M) (hg : Relation.TransGen (Calls (calls C.funs)) f g)
    (hf : Relation.TransGen (Calls (calls C.funs)) g f) :
    ∃ c ∈ D, c.fn = g ∧ c.tuple.length = M.clause.tuple.length := by
  obtain ⟨hc, rfl, -⟩ := translate_eval h
  unfold translate at h
  split at h
  · cases h
  rename_i hn
  have hv := List.findSome?_eq_none_iff.1 hn _ hc
  unfold violation at hv
  repeat' split at hv
  all_goals try cases hv
  all_goals
    rename_i hv
    have hv := (Option.or_eq_none_iff.1 hv).2
  · cases hv
  have hv := List.findSome?_eq_none_iff.1 hv g (mem_group hg hf)
  split at hv
  · cases hv
  · rename_i c' hc'
    split at hv
    · exact ⟨c', List.mem_of_find?_eq_some hc', by simpa using List.find?_some hc', by omega⟩
    · cases hv

end Solidity.DecreasesSpec
