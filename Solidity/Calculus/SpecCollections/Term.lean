import Solidity.Calculus.FilteredMembership
import Solidity.Calculus.SpecCollections.Values

/-!
# Specification collections: sorts, terms and formulas

Terms over finite sets, sequences, multisets and maps of Solidity's primitive
values, for specifications only: no program reads them.  They extend the scalar
terms `Tm` (`CTm.tm`, `CTm.kint`) and stay intrinsic: a term's sort is in its
type, a scalar binder is a position of `Γ`, a collection a specification names
(Dafny's ghost `var s := …`) a position of the second context `Δ`, which no
statement writes.

**Definedness is explicit.**  `CTm.eval` answers `none` where a term is not
defined, and nothing else makes a term undefined: a scalar halts (`Tm.eval`),
an index or a slice is out of range, a key is not in a map's domain, an array
view names no array, or a comprehension's body is undefined at an element of
its domain.  `CFml.wd t` says a term is defined; the `wd…` rules
(`Calculus/SpecCollections/Definedness.lean`) reduce it, as KeY's `wd(…)` rules.
A condition holds (`CFml.holds`) only where it is defined.  `c ? a : b`, hence
`∧`, `∨` and `→` between conditions, reads only the operand it needs.

**The scalar formulas keep their meaning.**  `CFml.base φ` is `holds σ φ`
(`Calculus/Logic.lean`): two halting terms may be equal there, and the finite
equality-membership (`Fml.finiteMember`) is unchanged.
-/

namespace Solidity.SpecCollections

variable {C : Contract}

/-! ## Sorts -/

/-- The sorts of specification terms. -/
inductive CSrt where
  /-- A Solidity value. -/
  | val (p : PrimTy)
  /-- A mathematical integer: an index, a cardinality, a multiplicity. -/
  | int
  | set (p : PrimTy)
  | seq (p : PrimTy)
  | mset (p : PrimTy)
  | map (k v : PrimTy)
  deriving DecidableEq, Repr

/-- What a sort denotes. -/
@[reducible] def CSrt.Den : CSrt → Type
  | .val p => p.Denote
  | .int => Int
  | .set p => FSet p.Denote
  | .seq p => List p.Denote
  | .mset p => MSet p.Denote
  | .map k v => FMap k.Denote v.Denote

instance CSrt.decEqDen : (s : CSrt) → DecidableEq s.Den
  | .val p => inferInstanceAs (DecidableEq p.Denote)
  | .int => inferInstanceAs (DecidableEq Int)
  | .set p => inferInstanceAs (DecidableEq (FSet p.Denote))
  | .seq p => inferInstanceAs (DecidableEq (List p.Denote))
  | .mset p => inferInstanceAs (DecidableEq (MSet p.Denote))
  | .map k v => inferInstanceAs (DecidableEq (FMap k.Denote v.Denote))

/-- A collection a comprehension or a quantifier ranges over, with its elements'
type; a map's elements are its keys. -/
inductive Dom : CSrt → PrimTy → Type where
  | set {p : PrimTy} : Dom (.set p) p
  | seq {p : PrimTy} : Dom (.seq p) p
  | mset {p : PrimTy} : Dom (.mset p) p
  | map {k v : PrimTy} : Dom (.map k v) k

/-- The elements, as often as they occur. -/
def Dom.elems : {s : CSrt} → {p : PrimTy} → Dom s p → s.Den → MSet p.Denote
  | _, _, .set, s => FSet.val s
  | _, _, .seq, l => .ofList l
  | _, _, .mset, m => m
  | _, _, .map, m => m.dom.val

/-- The elements `f` holds of kept: a sequence's in order, a map's with their values. -/
def Dom.filter : {s : CSrt} → {p : PrimTy} → Dom s p → (p.Denote → Bool) → s.Den → s.Den
  | _, _, .set, f, s => FSet.filter f s
  | _, _, .seq, f, l => List.filter f l
  | _, _, .mset, f, m => MSet.filter f m
  | _, _, .map, f, m => FMap.filter f m

/-- A collection with an image under a function on its elements. -/
inductive Img : CSrt → PrimTy → CSrt → PrimTy → Type where
  | set {p q : PrimTy} : Img (.set p) p (.set q) q
  | seq {p q : PrimTy} : Img (.seq p) p (.seq q) q
  | mset {p q : PrimTy} : Img (.mset p) p (.mset q) q

/-- The collection an image is taken of, as a domain. -/
def Img.dom : {s t : CSrt} → {p q : PrimTy} → Img s p t q → Dom s p
  | _, _, _, _, .set => .set
  | _, _, _, _, .seq => .seq
  | _, _, _, _, .mset => .mset

/-- An image, as a domain. -/
def Img.cod : {s t : CSrt} → {p q : PrimTy} → Img s p t q → Dom t q
  | _, _, _, _, .set => .set
  | _, _, _, _, .seq => .seq
  | _, _, _, _, .mset => .mset

def Img.apply : {s t : CSrt} → {p q : PrimTy} → Img s p t q → (p.Denote → q.Denote) → s.Den → t.Den
  | _, _, _, _, .set, f, s => FSet.image f s
  | _, _, _, _, .seq, f, l => List.map f l
  | _, _, _, _, .mset, f, m => MSet.map f m

/-! ## Symbols -/

/-- Constants. -/
inductive COp0 : CSrt → Type where
  | num (n : Int) : COp0 .int
  | bool (b : Bool) : COp0 (.val .bool)
  | seqEmpty {p : PrimTy} : COp0 (.seq p)
  | mapEmpty {k v : PrimTy} : COp0 (.map k v)

/-- Unary symbols. -/
inductive COp1 : CSrt → CSrt → Type where
  /-- A value read as an integer. -/
  | toInt {p : PrimTy} : COp1 (.val p) .int
  | seqSingleton {p : PrimTy} : COp1 (.val p) (.seq p)
  /-- The set of the elements; of a map, its domain. -/
  | setOf {s : CSrt} {p : PrimTy} (d : Dom s p) : COp1 s (.set p)
  /-- The multiset of the elements. -/
  | msetOf {s : CSrt} {p : PrimTy} (d : Dom s p) : COp1 s (.mset p)
  /-- The length of a sequence, the cardinality of the others. -/
  | card {s : CSrt} {p : PrimTy} (d : Dom s p) : COp1 s .int

/-- Binary symbols. -/
inductive COp2 : CSrt → CSrt → CSrt → Type where
  | eq {s : CSrt} : COp2 s s (.val .bool)
  | lt : COp2 .int .int (.val .bool)
  | le : COp2 .int .int (.val .bool)
  | add : COp2 .int .int .int
  | sub : COp2 .int .int .int
  | mem {s : CSrt} {p : PrimTy} (d : Dom s p) : COp2 (.val p) s (.val .bool)
  | seqConcat {p : PrimTy} : COp2 (.seq p) (.seq p) (.seq p)
  | seqGet {p : PrimTy} : COp2 (.seq p) .int (.val p)
  | union {p : PrimTy} : COp2 (.set p) (.set p) (.set p)
  | intersect {p : PrimTy} : COp2 (.set p) (.set p) (.set p)
  | setMinus {p : PrimTy} : COp2 (.set p) (.set p) (.set p)
  | subset {p : PrimTy} : COp2 (.set p) (.set p) (.val .bool)
  | count {p : PrimTy} : COp2 (.mset p) (.val p) .int
  | msetUnion {p : PrimTy} : COp2 (.mset p) (.mset p) (.mset p)
  | msetInter {p : PrimTy} : COp2 (.mset p) (.mset p) (.mset p)
  | msetMinus {p : PrimTy} : COp2 (.mset p) (.mset p) (.mset p)
  | mapGet {k v : PrimTy} : COp2 (.map k v) (.val k) (.val v)
  | mapRemove {k v : PrimTy} : COp2 (.map k v) (.val k) (.map k v)
  | mapOverride {k v : PrimTy} : COp2 (.map k v) (.map k v) (.map k v)

/-- Ternary symbols. -/
inductive COp3 : CSrt → CSrt → CSrt → CSrt → Type where
  /-- `s[from .. to]`. -/
  | seqSub {p : PrimTy} : COp3 (.seq p) .int .int (.seq p)
  | seqUpd {p : PrimTy} : COp3 (.seq p) .int (.val p) (.seq p)
  | msetUpd {p : PrimTy} : COp3 (.mset p) (.val p) .int (.mset p)
  | mapUpdate {k v : PrimTy} : COp3 (.map k v) (.val k) (.val v) (.map k v)

def COp0.eval : {s : CSrt} → COp0 s → s.Den
  | _, .num n => n
  | _, .bool b => (b : Bool)
  | _, .seqEmpty => []
  | _, .mapEmpty => .empty

def COp1.eval : {a s : CSrt} → COp1 a s → a.Den → s.Den
  | _, _, .toInt, x => PrimTy.key x
  | _, _, .seqSingleton, x => [x]
  | _, _, .setOf d, x => .ofMSet (d.elems x)
  | _, _, .msetOf d, x => d.elems x
  | _, _, .card d, x => ((d.elems x).card : Int)

/-- A sequence at an integer index: undefined out of range. -/
def getI {α : Type} (l : List α) (i : Int) : Option α := if 0 ≤ i then l[i.toNat]? else none

def COp2.eval : {a b s : CSrt} → COp2 a b s → a.Den → b.Den → Option s.Den
  | _, _, _, .eq, x, y => some (decide (x = y) : Bool)
  | _, _, _, .lt, x, y => some (decide (x < y) : Bool)
  | _, _, _, .le, x, y => some (decide (x ≤ y) : Bool)
  | _, _, _, .add, x, y => some (x + y : Int)
  | _, _, _, .sub, x, y => some (x - y : Int)
  | _, _, _, .mem d, x, y => some (decide ((d.elems y).Mem x) : Bool)
  | _, _, _, .seqConcat, x, y => some (List.append x y)
  | _, _, _, .seqGet, x, i => getI x i
  | _, _, _, .union, x, y => some (FSet.union x y)
  | _, _, _, .intersect, x, y => some (FSet.inter x y)
  | _, _, _, .setMinus, x, y => some (FSet.diff x y)
  | _, _, _, .subset, x, y => some (FSet.val x |>.all fun a => decide (FSet.Mem a y))
  | _, _, _, .count, x, y => some ((MSet.count y x : Nat) : Int)
  | _, _, _, .msetUnion, x, y => some (MSet.add x y)
  | _, _, _, .msetInter, x, y => some (MSet.inter x y)
  | _, _, _, .msetMinus, x, y => some (MSet.diff x y)
  | _, _, _, .mapGet, x, y => FMap.get? x y
  | _, _, _, .mapRemove, x, y => some (FMap.remove x y)
  | _, _, _, .mapOverride, x, y => some (FMap.override x y)

def COp3.eval : {a b c s : CSrt} → COp3 a b c s → a.Den → b.Den → c.Den → Option s.Den
  | _, _, _, _, .seqSub, l, i, j =>
    if 0 ≤ i ∧ i ≤ j ∧ j ≤ (List.length l : Int) then
      some ((List.take (Int.toNat j) l).drop (Int.toNat i)) else none
  | _, _, _, _, .seqUpd, l, i, x =>
    if 0 ≤ i ∧ i < (List.length l : Int) then some (List.set l (Int.toNat i) x) else none
  | _, _, _, _, .msetUpd, m, x, n => if 0 ≤ n then some (MSet.update m x (Int.toNat n)) else none
  | _, _, _, _, .mapUpdate, m, k, v => some (FMap.update m k v)

/-! ## Array views -/

/-- An array value's live elements. -/
def arrElems {R : RefTy} {E : Ty} (a : ArrTy R E) : SVal (.ref R) → List (SVal E) :=
  @ArrTy.casesOn (fun R E _ => SVal (.ref R) → List (SVal E)) R E a
    (fun {_} v => (SVal.view v).elems.toList) (fun {_} {_} v => SVec.toList (SVal.view v))

/-- The array at `r` in the storage `st`, as a sequence: its live elements. -/
def storSeqV {R : RefTy} {p : PrimTy} (a : ArrTy R (.prim p)) (st : Storage C)
    (r : SRef C (.ref R)) : Option (List p.Denote) :=
  (st.find r).map fun v => (arrElems a v).map fun (x : SVal (.prim p)) => (SVal.view x : p.Denote)

/-- The memory array `id`, as a sequence. -/
def memSeqV {R : RefTy} {p : PrimTy} (a : ArrTy R (.prim p)) {H : HTy} (hp : Heap H) (id : Nat) :
    Option (List p.Denote) :=
  (HRef.ofId? H R id).map fun r => MObj.elems a (hp.get r)

/-! ## Logical variables -/

/-- A position in a context of logical variables. -/
inductive CIdx : List CSrt → CSrt → Type where
  | here {Δ : List CSrt} {s : CSrt} : CIdx (s :: Δ) s
  | there {Δ : List CSrt} {s t : CSrt} (i : CIdx Δ s) : CIdx (t :: Δ) s

/-- The values of the logical variables. -/
def CEnv : List CSrt → Type
  | [] => Unit
  | s :: Δ => s.Den × CEnv Δ

def CEnv.get : {Δ : List CSrt} → {s : CSrt} → CIdx Δ s → CEnv Δ → s.Den
  | _, _, .here, ρ => ρ.1
  | _, _, .there i, ρ => CEnv.get i ρ.2

/-! ## Terms -/

/-- A specification term at the sort `s`, over the locals `Γ` and the logical
variables `Δ`. -/
inductive CTm (C : Contract) : Ctx → List CSrt → CSrt → Type where
  /-- A scalar term of the calculus. -/
  | tm {Γ : Ctx} {Δ : List CSrt} {p : PrimTy} (t : Tm C Γ (.val p)) : CTm C Γ Δ (.val p)
  /-- A KeY `int` term of the calculus (a ledger entry). -/
  | kint {Γ : Ctx} {Δ : List CSrt} (t : Tm C Γ .kint) : CTm C Γ Δ .int
  | lvar {Γ : Ctx} {Δ : List CSrt} {s : CSrt} (i : CIdx Δ s) : CTm C Γ Δ s
  /-- `r[..]` in the storage `st`: KeY's `array2seq`. -/
  | storSeq {Γ : Ctx} {Δ : List CSrt} {R : RefTy} {p : PrimTy} (a : ArrTy R (.prim p))
      (st : Tm C Γ .st) (r : Tm C Γ (.path (.ref R))) : CTm C Γ Δ (.seq p)
  /-- `i[..]` in the memory `m`: KeY's `array2seq`. -/
  | memSeq {Γ : Ctx} {Δ : List CSrt} {R : RefTy} {p : PrimTy} (a : ArrTy R (.prim p))
      (m : Tm C Γ .mem) (i : Tm C Γ (.ident R)) : CTm C Γ Δ (.seq p)
  | app0 {Γ : Ctx} {Δ : List CSrt} {s : CSrt} (o : COp0 s) : CTm C Γ Δ s
  | app1 {Γ : Ctx} {Δ : List CSrt} {a s : CSrt} (o : COp1 a s) (x : CTm C Γ Δ a) : CTm C Γ Δ s
  | app2 {Γ : Ctx} {Δ : List CSrt} {a b s : CSrt} (o : COp2 a b s) (x : CTm C Γ Δ a)
      (y : CTm C Γ Δ b) : CTm C Γ Δ s
  | app3 {Γ : Ctx} {Δ : List CSrt} {a b c s : CSrt} (o : COp3 a b c s) (x : CTm C Γ Δ a)
      (y : CTm C Γ Δ b) (z : CTm C Γ Δ c) : CTm C Γ Δ s
  /-- `c ? a : b`, reading only the operand it needs. -/
  | ite {Γ : Ctx} {Δ : List CSrt} {s : CSrt} (c : CTm C Γ Δ (.val .bool)) (a b : CTm C Γ Δ s) :
      CTm C Γ Δ s
  /-- `{x ∈ S | g}`. -/
  | filter {Γ : Ctx} {Δ : List CSrt} {s : CSrt} {p : PrimTy} (d : Dom s p) (x : Var)
      (S : CTm C Γ Δ s) (g : CTm C (.val p :: Γ) Δ (.val .bool)) : CTm C Γ Δ s
  /-- `{t | x ∈ S}`, KeY's `seqDef` on a sequence. -/
  | image {Γ : Ctx} {Δ : List CSrt} {s s' : CSrt} {p q : PrimTy} (d : Img s p s' q) (x : Var)
      (S : CTm C Γ Δ s) (t : CTm C (.val p :: Γ) Δ (.val q)) : CTm C Γ Δ s'
  /-- `map x ∈ S :: t`, KeY's `mapForeach` over a finite domain. -/
  | mapForeach {Γ : Ctx} {Δ : List CSrt} {k v : PrimTy} (x : Var) (S : CTm C Γ Δ (.set k))
      (t : CTm C (.val k :: Γ) Δ (.val v)) : CTm C Γ Δ (.map k v)
  /-- `∀ x ∈ S. g`, a condition. -/
  | all {Γ : Ctx} {Δ : List CSrt} {s : CSrt} {p : PrimTy} (d : Dom s p) (x : Var)
      (S : CTm C Γ Δ s) (g : CTm C (.val p :: Γ) Δ (.val .bool)) : CTm C Γ Δ (.val .bool)

/-- A condition's value: `false` where it is undefined. -/
def isTrue : Option PrimTy.bool.Denote → Bool
  | some b => (b : Bool)
  | none => false

/-- A body's values on the elements `m`: defined where the body is at each. -/
def onElems {p q : PrimTy} {α : Type} (m : MSet p.Denote) (f : p.Denote → Option q.Denote)
    (r : α) : Option α :=
  if (m.all fun v => (f v).isSome) = true then some r else none

/-- **A term's value**, `none` where it is not defined. -/
def CTm.eval {Δ : List CSrt} (ρ : CEnv Δ) : {Γ : Ctx} → (σ : State C Γ) → {s : CSrt} →
    CTm C Γ Δ s → Option s.Den
  | _, σ, _, .tm t => t.eval σ
  | _, σ, _, .kint t => t.eval σ
  | _, _, _, .lvar i => some (ρ.get i)
  | _, σ, _, .storSeq a st r => (st.eval σ).bind fun st => (r.eval σ).bind fun r => storSeqV a st r
  | _, σ, _, .memSeq a m i => (m.eval σ).bind fun m => (i.eval σ).bind fun i => memSeqV a m.heap i
  | _, _, _, .app0 o => some o.eval
  | _, σ, _, .app1 o x => (x.eval ρ σ).map o.eval
  | _, σ, _, .app2 o x y => (x.eval ρ σ).bind fun x => (y.eval ρ σ).bind fun y => o.eval x y
  | _, σ, _, .app3 o x y z => (x.eval ρ σ).bind fun x => (y.eval ρ σ).bind fun y =>
      (z.eval ρ σ).bind fun z => o.eval x y z
  | _, σ, _, .ite c a b => (c.eval ρ σ).bind fun c => if boolT c then a.eval ρ σ else b.eval ρ σ
  | _, σ, _, .filter (p := p) d _ S g => (S.eval ρ σ).bind fun S =>
      let f := fun v => g.eval ρ (σ.push (t := .val p) v)
      onElems (d.elems S) f (d.filter (fun v => isTrue (f v)) S)
  | _, σ, _, .image (p := p) (q := q) d _ S t => (S.eval ρ σ).bind fun S =>
      let f := fun v => t.eval ρ (σ.push (t := .val p) v)
      onElems (d.dom.elems S) f (d.apply (fun v => (f v).getD (PrimTy.dflt q)) S)
  | _, σ, _, .mapForeach (k := k) (v := v) _ S t => (S.eval ρ σ).bind fun S =>
      let f := fun x => t.eval ρ (σ.push (t := .val k) x)
      onElems (FSet.val S) f (FMap.ofFun S fun x => (f x).getD (PrimTy.dflt v))
  | _, σ, _, .all (p := p) d _ S g => (S.eval ρ σ).bind fun S =>
      let f := fun v => g.eval ρ (σ.push (t := .val p) v)
      onElems (d.elems S) f ((d.elems S).all fun v => isTrue (f v) : Bool)

/-- A term read with more locals around it. -/
def CTm.wk {Δ : List CSrt} : {Γ Γ' : Ctx} → Thin Γ Γ' → {s : CSrt} → CTm C Γ Δ s → CTm C Γ' Δ s
  | _, _, h, _, .tm t => .tm (t.wk h)
  | _, _, h, _, .kint t => .kint (t.wk h)
  | _, _, _, _, .lvar i => .lvar i
  | _, _, h, _, .storSeq a st r => .storSeq a (st.wk h) (r.wk h)
  | _, _, h, _, .memSeq a m i => .memSeq a (m.wk h) (i.wk h)
  | _, _, _, _, .app0 o => .app0 o
  | _, _, h, _, .app1 o x => .app1 o (x.wk h)
  | _, _, h, _, .app2 o x y => .app2 o (x.wk h) (y.wk h)
  | _, _, h, _, .app3 o x y z => .app3 o (x.wk h) (y.wk h) (z.wk h)
  | _, _, h, _, .ite c a b => .ite (c.wk h) (a.wk h) (b.wk h)
  | _, _, h, _, .filter d x S g => .filter d x (S.wk h) (g.wk h.keep)
  | _, _, h, _, .image d x S t => .image d x (S.wk h) (t.wk h.keep)
  | _, _, h, _, .mapForeach x S t => .mapForeach x (S.wk h) (t.wk h.keep)
  | _, _, h, _, .all d x S g => .all d x (S.wk h) (g.wk h.keep)

/-- `t` under one more local. -/
abbrev CTm.up {Γ : Ctx} {Δ : List CSrt} {s : CSrt} {u : LTy} (t : CTm C Γ Δ s) :
    CTm C (u :: Γ) Δ s := t.wk (.drop .refl)

theorem thin_push {Γ Γ' : Ctx} (h : Thin Γ Γ') {p : PrimTy} (σ : State C Γ') (v : p.Denote) :
    (σ.push (t := .val p) v).thin h.keep = (σ.thin h).push (t := .val p) v := rfl

theorem CTm.eval_wk {Δ : List CSrt} (ρ : CEnv Δ) {Γ Γ' : Ctx} (h : Thin Γ Γ') (σ : State C Γ')
    {s : CSrt} (t : CTm C Γ Δ s) : (t.wk h).eval ρ σ = t.eval ρ (σ.thin h) := by
  induction t generalizing Γ' with
  | tm t => exact Tm.eval_wk h σ t
  | kint t => exact Tm.eval_wk h σ t
  | lvar i => rfl
  | storSeq a st r => simp only [wk, eval, Tm.eval_wk]
  | memSeq a m i =>
    have e := Tm.eval_wk h σ m
    have e' := Tm.eval_wk h σ i
    simp only [wk, eval]
    exact congr (congrArg _ e) (funext fun m => congrArg (Option.bind · _) e')
  | app0 o => rfl
  | app1 o x ih => simp only [wk, eval, ih]
  | app2 o x y ih ih' => simp only [wk, eval, ih, ih']
  | app3 o x y z ih ih' ih'' => simp only [wk, eval, ih, ih', ih'']
  | ite c a b ih ih' ih'' => simp only [wk, eval, ih, ih', ih'']
  | filter d x S g ih ih' => simp only [wk, eval, ih, ih', thin_push]
  | image d x S g ih ih' => simp only [wk, eval, ih, ih', thin_push]
  | mapForeach x S g ih ih' => simp only [wk, eval, ih, ih', thin_push]
  | all d x S g ih ih' => simp only [wk, eval, ih, ih', thin_push]

theorem CTm.eval_up {Γ : Ctx} {Δ : List CSrt} (ρ : CEnv Δ) {p : PrimTy} (σ : State C Γ)
    (v : p.Denote) {s : CSrt} (t : CTm C Γ Δ s) :
    (t.up (u := .val p)).eval ρ (σ.push (t := .val p) v) = t.eval ρ σ := by
  rw [CTm.up, eval_wk]; rfl

/-- A term read over more logical variables. -/
def CTm.ren {Δ Δ' : List CSrt} (f : {s : CSrt} → CIdx Δ s → CIdx Δ' s) :
    {Γ : Ctx} → {s : CSrt} → CTm C Γ Δ s → CTm C Γ Δ' s
  | _, _, .tm t => .tm t
  | _, _, .kint t => .kint t
  | _, _, .lvar i => .lvar (f i)
  | _, _, .storSeq a st r => .storSeq a st r
  | _, _, .memSeq a m i => .memSeq a m i
  | _, _, .app0 o => .app0 o
  | _, _, .app1 o x => .app1 o (x.ren f)
  | _, _, .app2 o x y => .app2 o (x.ren f) (y.ren f)
  | _, _, .app3 o x y z => .app3 o (x.ren f) (y.ren f) (z.ren f)
  | _, _, .ite c a b => .ite (c.ren f) (a.ren f) (b.ren f)
  | _, _, .filter d x S g => .filter d x (S.ren f) (g.ren f)
  | _, _, .image d x S t => .image d x (S.ren f) (t.ren f)
  | _, _, .mapForeach x S t => .mapForeach x (S.ren f) (t.ren f)
  | _, _, .all d x S g => .all d x (S.ren f) (g.ren f)

/-- `t` under one more logical variable. -/
abbrev CTm.upL {Γ : Ctx} {Δ : List CSrt} {s u : CSrt} (t : CTm C Γ Δ s) : CTm C Γ (u :: Δ) s :=
  t.ren .there

theorem CTm.eval_ren {Δ Δ' : List CSrt} (f : {s : CSrt} → CIdx Δ s → CIdx Δ' s) (ρ : CEnv Δ)
    (ρ' : CEnv Δ') (h : ∀ {s : CSrt} (i : CIdx Δ s), ρ'.get (f i) = ρ.get i) {Γ : Ctx}
    (σ : State C Γ) {s : CSrt} (t : CTm C Γ Δ s) : (t.ren f).eval ρ' σ = t.eval ρ σ := by
  induction t with
  | tm t | kint t | storSeq a st r | memSeq a m i | app0 o => rfl
  | lvar i => exact congrArg some (h i)
  | app1 o x ih => simp only [ren, eval, ih f ρ h]
  | app2 o x y ih ih' => simp only [ren, eval, ih f ρ h, ih' f ρ h]
  | app3 o x y z ih ih' ih'' => simp only [ren, eval, ih f ρ h, ih' f ρ h, ih'' f ρ h]
  | ite c a b ih ih' ih'' => simp only [ren, eval, ih f ρ h, ih' f ρ h, ih'' f ρ h]
  | filter d x S g ih ih' => simp only [ren, eval, ih f ρ h, ih' f ρ h]
  | image d x S g ih ih' => simp only [ren, eval, ih f ρ h, ih' f ρ h]
  | mapForeach x S g ih ih' => simp only [ren, eval, ih f ρ h, ih' f ρ h]
  | all d x S g ih ih' => simp only [ren, eval, ih f ρ h, ih' f ρ h]

theorem CTm.eval_upL {Γ : Ctx} {Δ : List CSrt} (ρ : CEnv Δ) {u : CSrt} (σ : State C Γ)
    (v : u.Den) {s : CSrt} (t : CTm C Γ Δ s) : (t.upL (u := u)).eval (Δ := u :: Δ) (v, ρ) σ = t.eval ρ σ :=
  eval_ren (Δ' := u :: Δ) .there ρ (v, ρ) (fun _ => rfl) σ t

/-! ### Derived conditions -/

section Derived

variable {Γ : Ctx} {Δ : List CSrt}

/-- A condition that always holds. -/
abbrev CTm.tt : CTm C Γ Δ (.val .bool) := .app0 (.bool true)
/-- A condition that never holds. -/
abbrev CTm.ff : CTm C Γ Δ (.val .bool) := .app0 (.bool false)
def CTm.not (a : CTm C Γ Δ (.val .bool)) : CTm C Γ Δ (.val .bool) := .ite a .ff .tt
/-- `a ∧ b`: `b` is not read where `a` fails. -/
def CTm.and (a b : CTm C Γ Δ (.val .bool)) : CTm C Γ Δ (.val .bool) := .ite a b .ff
/-- `a ∨ b`: `b` is not read where `a` holds. -/
def CTm.or (a b : CTm C Γ Δ (.val .bool)) : CTm C Γ Δ (.val .bool) := .ite a .tt b
/-- `a → b`: `b` is not read where `a` fails. -/
def CTm.imp (a b : CTm C Γ Δ (.val .bool)) : CTm C Γ Δ (.val .bool) := .ite a b .tt
/-- `∃ x ∈ S. g`. -/
def CTm.ex {s : CSrt} {p : PrimTy} (d : Dom s p) (x : Var) (S : CTm C Γ Δ s)
    (g : CTm C (.val p :: Γ) Δ (.val .bool)) : CTm C Γ Δ (.val .bool) := .not (.all d x S g.not)

/-- A sequence display `[t₁, …, tₙ]`. -/
def CTm.seqLit {p : PrimTy} : List (CTm C Γ Δ (.val p)) → CTm C Γ Δ (.seq p)
  | [] => .app0 .seqEmpty
  | t :: ts => .app2 .seqConcat (.app1 .seqSingleton t) (.seqLit ts)

/-- A set display `{t₁, …, tₙ}`. -/
def CTm.setLit {p : PrimTy} (ts : List (CTm C Γ Δ (.val p))) : CTm C Γ Δ (.set p) :=
  .app1 (.setOf .seq) (.seqLit ts)

end Derived

/-! ## Formulas -/

/-- A specification over collections. -/
inductive CFml (C : Contract) : Ctx → List CSrt → Type where
  /-- A formula of the calculus, at its own meaning (`Solidity.holds`). -/
  | base {Γ : Ctx} {Δ : List CSrt} (φ : Fml C Γ) : CFml C Γ Δ
  /-- The condition `t` is defined and holds. -/
  | holds {Γ : Ctx} {Δ : List CSrt} (t : CTm C Γ Δ (.val .bool)) : CFml C Γ Δ
  /-- `wd(t)`: `t` is defined. -/
  | wd {Γ : Ctx} {Δ : List CSrt} {s : CSrt} (t : CTm C Γ Δ s) : CFml C Γ Δ
  | not {Γ : Ctx} {Δ : List CSrt} (φ : CFml C Γ Δ) : CFml C Γ Δ
  | and {Γ : Ctx} {Δ : List CSrt} (φ ψ : CFml C Γ Δ) : CFml C Γ Δ
  | imp {Γ : Ctx} {Δ : List CSrt} (φ ψ : CFml C Γ Δ) : CFml C Γ Δ
  /-- `∀ p x; φ` over every value of a primitive type. -/
  | all {Γ : Ctx} {Δ : List CSrt} (x : Var) (p : PrimTy) (φ : CFml C (.val p :: Γ) Δ) : CFml C Γ Δ
  /-- `φ` for every value of a logical variable: an integer, a collection. -/
  | allL {Γ : Ctx} {Δ : List CSrt} (s : CSrt) (φ : CFml C Γ (s :: Δ)) : CFml C Γ Δ
  /-- `let t in φ`: `t` is defined, and `φ` holds of its value, which no later
  statement changes (Dafny's ghost variable). -/
  | letL {Γ : Ctx} {Δ : List CSrt} {s : CSrt} (t : CTm C Γ Δ s) (φ : CFml C Γ (s :: Δ)) :
      CFml C Γ Δ
  /-- `⟨[ P ]⟩ φ`, read as `Fml.modal` is (`Modality.afterRunTR`). -/
  | modal {Γ Γ' : Ctx} {Δ : List CSrt} (m : Modality) (P : Prog C Γ Γ') (φ : CFml C Γ' Δ) :
      CFml C Γ Δ

/-- **Whether `φ` holds** in the state `σ`, for the values `ρ` of the logical
variables. -/
def CFml.sat : {Γ : Ctx} → {Δ : List CSrt} → CFml C Γ Δ → State C Γ → CEnv Δ → Prop
  | _, _, .base φ, σ, _ => Solidity.holds σ φ
  | _, _, .holds t, σ, ρ => t.eval ρ σ = some (true : Bool)
  | _, _, .wd t, σ, ρ => (t.eval ρ σ).isSome = true
  | _, _, .not φ, σ, ρ => ¬ φ.sat σ ρ
  | _, _, .and φ ψ, σ, ρ => φ.sat σ ρ ∧ ψ.sat σ ρ
  | _, _, .imp φ ψ, σ, ρ => φ.sat σ ρ → ψ.sat σ ρ
  | _, _, .all _ p φ, σ, ρ => ∀ v : p.Denote, φ.sat (σ.push (t := .val p) v) ρ
  | _, _, .allL s φ, σ, ρ => ∀ v : s.Den, φ.sat σ (v, ρ)
  | _, _, .letL t φ, σ, ρ => ∃ v, t.eval ρ σ = some v ∧ φ.sat σ (v, ρ)
  | _, _, .modal m P φ, σ, ρ => m.afterRunTR (fun o => φ.sat o.st ρ) (Prog.run σ P)

/-- `φ` holds in every state. -/
def CFml.Valid (φ : CFml C [] []) : Prop := ∀ σ : State C [], φ.sat σ ()

/-- `∃ p x; φ`. -/
def CFml.ex {Γ : Ctx} {Δ : List CSrt} (x : Var) (p : PrimTy) (φ : CFml C (.val p :: Γ) Δ) :
    CFml C Γ Δ := .not (.all x p (.not φ))

/-! ## Rules -/

/-- `a ⇝ b`, a term rule: wherever `a` is defined, `b` is, with the same value.
Where `a` is not defined, its `wd` rule says so. -/
def TRule {Γ : Ctx} {Δ : List CSrt} {s : CSrt} (a b : CTm C Γ Δ s) : Prop :=
  ∀ (σ : State C Γ) (ρ : CEnv Δ) (x : s.Den), a.eval ρ σ = some x → b.eval ρ σ = some x

/-- `φ ⇝ ψ`, a formula rule: the two hold in the same states. -/
def FRule {Γ : Ctx} {Δ : List CSrt} (φ ψ : CFml C Γ Δ) : Prop :=
  ∀ (σ : State C Γ) (ρ : CEnv Δ), φ.sat σ ρ ↔ ψ.sat σ ρ

/-- A term rule rewrites a condition that is defined. -/
theorem TRule.holds {Γ : Ctx} {Δ : List CSrt} {a b : CTm C Γ Δ (.val .bool)} (h : TRule a b)
    {σ : State C Γ} {ρ : CEnv Δ} (hd : (CFml.wd a).sat σ ρ) :
    (CFml.holds a).sat σ ρ ↔ (CFml.holds b).sat σ ρ := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hd
  show a.eval ρ σ = _ ↔ b.eval ρ σ = _
  rw [hx, h σ ρ x hx]

end Solidity.SpecCollections
