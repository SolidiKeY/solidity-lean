import Solidity.Calculus.FunContract

/-!
# Named specification predicates: definitions, calls, substitution

Dafny's `predicate P(x)`, `twostate predicate P(x)` and `opaque`/`reveal`
as a layer over the formulas of `Calculus/Fml.lean` (Lean only: solkey has
no user-defined predicate; the shape is KeY's observer symbol, whose heaps
are explicit arguments).

* `Form C Γ`: first-order specifications with a constructor `call` for a
  predicate call.  The call carries its definition's body, so a definition
  uses only predicates built before it: recursion cannot be written.
* `Pred C ps`: a definition with the typed parameters `ps`.  Its body reads
  the parameters and the current state; a two-state predicate (`Pred₂`) also
  has the snapshots `\old` reads (`Olds`) as its first two parameters.
* `Binding C Γ Δ`: what a call binds: the storage and the ledger its body
  reads as current, and one argument per parameter.  It is also the
  substitution `inst` applies, so a call under a substitution stays a call.
* `Form.toFml`: the core formula, every call unfolded.
-/

namespace Solidity.SpecPred

open Solidity

variable {C : Contract} {Γ Δ Θ : Ctx}

/-! ## Arguments -/

/-- An argument for a parameter of type `t`, read in `Γ`: a term of its
sort.  A ledger has no terms: it is the current one or a snapshot in scope. -/
inductive Arg (C : Contract) (Γ : Ctx) : LTy → Type where
  | val {p : PrimTy} (t : Tm C Γ (.val p)) : Arg C Γ (.val p)
  | path {R : RefTy} (p : Tm C Γ (.path (.ref R))) : Arg C Γ (.alias R)
  | mref {R : RefTy} (i : Tm C Γ (.ident R)) : Arg C Γ (.mem R)
  | store (s : Tm C Γ .st) : Arg C Γ .old
  /-- The current ledger, `net`. -/
  | net : Arg C Γ .oldNet
  /-- A ledger snapshot in scope, `oldNet`. -/
  | oldNet (i : Idx Γ .oldNet) : Arg C Γ .oldNet
  | int (t : Tm C Γ .kint) : Arg C Γ .kint

namespace Arg

/-- The local `i` as an argument. -/
def var : {t : LTy} → Idx Γ t → Arg C Γ t
  | .val _, i => .val (.pvV i)
  | .alias _, i => .path (.pvP i)
  | .mem _, i => .mref (.pvI i)
  | .old, i => .store (.pvS i)
  | .oldNet, i => .oldNet i
  | .kint, i => .int (.pvZ i)

/-- The argument read with more locals around it. -/
def wk (h : Thin Γ Δ) : {t : LTy} → Arg C Γ t → Arg C Δ t
  | _, .val t => .val (t.wk h)
  | _, .path p => .path (p.wk h)
  | _, .mref i => .mref (i.wk h)
  | _, .store s => .store (s.wk h)
  | _, .net => .net
  | _, .oldNet i => .oldNet (i.wk h)
  | _, .int t => .int (t.wk h)

def tmV {p : PrimTy} : Arg C Γ (.val p) → Tm C Γ (.val p) | .val t => t
def tmP {R : RefTy} : Arg C Γ (.alias R) → Tm C Γ (.path (.ref R)) | .path p => p
def tmI {R : RefTy} : Arg C Γ (.mem R) → Tm C Γ (.ident R) | .mref i => i
def tmS : Arg C Γ .old → Tm C Γ .st | .store s => s
def tmZ : Arg C Γ .kint → Tm C Γ .kint | .int t => t

/-- `net(a)` on the ledger an argument names. -/
def netAt : Arg C Γ .oldNet → Tm C Γ (.val .uint) → Tm C Γ .kint
  | .net, a => .app1 .net a
  | .oldNet i, a => .netOf i a

end Arg

/-- One argument per parameter. -/
inductive ArgList (C : Contract) (Γ : Ctx) : Ctx → Type where
  | nil : ArgList C Γ []
  | cons {t : LTy} {ps : Ctx} (a : Arg C Γ t) (as : ArgList C Γ ps) : ArgList C Γ (t :: ps)

namespace ArgList

/-- The argument of a parameter. -/
def get : {ps : Ctx} → {t : LTy} → ArgList C Γ ps → Idx ps t → Arg C Γ t
  | _, _, .cons a _, .here => a
  | _, _, .cons _ as, .there i => as.get i

def map (f : {t : LTy} → Arg C Γ t → Arg C Δ t) : {ps : Ctx} → ArgList C Γ ps → ArgList C Δ ps
  | _, .nil => .nil
  | _, .cons a as => .cons (f a) (as.map f)

/-- Every local of `Γ`, as itself. -/
def vars : (Γ : Ctx) → ArgList C Γ Γ
  | [] => .nil
  | _ :: Γ => .cons (.var .here) ((vars Γ).map (Arg.wk (.drop .refl)))

/-- The arguments of `ps` in front of those of `qs`. -/
def append : {ps qs : Ctx} → ArgList C Γ ps → ArgList C Γ qs → ArgList C Γ (ps ++ qs)
  | _, _, .nil, bs => bs
  | _, _, .cons a as, bs => .cons a (as.append bs)

end ArgList

/-- What a call binds, read in `Γ`: the storage `st` and the ledger `net` the
body reads as current, and its arguments.  The rest of the state (memory,
the contract's balance, the transaction) is the caller's, as under `\old`. -/
structure Binding (C : Contract) (Γ Δ : Ctx) where
  st : Tm C Γ .st := .app0 .storage
  net : Arg C Γ .oldNet := .net
  args : ArgList C Γ Δ

/-! ## Substitution in terms -/

/-- The next slot of the array at `p` in the storage `S`: `p[p.length]`,
which reads the current storage, written with `S` where that is another. -/
def nextAt {E : Ty} : Tm C Γ .st → Tm C Γ (.path (.ref (.array E))) → Tm C Γ (.path E)
  | .app0 .storage, p => .app1 .next p
  | S, p => .app2 .nextIn S p

/-- `p[i]`, its bound read in `S`. -/
def indexAt {R : RefTy} {k : PrimTy} {V : Ty} (it : IndexTy R k V) :
    Tm C Γ .st → Tm C Γ (.path (.ref R)) → Tm C Γ (.val k) → Tm C Γ (.path V)
  | .app0 .storage, p, i => .app2 (.at it) p i
  | S, p, i => .app3 (.atIn it) S p i

/-- A constant, `storage` the bound one. -/
def inst0 (θ : Binding C Γ Δ) {s : Srt} : Op0 C s → Tm C Γ s
  | .storage => θ.st
  | o => .app0 o

/-- A unary symbol applied, what reads the storage or the ledger reading the
bound one. -/
def inst1 (θ : Binding C Γ Δ) {a s : Srt} : Op1 C a s → Tm C Γ a → Tm C Γ s
  | .net, x => θ.net.netAt x
  | .next, x => nextAt θ.st x
  | o, x => .app1 o x

/-- A binary symbol applied, an index checked in the bound storage. -/
def inst2 (θ : Binding C Γ Δ) {a b s : Srt} : Op2 C a b s → Tm C Γ a → Tm C Γ b → Tm C Γ s
  | .at it, x, y => indexAt it θ.st x y
  | o, x, y => .app2 o x y

/-- **A term under a binding**: its locals the arguments, its storage and
ledger the bound ones, all at once. -/
def instTm (θ : Binding C Γ Δ) : {s : Srt} → Tm C Δ s → Tm C Γ s
  | _, .pvV i => (θ.args.get i).tmV
  | _, .pvP i => (θ.args.get i).tmP
  | _, .pvS i => (θ.args.get i).tmS
  | _, .pvI i => (θ.args.get i).tmI
  | _, .netOf i a => (θ.args.get i).netAt (instTm θ a)
  | _, .app0 o => inst0 θ o
  | _, .app1 o x => inst1 θ o (instTm θ x)
  | _, .app2 o x y => inst2 θ o (instTm θ x) (instTm θ y)
  | _, .app3 o x y z => .app3 o (instTm θ x) (instTm θ y) (instTm θ z)
  | _, .pvZ i => (θ.args.get i).tmZ

/-- An argument under a binding. -/
def Arg.inst (θ : Binding C Γ Δ) : {t : LTy} → Arg C Δ t → Arg C Γ t
  | _, .val t => .val (instTm θ t)
  | _, .path p => .path (instTm θ p)
  | _, .mref i => .mref (instTm θ i)
  | _, .store s => .store (instTm θ s)
  | _, .net => θ.net
  | _, .oldNet i => θ.args.get i
  | _, .int t => .int (instTm θ t)

namespace Binding

/-- The state as it is, every local itself. -/
def id (Γ : Ctx) : Binding C Γ Γ := { args := .vars Γ }

/-- `\old` as a binding: the snapshots as storage and ledger, every local
itself.  `\old(φ)` is `φ.inst (.old s n)`. -/
def old (s : Idx Γ .old) (n : Idx Γ .oldNet) : Binding C Γ Γ := ⟨.pvS s, .oldNet n, .vars Γ⟩

/-- `κ` read under `θ`. -/
def comp (κ : Binding C Δ Θ) (θ : Binding C Γ Δ) : Binding C Γ Θ :=
  ⟨instTm θ κ.st, κ.net.inst θ, κ.args.map (Arg.inst θ)⟩

/-- `θ` under a binder: the bound local itself, the rest shifted past it, so
no argument is captured. -/
def lift {t : LTy} (θ : Binding C Γ Δ) : Binding C (t :: Γ) (t :: Δ) :=
  ⟨θ.st.wk (.drop .refl), θ.net.wk (.drop .refl),
    .cons (.var .here) (θ.args.map (Arg.wk (.drop .refl)))⟩

end Binding

/-! ## Specifications with predicate calls -/

/-- A first-order specification read in `Γ`, with calls of predicates.  A
call holds its definition's body, so definitions are not recursive. -/
inductive Form (C : Contract) : Ctx → Type where
  | tt {Γ : Ctx} : Form C Γ
  | eq {Γ : Ctx} {p : PrimTy} (a b : Tm C Γ (.val p)) : Form C Γ
  | wellFormed {Γ : Ctx} (s : Tm C Γ .st) : Form C Γ
  | not {Γ : Ctx} (φ : Form C Γ) : Form C Γ
  | and {Γ : Ctx} (φ ψ : Form C Γ) : Form C Γ
  | imp {Γ : Ctx} (φ ψ : Form C Γ) : Form C Γ
  | all {Γ : Ctx} (x : Var) (p : PrimTy) (φ : Form C (.val p :: Γ)) : Form C Γ
  /-- `P(args)`, closed. -/
  | call {Γ ps : Ctx} (name : String) (body : Form C ps) (θ : Binding C Γ ps) : Form C Γ

namespace Form

/-- A specification under a binding; a call stays a call. -/
def inst : {Γ Δ : Ctx} → Binding C Γ Δ → Form C Δ → Form C Γ
  | _, _, _, .tt => .tt
  | _, _, θ, .eq a b => .eq (instTm θ a) (instTm θ b)
  | _, _, θ, .wellFormed s => .wellFormed (instTm θ s)
  | _, _, θ, .not φ => .not (φ.inst θ)
  | _, _, θ, .and φ ψ => .and (φ.inst θ) (ψ.inst θ)
  | _, _, θ, .imp φ ψ => .imp (φ.inst θ) (ψ.inst θ)
  | _, _, θ, .all x p φ => .all x p (φ.inst θ.lift)
  | _, _, θ, .call n b κ => .call n b (κ.comp θ)

/-- The core formula of a specification under a binding, every call replaced
by its body at the call's binding. -/
def expand : {Δ : Ctx} → Form C Δ → {Γ : Ctx} → Binding C Γ Δ → Fml C Γ
  | _, .tt, _, _ => .tt
  | _, .eq a b, _, θ => .eq (instTm θ a) (instTm θ b)
  | _, .wellFormed s, _, θ => .wellFormed (instTm θ s)
  | _, .not φ, _, θ => .not (φ.expand θ)
  | _, .and φ ψ, _, θ => .and (φ.expand θ) (ψ.expand θ)
  | _, .imp φ ψ, _, θ => .imp (φ.expand θ) (ψ.expand θ)
  | _, .all x p φ, _, θ => .all x p (φ.expand θ.lift)
  | _, .call _ b κ, _, θ => b.expand (κ.comp θ)

/-- **The core formula of a specification**: no call is left. -/
def toFml (φ : Form C Γ) : Fml C Γ := φ.expand (.id Γ)

end Form

/-! ## Definitions -/

/-- `predicate name(ps) { body }`. -/
structure Pred (C : Contract) (ps : Ctx) where
  name : String
  body : Form C ps

/-- `twostate predicate name(ps) { body }`: the snapshots `\old` reads are its
first two parameters, `Olds` as in a contract's `ensures`. -/
abbrev Pred₂ (C : Contract) (ps : Ctx) := Pred C (Olds ++ ps)

/-- A state a call names: a storage and a ledger.  Memory, the contract's
balance and `msg` are the caller's in either state. -/
structure At (C : Contract) (Γ : Ctx) where
  st : Tm C Γ .st
  net : Arg C Γ .oldNet

/-- The current state. -/
def At.now : At C Γ := ⟨.app0 .storage, .net⟩

/-- The snapshots in scope, what `\old` reads. -/
def At.old (s : Idx Γ .old) (n : Idx Γ .oldNet) : At C Γ := ⟨.pvS s, .oldNet n⟩

namespace Pred

variable {ps : Ctx}

/-- `P(args)`, closed. -/
def call (P : Pred C ps) (θ : Binding C Γ ps) : Form C Γ := .call P.name P.body θ

/-- `P(args)` one step unfolded: the body with the arguments in it, the calls
in the body still closed. -/
def unfold (P : Pred C ps) (θ : Binding C Γ ps) : Form C Γ := P.body.inst θ

/-- `P(args)` with the body read in the state `a`, the arguments in the
caller's: at `.old s n`, `P(total)` compares today's `total` with the old
state.  `\old(P(args))`, old arguments too, is
`(P.call { args }).inst (.old s n)`. -/
def callAt (P : Pred C ps) (a : At C Γ) (args : ArgList C Γ ps) : Form C Γ :=
  P.call ⟨a.st, a.net, args⟩

/-- A two-state call: in the body `\old` reads the storage and ledger `pre`,
the rest `cur`.  The arguments are read in the caller's state. -/
def call₂ (P : Pred₂ C ps) (pre cur : At C Γ) (args : ArgList C Γ ps) : Form C Γ :=
  P.call ⟨cur.st, cur.net, .cons pre.net (.cons (.store pre.st) args)⟩

end Pred

/-! ## Positions -/

/-- A position in a specification: `fill` puts a `Form C Δ` there. -/
inductive Ctxt (C : Contract) (Δ : Ctx) : Ctx → Type where
  | here : Ctxt C Δ Δ
  | not {Γ : Ctx} (K : Ctxt C Δ Γ) : Ctxt C Δ Γ
  | andL {Γ : Ctx} (K : Ctxt C Δ Γ) (ψ : Form C Γ) : Ctxt C Δ Γ
  | andR {Γ : Ctx} (φ : Form C Γ) (K : Ctxt C Δ Γ) : Ctxt C Δ Γ
  | impL {Γ : Ctx} (K : Ctxt C Δ Γ) (ψ : Form C Γ) : Ctxt C Δ Γ
  | impR {Γ : Ctx} (φ : Form C Γ) (K : Ctxt C Δ Γ) : Ctxt C Δ Γ
  | all {Γ : Ctx} (x : Var) (p : PrimTy) (K : Ctxt C Δ (.val p :: Γ)) : Ctxt C Δ Γ

def Ctxt.fill (φ : Form C Δ) : {Γ : Ctx} → Ctxt C Δ Γ → Form C Γ
  | _, .here => φ
  | _, .not K => .not (K.fill φ)
  | _, .andL K ψ => .and (K.fill φ) ψ
  | _, .andR ψ K => .and ψ (K.fill φ)
  | _, .impL K ψ => .imp (K.fill φ) ψ
  | _, .impR ψ K => .imp ψ (K.fill φ)
  | _, .all x p K => .all x p (K.fill φ)

/-- A position in a core formula, under programs and updates too. -/
inductive FCtxt (C : Contract) (Δ : Ctx) : Ctx → Type where
  | here : FCtxt C Δ Δ
  | not {Γ : Ctx} (K : FCtxt C Δ Γ) : FCtxt C Δ Γ
  | andL {Γ : Ctx} (K : FCtxt C Δ Γ) (ψ : Fml C Γ) : FCtxt C Δ Γ
  | andR {Γ : Ctx} (φ : Fml C Γ) (K : FCtxt C Δ Γ) : FCtxt C Δ Γ
  | impL {Γ : Ctx} (K : FCtxt C Δ Γ) (ψ : Fml C Γ) : FCtxt C Δ Γ
  | impR {Γ : Ctx} (φ : Fml C Γ) (K : FCtxt C Δ Γ) : FCtxt C Δ Γ
  | upd {Γ Γ' : Ctx} (m : Modality) (U : Upd C Γ Γ') (K : FCtxt C Δ Γ') : FCtxt C Δ Γ
  | modal {Γ Γ₁ Γ₀ : Ctx} (m : Modality) (P : Prog C Γ Γ₁) (κ : Frames C Γ₁ Γ₀)
      (K : FCtxt C Δ Γ₀) : FCtxt C Δ Γ
  | havoc {Γ : Ctx} (K : FCtxt C Δ Γ) : FCtxt C Δ Γ
  | all {Γ : Ctx} (x : Var) (p : PrimTy) (K : FCtxt C Δ (.val p :: Γ)) : FCtxt C Δ Γ
  | bind {Γ : Ctx} (m : Modality) (x : Var) (t : LTy) (K : FCtxt C Δ (t :: Γ)) : FCtxt C Δ Γ
  | anon {Γ : Ctx} (xs : List ((t : LTy) × Idx Γ t)) (K : FCtxt C Δ Γ) : FCtxt C Δ Γ
  | allocAll {Γ : Ctx} (x : Var) (R : RefTy) (K : FCtxt C Δ (.mem R :: Γ)) : FCtxt C Δ Γ
  | grow {Γ : Ctx} (K : FCtxt C Δ Γ) : FCtxt C Δ Γ

def FCtxt.fill (φ : Fml C Δ) : {Γ : Ctx} → FCtxt C Δ Γ → Fml C Γ
  | _, .here => φ
  | _, .not K => .not (K.fill φ)
  | _, .andL K ψ => .and (K.fill φ) ψ
  | _, .andR ψ K => .and ψ (K.fill φ)
  | _, .impL K ψ => .imp (K.fill φ) ψ
  | _, .impR ψ K => .imp ψ (K.fill φ)
  | _, .upd m U K => .upd m U (K.fill φ)
  | _, .modal m P κ K => .modal m P κ (K.fill φ)
  | _, .havoc K => .havoc (K.fill φ)
  | _, .all x p K => .all x p (K.fill φ)
  | _, .bind m x t K => .bind m x t (K.fill φ)
  | _, .anon xs K => .anon xs (K.fill φ)
  | _, .allocAll x R K => .allocAll x R (K.fill φ)
  | _, .grow K => .grow (K.fill φ)

end Solidity.SpecPred
