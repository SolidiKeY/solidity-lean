import Lean.Expr
import Init.Data.Array.Find
import Solidity.Semantics.Run
import Solidity.Evm.Machine
import Std.Data.DHashMap.Lemmas

/-!
# Checked compiled-twin migration, version 2

An additive producer/consumer protocol for the 28 frozen `implemented_by`
pairs without a kernel link in the trust baseline at commit `b3a3a92b887d`
(`scripts/trust/trust-implemented-by-baseline.json`): 21
interpreter sites, five memo/frame sites and two loop sites. Frozen v1 —
every original declaration, its compiled twin and the trust-surface pins — is
unchanged; nothing here is an `implemented_by` override.

Two kinds of evidence are kept apart.

* **Kernel equality for the original pair** (`Claim.original`) would identify
  a frozen logical declaration with its compiled twin. None is proved: an
  `unsafe` twin cannot even be named in a theorem, and the two loop twins
  (`runImpl'`, the `partial` `loopImpl`) have no proof. Its only source is a
  fresh trust extraction (`links`). This protocol produces no original claim,
  and its consumer refuses one by construction (`no_upgrade`).
* **A checked v2 consumer migration** (`Claim.migration r`) names a safe
  replacement (`Route.replacement`) whose logical and compiled readings are
  one declaration or are kernel-equal, together with the route's consumer
  guarantee (`Route.Guarantee`). The v1 equality gap of the original pair is
  left open: the migration preserves the audit obligation rather than
  discharging it.

Each obligation is keyed by its exact logical and compiled declaration names
(`Pair`). `routeOf` is the authoritative assignment; `produce` issues evidence
only along it and `consume` accepts evidence only for the exact pair and
route it was produced for (`consume_sound`). Unsupported pairs — the 21
interpreter sites — stay open (`produce_eq_none_iff`). The examples module
binds the 9 explicit pairs exactly (both names exist; `implemented_by`
is the twin). Lean renumbers the 19 generated bridges per elaboration, so
there only their stems and counts are checked against the build; their exact
names are fixed by the baseline digest and the audit's trust extraction.

What remains a parent obligation is listed per route in `Route.parentObligation`:
moving a production consumer onto its replacement (quoters, callee memo,
recursive frames, loop runners) and the original pairs' v1 equality.
-/

namespace Solidity.TrustSurface.CompiledTwinMigrationV2

/-! ## Typed replacements for the callee memo and recursive frames

QMemo routes reuse `Syntax/QuoteMemoV2.lean`, loop routes the frozen loops'
safe iteration functions. The callee memo and recursive frame have no safe
replacement elsewhere, so minimal generic forms live here, unused by
production consumers. A certified memo stores, at each key, the value of one
fixed function there, so a hit is the uncached computation. It replaces
`CallMemo.body?`/`setBody`, whose v1 compiled reading compares contract
pointers and casts. -/
namespace TypedBodyMemo

variable {Key : Type} [BEq Key] [Hashable Key] [LawfulBEq Key] {β : Type}

/-- A value together with its certificate; the certificate is erased. -/
abbrev Result (f : Key → β) (key : Key) := { v : β // v = f key }

/-- One fixed interpretation `f` of keys for the memo's lifetime. -/
abbrev Cache (f : Key → β) := Std.DHashMap Key (Result f)

/-- Read back a stored value (`CallMemo.body?`'s replacement). -/
def read {f : Key → β} (key : Key) (memo : Cache f) : Option (Result f key) :=
  memo.get? key

/-- Record a certified value (`CallMemo.setBody`'s replacement). -/
def write {f : Key → β} (key : Key) (r : Result f key) (memo : Cache f) : Cache f :=
  memo.insert key r

/-- Memoize one call of `f`, preserving the whole memo on a hit. -/
def memoWith (f : Key → β) (key : Key) (memo : Cache f) : β × Cache f :=
  match read key memo with
  | some r => (r.val, memo)
  | none => (f key, write key ⟨f key, rfl⟩ memo)

theorem read_write (f : Key → β) (key : Key) (r : Result f key) (memo : Cache f) :
    read key (write key r memo) = some r :=
  Std.DHashMap.get?_insert_self

theorem read_write_ne (f : Key → β) {key key' : Key} (h : (key == key') = false)
    (r : Result f key) (memo : Cache f) :
    read key' (write key r memo) = read key' memo := by
  simp only [read, write, Std.DHashMap.get?_insert, h, Bool.false_eq_true, dite_false]

theorem memoWith_value (f : Key → β) (key : Key) (memo : Cache f) :
    (memoWith f key memo).1 = f key := by
  unfold memoWith
  cases read key memo with
  | none => rfl
  | some r => exact r.property

end TypedBodyMemo

/-! A recursive frame's thunk retained at its index. Replaces `RecThunk.get`,
whose v1 compiled reading casts a thunk to the requested contract and frame:
here a mismatched index reads `none`, and no cast is performed. -/
namespace TypedFrame

variable {I : Type} [DecidableEq I] {T : I → Type}

/-- The thunk at index `i`, if it was made there. -/
def get (r : (i : I) × T i) (i : I) : Option (T i) :=
  if h : r.1 = i then some (h ▸ r.2) else none

theorem get_self (i : I) (t : T i) : get ⟨i, t⟩ i = some t := by
  simp only [get, dite_true]

theorem eq_of_get {r : (i : I) × T i} {i : I} {t : T i} (h : get r i = some t) :
    r = ⟨i, t⟩ := by
  obtain ⟨j, s⟩ := r
  unfold get at h
  split at h
  · rename_i hj
    subst hj
    cases h
    rfl
  · cases h

end TypedFrame

/-! ## Pairs, routes and claims -/

/-- An obligation's key: the exact logical declaration and its compiled twin. -/
structure Pair where
  logical : Lean.Name
  compiled : Lean.Name
  deriving DecidableEq, Repr

/-- Site families: generated or explicit interpreter calls, memo/frame state
casts, and partial loops. `label` is the audit's literal spelling. -/
inductive Family where
  | interpreter | memoFrame | loop
  deriving DecidableEq, Repr

/-- The literal CIFIX label of a family. -/
def Family.label : Family → String
  | .interpreter => "interpreter"
  | .memoFrame => "memo/frame"
  | .loop => "loop"

/-- The checked v2 migration routes, one per memo/frame or loop pair. -/
inductive Route where
  | quoteRead | quoteWrite | bodyRead | bodyWrite | frame | typedLoop | machineLoop
  deriving DecidableEq, Repr

/-- What a v2 consumer of the route may rely on, as kernel statements about the
replacement. None mentions a v1 compiled twin. The memo and frame guarantees
are representation laws (several hold largely by typing); they say nothing
about the v1 consumers, whose correctness is `Route.parentObligation`. -/
def Route.Guarantee : Route → Prop
  | .quoteRead =>
    (∀ (Body : Type) (m : Type → Type) [Monad m] [MonadStateOf (QMemoV2 Body) m]
      (sameBody : Body → Body → Bool) (body : Body) (hs : List Name) (k : Lean.Expr),
      (QMemoV2.find sameBody body hs k : m (Option Lean.Expr)) =
        QMemoV2.findImpl sameBody body hs k) ∧
    ∀ (Key : Type) [BEq Key] [Hashable Key] [LawfulBEq Key] (quote : Key → Lean.Expr)
      (key : Key) (memo : QMemoV2.Certified.Cache quote),
      (QMemoV2.Certified.quoteWith quote key memo).1 = quote key
  | .quoteWrite =>
    ∀ (Body : Type) (m : Type → Type) [Monad m] [MonadStateOf (QMemoV2 Body) m]
      (body : Body) (hs : List Name) (k e : Lean.Expr),
      (QMemoV2.add body hs k e : m Unit) = QMemoV2.addImpl body hs k e
  | .bodyRead =>
    ∀ (Key β : Type) [BEq Key] [Hashable Key] [LawfulBEq Key] (f : Key → β)
      (key : Key) (memo : TypedBodyMemo.Cache f),
      (TypedBodyMemo.memoWith f key memo).1 = f key ∧
        ∀ r, TypedBodyMemo.read key memo = some r → r.val = f key
  | .bodyWrite =>
    ∀ (Key β : Type) [BEq Key] [Hashable Key] [LawfulBEq Key] (f : Key → β)
      (key : Key) (r : TypedBodyMemo.Result f key) (memo : TypedBodyMemo.Cache f),
      TypedBodyMemo.read key (TypedBodyMemo.write key r memo) = some r ∧
        ∀ key', (key == key') = false →
          TypedBodyMemo.read key' (TypedBodyMemo.write key r memo) =
            TypedBodyMemo.read key' memo
  | .frame =>
    ∀ (I : Type) [DecidableEq I] (T : I → Type) (r : (i : I) × T i) (i : I) (t : T i),
      TypedFrame.get ⟨i, t⟩ i = some t ∧ (TypedFrame.get r i = some t → r = ⟨i, t⟩)
  | .typedLoop =>
    ∀ (α : Type) (body : α → TRes α) (c : α → TRes Bool) (n : Nat) (σ : α) (r : TRes α),
      TLoop.iterN body c n σ = .inr r → TLoop.run body c σ = r
  | .machineLoop =>
    ∀ (rc rb : Evm.Machine → Evm.Out) (n : Nat) (m : Evm.Machine) (r : Evm.Out),
      Evm.loopIterN rc rb n m = .inr r → Evm.loopRun rc rb m = r

/-- Every route's guarantee, proved from its replacement. -/
theorem Route.proof : (r : Route) → r.Guarantee
  | .quoteRead => ⟨fun _ _ _ _ => QMemoV2.find_eq_findImpl,
      fun _ _ _ _ => QMemoV2.Certified.quoteWith_value⟩
  | .quoteWrite => fun _ _ _ _ => QMemoV2.add_eq_addImpl
  | .bodyRead => fun _ _ _ _ _ f key memo =>
    ⟨TypedBodyMemo.memoWith_value f key memo, fun r _ => r.property⟩
  | .bodyWrite => fun _ _ _ _ _ f key r memo =>
    ⟨TypedBodyMemo.read_write f key r memo,
      fun _ h => TypedBodyMemo.read_write_ne f h r memo⟩
  | .frame => fun _ _ _ _ i t => ⟨TypedFrame.get_self i t, TypedFrame.eq_of_get⟩
  | .typedLoop => fun _ _ _ _ _ _ => TLoop.run_of_iterN
  | .machineLoop => fun _ _ _ _ _ => Evm.loopRun_of_iterN

/-- The replacement's logical and compiled declarations. Where they differ,
the route's guarantee includes their kernel equality; where they coincide,
the declaration is safe and has no compiler override. -/
def Route.replacement : Route → Pair
  | .quoteRead => ⟨``QMemoV2.find, ``QMemoV2.findImpl⟩
  | .quoteWrite => ⟨``QMemoV2.add, ``QMemoV2.addImpl⟩
  | .bodyRead => ⟨``TypedBodyMemo.read, ``TypedBodyMemo.read⟩
  | .bodyWrite => ⟨``TypedBodyMemo.write, ``TypedBodyMemo.write⟩
  | .frame => ⟨``TypedFrame.get, ``TypedFrame.get⟩
  | .typedLoop => ⟨``TLoop.iterN, ``TLoop.iterN⟩
  | .machineLoop => ⟨``Evm.loopIterN, ``Evm.loopIterN⟩

/-- What a production consumer still needs before it can use the route. -/
def Route.parentObligation : Route → String
  | .quoteRead | .quoteWrite =>
    "move the quoters onto QMemoV2; body comparator soundness and per-consumer cache validity"
  | .bodyRead | .bodyWrite =>
    "express callee elaboration as a function of its full key; replace CallMemo's consumer"
  | .frame => "carry the contract and frame index in the elaboration scope; replace RecThunk's consumer"
  | .typedLoop => "run TLoop consumers with explicit fuel and treat exhausted fuel as unknown"
  | .machineLoop => "run machine-loop consumers with explicit fuel and treat exhausted fuel as unknown"

/-- A claim about a pair. `original` is v1 kernel equality of the pair itself. -/
inductive Claim where
  | original | migration (r : Route)
  deriving DecidableEq, Repr

/-- What a claim asserts. This protocol has no proof of an original claim. -/
def Claim.Holds : Claim → Prop
  | .original => False
  | .migration r => r.Guarantee

/-- Producer evidence: the exact pair it is for, the claim and its proof. -/
structure Entry where
  pair : Pair
  claim : Claim
  sound : claim.Holds

/-- No evidence can carry a claim of v1 equality. -/
theorem Entry.claim_ne_original (e : Entry) : e.claim ≠ .original := fun h => by
  simpa only [h, Claim.Holds] using e.sound

/-! ## The exact 28-pair inventory -/

/-- The private name `_private.<mod>.0.<n>`. -/
def privateName (mod n : Lean.Name) : Lean.Name :=
  n.components.foldl (fun acc c => match c with
    | .str _ s => .str acc s
    | .num _ k => .num acc k
    | .anonymous => acc) (.num (`_private ++ mod) 0)

/-- The 21 interpreter sites: 19 compiler-generated bridges and the
explicit `evalNames` and `evalQuoteOpt` interpreter calls. All stay open. -/
def interpreterOpen : List Pair := [
  ⟨privateName `Solidity.Calculus.RuleShapes `Solidity.evalNames,
    privateName `Solidity.Calculus.RuleShapes `Solidity.evalNamesImpl⟩,
  ⟨`Solidity.Decide.evalCore.unsafe_impl_3, `Solidity.Decide.evalCore.unsafe_1⟩,
  ⟨`Solidity.Decide.reduceExpr.unsafe_impl_3, `Solidity.Decide.reduceExpr.unsafe_1⟩,
  ⟨`Solidity.DeclarationFacts.elabDeclarationFacts.unsafe_impl_3,
    `Solidity.DeclarationFacts.elabDeclarationFacts.unsafe_1⟩,
  ⟨`Solidity.elabAgainstWith.unsafe_impl_3, `Solidity.elabAgainstWith.unsafe_1⟩,
  ⟨`Solidity.freshName.unsafe_impl_3, `Solidity.freshName.unsafe_1⟩,
  ⟨`Solidity.intOf?.unsafe_impl_3, `Solidity.intOf?.unsafe_1⟩,
  ⟨`Solidity.natOf?.unsafe_impl_5, `Solidity.natOf?.unsafe_3⟩,
  ⟨`Solidity.Seq.goalFits.unsafe_impl_3, `Solidity.Seq.goalFits.unsafe_1⟩,
  ⟨`Solidity.Seq.prove.unsafe_impl_23, `Solidity.Seq.prove.unsafe_21⟩,
  ⟨`Solidity.Symex.normValid.unsafe_impl_3, `Solidity.Symex.normValid.unsafe_1⟩,
  ⟨`Solidity.Symex.normValid.unsafe_impl_6, `Solidity.Symex.normValid.unsafe_4⟩,
  ⟨`Solidity.Tools.certifyLong.unsafe_impl_3, `Solidity.Tools.certifyLong.unsafe_1⟩,
  ⟨`Solidity.Tools.elabCounterexample.unsafe_impl_10, `Solidity.Tools.elabCounterexample.unsafe_8⟩,
  ⟨`Solidity.Tools.elabCounterexample.unsafe_impl_7, `Solidity.Tools.elabCounterexample.unsafe_5⟩,
  ⟨`Solidity.Tools.evalLines.unsafe_impl_3, `Solidity.Tools.evalLines.unsafe_1⟩,
  ⟨`Solidity.Tools.evalSolRefute.unsafe_impl_5, `Solidity.Tools.evalSolRefute.unsafe_3⟩,
  ⟨`Solidity.Tools.evalSolRefute.unsafe_impl_8, `Solidity.Tools.evalSolRefute.unsafe_6⟩,
  ⟨`Solidity.Tools.resolveTarget?.unsafe_impl_3, `Solidity.Tools.resolveTarget?.unsafe_1⟩,
  ⟨`Solidity.Tools.resolveTarget?.unsafe_impl_6, `Solidity.Tools.resolveTarget?.unsafe_4⟩,
  ⟨`Solidity.Walk.evalQuoteOpt, `Solidity.Walk.evalQuoteOptImpl⟩]

/-- The routes of the five memo/frame sites. -/
def memoFrame : List Route := [.quoteRead, .quoteWrite, .bodyRead, .bodyWrite, .frame]

/-- The routes of the two loop sites. -/
def loops : List Route := [.typedLoop, .machineLoop]

/-- The exact frozen pair each route migrates. -/
def Route.pair : Route → Pair
  | .quoteRead => ⟨`Solidity.QMemo.find, `Solidity.QMemo.findImpl⟩
  | .quoteWrite => ⟨`Solidity.QMemo.add, `Solidity.QMemo.addImpl⟩
  | .bodyRead => ⟨`Solidity.CallMemo.body?, `Solidity.CallMemo.bodyImpl?⟩
  | .bodyWrite => ⟨`Solidity.CallMemo.setBody, `Solidity.CallMemo.setBodyImpl⟩
  | .frame => ⟨`Solidity.RecThunk.get,
      privateName `Solidity.Syntax.Elab.Context `Solidity.RecThunk.getImpl⟩
  | .typedLoop => ⟨`Solidity.TLoop.run, `Solidity.TLoop.runImpl'⟩
  | .machineLoop => ⟨`Solidity.Evm.loopRun, `Solidity.Evm.loopImpl⟩

/-- The family of a route's site. -/
def Route.family : Route → Family
  | .typedLoop | .machineLoop => .loop
  | _ => .memoFrame

/-- All seven routes. -/
def routes : List Route := memoFrame ++ loops

/-- The authoritative assignment: the route of an exact pair, if it has one. -/
def routeOf (p : Pair) : Option Route := routes.find? (·.pair == p)

/-- All 28 frozen pairs. -/
def pairs : List Pair := interpreterOpen ++ routes.map Route.pair

/-- The family of a pair, if it is one of the 28. -/
def family (p : Pair) : Option Family :=
  match routeOf p with
  | some r => some r.family
  | none => if interpreterOpen.contains p then some .interpreter else none

/-! ## Producer and consumer -/

/-- **Producer**: evidence for exactly the pairs `routeOf` assigns, along
their route; `none` keeps the pair open. -/
def produce (p : Pair) : Option Entry :=
  match routeOf p with
  | some r => some ⟨p, .migration r, r.proof⟩
  | none => none

/-- The published inventory: every frozen pair with its evidence or `none`. -/
def inventory : List (Pair × Option Entry) := pairs.map fun p => (p, produce p)

/-- **Consumer**: accept a claim for `p` only from evidence produced for that
exact pair and claim, along the pair's assigned route. An original claim is
never accepted. -/
def consume (p : Pair) (c : Claim) (e : Entry) : Bool :=
  e.pair == p && e.claim == c &&
    match c with
    | .original => false
    | .migration r => routeOf p == some r

/-- **Consumer guarantee**: an accepted claim is a migration along the pair's
own route, by evidence for that exact pair, and the route's guarantee holds. -/
theorem consume_sound {p : Pair} {c : Claim} {e : Entry} (h : consume p c e = true) :
    e.pair = p ∧ e.claim = c ∧ ∃ r, c = .migration r ∧ routeOf p = some r ∧ r.Guarantee := by
  simp only [consume, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hp, hc⟩, hr⟩ := h
  refine ⟨hp, hc, ?_⟩
  cases c with
  | original => cases hr
  | migration r =>
    simp only [beq_iff_eq] at hr
    exact ⟨r, rfl, hr, r.proof⟩

/-- **No upgrade**: no evidence is accepted as v1 equality of any pair. -/
theorem no_upgrade (p : Pair) (e : Entry) : consume p .original e = false := by
  simp only [consume, Bool.and_false]

/-- Evidence for another pair is refused. -/
theorem consume_wrong_pair {p : Pair} {c : Claim} {e : Entry} (h : e.pair ≠ p) :
    consume p c e = false := by
  simp only [consume, beq_eq_false_iff_ne.mpr h, Bool.false_and]

/-- The producer's evidence is accepted for its own pair and claim. -/
theorem consume_produce {p : Pair} {e : Entry} (h : produce p = some e) :
    consume p e.claim e = true := by
  unfold produce at h
  split at h
  · rename_i r hr
    cases h
    simp only [consume, hr, beq_self_eq_true, Bool.and_self]
  · cases h

/-- A pair stays open exactly when it has no route. -/
theorem produce_eq_none_iff (p : Pair) : produce p = none ↔ routeOf p = none := by
  unfold produce
  split <;> simp_all

end Solidity.TrustSurface.CompiledTwinMigrationV2
