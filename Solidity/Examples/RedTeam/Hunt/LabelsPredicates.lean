import Solidity.Calculus.LabelledOld.Sound
import Solidity.Calculus.Spec
import Solidity.Calculus.SpecPredicates.TotalUpdates
import Solidity.PredicateSpec.Meaning

/-!
# Hunt: labelled old states and named predicates

One false specification is accepted (6b, `Capture`); the other attacks are refused or refuted.

## Finding: a quantifier captures a parameter spelled with another leading zero (`Capture`)

**Claim.** Two names spelled apart are two variables: `predicate only(uint se1)
{ forall uint se01; se01 == se1 }` says that every `uint` is its argument, so `only(0)` is false.

**Culprit.** `Var.ofName` (`Solidity/AST.lean`) reads `se1` and `se01` as the one variable
`.fresh "se" 1`, since `FreshNames.parse` drops leading zeros. `PredDecl.translate` and
`Clause.form` (`Solidity/PredicateSpec/Translate.lean`) and `SpecExpr.fml`
(`Solidity/Calculus/SurfaceSpec.lean`) compare and look up the spellings but declare the
variables, so nothing sees the clash and the bound one shadows the parameter.

**Witness.** `captured`: the translation of `only(0)` is accepted and valid. `expected`: with the
names `a` and `b` it holds in no state. `clause`: the same happens without predicates. Both
witnesses bind in `SpecExpr.fml`; `Clause.form`'s own quantifier and two parameters of one
declaration are read from the source to have the same pattern, without a witness here. The core
layer of `Calculus/SpecPredicates/` is not at fault (`not_captured`): it has no names.

**Suggested fix.** Let `FreshNames.parse` read only what `FreshNames.name` prints, or refuse in
these translations two different names in scope with the same `Var.ofName`.

## The attacks

1. At the start of a program these are refused: an assertion that reads a label not set yet
   (`read_before`), a label set twice with unmarked statements between (`set_twice`), and a read of
   a label set in an `if`, by an assertion right after it (`set_in_branch`) or by the postcondition
   (`set_in_branch_ens`). For any program where a path misses the label it reads,
   `Labelled.obligation_refused` (`Calculus/LabelledOld/Paths.lean`) gives the refusal. In `again`
   a label is set in an `if` and again after it; the claim that the first capture is read is not
   provable (`set_again`).
2. `\old@here(i)` of a local declared after `here` is `i` itself (`old_local`); in `later`, where
   `i` goes from `0` to `1`, `\old@here(i) == 0` is not provable (`declared_later`).
3. With a label named as the state variable `total`, `total == \old@total(total)` is not provable
   after a write (`state_variable`); a program's label `entry` does not change what `\old` reads
   (`entry_label`). Two labels differ in the name of the storage snapshot and in that of the
   ledger's (`vars_injective`).
4. No predicate's body calls the predicate (`not_recursive`), and no two call each other
   (`not_mutual`). Declarations with a cycle of one or two are refused (`declared`).
5. `calls()`, which reads `owner` through another predicate, is true before `owner = 5` and false
   after it; the call the update moves into reads the storage written and is false too
   (`moved_over_write`). `free()` at that storage does not fold back to `free()` before the write
   (`no_fold`).
6. In the core layer, `forall uint b; allEq(b)` does not capture its argument (`not_captured`);
   `PredicateSpec.call_ok` says the same of any translated call: it means the body under the
   caller's arguments.
7. A lemma that is false in some state is no `Lemma` (`no_false_lemma`), so `a == 0` for every `a`
   is none (`false_lemma`).

"Not provable" is: the program has an obligation, and it is not valid, since the run from the fresh
contract ends where the claim is false.
-/

namespace Solidity.HuntLabelsPredicates

open Solidity Solidity.LabelledOld Solidity.SpecPred

/-- `uint total; uint owner;` -/
def C : Contract := contract!{ uint total; uint owner; }

local instance : InContract := ⟨C⟩

/-- The fresh contract: `total == 0 && owner == 0`. -/
abbrev fresh : State C [] := State.init C

def lit {Γ : Ctx} (n : Nat) (h : PrimTy.uint.inRange n = true := by decide) :
    Tm C Γ (.val .uint) := .app0 (.lit ⟨n, h⟩)

/-- `total` and `owner` read in the storage `s`. -/
def total {Γ : Ctx} (s : Tm C Γ .st) : Tm C Γ (.val .uint) :=
  .app2 .find s (.app0 (.root "total" rfl))
def owner {Γ : Ctx} (s : Tm C Γ .st) : Tm C Γ (.val .uint) :=
  .app2 .find s (.app0 (.root "owner" rfl))

/-! ## 6b. The finding -/

namespace Capture
open Solidity.PredicateSpec

/-- `predicate only(uint x) { forall uint y; y == x }`, with the names given. -/
def only (x y : String) : PredDecl :=
  { name := "only", params := [(x, .uint)]
    body := .expr (.all .uint y (.binop .eqB (.name y) (.name x))) }

/-- The clause `only(0)`, translated where no local is in scope. -/
def claim (x y : String) : Except SpecError (Form C []) := do
  let E ← translate C [only x y]
  Clause.form E { storage := .storage, ensures := false, locals := [], result := none } []
    (.call "only" [.num 0])

/-- `forall uint y; y == i` -/
def body (y : Var) (i : Idx [.val .uint, .val .uint] (.val .uint)) : Form C [.val .uint] :=
  .all y .uint (.eq (.pvV .here) (.pvV i))

theorem claim_of {x y : String} {φ : Form C [.val .uint]}
    (h : (only x y).translate [] = .ok (⟨only x y, "only", φ⟩ : Entry C)) :
    claim x y = .ok (.call "only" φ { args := .cons (.val (lit 0)) .nil }) := by
  have ht : translate C [only x y] = .ok [⟨only x y, "only", φ⟩] := by
    unfold translate build
    have hd : ([only x y].find? fun d => (nextCall [only x y] d).isNone) = some (only x y) := rfl
    simp only [List.map, firstDup, List.length, List.not_mem_nil, if_false, hd, h]
    rfl
  unfold claim
  rw [ht]
  show (bindCall _ _ _ _ >>= _) = _
  simp only [bindCall, bindParams, only, SpecExpr.term]
  rfl

/-- `se01` is spelled apart from `se1` and is the same variable. -/
theorem one_variable : "se1" ≠ "se01" ∧ Var.ofName "se1" = Var.ofName "se01" := by decide

/-- Actual: the bound `se01` captures the parameter `se1`, and `only(0)`, "every `uint` is `0`",
holds in every state. -/
theorem captured : ∃ φ, claim "se1" "se01" = .ok φ ∧ Fml.Valid φ.toFml := by
  refine ⟨_, claim_of (φ := body (.fresh "se" 1) .here) ?_, fun _ _ => rfl⟩
  show ((lift (SpecExpr.fml C _ _) >>= _) >>= _) = _
  simp only [SpecExpr.fml, SpecExpr.termPair, SpecExpr.term]; rfl

/-- Expected: with the names `a` and `b` the same clause holds in no state. -/
theorem expected : ∃ φ, claim "a" "b" = .ok φ ∧ ∀ σ, ¬ holds σ φ.toFml := by
  refine ⟨_, claim_of (φ := body (.user "b") (.there .here)) ?_, fun _ h => ?_⟩
  · show ((lift (SpecExpr.fml C _ _) >>= _) >>= _) = _
    simp only [SpecExpr.fml, SpecExpr.termPair, SpecExpr.term]; rfl
  · have h : (some 1 : Option Int) = some 0 :=
      congrArg (Option.map fun v : PrimTy.uint.Denote => v.1) (h ⟨1, by decide⟩)
    exact absurd h (by decide)

/-- The cause is in the clause compiler, not in the call: `forall uint se1; forall uint se01;
se01 == se1`, a clause without predicates, is accepted and valid too. -/
theorem clause : ∃ r φ, (SpecExpr.all .uint "se1" (.all .uint "se01"
      (.binop .eqB (.name "se01") (.name "se1")))).fml C
        { storage := .storage, ensures := false, locals := [], result := none } = .ok r ∧
      r [] = .ok φ ∧ Fml.Valid φ := by
  refine ⟨.all (.ofName "se1") .uint (.all (.ofName "se01") .uint
    (.eq (.pv (.ofName "se01")) (.pv (.ofName "se1")))), _, ?_, rfl, fun _ _ _ => rfl⟩
  simp only [SpecExpr.fml, SpecExpr.termPair, SpecExpr.term]; rfl

end Capture

/-! ## Claims refuted by a run -/

/-- The equation a claim is, read in `t` and found false. -/
noncomputable def refutes {Γ : Ctx} : Claim C Γ → Config C Γ → Bool
  | ⟨Ls, .eq a b⟩, t => match recall t.2 t.1 Ls with
    | some τ => !decide (a.denote τ = b.denote τ)
    | none => true
  | _, _ => false

theorem not_holds {Γ : Ctx} {A : Claim C Γ} {t : Config C Γ} (h : refutes A t = true) :
    ¬ A.Holds t := by
  rintro ⟨τ, hr, hτ⟩
  unfold refutes at h
  split at h
  · rw [hr] at h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h hτ
  · cases h

/-- `P` run on the fresh contract ends where `ens` is false. -/
noncomputable def fails {Γ : Ctx} (P : Labelled C [] Γ) (ens : Claim C Γ) : Bool :=
  match P.run (fresh, History.entry fresh) with
  | .ok t => refutes ens t
  | .error _ => false

/-- Then the obligation, if there is one, is not valid. -/
theorem unprovable {Γ : Ctx} (P : Labelled C [] Γ) (ens : Claim C Γ) {φ : Fml C []}
    (h : fails P ens = true) (hφ : P.obligation .tt ens = .ok φ) : ¬ Fml.Valid φ := fun hv => by
  have hc := (P.correct_of_obligation hφ hv fresh trivial).2
  unfold fails at h
  split at h
  · next t ht => rw [ht] at hc; exact not_holds h hc.1
  · cases h

/-! ## 1. A label not set, set twice, set in a branch -/

section Labels
variable {Γ Γ₁ Γ₂ Γ₃ : Ctx} (L : Name)

/-- `assert \old@L(…); …`: refused, also where `L` is set later. -/
theorem read_before (req : Fml C Γ) (φ : TwoState C Γ) (Q : Labelled C Γ Γ₁) (ens : Claim C Γ₁) :
    (Labelled.assert (φ.since (.named L)) Q).obligation req ens =
      .error (.outOfScope (.named L)) := by
  rfl

/-- `label L; P label L; …`: refused, `P` without marks. -/
theorem set_twice (req : Fml C Γ) (P : Prog C Γ Γ₁) (Q : Labelled C Γ₁ Γ₂) (ens : Claim C Γ₂) :
    (Labelled.label L (.code P (.label L Q))).obligation req ens = .error (.redeclared L) := by
  simp only [Labelled.obligation, Labelled.vc, Scope.at?, Scope.capture, List.cons_append,
    List.nil_append, List.append_eq, Scope.ext, List.map_nil, reduceCtorEq, decide_false,
    Bool.false_eq_true, not_false_eq_true, List.find?_cons_of_neg, List.find?_nil, Option.map_none,
    List.map_cons, decide_true, List.find?_cons_of_pos, Option.map_some]

/-- `if (c) { … } else { … } assert \old@L(…); …`: refused, whatever the branches set. -/
theorem set_in_branch (req : Fml C Γ) (c : Val C Γ .bool) (thn : Labelled C Γ Γ₁)
    (els : Labelled C Γ Γ₂) (φ : TwoState C Γ) (Q : Labelled C Γ Γ₃) (ens : Claim C Γ₃) :
    (Labelled.ite c thn els (.assert (φ.since (.named L)) Q)).obligation req ens =
      .error (.outOfScope (.named L)) := by
  rfl

/-- The same for a postcondition that reads `L`. -/
theorem set_in_branch_ens (req : Fml C Γ) (c : Val C Γ .bool) (thn : Labelled C Γ Γ₁)
    (els : Labelled C Γ Γ₂) (φ : TwoState C Γ) :
    (Labelled.ite c thn els .nil).obligation req (φ.since (.named L)) =
      .error (.outOfScope (.named L)) := by
  rfl

end Labels

/-- `total == \old@L(total) + n` -/
def plus (n : Nat) (L : Label) (h : PrimTy.uint.inRange n = true := by decide) : Claim C [] :=
  TwoState.since (.eq (total (.app0 .storage))
    (.app2 (.binop (p := .uint) .add rfl) (total (.pvS (.there .here))) (lit n h))) L

/-- `total = total + 1;` -/
def step : Prog C [] [] := sol{ total = total + 1; }

/-- `total <= owner`, true on the fresh contract. -/
def test : Val C [] .bool :=
  .binop .le rfl rfl (.read (.root "total" rfl)) (.read (.root "owner" rfl))

/-- `if (total <= owner) { label here; } total = total + 1; label here;`: the second capture is
allowed, the first being out of scope. -/
def again : Labelled C [] [] :=
  .ite test (.label "here" .nil) .nil (.code step (.label "here" .nil))

/-- The claim that `\old@here` reads the first capture is not provable. -/
theorem set_again : ∃ φ, again.obligation .tt (plus 1 (.named "here")) = .ok φ ∧ ¬ Fml.Valid φ :=
  ⟨_, rfl, unprovable again (plus 1 (.named "here")) (by decide +kernel) rfl⟩

/-! ## 2. A local declared after the label -/

/-- `label here; uint i = 0; i = i + 1;` -/
def later : Labelled C [] [.val .uint] := .label "here" (.code (sol{ uint i = 0; i = i + 1; }) .nil)

/-- `i == n`, read past the snapshots. -/
def isLocal (n : Nat) (h : PrimTy.uint.inRange n = true := by decide) :
    Form C (Olds ++ [.val .uint]) := .eq (.pvV (.there (.there .here))) (lit n h)

/-- `\old(i == n)`, the snapshots those of `here`. -/
def oldLocal (n : Nat) (h : PrimTy.uint.inRange n = true := by decide) : Claim C [.val .uint] :=
  ⟨[.named "here"], ((isLocal n h).inst (.old (.there .here) .here)).toFml⟩

/-- `\old` leaves the local as it is. -/
theorem old_local (n : Nat) (h : PrimTy.uint.inRange n = true) :
    (isLocal n h).inst (.old (.there .here) .here) = isLocal n h := rfl

/-- `\old@here(i) == 0` is not provable: `i` is `1` at the end. -/
theorem declared_later : ∃ φ, later.obligation .tt (oldLocal 0) = .ok φ ∧ ¬ Fml.Valid φ :=
  ⟨_, rfl, unprovable later (oldLocal 0) (by decide +kernel) rfl⟩

/-! ## 3. A label with the name of a variable -/

/-- `label total; total = total + 1;` -/
def named : Labelled C [] [] := .label "total" (.code step .nil)

/-- `total == \old@total(total)` is not provable. -/
theorem state_variable : ∃ φ, named.obligation .tt (plus 0 (.named "total")) = .ok φ ∧
    ¬ Fml.Valid φ := ⟨_, rfl, unprovable named (plus 0 (.named "total")) (by decide +kernel) rfl⟩

/-- `total = total + 1; label entry;` -/
def namedEntry : Labelled C [] [] := .code step (.label "entry" .nil)

/-- `total == \old(total)` is not provable: the program's `entry` is not the entry's label. -/
theorem entry_label : ∃ φ, namedEntry.obligation .tt (plus 0 .entry) = .ok φ ∧ ¬ Fml.Valid φ :=
  ⟨_, rfl, unprovable namedEntry (plus 0 .entry) (by decide +kernel) rfl⟩

/-- Two labels differ in the name of the storage snapshot and in that of the ledger's. -/
theorem vars_injective {L M : Label} (h : L.vars.1 = M.vars.1 ∨ L.vars.2 = M.vars.2) : L = M := by
  have cancel {p a b : String} (h : p ++ a = p ++ b) : a = b :=
    String.ext (List.append_cancel_left (congrArg String.data h))
  have apart {p q a : String} (hl : q.length < p.length) (h : p ++ a = q) : False := by
    have := congrArg String.length h
    rw [String.length_append] at this
    omega
  cases L <;> cases M <;> simp only [Label.vars, Var.user.injEq] at h
  · rfl
  · exact (h.elim (apart (by decide) ·.symm) (apart (by decide) ·.symm)).elim
  · exact (h.elim (apart (by decide)) (apart (by decide))).elim
  · exact congrArg Label.named (h.elim cancel cancel)

/-! ## 4. A predicate that calls itself -/

theorem size_fill {Δ : Ctx} (φ : Form C Δ) : {Γ : Ctx} → (K : Ctxt C Δ Γ) →
    sizeOf φ ≤ sizeOf (K.fill φ)
  | _, .here => Nat.le_refl _
  | _, .not K | _, .andL K _ | _, .andR _ K | _, .impL K _ | _, .impR _ K | _, .all _ _ K => by
    have := size_fill φ K
    simp only [Ctxt.fill, Form.not.sizeOf_spec, Form.and.sizeOf_spec, Form.imp.sizeOf_spec,
      Form.all.sizeOf_spec]
    omega

theorem size_call {Γ Δ ps : Ctx} (K : Ctxt C Δ Γ) (P : Pred C ps) (θ : Binding C Δ ps) :
    sizeOf P.body < sizeOf (K.fill (P.call θ)) := by
  refine Nat.lt_of_lt_of_le ?_ (size_fill _ K)
  simp only [Pred.call, Form.call.sizeOf_spec]
  omega

/-- No predicate's body has a call of the predicate, at any position. -/
theorem not_recursive {Δ ps : Ctx} (P : Pred C ps) (K : Ctxt C Δ ps) (θ : Binding C Δ ps) :
    P.body ≠ K.fill (P.call θ) := fun h =>
  Nat.lt_irrefl _ (h ▸ size_call K P θ)

/-- Nor do two predicates call each other. -/
theorem not_mutual {Δ Θ ps qs : Ctx} (P : Pred C ps) (Q : Pred C qs) (K : Ctxt C Δ ps)
    (θ : Binding C Δ qs) (J : Ctxt C Θ qs) (κ : Binding C Θ ps) :
    ¬ (P.body = K.fill (Q.call θ) ∧ Q.body = J.fill (P.call κ)) := fun ⟨h, h'⟩ => by
  have a := size_call K Q θ
  have b := size_call J P κ
  rw [← h] at a
  rw [← h'] at b
  omega

section Declared
open Solidity.PredicateSpec

/-- `predicate P() { !Q() }` -/
def notCall (P Q : String) : PredDecl := { name := P, params := [], body := .not (.call Q []) }

/-- As declarations, these two cycles are refused, and so is a second declaration of a name. -/
theorem declared : translate C [notCall "P" "P"] = .error (.recursive ["P", "P"]) ∧
    translate C [notCall "P" "Q", notCall "Q" "P"] = .error (.recursive ["P", "Q", "P"]) ∧
    translate C [{ name := "P", params := [], body := .expr (.bool true) }, notCall "P" "P"] =
      .error (.duplicate "P") := ⟨rfl, rfl, rfl⟩

end Declared

/-! ## 5. A closed call moved over a write that the predicate reads -/

/-- `predicate free() { owner == 0 }` -/
def free : Pred C [] := ⟨"free", .eq (owner (.app0 .storage)) (lit 0)⟩

/-- `predicate calls() { free() }` -/
def calls : Pred C [] := ⟨"calls", free.call { args := .nil }⟩

/-- `save(storage, owner, 5)` -/
def saved : Tm C [] .st :=
  .app3 .save (.app0 .storage) (.app0 (.root "owner" rfl)) (.app1 .sval (lit 5))

/-- `{ storage := save(storage, owner, 5) }`, what `owner = 5;` does. -/
def write : Upd C [] [] := .snoc .nil (.storage saved)

/-- `calls()` holds before the write, not after it; moved over the write the call reads
the storage written, where it is false too. -/
theorem moved_over_write : holds fresh (calls.call { args := .nil }).toFml ∧
    ¬ holds fresh (.upd .box write (calls.call { args := .nil }).toFml) ∧
    updBinding? write = some ⟨saved, .net, .nil⟩ ∧
    ¬ holds fresh (calls.call ⟨saved, .net, .nil⟩).toFml := by
  have hn : ¬ holds fresh (calls.call ⟨saved, .net, .nil⟩).toFml := fun h => by
    have h : ((owner saved).denote fresh).map (·.1) = some 0 := congrArg (Option.map (·.1)) h
    revert h; decide +kernel
  refine ⟨by show _ = _; decide +kernel, fun h => hn ?_, rfl, hn⟩
  obtain ⟨st, hst, -⟩ := tmReturnsB_eval fresh saved rfl
  have hL : write.Lands fresh (fresh.globG.withStorage st) { fresh with storage := st } :=
    ⟨by
      show ((Upd.nil : Upd C [] []).globT fresh).bind
        (fun g => (saved.eval fresh).bind fun w => some (g.withStorage w)) = _
      rw [hst]; rfl, rfl, nofun⟩
  exact (holds_updBinding (η := ⟨saved, .net, .nil⟩) rfl hL (calls.call { args := .nil })).2
    (h.of_lands hL)

/-- Nor does it fold back to the call at the storage before. -/
theorem no_fold : ((free.call ⟨saved, .net, .nil⟩ : Form C []).unfoldAt? []).bind
    (·.foldAt? [] free ({ args := .nil } : Binding C [] [])) = none := by decide +kernel

/-! ## 6a. An argument named as a quantified variable -/

/-- `predicate allEq(uint a) { forall uint b; b == a }` -/
def allEq : Pred C [.val .uint] :=
  ⟨"allEq", .all (.user "b") .uint (.eq (.pvV .here) (.pvV (.there .here)))⟩

/-- `forall uint b; allEq(b)`: true if the inner `b` captured the argument, false in every state. -/
theorem not_captured (σ : State C []) : ¬ holds σ
    (Form.all (.user "b") .uint (allEq.call { args := .cons (.val (.pvV .here)) .nil })).toFml := fun h => by
  have h : (some 1 : Option Int) = some 0 :=
    congrArg (Option.map fun v : PrimTy.uint.Denote => v.1) (h ⟨0, by decide⟩ ⟨1, by decide⟩)
  exact absurd h (by decide)

/-! ## 7. A false lemma -/

/-- A lemma false in a state is no `Lemma`: the proof is a field. -/
theorem no_false_lemma {ps : Ctx} (L : Lemma C ps) (σ : State C ps) :
    ¬ (holds σ L.requires.toFml ∧ ¬ holds σ L.ensures.toFml) := fun h => h.2 (L.proved σ h.1)

/-- `lemma zero(uint a) ensures a == 0`, false at `a == 1`. -/
theorem false_lemma (L : Lemma C [.val .uint]) (hr : L.requires = .tt)
    (he : L.ensures = .eq (.pvV .here) (lit 0)) : False := by
  refine no_false_lemma L (fresh.push (t := .val .uint) ⟨1, by decide⟩)
    ⟨by rw [hr]; trivial, fun h => ?_⟩
  rw [he] at h
  have h : (some 1 : Option Int) = some 0 :=
    congrArg (Option.map fun v : PrimTy.uint.Denote => v.1) h
  exact absurd h (by decide)

/-- info: 'Solidity.HuntLabelsPredicates.Capture.captured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Capture.captured

open Lean Elab Command in
run_elab do
  for target in [``Capture.one_variable, ``Capture.captured, ``Capture.expected, ``Capture.clause,
      ``read_before, ``set_twice, ``set_in_branch,
      ``set_in_branch_ens, ``set_again, ``old_local, ``declared_later, ``state_variable,
      ``entry_label, ``vars_injective, ``not_recursive, ``not_mutual, ``declared,
      ``moved_over_write, ``no_fold, ``not_captured, ``no_false_lemma, ``false_lemma] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntLabelsPredicates
