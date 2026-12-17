import Solidity.Syntax.Splice
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Sound
import Solidity.Calculus.CallbackSound
import Solidity.Calculus.CorrectCallback

/-!
# Houdini: keep only the inductive invariant candidates

A `System` has entry sites (constructor, loop entry) that must establish the
invariant and step sites (public functions, loop bodies) that must preserve
it; a site is a precondition and a storage program (`Prog C [] []`: no
locals at the site boundary; `System.ofContract` binds the constructor and
functions at supplied arguments; `scripts/houdini/run.mjs` reads them from a source via `verify`).  `filter` checks per candidate `c`
`pre → [prog] c` at each entry and `pre ∧ J → [prog] c` at each step, `J`
the conjunction kept, drops every candidate with an unproved obligation and
repeats to the fixpoint, at most `n` rounds.  It is sound, not complete.
An `Oracle` checks obligations by the kernel's walk (`Checker.plain`,
`Seq.residueWithin`, its step budget the time per obligation) or by a table
of derivations: valid by `Proves.sound`, or, under callbacks, by
`ProvesC.sound_of`.  No rule is added (`filter_inductive`).
-/

namespace Solidity.Houdini

variable {C : Contract}

/-! ## Systems and obligations -/

/-- A site of a system: a name for the report, the precondition it may
assume (a public function's `require`s, a loop's guard) and its program. -/
structure Site (C : Contract) where
  name : String
  pre : Spec C [] := .tt
  prog : Prog C [] []

/-- A system of sites: what establishes the invariant (the constructor, a
loop's entry) and what must preserve it (every public function, a loop's
body). -/
structure System (C : Contract) where
  entries : List (Site C)
  steps : List (Site C)

/-- Elaborate an actual deployment and every declared function for a given
argument assignment. The intrinsic declaration list has no visibility filter.
Failure to bind any call rejects the entire system. To cover all inputs one
must prove the result for every argument assignment. -/
def System.ofContract [FreshNames] (C : Contract) (args : String → List RawExpr) :
    Except String (System C) := do
  let site (name : String) (block : Blk C []) : Except String (Site C) :=
    match block with
    | ⟨[], prog⟩ => .ok { name, prog }
    | _ => .error s!"{name} leaves locals in scope"
  let entry ← site "constructor" (← ctorProgS C (args "constructor"))
  let names := C.funs.map (·.1)
  unless names.eraseDups.length == names.length do throw "ambiguous function names"
  let steps ← names.mapM fun name => do
    site name (← elabProgS C [.call (.name name) (args name)])
  return { entries := [entry], steps }

open Lean in
/-- Splice the closed calls computed by the elaborator, as in `sol[C]{ … }`.
Contract sites have no extra assumptions. -/
def contractSitesExpr [FreshNames] (c : Lean.Expr) (C : Contract)
    (args : String → List RawExpr) : Except String Lean.Expr := do
  let S ← System.ofContract C args
  let ty := mkApp (mkConst ``Site) c
  let sites (ss : List (Site C)) := ss.foldr (fun s rest =>
    let pre := mkApp2 (mkConst ``Spec.tt) c ((Prog.quoteShared c s.prog).2.1)
    let site := mkApp4 (mkConst ``Site.mk) c (toExpr s.name) pre (Prog.quoteShared c s.prog).1
    mkApp3 (mkConst ``List.cons [0]) ty site rest) (mkApp (mkConst ``List.nil [0]) ty)
  return mkApp3 (mkConst ``System.mk) c (sites S.entries) (sites S.steps)

elab "houdiniSites[" c:term "](" args:term ")" : term =>
  elabAgainst c fun q => `(contractSitesExpr $q $c $args)

/-- The conjunction of candidates: `c₁ ∧ (c₂ ∧ … cₙ)`, `true` for none. -/
def conj : List (Spec C []) → Spec C []
  | [] => .tt
  | [c] => c
  | c :: cs => .and c (conj cs)

/-- `pre → [prog] c`: the site establishes `c`. -/
def Site.establishes (s : Site C) (c : Spec C []) : Spec C [] :=
  .imp s.pre (.box s.prog c)

/-- `pre ∧ J → [prog] c`: the site preserves `c` from `J`. -/
def Site.preserves (s : Site C) (J c : Spec C []) : Spec C [] :=
  .imp (.and s.pre J) (.box s.prog c)

/-- **`J` is inductive in the validity `V`**: every entry site establishes
it and every step site preserves it. -/
def Inductive (V : Spec C [] → Prop) (S : System C) (J : Spec C []) : Prop :=
  (∀ s ∈ S.entries, V (s.establishes J)) ∧ (∀ s ∈ S.steps, V (s.preserves J J))

/-! ## Checkers -/

/-- A box over a conjunction is valid when the boxes over its sides are. -/
def BoxAnd (V : Spec C [] → Prop) : Prop :=
  ∀ (p : Spec C []) (P : Prog C [] []) (a b : Spec C []),
    V (.imp p (.box P a)) → V (.imp p (.box P b)) → V (.imp p (.box P (.and a b)))

/-- A Boolean test of an obligation, sound for the validity `Valid`, which
reads a box over a conjunction as the conjunction of the boxes. -/
structure Checker (C : Contract) where
  Valid : Spec C [] → Prop
  check : Spec C [] → Bool
  sound : ∀ φ, check φ = true → Valid φ
  boxAnd : BoxAnd Valid

/-- `sol_prove`'s walk, within `steps` steps, leaves no leaf. -/
def walkCloses (R : RuleSet) (steps : Nat) (φ : Spec C []) : Bool :=
  match Seq.residueWithin steps R .nil φ.toFml with
  | some [] => true
  | _ => false

/-- A closed walk is a derivation (`Proves.of_residueWithin`). -/
theorem proves_of_walkCloses {R : RuleSet} {steps : Nat} {φ : Spec C []}
    (h : walkCloses R steps φ = true) : Proves C R [] .nil φ.toFml := by
  unfold walkCloses at h
  split at h
  · rename_i hr
    exact Proves.of_residueWithin steps hr (fun _ hl => nomatch hl)
  · cases h

theorem sat_boxAnd {p : Spec C []} {P : Prog C [] []} {a b : Spec C []}
    (ha : Spec.Valid (.imp p (.box P a))) (hb : Spec.Valid (.imp p (.box P b))) :
    Spec.Valid (.imp p (.box P (.and a b))) := by
  intro σ hp
  have ha := ha σ hp
  have hb := hb σ hp
  simp only [Spec.sat] at ha hb ⊢
  split at ha <;> rename_i h <;> simp only [h] at hb ⊢
  · exact ⟨ha, hb⟩
  · exact ha

/-- **The checker of the calculus**: an obligation whose walk closes is
valid (`Proves.valid`, from `Proves.sound`). -/
def Checker.plain (R : RuleSet) (steps : Nat) : Checker C where
  Valid := Spec.Valid
  check := walkCloses R steps
  sound _ h := Proves.valid (proves_of_walkCloses h)
  boxAnd _ _ _ _ := sat_boxAnd

theorem satC_boxAnd {I : Invariant C} {pay : Bool} {p : Spec C []} {P : Prog C [] []}
    {a b : Spec C []} (ha : Spec.ValidC I (.imp p (.box P a)) pay)
    (hb : Spec.ValidC I (.imp p (.box P b)) pay) :
    Spec.ValidC I (.imp p (.box P (.and a b))) pay := by
  intro σ hp o he
  have ha := ha σ hp o he
  have hb := hb σ hp o he
  cases o with
  | ok o => exact ⟨ha, hb⟩
  | halt e => exact ha
  | violated => exact ha

/-- A callback-free obligation proved by the calculus holds under every
callback invariant (`ProvesC.plain`, then `ProvesC.sound_of`). -/
theorem validC_of_walkCloses (I : Invariant C) (pay : Bool) {steps : Nat} {φ : Spec C []}
    (h : walkCloses .all steps φ = true) (hc : φ.toFml.callsBack pay = false) :
    Spec.ValidC I φ pay := by
  have d : ProvesC I.fml pay [] (Hyps.nil : Hyps C [] []) φ.toFml :=
    .plain (proves_of_walkCloses h) hc
  exact (Spec.validC_iff I φ pay).2 (fun σ => ProvesC.sound_of I.fo I.noTransfer d σ)

/-- **The checker under callbacks**: a callee may call back into the
contract keeping `I` (`pay`: from `transfer` and `send` too).  It accepts an
obligation with no callback site whose walk closes. -/
def Checker.callback (I : Invariant C) (pay : Bool) (steps : Nat) : Checker C where
  Valid φ := Spec.ValidC I φ pay
  check φ := walkCloses .all steps φ && !φ.toFml.callsBack pay
  sound φ h := by
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact validC_of_walkCloses I pay h.1 h.2
  boxAnd _ _ _ _ := satC_boxAnd

/-! ## Obligations and oracles: candidates and sites by position -/

instance : Inhabited (Site C) := ⟨{ name := "", prog := .nil }⟩

/-- An obligation: entry site `s` establishes candidate `c`, or step site
`s` preserves candidate `c` from the conjunction of the candidates `ks`. -/
inductive Ob where
  | establish (s c : Nat)
  | preserve (s : Nat) (ks : List Nat) (c : Nat)
  deriving DecidableEq, Repr

/-- The candidate at a position (`true` past the end). -/
def cand (cs : List (Spec C [])) (i : Nat) : Spec C [] := cs.getD i .tt

/-- The conjunction of the candidates at the positions `ks`. -/
def conjAt (cs : List (Spec C [])) (ks : List Nat) : Spec C [] := conj (ks.map (cand cs))

/-- The formula an obligation stands for. -/
def Ob.spec (S : System C) (cs : List (Spec C [])) : Ob → Spec C []
  | .establish s c => (S.entries.getD s default).establishes (cand cs c)
  | .preserve s ks c => (S.steps.getD s default).preserves (conjAt cs ks) (cand cs c)

/-- A sound test of the obligations of the system `S` and the candidates
`cs`, in the validity `V`. -/
structure Oracle (V : Spec C [] → Prop) (S : System C) (cs : List (Spec C [])) where
  check : Ob → Bool
  sound : ∀ o, check o = true → V (o.spec S cs)

/-- The checker's test of each obligation's formula. -/
def Oracle.walk (K : Checker C) (S : System C) (cs : List (Spec C [])) :
    Oracle K.Valid S cs where
  check o := K.check (o.spec S cs)
  sound o h := K.sound _ h

/-- A table of obligations, each proved. -/
def Oracle.certified {V : Spec C [] → Prop} {S : System C} {cs : List (Spec C [])}
    (proved : List Ob) (h : ∀ o ∈ proved, V (o.spec S cs)) : Oracle V S cs where
  check o := proved.contains o
  sound o ho := h o (List.elem_iff.1 ho)

/-- A table of obligations, each derived in the calculus: valid by
`Proves.sound` (`Proves.valid`). -/
def Oracle.proves {S : System C} {cs : List (Spec C [])} (R : RuleSet) (proved : List Ob)
    (h : ∀ o ∈ proved, Proves C R [] .nil (o.spec S cs).toFml) : Oracle Spec.Valid S cs :=
  .certified proved fun o ho => Proves.valid (h o ho)

/-- A table of obligations, each derived in the calculus with callbacks
under the invariant `I`: valid by `ProvesC.sound_of`. -/
def Oracle.provesC {S : System C} {cs : List (Spec C [])} (I : Invariant C) (pay : Bool)
    (proved : List Ob) (h : ∀ o ∈ proved, ProvesC I.fml pay [] .nil (o.spec S cs).toFml) :
    Oracle (fun φ => Spec.ValidC I φ pay) S cs :=
  .certified proved fun o ho =>
    (Spec.validC_iff I _ pay).2 (fun σ => ProvesC.sound_of I.fo I.noTransfer (h o ho) σ)

/-- Either oracle. -/
def Oracle.or {V : Spec C [] → Prop} {S : System C} {cs : List (Spec C [])}
    (A B : Oracle V S cs) : Oracle V S cs where
  check o := A.check o || B.check o
  sound o h := by
    cases ha : A.check o
    · simp only [ha, Bool.false_or] at h; exact B.sound o h
    · exact A.sound o ha

/-! ## The filter -/

variable {V : Spec C [] → Prop} {S : System C} {cs : List (Spec C [])}

/-- Whether every obligation of candidate `i` is proved, from the
candidates `ks`. -/
def keeps (O : Oracle V S cs) (ks : List Nat) (i : Nat) : Bool :=
  (List.range S.entries.length).all (fun s => O.check (.establish s i)) &&
    (List.range S.steps.length).all (fun s => O.check (.preserve s ks i))

/-- **Houdini** from the candidates `ks`: drop the candidates whose
obligations fail until none is dropped, at most `n` rounds; `none` when
the rounds run out first. -/
def filterFrom (O : Oracle V S cs) : Nat → List Nat → Option (List Nat)
  | 0, ks => if ks = [] then some [] else none
  | n + 1, ks =>
    let ks' := ks.filter (keeps O ks)
    if ks'.length = ks.length then some ks else filterFrom O n ks'

/-- **Houdini**: `filterFrom` every candidate proposed. -/
def filter (O : Oracle V S cs) (n : Nat) : Option (List Nat) :=
  -- Even a box with postcondition true can panic. Check the empty
  -- conjunction explicitly, using cand's past-the-end value.
  let result := filterFrom O n (List.range cs.length)
  if result = some [] ∧ keeps O [] cs.length = false then none else result

private theorem raw_result (O : Oracle V S cs) {n : Nat} {ks : List Nat}
    (h : filter O n = some ks) :
    filterFrom O n (List.range cs.length) = some ks := by
  simp only [filter] at h
  split at h
  · contradiction
  · exact h

/-- The candidates kept, as formulas. -/
def kept (cs : List (Spec C [])) (ks : List Nat) : List (Spec C []) := ks.map (cand cs)

/-- Every candidate `filterFrom` keeps was given, and its obligations are
proved, from the candidates kept. -/
theorem filterFrom_kept (O : Oracle V S cs) :
    ∀ (n : Nat) (ks js : List Nat), filterFrom O n ks = some js →
      (∀ i ∈ js, i ∈ ks) ∧
      ∀ i ∈ js, (∀ s < S.entries.length, V (Ob.spec S cs (.establish s i))) ∧
        ∀ s < S.steps.length, V (Ob.spec S cs (.preserve s js i))
  | 0, ks, js, h => by
    simp only [filterFrom] at h
    split at h
    · cases h; simp
    · contradiction
  | n + 1, ks, js, h => by
    simp only [filterFrom] at h
    split at h
    · rename_i hl
      cases h
      have hall := List.length_filter_eq_length_iff.1 hl
      refine ⟨fun _ hc => hc, fun i hi => ?_⟩
      have hk := hall i hi
      simp only [keeps, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hk
      exact ⟨fun s hs => O.sound _ (hk.1 s hs), fun s hs => O.sound _ (hk.2 s hs)⟩
    · obtain ⟨hsub, hval⟩ := filterFrom_kept O n _ js h
      exact ⟨fun c hc => (List.mem_filter.1 (hsub c hc)).1, hval⟩

/-- A box over each candidate of a nonempty list is a box over their
conjunction. -/
theorem valid_conj (hand : BoxAnd V) (p : Spec C []) (P : Prog C [] []) :
    ∀ (ks : List (Spec C [])), ks ≠ [] →
      (∀ c ∈ ks, V (.imp p (.box P c))) → V (.imp p (.box P (conj ks)))
  | [], h, _ => (h rfl).elim
  | [c], _, hv => hv c (List.mem_singleton_self c)
  | c :: d :: ds, _, hv =>
    hand p P c (conj (d :: ds)) (hv c (List.mem_cons_self ..))
      (valid_conj hand p P (d :: ds) (List.cons_ne_nil d ds)
        (fun e he => hv e (List.mem_cons_of_mem c he)))

/-- **Houdini is sound**: the candidates `filter` keeps are among those
proposed, and, when one is kept, their conjunction is inductive: every
entry site establishes it and every step site preserves it, in the
validity `V`, where a box over a conjunction is the boxes' conjunction. -/
theorem filter_inductive (hand : BoxAnd V) (O : Oracle V S cs) {n : Nat} {ks : List Nat}
    (h : filter O n = some ks) (hne : ks ≠ []) :
    (∀ i ∈ ks, i < cs.length) ∧ Inductive V S (conj (kept cs ks)) := by
  obtain ⟨hsub, hv⟩ := filterFrom_kept O n _ ks (raw_result O h)
  have hne' : kept cs ks ≠ [] := by simp [kept, hne]
  refine ⟨fun i hi => List.mem_range.1 (hsub i hi), fun s hs => ?_, fun s hs => ?_⟩
  · refine valid_conj hand s.pre s.prog _ hne' fun c hc => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    have := (hv i hi).1 j hj
    simpa [Ob.spec, Site.establishes, List.getElem?_eq_getElem hj] using this
  · refine valid_conj hand (.and s.pre (conj (kept cs ks))) s.prog _ hne' fun c hc => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    have := (hv i hi).2 j hj
    simpa [Ob.spec, Site.preserves, conjAt, kept, List.getElem?_eq_getElem hj] using this

/-- Sound for every successful return, including an empty conjunction. -/
theorem filter_sound (hand : BoxAnd V) (O : Oracle V S cs) {n : Nat} {ks : List Nat}
    (h : filter O n = some ks) :
    (∀ i ∈ ks, i < cs.length) ∧ Inductive V S (conj (kept cs ks)) := by
  by_cases hn : ks = []
  · subst ks
    have hr := raw_result O h
    have hk : keeps O [] cs.length = true := by
      cases he : keeps O [] cs.length
      · simp [filter, hr, he] at h
      · rfl
    simp only [keeps, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hk
    refine ⟨by simp, fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
      simpa [Ob.spec, cand, List.getD, List.getElem?_eq_getElem hj, kept, conj] using
        O.sound _ (hk.1 j hj)
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
      simpa [Ob.spec, cand, List.getD, List.getElem?_eq_getElem hj, kept, conj, conjAt] using
        O.sound _ (hk.2 j hj)
  · exact filter_inductive hand O h hn

/-- An entry prefix establishes the invariant before the first guard test.
The guarded loop body preserves it before the next test. -/
def System.ofLoop (entry body : Prog C [] []) (guard : Spec C []) : System C where
  entries := [{ name := "entry", prog := entry }]
  steps := [{ name := "body", pre := guard, prog := body }]

/-- **The goal `invariantCandidatesFiltered`**: for every oracle sound for
the calculus's validity (`Spec.Valid`; `Oracle.proves`, by `Proves.sound`,
and the walk, `Checker.plain`) or for it under callbacks (`Spec.ValidC`;
`Oracle.provesC`, by `ProvesC.sound_of`), the candidates `filter` keeps
are among those proposed and their conjunction is inductive. -/
theorem invariant_candidates_filtered :
    (∀ (C : Contract) (S : System C) (cs : List (Spec C [])) (O : Oracle Spec.Valid S cs)
        (n : Nat) (ks : List Nat), filter O n = some ks → ks ≠ [] →
      (∀ i ∈ ks, i < cs.length) ∧ Inductive Spec.Valid S (conj (kept cs ks))) ∧
    (∀ (C : Contract) (I : Invariant C) (pay : Bool) (S : System C) (cs : List (Spec C []))
        (O : Oracle (fun φ => Spec.ValidC I φ pay) S cs) (n : Nat) (ks : List Nat),
      filter O n = some ks → ks ≠ [] →
        (∀ i ∈ ks, i < cs.length) ∧ Inductive (fun φ => Spec.ValidC I φ pay) S (conj (kept cs ks))) :=
  ⟨fun _ _ _ O _ _ h hne => filter_inductive (fun _ _ _ _ => sat_boxAnd) O h hne,
   fun _ _ _ _ _ O _ _ h hne => filter_inductive (fun _ _ _ _ => satC_boxAnd) O h hne⟩

/-! ## Reports -/

/-- The first failed obligation of each candidate of a round. -/
def failures (O : Oracle V S cs) (ks : List Nat) : List Ob :=
  ks.filterMap fun i =>
    match (List.range S.entries.length).find? (fun s => !O.check (.establish s i)) with
    | some s => some (.establish s i)
    | none =>
      ((List.range S.steps.length).find? (fun s => !O.check (.preserve s ks i))).map
        fun s => .preserve s ks i

end Solidity.Houdini

/-- info: 'Solidity.Houdini.filter_inductive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Houdini.filter_inductive

/-- info: 'Solidity.Houdini.invariant_candidates_filtered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Houdini.invariant_candidates_filtered
