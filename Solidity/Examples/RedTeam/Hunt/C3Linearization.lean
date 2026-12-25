import Solidity.Frontend.C3Exactness.GraphControls
import Solidity.Frontend.OverrideValidation.Validity
import Solidity.Frontend.Static.WellFormedCheck

/-!
# C3 hunt: hierarchies that solc and the frontend linearize differently

## 1. Bases are not resolved through qualifiers and imports (`Qualified`): defect

**Claim.** `Solidity/Source/WellFormed.lean:193`: a `WellFormed` unit has resolved bases with a C3
order. `Solidity/Frontend/C3Exactness/Identity.lean` reads the output as the positions of the
declarations inherited from.

**Culprit.** `Solidity/Source/Resolve.lean:26` (`Env.bases.names`) keeps the last name of a base
path and drops the qualifier, and `basesOK` looks that name up among the unit's own declarations.

**Outside source** (solc 0.8.38, commit 1835d247), where `M.sol` declares a contract `A`:

* `contract A {} contract B is X.A {}` is rejected, "Identifier not found or not unique", but
  `WellFormed` accepts it (`dangling_wellFormed`).
* `import "./M.sol" as M; interface A {} contract B is M.A {}` gives `B` the bases `[B, M.sol:A]`.
  The model accepts the unit and gives `[B, A]` with the local interface (`shadowed_position`).
* The same unit with the local `A` renamed to `Z` is still accepted by solc with the same bases of
  `B`; the model refuses it (`renamed_refused`).
* `import "./M.sol" as M; contract A is M.A {}` is accepted by solc; the model sees a contract that
  inherits from itself (`false_cycle`) and refuses it.
* `import "./M.sol"; contract C is A {}`, and `import {A as Q} from "./M.sol"; contract A {}
  contract C is Q {}`, are accepted by solc and refused by the model (`imported_refused`).

`GraphValid`, the override check, resolves whole paths, but within the unit too: it refuses the
first four units (`graphValid_refuses`), of which solc accepts three. The theorems of `C3Exactness`
stay true: they speak of `Env.bases`. **Suggested fix.** Resolve base paths through the imports;
until then refuse a path with a qualifier in `basesOK`, which stops the two wrong acceptances but
not the wrong refusals.

## 2. Refuted attacks

These speak of the names in `Env.bases`; whether they are the right bases is section 1.

* **Order reversed against solc** (`Order`). solc merges the bases' orders, last base first,
  followed by the list "contract, then its direct bases, last first"; the model leaves the contract
  out of that list. `linearize_iff_solc` proves that under `basesOK` both merges give the same
  order, and `linearize_none_iff_solc` that they fail together. `SolcLin` transcribes solc's
  `linearizeBaseContracts`; `wide` compares with observed compiler output.
* **Repeated bases** (`Refused`). `repeated_refused`: a base list with a repetition is refused at
  every fuel, in every environment.
* **Accepted and refused hierarchies** (`Refused`). A base declared later, a cycle of three, a
  library or a struct as base, and a base listed after a contract that derives from it are refused,
  as by solc. A second contract of the same name passes `basesOK` (`graphDuplicate`), but not
  `WellFormed` (`duplicate_illFormed`).
* **Renaming and reordering** (`Rename`). `linearize_rename`: between two units that `basesOK`
  admits, a renaming that is injective on the ancestors of `c` and commutes with their base lists
  maps the result, success or refusal, onto the result. `linearize_reorder`: two admitted units with
  the same base lists agree, whatever the order of their declarations. Section 1 is outside this
  theorem: renaming a local declaration leaves the text `M.A` alone, so the base lists do not
  commute.
-/

namespace Solidity.HuntC3Linearization

open Solidity.Source Solidity.Frontend.C3Exactness

/-! ## Defect -/

namespace Qualified

def contractIs (c : String) (p : IdPath) : Syn .top :=
  .contract false c .none (.cons (.inherit p .none) .nil) .nil

def imported : Syn .top := .importPath "./M.sol" (some "M")

/-- `contract A {} contract B is X.A {}` -/
def dangling : Syn .unit :=
  .unit (.cons (.contract false "A" .none .nil .nil) (.cons (contractIs "B" ⟨"X", ["A"]⟩) .nil))

/-- `import "./M.sol" as M; interface N {} contract B is M.A {}` -/
def localNamed (n : String) : Syn .unit :=
  .unit (.cons imported (.cons (.interface n .nil .nil) (.cons (contractIs "B" ⟨"M", ["A"]⟩) .nil)))

/-- `import "./M.sol" as M; contract A is M.A {}` -/
def sameName : Syn .unit := .unit (.cons imported (.cons (contractIs "A" ⟨"M", ["A"]⟩) .nil))

/-- Settings play no part in the check. -/
theorem wellFormed_of {u : Syn .unit}
    (h : Frontend.Static.wellFormedB (resolveUnit graphSettings u) = true) (s : Settings) :
    WellFormed (resolveUnit s u) :=
  Frontend.Static.wellFormed_iff.mp (show Frontend.Static.wellFormedB (resolveUnit s u) = true from h)

/-- Actual: a base that names nothing is well formed. -/
theorem dangling_wellFormed (s : Settings) :
    WellFormed (resolveUnit s dangling) ∧ InProfileSyntax (resolveUnit s dangling) :=
  ⟨wellFormed_of (by decide +kernel) s, by
    change dangling.rejections = []; decide +kernel⟩

theorem dangling_linearized : dangling.env.linearize "B" = some ["B", "A"] := by decide +kernel

/-- Actual: `B is M.A` is well formed and inherits from the local interface `A`. -/
theorem shadowed_wellFormed (s : Settings) :
    WellFormed (resolveUnit s (localNamed "A")) ∧
      InProfileSyntax (resolveUnit s (localNamed "A")) :=
  ⟨wellFormed_of (by decide +kernel) s, by
    change (localNamed "A").rejections = []; decide +kernel⟩

/-- The ancestor of `B` is position 0, the local interface. -/
theorem shadowed_position : IdentityLin (localNamed "A").env 1 [1, 0] ∧
    ((localNamed "A").decls[0]?).map (·.kind) = some .interface :=
  ⟨(unit_identity_iff _ (by decide +kernel) "B" (by decide +kernel) _).mp (by decide +kernel),
    by decide +kernel⟩

/-- Renaming the unrelated local interface turns acceptance into refusal. -/
theorem renamed_refused : (localNamed "A").env.basesOK = true ∧
    (localNamed "Z").env.basesOK = false := by decide +kernel

/-- Actual: `A is M.A` is a cycle of the model, refused by admission and at every fuel. -/
theorem false_cycle : CyclePath sameName.env "A" "A" ∧ sameName.env.basesOK = false ∧
    ∀ n, sameName.env.linearizeF n "A" = none :=
  have h : CyclePath sameName.env "A" "A" := .direct (by decide +kernel)
  ⟨h, by decide +kernel, h.linearizeF_none⟩

/-- `import "./M.sol"; contract C is A {}` -/
def plainImport : Syn .unit :=
  .unit (.cons (.importPath "./M.sol" none) (.cons (contractIs "C" ⟨"A", []⟩) .nil))

/-- `import {A as Q} from "./M.sol"; contract A {} contract C is Q {}` -/
def namedImport : Syn .unit :=
  .unit (.cons (.importSymbols (.importAlias "A" (some "Q")) .nil "./M.sol")
    (.cons (.contract false "A" .none .nil .nil) (.cons (contractIs "C" ⟨"Q", []⟩) .nil)))

/-- Actual: an imported base is refused without any qualifier. -/
theorem imported_refused :
    plainImport.env.basesOK = false ∧ namedImport.env.basesOK = false := by decide +kernel

/-- The override check resolves whole paths and refuses the four qualified units; it accepts the
first two without the qualifier. -/
theorem graphValid_refuses : (∀ u ∈ [dangling, localNamed "A", localNamed "Z", sameName],
    Frontend.OverrideValidation.graphValidB u.env = false) ∧
    ∀ u ∈ [graphUnit [("A", []), ("B", ["A"])], .unit (.cons imported
        (.cons (.interface "A" .nil .nil) (.cons (contractIs "B" ⟨"A", []⟩) .nil)))],
      Frontend.OverrideValidation.graphValidB u.env = true := by
  decide +kernel

end Qualified

/-! ## Refuted attacks -/

namespace Order

/-- solc's `linearizeBaseContracts`: the last list to merge starts with the contract itself. -/
inductive SolcLin (E : Env) : String → List String → Prop where
  | mk {c : String} {Ls : List (List String)} {L : List String} :
      Ls.length = (E.bases c).reverse.length →
      (∀ (i : Nat) (b : String) (Lb : List String),
        (E.bases c).reverse[i]? = some b → Ls[i]? = some Lb → SolcLin E b Lb) →
      Trace (Ls ++ [c :: (E.bases c).reverse]) L → SolcLin E c L

variable {α : Type} [DecidableEq α]

theorem active_idem (ls : List (List α)) : active (active ls) = active ls := by
  simp only [active, List.filter_filter, Bool.and_self]

/-- A trace depends on the nonempty lists only. -/
theorem trace_congr {ls ls' : List (List α)} (h : active ls = active ls') {M : List α}
    (ht : Trace ls M) : Trace ls' M := by
  cases ht with
  | done he => exact .done (h ▸ he)
  | step hf ht => exact .step (h ▸ hf) (by rw [residual, ← h]; exact ht)

/-- The contract in front of its direct bases is chosen first, and nothing else changes. -/
theorem trace_root {Ls : List (List α)} {bs L : List α} {c : α}
    (heads : ∀ l ∈ Ls, ∀ h, l.head? = some h → h ∈ bs)
    (hc : ∀ l ∈ Ls, c ∉ l) (hb : c ∉ bs) :
    Trace (Ls ++ [c :: bs]) L ↔ ∃ M, L = c :: M ∧ Trace (Ls ++ [bs]) M := by
  have ha : active (Ls ++ [c :: bs]) = active Ls ++ [c :: bs] := by simp [active]
  have hsub : ∀ l ∈ active Ls, l ∈ Ls := fun l hl => (List.mem_filter.mp hl).1
  have hf : first (active (Ls ++ [c :: bs])) = some c := by
    rw [ha]
    refine (first_iff _ c).mpr ⟨active Ls, c :: bs, [], rfl, ?_, ?_⟩
    · refine Option.filter_eq_some_iff.mpr ⟨rfl, (admissible_iff _ c).mpr fun l hl hm => ?_⟩
      rcases List.mem_append.mp hl with h | h
      · exact hc l (hsub l h) (List.mem_of_mem_drop hm)
      · cases List.mem_singleton.mp h
        exact hb hm
    · intro l hl
      refine Option.filter_eq_none_iff.mpr fun h hh hadm => ?_
      exact (admissible_iff _ h).mp hadm (c :: bs) (by simp) (heads l (hsub l hl) h hh)
  have keep : ∀ l : List α, c ∉ l → l.filter (· ≠ c) = l := fun l hl =>
    List.filter_eq_self.mpr fun x hx => decide_eq_true fun he => hl (he ▸ hx)
  have hr : active (residual (Ls ++ [c :: bs]) c) = active (Ls ++ [bs]) := by
    have hm : (active Ls).map (fun l => l.filter (· ≠ c)) = active Ls :=
      (List.map_congr_left fun l hl => keep l (hc l (hsub l hl))).trans (List.map_id _)
    have hbs : (c :: bs).filter (· ≠ c) = bs := by
      rw [List.filter_cons_of_neg (by simp), keep bs hb]
    rw [residual, ha, List.map_append, hm, List.map_singleton, hbs]
    simp only [active, List.filter_append, List.filter_filter, Bool.and_self]
  constructor
  · intro ht
    cases ht with
    | done he => rw [he, first_empty] at hf; cases hf
    | step hf' ht =>
      cases Option.some.inj (hf.symm.trans hf')
      exact ⟨_, rfl, trace_congr hr ht⟩
  · rintro ⟨M, rfl, ht⟩
    exact .step hf (trace_congr hr.symm ht)

/-- Below an admitted contract, the two merges differ by the contract in front. -/
theorem merge_iff_solc {E : Env} (ha : E.basesOK = true) {c : String} {Ls : List (List String)}
    (hlen : Ls.length = (E.bases c).reverse.length)
    (hch : ∀ (i : Nat) (b : String) (Lb : List String),
      (E.bases c).reverse[i]? = some b → Ls[i]? = some Lb → ExactLin E b Lb) (L : List String) :
    Trace (Ls ++ [c :: (E.bases c).reverse]) L ↔
      ∃ M, L = c :: M ∧ Trace (Ls ++ [(E.bases c).reverse]) M := by
  refine trace_root (fun l hl h hh => ?_) (fun l hl hm => ?_) fun hm => ?_
  · obtain ⟨i, b, hb, hLb⟩ := paired_get hlen hl
    cases hch i b l hb hLb with
    | mk _ _ _ => cases hh; exact List.mem_of_getElem? hb
  · obtain ⟨i, b, hb, hLb⟩ := paired_get hlen hl
    have hr := (hch i b l hb hLb).rank_bound ha c hm
    have := base_rank_lt ha (List.mem_reverse.mp (List.mem_of_getElem? hb))
    omega
  · exact Nat.lt_irrefl _ (base_rank_lt ha (List.mem_reverse.mp hm))

/-- **Refuted: base order reversed.** The model's order is that of solc's merge. -/
theorem linearize_iff_solc {E : Env} (ha : E.basesOK = true) (c : String) (L : List String) :
    E.linearize c = some L ↔ SolcLin E c L := by
  rw [linearize_exact_iff ha]
  constructor
  · intro ht
    induction ht with
    | mk hlen hch ht ih => exact .mk hlen ih ((merge_iff_solc ha hlen hch _).mpr ⟨_, rfl, ht⟩)
  · intro ht
    induction ht with
    | mk hlen _ ht ih =>
      obtain ⟨M, rfl, hm⟩ := (merge_iff_solc ha hlen ih _).mp ht
      exact .mk hlen ih hm

/-- **Refuted: a merge only one of the two completes**, on the bases `Env.bases` names. -/
theorem linearize_none_iff_solc {E : Env} (ha : E.basesOK = true) (c : String) :
    E.linearize c = none ↔ ¬ ∃ L, SolcLin E c L := by
  simp only [← linearize_iff_solc ha, Option.eq_none_iff_forall_ne_some, not_exists, ne_eq]

/-- Five contracts over one root, three mixes of them, and their join. -/
def wide (k₁ k₂ k₃ z : List String) : Syn .unit := graphUnit
  [("O", []), ("A", ["O"]), ("B", ["O"]), ("C", ["O"]), ("D", ["O"]), ("E", ["O"]),
    ("K1", k₁), ("K2", k₂), ("K3", k₃), ("Z", z)]

/-- `linearizedBaseContracts` of `Z` as solc 0.8.38 prints it. -/
theorem wide_observed :
    (wide ["A", "B", "C"] ["D", "B", "E"] ["D", "A"] ["K1", "K2", "K3"]).env.linearize "Z" =
      some ["Z", "K3", "K2", "E", "K1", "C", "B", "A", "D", "O"] := by decide +kernel

/-- The same with every base list reversed, also as solc 0.8.38 prints it. -/
theorem wideReversed_observed :
    (wide ["C", "B", "A"] ["E", "B", "D"] ["A", "D"] ["K3", "K2", "K1"]).env.linearize "Z" =
      some ["Z", "K1", "K2", "K3", "D", "A", "B", "C", "E", "O"] := by decide +kernel

end Order

namespace Refused

/-- **Refuted: a repeated base is accepted.** solc: "Linearization of inheritance graph
impossible". -/
theorem repeated_refused {E : Env} {c : String} (h : ¬ (E.bases c).Nodup) (n : Nat) :
    E.linearizeF n c = none := by
  cases hs : E.linearizeF n c with
  | none => rfl
  | some L =>
    have ht := linearizeF_exact_sound n c L hs
    cases ht with
    | mk hlen hch hm =>
      have ht := ExactLin.mk hlen hch hm
      exact absurd ((List.pairwise_reverse.mp (ht.tail_nodup.sublist ht.direct_order)).imp Ne.symm) h

/-- `contract A {} contract C is A, A {}` -/
theorem twice (n : Nat) : (graphUnit [("A", []), ("C", ["A", "A"])]).env.linearizeF n "C" = none :=
  repeated_refused (by decide +kernel) n

/-- `C is B, A` with `B is A`; solc: "Linearization of inheritance graph impossible". The other
order, `C is A, B`, is accepted by both (`graphRedundant_public`). -/
theorem derived_first :
    (graphUnit [("A", []), ("B", ["A"]), ("C", ["B", "A"])]).env.linearize "C" = none := by
  decide +kernel

/-- `contract C is A {} contract A {}`; solc: "Definition of base has to precede definition of
derived contract". The merge alone would accept it. -/
theorem forward : (graphUnit [("C", ["A"]), ("A", [])]).env.basesOK = false ∧
    (graphUnit [("C", ["A"]), ("A", [])]).env.linearize "C" = some ["C", "A"] := by decide +kernel

def ring : Syn .unit := graphUnit [("P", ["Q"]), ("Q", ["R"]), ("R", ["P"])]

/-- A cycle of three contracts is refused by admission and at every fuel. -/
theorem ring_refused : ring.env.basesOK = false ∧ ∀ n, ring.env.linearizeF n "P" = none :=
  have h : CyclePath ring.env "P" "P" :=
    .step (b := "Q") (by decide +kernel) (.step (b := "R") (by decide +kernel)
      (.direct (by decide +kernel)))
  ⟨by decide +kernel, h.linearizeF_none⟩

/-- `library A {} contract C is A {}`; solc: "Libraries cannot be inherited from." -/
theorem library_base : (Syn.unit (.cons (.library "A" .nil)
    (.cons (Qualified.contractIs "C" ⟨"A", []⟩) .nil))).env.basesOK = false := by decide +kernel

/-- `struct A { uint x; } contract C is A {}`; solc: "Contract expected." -/
theorem struct_base : (Syn.unit (.cons
    (.topPart (.struct "A" (.structMember (.elem (.int false 256 (by decide))) "x") .nil))
    (.cons (Qualified.contractIs "C" ⟨"A", []⟩) .nil))).env.basesOK = false := by decide +kernel

/-- `contract A {} contract A is A {}`; solc: "Identifier already declared." -/
theorem duplicate_illFormed (s : Settings) : ¬ WellFormed (resolveUnit s graphDuplicate) :=
  fun h => graphDuplicate_clashes h.noClash

end Refused

namespace Rename

variable {E E' : Env} {f : String → String}

/-- `f` carries the ancestors of `c` in `E` into `E'` without merging two of them. -/
structure Carries (E E' : Env) (f : String → String) (c : String) : Prop where
  inj : InjectsOn (Reaches E c) f
  bases : ∀ x, Reaches E c x → E'.bases (f x) = (E.bases x).map f

theorem Carries.base {c b : String} (h : Carries E E' f c) (hb : b ∈ E.bases c) :
    Carries E E' f b :=
  ⟨fun x y hx hy => h.inj x y (.step hb hx) (.step hb hy), fun x hx => h.bases x (.step hb hx)⟩

/-- The merge input of the renamed contract is the renamed merge input. -/
theorem merge_input {c : String} {Ls : List (List String)} (h : Carries E E' f c)
    (hlen : Ls.length = (E.bases c).reverse.length)
    (hch : ∀ (i : Nat) (b : String) (Lb : List String),
      (E.bases c).reverse[i]? = some b → Ls[i]? = some Lb → ExactLin E b Lb)
    (ih : ∀ (i : Nat) (b : String) (Lb : List String), (E.bases c).reverse[i]? = some b →
      Ls[i]? = some Lb → Carries E E' f b → ExactLin E' (f b) (Lb.map f)) :
    (E'.bases (f c)).reverse = (E.bases c).reverse.map f ∧
    (Ls.map (List.map f)).length = (E'.bases (f c)).reverse.length ∧
    (∀ (i : Nat) (b : String) (Lb : List String), (E'.bases (f c)).reverse[i]? = some b →
      (Ls.map (List.map f))[i]? = some Lb → ExactLin E' b Lb) ∧
    ∀ x ∈ (Ls ++ [(E.bases c).reverse]).flatten, Reaches E c x := by
  have he : (E'.bases (f c)).reverse = (E.bases c).reverse.map f := by
    rw [h.bases c .refl, List.map_reverse]
  refine ⟨he, by rw [he, List.length_map, List.length_map, hlen], fun i b Lb hb hLb => ?_,
    fun x hx => ?_⟩
  · rw [he, List.getElem?_map] at hb
    rw [List.getElem?_map] at hLb
    obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨L₀, hL₀, rfl⟩ := Option.map_eq_some_iff.mp hLb
    exact ih i b₀ L₀ hb₀ hL₀ (h.base (List.mem_reverse.mp (List.mem_of_getElem? hb₀)))
  · obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
    rcases List.mem_append.mp hl with hls | hbs
    · obtain ⟨i, b, hb, hLb⟩ := paired_get hlen hls
      exact .step (List.mem_reverse.mp (List.mem_of_getElem? hb))
        (((hch i b l hb hLb).mem_iff x).mp hxl)
    · cases List.mem_singleton.mp hbs
      exact .step (List.mem_reverse.mp hxl) .refl

theorem exact_rename {c : String} {L : List String} (ht : ExactLin E c L)
    (h : Carries E E' f c) : ExactLin E' (f c) (L.map f) := by
  induction ht with
  | mk hlen hch ht ih =>
    obtain ⟨he, hlen', hch', hs⟩ := merge_input h hlen hch ih
    have hm := ht.rename h.inj hs
    rw [List.map_append, List.map_singleton, ← he] at hm
    exact .mk hlen' hch' hm

theorem blocked_rename {c : String} (ht : GraphBlocked E c) (h : Carries E E' f c) :
    GraphBlocked E' (f c) := by
  induction ht with
  | merge hlen hch hm =>
    obtain ⟨he, hlen', hch', hs⟩ := merge_input h hlen hch
      fun i b Lb hb hLb hc => exact_rename (hch i b Lb hb hLb) hc
    have hm := hm.rename h.inj hs
    rw [List.map_append, List.map_singleton, ← he] at hm
    exact .merge hlen' hch' hm
  | base hb _ ih =>
    exact .base (by rw [h.bases _ .refl]; exact List.mem_map_of_mem hb) (ih (h.base hb))

/-- **Refuted: results change under renaming.** Success and refusal both carry over. -/
theorem linearize_rename (ha : E.basesOK = true) (ha' : E'.basesOK = true) {c : String}
    (h : Carries E E' f c) : E'.linearize (f c) = (E.linearize c).map (List.map f) := by
  rcases graph_trace_or_blocked ha c with ⟨L, ht⟩ | hb
  · rw [(linearize_exact_iff ha c L).mpr ht]
    exact (linearize_exact_iff ha' _ _).mpr (exact_rename ht h)
  · rw [(linearize_none_iff_blocked ha c).mpr hb]
    exact (linearize_none_iff_blocked ha' _).mpr (blocked_rename hb h)

/-- **Refuted: results change with the declaration order.** -/
theorem linearize_reorder (ha : E.basesOK = true) (ha' : E'.basesOK = true)
    (h : ∀ x, E'.bases x = E.bases x) (c : String) : E'.linearize c = E.linearize c := by
  have := linearize_rename (f := id) ha ha' (c := c)
    ⟨fun _ _ _ _ he => he, fun x _ => by rw [List.map_id]; exact h x⟩
  simpa only [id_eq, List.map_id_fun, Option.map_id_fun] using this

def swap : String → String
  | "A" => "D" | "D" => "A" | "B" => "C" | "C" => "B" | x => x

def swappedDiamond : Syn .unit :=
  graphUnit [("D", []), ("C", ["D"]), ("B", ["D"]), ("A", ["C", "B"])]

/-- `linearize_rename` at the diamond with `A`, `D` and `B`, `C` swapped: the order follows the
declarations, not the names. -/
theorem swapped : swappedDiamond.env.linearize "A" = some ["A", "B", "C", "D"] := by
  have hm := graphDiamond_exact.mem_iff
  have h : Carries graphDiamond.env swappedDiamond.env swap "D" :=
    ⟨fun x y hx hy => (by decide +kernel : ∀ x ∈ ["D", "C", "B", "A"], ∀ y ∈ ["D", "C", "B", "A"],
        swap x = swap y → x = y) x ((hm x).mpr hx) y ((hm y).mpr hy),
      fun x hx => (by decide +kernel : ∀ x ∈ ["D", "C", "B", "A"],
        swappedDiamond.env.bases (swap x) = (graphDiamond.env.bases x).map swap) x ((hm x).mpr hx)⟩
  have := linearize_rename graphDiamond_admitted (by decide +kernel) h
  rwa [graphDiamond_public] at this

end Rename

/-- info: 'Solidity.HuntC3Linearization.Qualified.dangling_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Qualified.dangling_wellFormed
/-- info: 'Solidity.HuntC3Linearization.Qualified.dangling_linearized' does not depend on any axioms -/
#guard_msgs in #print axioms Qualified.dangling_linearized
/-- info: 'Solidity.HuntC3Linearization.Qualified.shadowed_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Qualified.shadowed_wellFormed
/-- info: 'Solidity.HuntC3Linearization.Qualified.shadowed_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Qualified.shadowed_position
/-- info: 'Solidity.HuntC3Linearization.Qualified.renamed_refused' does not depend on any axioms -/
#guard_msgs in #print axioms Qualified.renamed_refused
/-- info: 'Solidity.HuntC3Linearization.Qualified.false_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Qualified.false_cycle
/-- info: 'Solidity.HuntC3Linearization.Qualified.graphValid_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Qualified.graphValid_refuses
/-- info: 'Solidity.HuntC3Linearization.Order.linearize_iff_solc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Order.linearize_iff_solc
/-- info: 'Solidity.HuntC3Linearization.Order.linearize_none_iff_solc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Order.linearize_none_iff_solc
/-- info: 'Solidity.HuntC3Linearization.Order.wide_observed' does not depend on any axioms -/
#guard_msgs in #print axioms Order.wide_observed
/-- info: 'Solidity.HuntC3Linearization.Order.wideReversed_observed' does not depend on any axioms -/
#guard_msgs in #print axioms Order.wideReversed_observed
/-- info: 'Solidity.HuntC3Linearization.Refused.repeated_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refused.repeated_refused
/-- info: 'Solidity.HuntC3Linearization.Refused.twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refused.twice
/-- info: 'Solidity.HuntC3Linearization.Refused.derived_first' does not depend on any axioms -/
#guard_msgs in #print axioms Refused.derived_first
/-- info: 'Solidity.HuntC3Linearization.Refused.forward' does not depend on any axioms -/
#guard_msgs in #print axioms Refused.forward
/-- info: 'Solidity.HuntC3Linearization.Refused.ring_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refused.ring_refused
/-- info: 'Solidity.HuntC3Linearization.Refused.library_base' does not depend on any axioms -/
#guard_msgs in #print axioms Refused.library_base
/-- info: 'Solidity.HuntC3Linearization.Refused.struct_base' does not depend on any axioms -/
#guard_msgs in #print axioms Refused.struct_base
/-- info: 'Solidity.HuntC3Linearization.Qualified.imported_refused' does not depend on any axioms -/
#guard_msgs in #print axioms Qualified.imported_refused
/-- info: 'Solidity.HuntC3Linearization.Refused.duplicate_illFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Refused.duplicate_illFormed
/-- info: 'Solidity.HuntC3Linearization.Rename.linearize_rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rename.linearize_rename
/-- info: 'Solidity.HuntC3Linearization.Rename.linearize_reorder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rename.linearize_reorder
/-- info: 'Solidity.HuntC3Linearization.Rename.swapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rename.swapped

end Solidity.HuntC3Linearization
