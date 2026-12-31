import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailLexLift

/-!
# The step from a hoist to its `.callRet`, at every name

At `DispatchReserve.raised Callable` the hoist of `f(as)` rises to its `.callRet` at a name outside
`Callable`, unless the reserve is at most `u sc f` (`hoist_callRet_iff`). The call tail makes that step
only for the callee itself, once the guards before it have passed (`hoist_callRet`). At an undeclared
name, unless it is of function type, the arm that is left asks for none (`untyped_silent`):

| `f` | the step from the hoist of `f(…)` |
|---|---|
| a type that is a cast, an enum, `#array` | none: `Reaches` |
| `address`, a name of `Conversion.earlierBuiltin` such as `keccak256`, a struct | none if `f` is undeclared: `Reaches.undeclared` |
| other names, such as `bool8`, `bytes`, `#abiBytes8`, `#sliceV` | possible if `f` is declared or of function type |

Runs below make the step at function-typed locals of the last row. The hoists at `uint8`, `address` and
`keccak256` ask for none there, but the `.callRet` of `#callValue(f, …)` does.

`entry r u` charges a name of `Raised sc` at least `r`, and any other what `u sc` says, for a call and for
a head alike. So for arguments that cost no more the step is no rise at any name, from a hoist
(`hoist_enters`), from a statement with the call in it (`statement_enters`) or from a call statement
(`call_hoists`). `Raised sc` has `#callValue` and the names that `sc` does not declare, except those of
`Written` and `#sliceV`; `partners` adds a declared name that `SliceCodings.Charges` ties to a raised one.

* Every raised name pays where `r` bounds the charges (`entry_pays`). Only `#callValue` and undeclared
  names may dispatch (`CallArm.elabCallRetCore_no_dispatch`), so `raised_undeclared` names the rest.
* `leading` and `payment` meet the conditions that `Callable` meets (`final_conditions`).
* The two forms agree at `f` exactly where `r ≤ u sc f`, or `f` is raised and `Callable` (`agree_iff`), and
  so do the components at entries with such calls only (`value_agree`). An undeclared `Callable` name
  is raised (`raised_callable`), a declared one only if it is `#callValue`.

**What is left**: a dispatch through an undeclared name of function type that is in `Written` or is
`#sliceV`. If names of `Written` are free, it does not rise in a scope that declares no raised and no
charged name (`calm_dispatch`), so not where these are Solidity identifiers (`source_dispatch`); names
made by a front end are not examined. In another scope the landed conditions can exclude it:
`bool8_conflict` for any two light components, at a function `#sliceCopy`, and `view_conflict` for one
component, such as `leading`, at a function `#callValue`. The other steps that `DispatchReserve` lists
as missing, its `OutputsKeep` and `RawOpens` are not treated here, and
**`Solidity.Goals.elabKernelTotal` is not proved here**.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedEntry
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm
open ElabAgree.HoistCallTailDecreases (Dispatched ValueCall Requests)
open StatementLexLift (pair Stays)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open TryPushCodings (Written)
open DispatchReserve

variable {C : Contract} {sc : ElabScope} {f g : String} {args as as' : List RawExpr}
  {res : Option (Var × PrimTy)} {w : Nat} {t c₀ rn sf : Bool}

abbrev Undeclared (sc : ElabScope) (f : String) : Prop := sc.funs.all (·.1 != f) = true

/-- What the guards of `hoistWith` before its function calls leave of a name `f`: no conversion, and
if `sc` does not declare it, no built-in and no struct either. -/
structure Reaches (C : Contract) (sc : ElabScope) (f : String) : Prop where
  enum : lookupBy f C.enums = none
  cast : castTy? f = none
  array : f ≠ "#array"
  undeclared : Undeclared sc f → Conversion.earlierBuiltin f = false ∧ f ≠ "address" ∧
    (C.structFields f).isEmpty = true

/-- **A function call of the tail meets the guards.** -/
theorem reaches (h : Dispatched C sc f args) : Reaches C sc f := by
  obtain ⟨⟨generic, literal, later⟩, unselected, plain⟩ := h
  simp only [Conversion.select, generic, literal, later, Option.isSome_none, Bool.or_false,
    Bool.false_eq_true, if_false] at unselected
  split at unselected; · cases unselected
  next ne =>
  refine ⟨?_, ?_, ?_, fun free => ⟨?_, ?_, ?_⟩⟩
  · cases h : lookupBy f C.enums <;> simp_all
  · cases h : lookupBy f C.enums <;> cases h' : castTy? f <;> simp_all
  · rintro rfl; exact absurd generic (by simp [Conversion.dedicated])
  · simpa [free] using later
  · simpa [free] using ne
  · simpa [free] using plain

/-- **A request of the call tail for a `.callRet` is for the callee itself**, which meets the
guards. So the hoist of a cast, of an enum conversion or of `#array`, and that of an undeclared
built-in, `address` or struct, makes none in the tail. -/
theorem hoist_callRet {R : RawExpr → RawExpr → Prop}
    (h : TailLexLift.TailRequest C R sc f args (.callRet g as res w t c₀ rn sf)) :
    g = f ∧ Reaches C sc f := by
  have none {a : RawExpr} : ¬ Requests C R a (.callRet g as res w t c₀ rn sf) := fun r => by
    generalize e : Call.callRet g as res w t c₀ rn sf = i at r
    induction r <;> simp_all
  cases h with
  | conversion _ _ r | argument _ _ _ r | base _ r => exact (none r).elim
  | declaredResult d => exact ⟨rfl, reaches d⟩
  | valueResult _ _ v => exact ⟨rfl, reaches v.dispatched⟩

/-- **An undeclared name that is not of function type asks for none**: production then runs this
part of its declared-call arm, which makes no request. -/
theorem untyped_silent [FreshNames] (k : DecodeKnot C) (P : SProg C) (st : ECtx × Nat)
    (memo : CallMemo) (ne : f ≠ callValueName) (free : Undeclared sc f) :
    DecodeTrace C k (fun K => HoistCallResult.declaredCallResult C K f P args) sc st memo [] := by
  obtain ⟨sites, trace, all⟩ := HoistCallResult.declaredCallResult_trace C k f P args sc st memo
    (beq_eq_false_iff_ne.mpr ne)
  cases sites with
  | nil => exact trace
  | cons s _ =>
    obtain ⟨_, _, _, g, d, found, _⟩ := all s (.head _)
    exact absurd (List.find?_some found) (by
      simpa using List.all_eq_true.mp free _ (List.mem_of_find?_eq_some found))

/-- A name of `Written` starts with one of these pairs. -/
theorem unwritten {c d : Char} {cs : List Char} (eq : f.data = c :: d :: cs)
    (other : c ∉ ['u', 'i', 'b'] ∧ (c, d) ∉ [('a', 'd'), ('k', 'e'), ('#', 'b'), ('#', 'a')]) :
    ¬ Written f := fun h => by
  have get : f.get 0 = c := by simp [String.get, String.utf8GetAux, eq]
  have first {s : String} (hs : 0 < s.endPos.byteIdx) (ne : f.get 0 ≠ s.get 0) :=
    HoistConditional.prefix_first_ne_export f s hs ne
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
  have narrow : narrowTy? f = none := by
    unfold narrowTy?; rw [first (s := "uint") (by decide) (get ▸ other.1.1),
      first (s := "int") (by decide) (get ▸ other.1.2.1)]; rfl
  have bytes : bytesTy? f = none := by
    unfold bytesTy?; rw [first (s := "bytes") (by decide) (get ▸ other.1.2.2)]; rfl
  have cast : castTy? f = none := by
    unfold castTy?; rw [narrow]; dsimp only
    split <;> first | rfl | (simp at eq; simp [← eq.1] at other)
  cases h with
  | type p n => unfold tyName at eq; split at eq <;> cases p <;>
      simp [PrimTy.toStr, toString] at eq <;> simp [← eq.1] at other
  | primitive h =>
    rcases h with h | h | rfl | rfl
    · simp [bytes] at h
    · simp [cast] at h
    all_goals simp at eq; simp [← eq.1, ← eq.2.1] at other
  | fixed h =>
    simp only [TryPushCodings.fixedNames, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [bytesIndexName, bytesLitName] at eq <;> simp [← eq.1, ← eq.2.1] at other
  | bytePrefix n => simp at eq; simp [← eq.1, ← eq.2.1] at other
  | mark n => simp [abiBytesMark, toString] at eq; simp [← eq.1, ← eq.2.1] at other

/-- The name whose charge `SliceCodings.Charges` ties to that of `f`: `f` is raised with it. -/
def partners (f : String) : List String :=
  if f = "#sliceAt" then ["#sliceIndex"] else if f = "#sliceDecode" then ["abi.decode"]
  else if f = "abi.decode" then ["#sliceDecode"] else []

/-- The names raised in `sc`. -/
def Raised (sc : ElabScope) (f : String) : Prop :=
  f = callValueName ∨ (∃ g ∈ f :: partners f, Undeclared sc g) ∧ ¬ Written f ∧ f ≠ sliceViewName

/-- **The scheme**: `charge`, for a call and for a head alike. -/
noncomputable def entry (r : Nat) (u : ElabScope → String → Nat) (p : Part) (sc : ElabScope) :
    Scheme := scheme (charge (Raised sc) r (u sc)) (charge (Raised sc) r (u sc)) p

variable {r : Nat} {u : ElabScope → String → Nat} {p : Part} {S : ElabScope → Scheme}

/-- An undeclared name is raised, or one of the two exceptions. -/
theorem raised_undeclared (free : Undeclared sc f) :
    Raised sc f ∨ Written f ∨ f = sliceViewName :=
  Classical.byCases .inl fun h => .inr <| Classical.byContradiction fun no =>
    h (.inr ⟨⟨f, .head _, free⟩, fun w => no (.inl w), fun e => no (.inr e)⟩)

/-- An undeclared `Callable` name is raised. -/
theorem raised_callable (h : Callable f) (free : Undeclared sc f) : Raised sc f :=
  (raised_undeclared free).resolve_right fun k => k.elim (callable_written f · h) fun e => by
    subst e; rcases h with h | ⟨h, _⟩ <;> exact absurd h (by decide)

/-- **A fresh name of the default spelling is raised** where it is undeclared. -/
theorem raised_fresh {k : Nat} (free : Undeclared sc (@seName (.ofPrefixes "se" "sp" "ie" "mv") k)) :
    Raised sc (@seName (.ofPrefixes "se" "sp" "ie" "mv") k) := by
  have eq : (@seName (.ofPrefixes "se" "sp" "ie" "mv") k).data = 's' :: 'e' :: (toString k).data := rfl
  refine ((raised_undeclared free).resolve_right fun h => h.elim (unwritten eq (by decide)) fun h => ?_)
  rw [h] at eq; simp [sliceViewName] at eq

theorem raised_written (h : Written f) : ¬ Raised sc f := fun k => k.elim
  (fun e => callable_written f h (.inl e)) (·.2.1 h)

/-- The head and the call cost the same: both directions, at every name. -/
theorem enter (f) : (entry r u p sc).head f = (entry r u p sc).w.call f := by simp only [entry, scheme_call]

/-- **The hoist of a call does not rise to its `.callRet`**, at any name, if the arguments cost no more. -/
theorem hoist_enters
    (args' : exprPotentials (entry r u p sc).w as' ≤ exprPotentials (entry r u p sc).w as) : value (entry r u p) (.callRet f as' res w t c₀ rn sf) sc ≤
      value (entry r u p) (.hoist (.call f as)) sc := by
  have := enter (r := r) (u := u) (p := p) (sc := sc) f
  simp only [value, exprPotential]; omega

/-- The same from a statement with an expression that costs at least the call. -/
theorem statement_enters {s : RawStmt} {e : RawExpr} (mem : e ∈ s.exprs)
    (within : exprPotential (entry r u p sc).w (.call f as) ≤ exprPotential (entry r u p sc).w e)
    (args' : exprPotentials (entry r u p sc).w as' ≤ exprPotentials (entry r u p sc).w as) :
    value (entry r u p) (.callRet f as' res w t c₀ rn sf) sc ≤ value (entry r u p) (.stmt s) sc :=
  Nat.le_trans (hoist_enters args') (Nat.le_trans within (Nat.le_trans
    ((weight_le.mp (Nat.le_refl _)).1 e mem) (Nat.le_add_right _ _)))

/-- A call statement does not rise to the hoist of its call. -/
theorem call_hoists : value (entry r u p) (.hoist (.call f as)) sc ≤
    value (entry r u p) (.stmt (.call (.name f) as)) sc :=
  statement_hoist (Nat.le_of_eq (enter f).symm)

/-- The captured call of `#callValue` does not rise. -/
theorem captured [FreshNames] : FreshCallValuePayment.CaptureStays C (value (entry r u p)) :=
  captured_stays (fun _ => scheme_light ..) fun _ => Nat.le_of_eq (enter _).symm

/-- **A raised name pays**, where `r` bounds the charges. -/
theorem entry_pays [FreshNames] (low : ∀ g, u sc g ≤ r) (h : Raised sc f) :
    Pays (entry r u p sc) sc f := by
  have cover (g) : charge (Raised sc) r (u sc) g ≤ charge (Raised sc) r (u sc) f := by
    have := (charge_le (K := Raised sc) (r := r) (u sc) g).2; have := low g; have := low f
    rw [show charge (Raised sc) r (u sc) f = max (u sc f) r from if_pos h]; omega
  exact ⟨scheme_light .., fun g _ => by simpa only [entry, scheme_call] using cover g,
    fun g => by simpa only [entry, scheme_call] using cover g⟩

/-- The hoist of `#callValue(g, …)` does not rise to that of `g(…)`. -/
theorem entry_declared (low : ∀ g, u sc g ≤ r) (g : String) :
    value (entry r u p) (.hoist (.call g as)) sc ≤
      value (entry r u p) (.hoist (.call callValueName (.name g :: as))) sc := by
  refine declared_hoist ?_
  have := (charge_le (K := Raised sc) (r := r) (u sc) g).2; have := low g
  simp only [entry, scheme_call]; rw [charge.eq_def _ _ _ callValueName, if_pos (.inl rfl)]; omega

/-- **A dispatch through any name `f`**, where the functions in scope, the literal of a panic and
`address` cost no more than its head. -/
theorem free_dispatch [FreshNames] (L : Light (S sc))
    (scope : ∀ g, sc.funs.any (·.1 == g) = true →
      (S sc).w.call g ≤ (S sc).head f ∧ (S sc).head g ≤ (S sc).head f)
    (lit : (S sc).w.call bytesLitName ≤ (S sc).head f)
    (address : (S sc).w.call "address" ≤ (S sc).head f) :
    OutsideOrdinary.LeadingBounds C (value S) sc f args res
      (value S (.callRet f args res w t false rn sf) sc) := by
  have name (z : String) : exprPotential (S sc).w (.name z) = 0 := L.atom
  have operand {e} (h : Operand args e) :
      exprPotential (S sc).w e ≤ exprPotentials (S sc).w args := by
    rcases h with h | ⟨z, rfl⟩
    · exact argument_le _ h
    · exact Nat.le_trans (Nat.le_of_eq (name z)) (Nat.zero_le _)
  have names {as} (h : DispatchNames as) : exprPotentials (S sc).w as = 0 :=
    Nat.le_zero.mp <| potentials_le _ _ _ fun e he => by
      obtain ⟨z, rfl⟩ := h e he; exact Nat.le_of_eq (name z)
  have plain {T y} {e : RawExpr} (h : exprPotential (S sc).w e ≤ (S sc).head f) :
      value S (.stmt (.decl T y (some e))) sc ≤ value S (.callRet f args res w t false rn sf) sc :=
    Fits.value ⟨rfl, weight_le.mpr ⟨fun x hx => by
      cases List.mem_singleton.mp hx; exact Nat.le_trans h (Nat.le_add_right _ _),
      Nat.zero_le _, nofun⟩⟩
  constructor
  case capture => exact fun s hs => Nat.le_trans (capture_le L hs) (Nat.le_add_left _ _)
  case destination => exact fun T y => Fits.value ⟨rfl, weight_le.mpr ⟨nofun, Nat.zero_le _, nofun⟩⟩
  case memoryChain =>
    intro tag dst as cands ht hn _ hc
    refine chain_le L (body := fun g => .assign (.name dst) (.call g as))
      (Nat.le_trans (operand ht) (Nat.le_add_left _ _)) cands
      (fun c hm => ⟨rfl, weight_le.mpr ⟨?_, Nat.zero_le _, nofun⟩⟩)
      (fail_le L (Nat.le_trans lit (Nat.le_add_right _ _)) (by unfold memoryFail; split <;> simp))
    have := (scope c.1 (hc.2 c hm)).1
    simp only [RawStmt.exprs, List.forall_mem_cons, exprPotential, L.atom, names hn]
    exact ⟨Nat.zero_le _, Nat.le_trans this (Nat.le_add_right _ _), nofun⟩
  case candidate =>
    intro _ g as hg hn _
    have := scope g hg
    rw [candidate_value L, names hn]; simp only [value]; split <;> omega
  case selectorChain =>
    intro _ r sl as k s ha _ _ chain
    exact (selectorChain_le (S := S) L chain (Nat.le_trans (potentials_le _ _ _ fun e he =>
      operand (ha e he)) (Nat.le_add_left _ _))).value
  case receiver =>
    exact fun _ T y a => plain (by simpa [exprPotential, exprPotentials, L.atom] using address)
  all_goals
    exact fun _ => by intros; exact plain (by
      simp [exprPotential, L.atom, L.binary .div nofun, L.binary .sub nofun, L.binary .mul nofun])

/-- In a scope that declares neither a raised nor a charged name, no dispatch rises, whatever `f` is,
if the names of `Written` are free. -/
theorem calm_dispatch [FreshNames] (free : ∀ g, Written g → u sc g = 0)
    (calm : ∀ g, sc.funs.any (·.1 == g) = true → ¬ Raised sc g ∧ u sc g = 0) :
    OutsideOrdinary.LeadingBounds C (value (entry r u p)) sc f args res
      (value (entry r u p) (.callRet f args res w t false rn sf) sc) := by
  have zero {g} (h : ¬ Raised sc g) (h' : u sc g = 0) : charge (Raised sc) r (u sc) g = 0 :=
    (if_neg h).trans h'
  refine free_dispatch (scheme_light ..) (fun g hg => ?_) ?_ ?_ <;>
    simp only [entry, scheme_call]
  · rw [zero (calm g hg).1 (calm g hg).2]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · have h : Written bytesLitName := .fixed (by decide)
    rw [zero (raised_written h) (free _ h)]; exact Nat.zero_le _
  · have h : Written "address" := .primitive (.inr (.inr (.inr rfl)))
    rw [zero (raised_written h) (free _ h)]; exact Nat.zero_le _

/-- The reserve keeps the conditions of the slice files. -/
theorem entry_slices (low : ∀ g, u sc g ≤ r) (view : u sc sliceViewName = 0)
    (charges : SliceCodings.Charges (u sc)) :
    SliceCodings.Charges (charge (Raised sc) r (u sc)) := by
  have at_ : ¬ Written "#sliceAt" := unwritten rfl (by decide)
  have coder : ¬ Written "abi.decode" ∧ ¬ Written "#sliceDecode" :=
    ⟨unwritten rfl (by decide), unwritten rfl (by decide)⟩
  have pays {f} (h : Raised sc f) : charge (Raised sc) r (u sc) f = r :=
    (if_pos h).trans (Nat.max_eq_right (low f))
  have keep (f) (h : ¬ Raised sc f) : charge (Raised sc) r (u sc) f = u sc f := if_neg h
  have view' : ¬ Raised sc sliceViewName := fun h => h.elim (by decide) (·.2.2 rfl)
  constructor
  · by_cases h : Raised sc "#sliceIndex"
    · have : Raised sc "#sliceAt" := .inr ⟨⟨_, .tail _ (.head _), by
        simpa [partners] using (h.resolve_left (by decide)).1⟩, at_, by decide⟩
      rw [pays h, pays this]; exact Nat.le_refl _
    · rw [keep _ h]; exact Nat.le_trans charges.element (charge_le _ _).1
  · have tied : Raised sc "abi.decode" ↔ Raised sc "#sliceDecode" := by
      simp [Raised, partners, coder, show "abi.decode" ≠ callValueName by decide,
        show "#sliceDecode" ≠ callValueName by decide, show "abi.decode" ≠ sliceViewName by decide,
        show "#sliceDecode" ≠ sliceViewName by decide, or_comm]
    rw [keep _ view', view]
    by_cases h : Raised sc "abi.decode"
    · rw [pays h, pays (tied.mp h)]; exact Nat.le_refl _
    · rw [keep _ h, keep _ (h <| tied.mpr ·)]; have := charges.decode; omega

/-- **The two forms agree at `f` exactly here.** -/
theorem agree_iff : ((entry r u p sc).w.call f = (raised Callable r u p sc).w.call f ∧
      (entry r u p sc).head f = (raised Callable r u p sc).head f) ↔
    r ≤ u sc f ∨ Raised sc f ∧ Callable f := by
  simp only [entry, raised, scheme_call, charge]
  by_cases h : Raised sc f <;> by_cases k : Callable f <;> simp only [h, k, if_true, if_false] <;>
    simp <;> omega

open Classical in
/-- **The two components agree** at an entry whose calls all have such names. -/
theorem value_agree (i : Call) (calls : ∀ e ∈ charged i,
      LoopCodings.calls (fun f => !decide (r ≤ u sc f ∨ Raised sc f ∧ Callable f)) e = 0) :
    value (entry r u p) i sc = value (raised Callable r u p) i sc := by
  have at_ (f) (h : (!decide (r ≤ u sc f ∨ Raised sc f ∧ Callable f)) = false) :=
    (agree_iff (r := r) (u := u) (p := p)).mpr (of_decide_eq_true (Bool.not_inj h))
  simp only [entry, raised, scheme_call] at at_
  have one := value_mono (p := p) (fun f h =>
    ⟨Nat.le_of_eq (at_ f h).1, Nat.le_of_eq (at_ f h).2⟩) i sc calls
  have two := value_mono (p := p) (fun f h =>
    ⟨Nat.le_of_eq (at_ f h).1.symm, Nat.le_of_eq (at_ f h).2.symm⟩) i sc calls
  exact Nat.le_antisymm (by cases i <;> exact one) (by cases i <;> exact two)

/-- The leading count and the payment, with the reserves of `DispatchReserve`. -/
noncomputable abbrev leading : ElabScope → Scheme := entry 1 LeadingCount.lead .leading
noncomputable abbrev payment : ElabScope → Scheme := entry 3 (fun _ => sliced hoistWeights.call) .payment

/-- Every raised name pays at both. -/
theorem final_pays [FreshNames] (h : Raised sc f) : Pays (leading sc) sc f ∧ Pays (payment sc) sc f :=
  ⟨entry_pays (fun g => (charges_low g).1) h, entry_pays (fun g => (charges_low (sc := sc) g).2) h⟩

/-- **Both meet the landed conditions** for the passes, narrowing, the loops and the slices. -/
theorem final_conditions (sc : ElabScope) :
    PassPaymentCharges.FreeWrites (payment sc).w.call ∧
    TryPushCodings.Conditions (exprPotential (leading sc).w) ∧
    LoopPaymentCharges.Charges (payment sc).w.call ∧
    SliceCodings.Charges (payment sc).w.call ∧ SliceCodings.Charges (leading sc).w.call := by
  have passes := reserved_passes (K := Raised sc) (fun _ => raised_written) sc
  refine ⟨passes.1, passes.2, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (if_neg (raised_written (.fixed (by decide)))).trans (by decide)
  · exact Nat.le_trans (by decide) (charge_le (K := Raised sc) (r := 3) _ "#sliceCopy").1
  · exact entry_slices (u := fun _ => sliced hoistWeights.call)
      (fun g => (charges_low (sc := sc) g).2) (show sliced hoistWeights.call sliceViewName = 0 by decide)
      (show SliceCodings.Charges (sliced hoistWeights.call) from ⟨by decide, by decide⟩)
  · exact entry_slices (fun g => (charges_low g).1) (LeadingCount.lead_other (by decide))
      (LeadingCount.slice_charges sc)

/-- **No dispatch rises** at either where no function in scope is named `abi.decode` or with a
leading `#`; neither is a Solidity identifier. -/
theorem source_dispatch [FreshNames]
    (source : ∀ g, sc.funs.any (·.1 == g) = true → g.get 0 ≠ '#' ∧ g ≠ "abi.decode") :
    OutsideOrdinary.LeadingBounds C (value leading) sc f args res
      (value leading (.callRet f args res w t false rn sf) sc) ∧
    OutsideOrdinary.LeadingBounds C (value payment) sc f args res
      (value payment (.callRet f args res w t false rn sf) sc) := by
  have names : ∀ s ∈ ["#sliceAt", "#sliceDecode", callValueName, "#slice", "#sliceCopy"],
      s.get 0 = '#' := by decide
  have ne (g) (hg : sc.funs.any (·.1 == g) = true) (s) (hs : s ∈ _) : g ≠ s :=
    fun e => (source g hg).1 (e ▸ names s hs)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ne
  have calm (g) (hg : sc.funs.any (·.1 == g) = true) : ¬ Raised sc g := by
    simp only [Raised, partners, ne g hg, source g hg, if_false, List.mem_singleton,
      exists_eq_left, false_or]
    intro ⟨free, _⟩
    obtain ⟨d, hd, eq⟩ := List.any_eq_true.mp hg
    simpa [eq_of_beq eq] using List.all_eq_true.mp free d hd
  constructor <;> refine calm_dispatch (fun g h => ?_) fun g hg => ⟨calm g hg, ?_⟩
  · exact LeadingCount.lead_other (PassCodings.coding_unwritten h)
  · exact LeadingCount.lead_declared hg
  · by_cases e : g = bytesLitName; · subst e; decide
    · exact PassPaymentCharges.sliced_free.free g h e
  · simp [sliced, hoistWeights, ne g hg]

/-- **A name that the passes write cannot pay for a candidate `#sliceCopy`** under the landed
conditions, if its `.callRet` does not rise from its hoist. -/
theorem written_conflict [FreshNames] {A B : ElabScope → Scheme} (LA : Light (A sc))
    (LB : Light (B sc)) (passes : TryPushCodings.Conditions (exprPotential (A sc).w))
    (writes : PassPaymentCharges.FreeWrites (B sc).w.call)
    (loops : LoopPaymentCharges.Charges (B sc).w.call) (h : Written f) (x : Var × PrimTy)
    (enters : Stays (pair (value A) (value B)) (.callRet f [] res w t c₀ rn sf) sc
      (pair (value A) (value B) (.hoist (.call f [])) sc)) :
    ¬ Stays (pair (value A) (value B)) (.stmt (candidateCall (some x) [] "#sliceCopy")) sc
      (pair (value A) (value B) (.callRet f [] res w t c₀ rn sf) sc) := fun low => by
  have none : (A sc).w.call f = 0 ∧ (B sc).w.call f = 0 := by
    refine ⟨Nat.le_zero.mp (passes.written f [] h), ?_⟩
    by_cases e : f = bytesLitName; · subst e; exact loops.literal
    · exact writes.free f h e
  have copy := loops.copy
  rw [NestedOrdinaryOutside.stays_pair_iff, NestedOrdinaryOutside.NestedLow] at enters low; rw [candidate_value LA, candidate_value LB] at low
  simp only [value, exprPotential, exprPotentials, Option.isSome_some, if_true, none] at enters low; omega

def copier : FunDecl := { params := [], rets := [("uint", .prim .uint)], body := [] }
/-- One function `#sliceCopy`, which returns a `uint`. -/
def world : Contract := { vars := [], funs := [("#sliceCopy", copier)] }
/-- The scope of a later function of `world`. -/
def later : ElabScope := { funs := world.funs, top := false }

/-- **At a function-typed local `bool8` the landed conditions conflict**: the tail asks for the
`.callRet`, and no pair of components that meets them stays there and at the candidate. -/
theorem bool8_conflict [FreshNames] {R : RawExpr → RawExpr → Prop} (x : Var × PrimTy) :
    TailLexLift.TailRequest world R later "bool8" []
      (.callRet "bool8" [] (some x) w false false true false) ∧
    ∀ A B : ElabScope → Scheme, Light (A later) → Light (B later) →
      TryPushCodings.Conditions (exprPotential (A later).w) →
      PassPaymentCharges.FreeWrites (B later).w.call →
      LoopPaymentCharges.Charges (B later).w.call →
      Stays (pair (value A) (value B)) (.callRet "bool8" [] (some x) w false false true false) later
        (pair (value A) (value B) (.hoist (.call "bool8" [])) later) →
      ¬ NestedOrdinaryOutside.Shapes world later "bool8" [] (some x) fun i =>
        Stays (pair (value A) (value B)) i later
          (pair (value A) (value B) (.callRet "bool8" [] (some x) w false false true false) later) := by
  constructor
  · have first (s : String) (hs : 0 < s.endPos.byteIdx) (ne : "bool8".get 0 ≠ s.get 0) :=
      HoistConditional.prefix_first_ne_export "bool8" s hs ne
    have cast : castTy? "bool8" = none := by
      unfold castTy? narrowTy?
      rw [first "uint" (by decide) (by decide), first "int" (by decide) (by decide)]; rfl
    have early : Conversion.earlierBuiltin "bool8" = false := by
      unfold Conversion.earlierBuiltin; rw [first "#bytesPrefix" (by decide) (by decide)]; decide
    refine .valueResult x w (h := .name "bool8") (rest := [])
      ⟨⟨⟨rfl, rfl, ?_⟩, ?_, ?_⟩, .inr ⟨by decide, rfl, rfl⟩, ?_⟩
    · rw [early, Bool.and_false]
    · simp only [Conversion.select, early, cast]; decide
    all_goals first | decide | (rintro _ ⟨⟩; decide)
  · exact fun A B LA LB passes writes loops enters all =>
      written_conflict LA LB passes writes loops (.type .bool 8) x enters
        (all.candidate rfl "#sliceCopy" [] (by decide) (fun _ h => nomatch h) rfl)

/-- **Nor can `#sliceV` for a candidate `#callValue`** where that name pays, `abi.decode` is charged,
the slice conditions hold and the entries do not rise. -/
theorem view_conflict [FreshNames] {R : ElabScope → Scheme}
    (slices : SliceCodings.Charges (R sc).w.call) (P : Pays (R sc) sc callValueName)
    (enters : ∀ f ∈ [callValueName, sliceViewName], (R sc).head f ≤ (R sc).w.call f)
    (hoists : (R sc).w.call "#sliceDecode" ≤ (R sc).head "#sliceDecode")
    (decode : 0 < (R sc).w.call "abi.decode") (x : Var × PrimTy) :
    ¬ value R (.stmt (candidateCall (some x) [] callValueName)) sc ≤
      value R (.callRet sliceViewName [] res w t c₀ rn sf) sc := fun low => by
  have none : DispatchNames [] := fun _ h => nomatch h
  have := (dispatch_iff P.light none none x _).mp low
  have := slices.decode; have := P.head "#sliceDecode"; have := enters _ (.head _); have := enters _ (.tail _ (.head _))
  omega

example [FreshNames] (free : Undeclared sc "abi.decode") (x : Var × PrimTy) :
    ¬ value leading (.stmt (candidateCall (some x) [] callValueName)) sc ≤
      value leading (.callRet sliceViewName [] res w t c₀ rn sf) sc :=
  view_conflict (final_conditions sc).2.2.2.2 (final_pays (.inl rfl)).1
    (fun _ _ => Nat.le_of_eq (enter _)) (Nat.le_of_eq (enter _).symm)
    (by have h := (raised_undeclared free).resolve_right (·.elim (unwritten rfl (by decide)) (by decide))
        simp only [entry, scheme_call]; rw [charge, if_pos h]; omega) x

/-- Callbacks that stop at the first call they are asked for, to run production. -/
private def spy : DecodeKnot world
  | .hoist _ => pure ([], .num 0)
  | .stmt (.assign _ (.call g _)) => throw s!"calls {g}"
  | .stmt _ => pure []
  | .callRet g .. => throw s!"callRet {g}"

/-- What the entry `i` asks for, where the names `locals` have the type of `copier`. -/
private def asks (locals : List String) (i : Call) : String :=
  let ty := (FunDecl.sigTy? world copier).getD ""
  match knotF world spy i later (locals.map fun f => (f, .val .uint 256 [("#" ++ ty, 1)]), 0) {} with
  | .ok _ => ""
  | .error e => e

private def hoisted (locals : List String) (f : String) := asks locals (.hoist (.call f [.num 0]))
private def res₀ : Option (Var × PrimTy) := some (.fresh "x" 0, .uint)

#guard ["bool8", "bytes", "#abiBytes8", "#sliceV"].all fun f => hoisted [f] f == s!"callRet {f}" &&
  hoisted [] f == s!"{f} is not a function declared before this one" &&
  asks [f] (.callRet f [] res₀ 256 false false false false) == "calls #sliceCopy"
#guard ["uint8", "address", "keccak256", "abi.encode", "#array"].all fun f => hoisted [f] f == "" &&
  asks [f] (.callRet callValueName [.name f] res₀ 256 false false false false) == s!"callRet {f}"

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedEntry.hoist_callRet' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hoist_callRet
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedEntry.final_conditions' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms final_conditions
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedEntry.source_dispatch' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms source_dispatch
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedEntry.bool8_conflict' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bool8_conflict

end Solidity.ElabKnotLaws.RankClosed.RaisedEntry
