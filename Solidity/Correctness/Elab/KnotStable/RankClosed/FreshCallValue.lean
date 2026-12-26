import Solidity.Correctness.Elab.KnotStable.DeclaredCallValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.Dispatch

/-! The Call arm at an undeclared `#callValue` when a fresh name spells `#callValue`.
`Dispatch.outsideAgree` excludes such a `FreshNames`; the goal does not (`fresh_callValue`).

* **What the capture reaches.** The capture of `#callValue(e, as…)` takes the fresh name of the
  current counter and calls `as…` through it (`selection_run`). A branch that calls
  `#callValue(as…)` comes from that clash only; the call has one argument less, at the parent's
  scope with `top` cleared (`self_run`). No candidate of the memory dispatch is `#callValue`
  (`memory_avoids`). Without a capture, a local named `#callValue` as `e` reaches `#callValue(as…)`
  too; `Dispatch.named` bounds that call.
* **The inequality** `CapturePays p`: the statement `#callValue(as…)` lies below the parent
  `#callValue(e, as…)`. It is about the potential, raw syntax and the scope, in any well-founded
  order. A second hypothesis is needed for `OutsideAgree` at every `FreshNames`: the other bounds
  and callees (`outsideAgree_of_bounds`), or the landed comparisons `Keeps` (sufficient, not
  minimal; `outsideAgree_of_keeps`).
* **The landed `potential` does not pay** unless `e` outweighs `as` (`landed_short`): with a clash
  the cut agreement fails at some knot, in every contract (`landed_disagrees`). That knot is not
  the measured one, so `OutsideAgree` at `potential` is neither proved nor refuted for such names.
  This refutes a route, not `Solidity.Goals.elabKernelTotal`.
* **A potential that pays**: `refined C`, the landed one on a finer scale. `outsideAgree_refined`
  proves `OutsideAgree` there for every `FreshNames` and contract.

`CapturePays` asks for every `e` and both values of `top`, as `CallValueBounds` does. The runs need
it for a typed `e` only. Below the top it is necessary at any knot where the parent succeeds with
a result and agrees with its cut (`pays_of_agree`). No theorem here proves `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankClosed.FreshCallValue
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional
open RankPotential RankCompose CallArm

variable {C : Contract} {sc : ElabScope} {e : RawExpr} {as : List RawExpr}
  {res : Option (Var × PrimTy)} {w : Nat} {t rn sf : Bool}

/-- No function in scope is named `#callValue`. -/
abbrev Undeclared (sc : ElabScope) : Prop := sc.funs.all (·.1 != callValueName) = true

/-! ## What the capture reaches -/

/-- `Returned` through a bind, with the state between. -/
private theorem bind_inv {β γ : Type} {x : ElabM β} {f : β → ElabM γ} {st st' : ECtx × Nat}
    {memo memo' : CallMemo} {v : γ} (h : Returned (x >>= f) sc st memo v st' memo') :
    ∃ a s m, Returned x sc st memo a s m ∧ Returned (f a) sc s m v st' memo' := by
  change (x sc st memo).bind (fun r => f r.1.1 sc r.1.2 r.2) = _ at h
  unfold Returned
  cases hx : x sc st memo with
  | error => rw [hx] at h; cases h
  | ok r => rw [hx] at h; exact ⟨_, _, _, rfl, h⟩

variable [FreshNames] {st st₁ : ECtx × Nat} {memo m₁ : CallMemo} {ss : List RawStmt} {Γ : ECtx}

/-- **Every selection that generates a branch**, with its state: the capture of `e` under the
fresh name of the *current* counter and the call through it, or one external call. -/
theorem selection_run
    (run : Returned (callValueSelect C e as res w rn) sc st memo (.inr (ss, Γ)) st₁ m₁) :
    ((∀ g, e = .name g → sc.funs.any (·.1 == g) = false ∧ fnTyOf? C st.1 g = none) ∧
      ∃ ty, fnTyOfExpr C st.1 e = some ty ∧ ss =
        [.decl (.named ty) (seName st.2) (some e), candidateCall res as (seName st.2)]) ∨
    (∃ r r' g s, e = .field r g ∧ (r' = r ∨ r' = .env .selfAddress) ∧
      GeneratedExtCall r' g as s ∧ ss = [s]) := by
  have shape := callValueSelect_out C ⟨_, _, _, _, run⟩
  unfold callValueSelect at run
  dsimp -zeta only at run
  extract_lets finish branch at run
  have hf {ts s m} (h : Returned (finish ts) sc s m (.inr (ss, Γ)) st₁ m₁) : ss = ts := by
    dsimp only [finish] at h
    obtain ⟨_, _, _, _, h⟩ := bind_inv h
    cases rn <;> rcases res with _ | ⟨x, q⟩ <;> dsimp only at h
    all_goals first
      | (cases h; rfl)
      | (obtain ⟨_, _, _, _, h⟩ := bind_inv h; cases h; rfl)
  have ⟨name, h⟩ : (∀ g, e = .name g → sc.funs.any (·.1 == g) = false ∧ fnTyOf? C st.1 g = none) ∧
      Returned (branch PUnit.unit) sc st memo (.inr (ss, Γ)) st₁ m₁ := by
    split at run
    · obtain ⟨_, _, _, hg, run⟩ := bind_inv run
      cases hg
      obtain ⟨_, _, _, hg, run⟩ := bind_inv run
      cases hg
      split at run
      · cases run
      · rename_i free
        rw [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at free
        exact ⟨by rintro _ ⟨⟩; exact free, run⟩
    · rename_i other
      exact ⟨fun g h => absurd h (other g), run⟩
  dsimp -zeta only [branch] at h
  obtain ⟨_, _, _, hg, h⟩ := bind_inv h
  cases hg
  split at h
  · split at h
    · obtain ⟨_, _, _, _, h⟩ := bind_inv h
      obtain ⟨_, _, _, _, h⟩ := bind_inv h
      rcases shape with ⟨_, _, two⟩ | ext
      · cases (hf h).symm.trans two
      · exact .inr ext
    · obtain ⟨_, _, _, hg, _⟩ := bind_inv h
      cases hg
  · split at h
    · rename_i ty typed
      obtain ⟨_, _, _, hg, h⟩ := bind_inv h
      cases hg
      obtain rfl := hf h
      exact .inl ⟨name, ty, typed, by cases res <;> rfl⟩
    · obtain ⟨_, _, _, hg, _⟩ := bind_inv h
      cases hg

/-- One counter at most spells `#callValue`. -/
theorem clash_unique {i j : Nat} (hi : seName i = callValueName) (hj : seName j = callValueName) :
    i = j := by
  have read := (FreshNames.roundTrip "se" (by simp) i).symm.trans
    ((congrArg FreshNames.parse (hi.trans hj.symm)).trans (FreshNames.roundTrip "se" (by simp) j))
  cases read; rfl

/-- **What a parent `#callValue(e, as…)` reaches through a capture named `#callValue`**: the
clash is at the counter `st.2`, `e` has a function type in the context `st.1` and is no name that
the selection answers itself, and the branch is the capture and the call `#callValue(as…)`. The
branch runs with `top` cleared, where `#callValue` is still undeclared; the call has one argument
less; and no other counter spells `#callValue`. -/
theorem self_run (h : Undeclared sc)
    (run : Returned (callValueSelect C e as res w rn) sc st memo (.inr (ss, Γ)) st₁ m₁)
    (self : candidateCall res as callValueName ∈ ss) :
    seName st.2 = callValueName ∧
    (∀ g, e = .name g → sc.funs.any (·.1 == g) = false ∧ fnTyOf? C st.1 g = none) ∧
    (∃ ty, fnTyOfExpr C st.1 e = some ty ∧
      ss = [.decl (.named ty) callValueName (some e), candidateCall res as callValueName]) ∧
    Undeclared { sc with top := false } ∧ as.length < (e :: as).length ∧
    ∀ j, seName j = callValueName → j = st.2 := by
  rcases selection_run run with ⟨name, ty, typed, rfl⟩ | ⟨_, _, _, _, _, _, ext, rfl⟩
  · have same : seName st.2 = callValueName := by
      rcases res with _ | ⟨x, q⟩ <;> simp [candidateCall] at self <;> exact self.symm
    exact ⟨same, name, ⟨ty, typed, by rw [same]⟩, h, Nat.lt_succ_self _,
      fun _ clash => clash_unique clash same⟩
  · cases List.mem_singleton.mp self
    rcases res with _ | ⟨x, q⟩ <;> cases ext

/-- The candidates of such a parent's memory dispatch are functions in scope, never `#callValue`. -/
theorem memory_avoids {ty : String} {d : MemoryDispatchInput} (h : Undeclared sc)
    (run : ElabAgree.Out sc (memoryDispatchPrefix C e ty as) d) :
    ∀ c ∈ d.cands, c.1 ≠ callValueName := by
  intro c hc same
  obtain ⟨_, _, _, _, _, inScope⟩ :=
    memoryPrefix_out C run (fun _ => True) trivial (fun _ _ => trivial) fun _ => trivial
  obtain ⟨g, hg, name⟩ := List.any_eq_true.mp (inScope c hc)
  have := List.all_eq_true.mp h g hg
  simp_all

/-! ## The inequality -/

variable {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}

/-- **The inequality.** Where no function in scope is named `#callValue`, the call
`#callValue(as…)`, written as a captured call is, has a smaller potential than the parent
`#callValue(e, as…)`. `et3r-rank-open-discharge` must discharge it at the final potential. -/
def CapturePays (p : Call → ElabScope → α) : Prop :=
  ∀ (sc : ElabScope) (e : RawExpr) (as : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (rn sf : Bool), Undeclared sc →
    WellFoundedRelation.rel (p (.stmt (candidateCall res as callValueName)) sc)
      (p (.callRet callValueName (e :: as) res w false false rn sf) sc)

variable [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The entry `i` at `sc` runs alike at the knot `k` and at its cut below the rank of `i`. -/
abbrev CutAgrees (C : Contract) (p : Call → ElabScope → α) (k : DecodeKnot C) (i : Call)
    (sc : ElabScope) : Prop :=
  Agree sc (knotF C k i) (knotF C (cut (ElabV3.weightedRank C p) (ElabV3.weightedRank C p i sc) k) i)

/-- **`OutsideAgree` for every `FreshNames`**, in any well-founded order: from the cut agreement at
the other callees and the bounds of the parents `#callValue(e, as…)`, whose field `captured`
contains the instance of `CapturePays` at a clash. -/
theorem outsideAgree_of_bounds
    (others : ∀ f args res w t rn sf sc, f ≠ callValueName → sc.funs.all (·.1 != f) = true →
      CutAgrees C p (knotWith (ElabV3.weightedRank C p) C) (.callRet f args res w t false rn sf) sc)
    (bounds : ∀ e as res w rn sf sc, Undeclared sc → CallValueBounds C p sc e as res w rn
      (p (.callRet callValueName (e :: as) res w false false rn sf) sc)) :
    OutsideAgree C p := fun f args res w t rn sf sc h =>
  if hf : f = callValueName then by
    subst hf
    exact callValue_cut_agree C sc args res w t rn sf p _ fun e as he ht => by
      subst he ht; exact bounds e as res w rn sf sc h
  else others f args res w t rn sf sc hf h

/-- `p` keeps the landed comparisons below the calls that are `Outside`: what `potential C` puts
below such a parent, `p` does too. -/
def Keeps (C : Contract) (p : Call → ElabScope → α) : Prop :=
  ∀ f args res w t rn sf sc, sc.funs.all (·.1 != f) = true →
    ∀ i sc', potential C i sc' < callCost C sc f args →
      WellFoundedRelation.rel (p i sc') (p (.callRet f args res w t false rn sf) sc)

/-- **`OutsideAgree` for every `FreshNames`, from the inequality.** The other callees come from
`call_cut_agree_outside`: it holds at any knot, so at the knot cut by `p`, whose landed cut is that
of the whole knot. At `#callValue` the landed clauses give every bound but the one at a clash,
which is `CapturePays p`. Both hypotheses are for `et3r-rank-open-discharge` to discharge at the
final potential; they hold at `refined C`. -/
theorem outsideAgree_of_keeps (keeps : Keeps C p) (pays : CapturePays p) : OutsideAgree C p := by
  refine outsideAgree_of_bounds (fun f args res w t rn sf sc hf h st memo => ?_)
    (fun e as res w rn sf sc h => ?_)
  · have at' (k : DecodeKnot C) := call_cut_agree_outside k f args res w t false rn sf ⟨rfl, h⟩
      (fun self => absurd self hf) st memo
    refine (at' _).trans (Eq.trans ?_ (at' _).symm)
    refine congrArg (fun k => knotF C k (.callRet f args res w t false rn sf) sc st memo) ?_
    refine cut_congr fun i sc' low => (if_pos (Prod.lex_def.mpr ?_)).symm
    exact (Prod.lex_def.mp low).imp_right fun low =>
      ⟨low.1, keeps f args res w t rn sf sc h i sc' low.2⟩
  · have low {i} := keeps callValueName (e :: as) res w false rn sf sc h i sc
    have out : Outside sc callValueName false := ⟨rfl, h⟩
    have room := room_outside (C := C) out (e :: as)
    exact {
      named := by rintro g rfl; exact low (named out g as)
      callee := fun ty y => low (capture room ⟨e, _, y, .inl List.mem_cons_self, .inl rfl⟩)
      captured := fun k => by
        by_cases clash : seName k = callValueName
        · rw [clash]; exact pays sc e as res w rn sf h
        · exact low (captured out res e as clash)
      member := by rintro r r' g s rfl hr hs; exact low (member room rfl hr hs)
      capture := fun _ s hs => low (capture room hs)
      destination := fun _ T y => low (destination room T y)
      memoryChain := fun _ tag dst as cands fail ht hn _ hl hc hf =>
        low (RankClosed.memoryChain room dst ht hn hl hc hf) }

/-! ## A concrete potential -/

/-- The arguments of a statement that calls `#callValue` as a captured call is written. -/
def selfCall? : RawStmt → Option (List RawExpr)
  | .call (.name f) as | .assign (.name _) (.call f as) =>
      if f = callValueName then some as else none
  | _ => none

/-- **The landed potential on a finer scale**: four times `potential C`, except that an undeclared
call `#callValue(as…)` costs four times its `callCost`, its hoist one more, and a statement that
makes it two more. -/
def refined (C : Contract) : Call → ElabScope → Nat
  | .hoist e, sc => match e with
    | .call f as => if f = callValueName ∧ Undeclared sc then 4 * callCost C sc callValueName as + 1
        else 4 * hoistCost C (.call f as)
    | e => 4 * hoistCost C e
  | .stmt s, sc => match selfCall? s with
    | some as => if Undeclared sc then 4 * callCost C sc callValueName as + 2
        else 4 * stmtCost C sc s
    | none => 4 * stmtCost C sc s
  | .callRet f args .., sc => 4 * callCost C sc f args

section Refined
omit [FreshNames]

/-- The three costs of one undeclared call `#callValue(as…)`, one apart. -/
private theorem self_costs (h : Undeclared sc) (as : List RawExpr) :
    weight C (.call callValueName as) = callCost C sc callValueName as + 1 ∧
      hoistCost C (.call callValueName as) = callCost C sc callValueName as + 1 := by
  have := weight_pos (C := C) (.call callValueName as)
  have cost := callCost_outside (C := C) (c := false) ⟨rfl, h⟩ as
  have : hoistCost C (.call callValueName as) = weight C (.call callValueName as) := by
    rw [hoistCost, if_neg]
    exact fun h => h.elim (by decide) nofun
  omega

/-- The landed cost of a statement that makes this call is at least two above it. -/
private theorem self_stmt {s : RawStmt} (h : Undeclared sc) (hs : selfCall? s = some as) :
    callCost C sc callValueName as + 2 ≤ stmtCost C sc s := by
  have undeclared : sc.funs.any (·.1 == callValueName) = false :=
    List.any_eq_false.mpr fun x hx => by have := List.all_eq_true.mp h x hx; simp_all
  have charged : charge C sc true (.call callValueName as) = callCost C sc callValueName as + 1 := by
    rw [← (self_costs h as).1]
    simp [charge, root, undeclared, show callValueName ≠ "address" by decide,
      show callValueName ≠ bytesLitName by decide]
  have ⟨d, m⟩ : direct s = true ∧ .call callValueName as ∈ ElabV3.statementCallExprs s := by
    unfold selfCall? at hs
    split at hs <;> (try split at hs) <;> cases hs <;> subst_vars <;>
      simp [direct, ElabV3.statementCallExprs, RawStmt.exprs]
  have := charge_lt_stmtCost (C := C) (sc := sc) m
  rwa [d, charged] at this

/-- The new places are at most the old ones, and less than one landed step (four) below them
except at a statement that calls `#callValue`. -/
theorem refined_bounds (i : Call) (sc : ElabScope) : refined C i sc ≤ 4 * potential C i sc ∧
    ((∀ s, i = .stmt s → selfCall? s = none) → 4 * potential C i sc ≤ refined C i sc + 3) := by
  cases i with
  | hoist e =>
    simp only [refined, potential]
    split
    · split
      · obtain ⟨rfl, h⟩ := ‹_ ∧ _›
        have := (self_costs (C := C) h ‹_›).2
        omega
      · omega
    · omega
  | stmt s =>
    simp only [refined, potential]
    split
    · rename_i hs
      refine ⟨?_, fun plain => by simp [plain s rfl] at hs⟩
      split
      · have := self_stmt (C := C) ‹_› hs; omega
      · exact Nat.le_refl _
    · omega
  | callRet => simp only [refined, potential]; omega

/-- **Every landed decrease is kept**, except below a statement that calls `#callValue`. -/
theorem refined_lt {i j : Call} {sc sc' : ElabScope}
    (plain : ∀ s, j = .stmt s → selfCall? s = none)
    (low : potential C i sc' < potential C j sc) : refined C i sc' < refined C j sc := by
  have := (refined_bounds (C := C) i sc').1
  have := (refined_bounds (C := C) j sc).2 plain
  omega

private theorem refined_self_eq {s : RawStmt} (h : Undeclared sc) (hs : selfCall? s = some as) :
    refined C (.stmt s) sc = 4 * callCost C sc callValueName as + 2 := by
  simp only [refined, hs]
  exact if_pos h

/-- Below a statement that calls an undeclared `#callValue(as…)` these remain: the call, its hoist
and the hoists of its arguments. -/
theorem refined_self {s : RawStmt} (h : Undeclared sc) (hs : selfCall? s = some as)
    (res : Option (Var × PrimTy)) (w : Nat) (t rn sf : Bool) :
    refined C (.callRet callValueName as res w t false rn sf) sc < refined C (.stmt s) sc ∧
      refined C (.hoist (.call callValueName as)) sc < refined C (.stmt s) sc ∧
      ∀ a ∈ as, refined C (.hoist a) sc < refined C (.stmt s) sc := by
  rw [refined_self_eq h hs, show refined C (.hoist (.call callValueName as)) sc = _ from
    if_pos ⟨rfl, h⟩]
  refine ⟨by simp only [refined]; omega, by omega, fun a ha => ?_⟩
  have low := (refined_bounds (C := C) (.hoist a) sc).1
  have := hoistCost_le (C := C) a
  have := weight_le_weights (C := C) ha
  have := (self_costs (C := C) h as).1
  have := unit_le_reserve (C := C) callValueName as.length
  simp only [potential, weight, unit] at *
  omega

private theorem candidate_self [FreshNames] (res : Option (Var × PrimTy)) (as : List RawExpr) :
    selfCall? (candidateCall res as callValueName) = some as := by
  rcases res with _ | ⟨x, q⟩ <;> simp [candidateCall, selfCall?]

/-- `refined C` keeps the landed comparisons below every call. -/
theorem refined_keeps (C : Contract) : Keeps C (refined C) :=
  fun _ _ _ _ _ _ _ _ _ _ _ low => refined_lt (fun _ h => by cases h) low

/-- The inequality holds at `refined C`, in every contract and for every callee. -/
theorem refined_pays [FreshNames] (C : Contract) : CapturePays (refined C) := by
  intro sc e as res w rn sf h
  have one := (self_costs (C := C) h as).1
  have more := (self_costs (C := C) h (e :: as)).1
  show refined C (.stmt _) sc < refined C (.callRet ..) sc
  rw [refined_self_eq h (candidate_self res as), refined]
  simp only [weight, weights, callReserve, if_true, List.length_cons] at one more
  omega

end Refined

/-- **The Call arm's cut agreement at every `Outside` parent, for every `FreshNames`**, at
`refined C`. That the other arms descend there too is not proved. -/
theorem outsideAgree_refined (C : Contract) : OutsideAgree C (refined C) :=
  outsideAgree_of_keeps (refined_keeps C) (refined_pays C)

/-! ## The inequality is needed -/

/-- The function-value callback of the knot: the selection, then its branch. -/
private theorem value_run (k : DecodeKnot C) : ∃ rc, (rec C k).callValue e as res w rn =
    callValueSelect C e as res w rn >>=
      callValueSelected C (elabBranchWith C fun s => k (.stmt s)) rc as res w rn :=
  ⟨_, callValueWith_eq_select C _ _ e as res w rn⟩

/-- A parent `#callValue(e, as…)` with a result, up to its function-value branch. -/
private theorem parent_run (k : DecodeKnot C) (h : Undeclared sc) (r : Var × PrimTy) :
    knotF C k (.callRet callValueName (e :: as) (some r) w false false rn sf) sc =
      ((rec C k).callValue e as (some r) w rn >>= fun P => pure (P, none, [])) sc := by
  have none : sc.funs.find? (·.1 == callValueName) = none :=
    List.find?_eq_none.mpr fun x hx => by have := List.all_eq_true.mp h x hx; simp_all
  funext st memo
  change (CallMemo.enter (_ && ((sc.funs.find? _).map _).getD false) _ _ >>= fun entry =>
    elabCallRetCore C (rec C k) callValueName (e :: as) (some r) w false false rn sf >>= fun out =>
      CallMemo.leave entry >>= fun _ => pure out) sc st memo = _
  rw [none, Option.map_none, Option.getD_none, Bool.and_false]
  refine (congrArg (Except.bind · fun out => .ok out)
    (elabCallRetCore_callValue C (rec C k) sc (e :: as) (some r) w false rn sf st memo)).trans ?_
  change Except.bind _ _ = (callValueEntry C (rec C k) (e :: as) (some r) w false rn) sc st memo
  cases callValueEntry C (rec C k) (e :: as) (some r) w false rn sc st memo <;> rfl

omit [FreshNames] in
/-- A list that runs below the cut `a` runs statements below `a` only. -/
private theorem all_below {μ : Call → ElabScope → α} {a : α} {k : DecodeKnot C}
    {st' : ECtx × Nat} {memo' : CallMemo} {P : SProg C}
    (run : Returned (elabStmtsPWith C (fun s => cut μ a k (.stmt s)) ss) sc st memo P st' memo') :
    ∀ s ∈ ss, WellFoundedRelation.rel (μ (.stmt s) sc) a := by
  induction ss generalizing st st' memo memo' P with
  | nil => simp
  | cons s ss ih =>
    obtain ⟨_, _, _, one, run⟩ := bind_inv run
    obtain ⟨_, _, _, rest, _⟩ := bind_inv run
    refine List.forall_mem_cons.mpr ⟨Classical.byContradiction fun off => ?_, ih rest⟩
    simp only [Returned, cut, if_neg off] at one
    cases one

/-- **The inequality is needed where a run gets that far**: if the parent, below the top, has a
result, succeeds at the knot `k` and agrees with its cut there, every statement of its branch lies below it. For a
capture named `#callValue` this is the instance of `CapturePays p`. -/
theorem pays_of_agree {k : DecodeKnot C} {r : Var × PrimTy} {st' : ECtx × Nat} {memo' : CallMemo} {v}
    (h : Undeclared sc) (top : sc.top = false)
    (select : Returned (callValueSelect C e as (some r) w rn) sc st memo (.inr (ss, Γ)) st₁ m₁)
    (run : Returned (knotF C k (.callRet callValueName (e :: as) (some r) w false false rn sf))
      sc st memo v st' memo')
    (agree : CutAgrees C p k (.callRet callValueName (e :: as) (some r) w false false rn sf) sc) :
    ∀ s ∈ ss, WellFoundedRelation.rel (p (.stmt s) sc)
      (p (.callRet callValueName (e :: as) (some r) w false false rn sf) sc) := by
  intro s hs
  have run := (agree st memo).symm.trans run
  rw [parent_run _ h] at run
  obtain ⟨_, _, _, run, _⟩ := bind_inv run
  obtain ⟨rc, eq⟩ := value_run (e := e) (as := as) (res := some r) (w := w) (rn := rn)
    (cut (ElabV3.weightedRank C p) (ElabV3.weightedRank C p
      (.callRet callValueName (e :: as) (some r) w false false rn sf) sc) k)
  rw [eq] at run
  obtain ⟨_, _, _, chosen, run⟩ := bind_inv run
  cases select.symm.trans chosen
  obtain ⟨_, _, _, run, _⟩ := bind_inv run
  unfold elabBranchWith at run
  obtain ⟨_, _, _, _, run⟩ := bind_inv run
  obtain ⟨_, _, _, run, _⟩ := bind_inv run
  have low := all_below (sc := { sc with top := false }) run s hs
  rw [show { sc with top := false } = sc by cases sc; cases top; rfl] at low
  rcases Prod.lex_def.mp low with low | ⟨_, low⟩
  · exact (WellFoundedRelation.wf.induction
      (C := fun a => ¬WellFoundedRelation.rel a a) _ (fun a ih h => ih a h h) low).elim
  · exact low

/-- **The landed potential does not pay** unless the callee outweighs the arguments. -/
theorem landed_short (h : Undeclared sc) (heavy : weight C e ≤ weights C as)
    (res : Option (Var × PrimTy)) :
    callCost C sc callValueName (e :: as) <
      stmtCost C sc (candidateCall res as callValueName) := by
  have low := self_stmt (C := C) h (candidate_self res as)
  have one := (self_costs (C := C) h as).1
  have more := (self_costs (C := C) h (e :: as)).1
  simp only [weight, weights, callReserve, if_true, List.length_cons] at one more
  omega

/-- `true ? f : f`, a callee that is not a name. -/
private def choice : RawExpr := .ternary (.bool true) (.name "f") (.name "f")

private theorem choice_typed (C : Contract) :
    ∃ ty, fnTyOfExpr C [("f", .val .uint 256 [("#function()", 1)])] choice = some ty := by
  have row : "#function()".startsWith "#function(" = true :=
    (Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk
      "#function()".data "#function(".data).trans (by decide)
  simp [choice, fnTyOfExpr, fnTyOf?, localFn?, lookupBy, LocalTy.shape, fnRow?, row]

/-- A knot whose callbacks all succeed and generate nothing. -/
private def quiet (C : Contract) : DecodeKnot C
  | .hoist e => pure ([], e)
  | .stmt _ => pure []
  | .callRet .. => pure ([], none, [])

/-- **At the landed potential the cut agreement fails at some knot**, in every contract, once a
fresh name is `#callValue`. So `call_cut_agree_outside`, which is for any knot, needs its premise. -/
theorem landed_disagrees (C : Contract) {n : Nat} (clash : seName n = callValueName)
    (r : Var × PrimTy) (w : Nat) (sf : Bool) :
    ∃ (k : DecodeKnot C) (sc : ElabScope) (args : List RawExpr), Undeclared sc ∧
      ¬ CutAgrees C (potential C) k (.callRet callValueName args (some r) w false false false sf)
        sc := by
  let sc : ElabScope := { funs := [], top := false }
  have free : Undeclared sc := rfl
  refine ⟨quiet C, sc, [choice, choice], free, fun agree => ?_⟩
  obtain ⟨ty, typed⟩ := choice_typed C
  let Γ : ECtx := [("f", .val .uint 256 [("#function()", 1)])]
  have select : Returned (callValueSelect C choice [choice] (some r) w false) sc (Γ, n) {}
      (.inr ([.decl (.named ty) (seName n) (some choice),
        candidateCall (some r) [choice] (seName n)], Γ)) (Γ, n + 1) {} := by
    unfold Returned callValueSelect
    replace typed : fnTyOfExpr C Γ choice = some ty := typed
    simp only [choice] at typed ⊢
    have first {β γ : Type} {x : ElabM β} {f : β → ElabM γ} {a : β}
        (h : x sc (Γ, n) {} = .ok ((a, (Γ, n)), {})) :
        (x >>= f) sc (Γ, n) {} = f a sc (Γ, n) {} := by
      change (x sc (Γ, n) {}).bind _ = _
      rw [h]; rfl
    rw [first (a := PUnit.unit) rfl, first (a := Γ) rfl]
    simp only [extMember?]; rw [typed]; rfl
  have run : Returned (knotF C (quiet C)
      (.callRet callValueName [choice, choice] (some r) w false false false sf)) sc (Γ, n) {}
      ([], none, []) (Γ, n + 1) {} := by
    obtain ⟨rc, eq⟩ := value_run (e := choice) (as := [choice]) (res := some r) (w := w)
      (rn := false) (quiet C)
    unfold Returned
    rw [parent_run _ free, eq]
    change ((callValueSelect C choice [choice] (some r) w false sc (Γ, n) {}).bind _).bind _ = _
    rw [select]
    rfl
  have low := pays_of_agree free rfl select run agree _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [clash] at low
  exact Nat.lt_asymm low (landed_short free (by simp [weights]) _)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.FreshCallValue.outsideAgree_refined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outsideAgree_refined
/-- info: 'Solidity.ElabKnotLaws.RankClosed.FreshCallValue.landed_disagrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_disagrees

end Solidity.ElabKnotLaws.RankClosed.FreshCallValue
