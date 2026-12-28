import Solidity.Correctness.Elab.KnotStable.DeclaredCallValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.Dispatch

/-! The Call arm at an undeclared `#callValue` when a fresh name spells `#callValue`.
`Dispatch.outsideAgree` excludes such a `FreshNames`; the goal does not (`fresh_callValue`).

* **What the capture reaches.** Without `targets`, which it refuses, and unless it runs the memory
  dispatch (`memoryCall`), `#callValue(e, as…)` captures `e` exactly in the contexts of `Selects`
  (`selection_run`, `select_captures`), under the current fresh name, and runs the branch
  (`parent_run`). At a clash this calls `#callValue(as…)`, one argument less (`self_run`), only if
  the capture's declaration succeeds, in the locals this leaves, with `top` cleared (`branch_run`).
* **The inequality** `CapturePays C p`: below the top, if in some context the parent captures `e`,
  the statement `#callValue(as…)` lies below `#callValue(e, as…)`. Asked at a clash only, it gives
  `OutsideAgree` with the landed comparisons `Keeps`, in any well-founded order, for every
  `FreshNames` (`outsideAgree_of_keeps`). It is the smallest one: at a clash, given `Keeps`, it is
  equivalent to the cut agreement of these parents at every knot (`capturePays_iff`).
* **The landed `potential` does not pay** (`landed_short`): at a clash the agreement fails at some
  knot, in every contract (`landed_disagrees`). That knot is not the measured one, so `OutsideAgree`
  at `potential` stays open there: this refutes a route, not the goal. A finer scale of it,
  `refined C`, pays (`outsideAgree_refined`).

No theorem here proves `Solidity.Goals.elabKernelTotal`. -/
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
  have ⟨⟨⟨a, s⟩, m⟩, hx, hf⟩ := bind_ok (x := x sc st memo) (f := fun r => f r.1.1 sc r.1.2 r.2) h
  exact ⟨a, s, m, hx, hf⟩

/-- A bind whose first stage returns. -/
private theorem bind_val {β γ : Type} {x : ElabM β} {f : β → ElabM γ} {st st' : ECtx × Nat}
    {memo memo' : CallMemo} {a : β} (h : Returned x sc st memo a st' memo') :
    (x >>= f) sc st memo = f a sc st' memo' := by
  change (x sc st memo).bind _ = _
  rw [h]; rfl

private theorem ctx_bind {γ : Type} (f : ECtx → ElabM γ) (st : ECtx × Nat) (memo : CallMemo) :
    (ctx >>= f) sc st memo = f st.1 sc st memo := rfl
private theorem read_bind {γ : Type} (f : ElabScope → ElabM γ) (st : ECtx × Nat) (memo : CallMemo) :
    (read >>= f) sc st memo = f sc sc st memo := rfl

/-- **How the branch runs its capture `d` and its call `c`**, for any statement producer: `d` at
the parent's scope with `top` cleared; only if it succeeds, `c` at the same scope, from the locals
and the counter that `d` leaves. The locals of the branch are dropped at its end. -/
theorem branch_run (stmt : RawStmt → ElabM (SProg C)) (d c : RawStmt)
    (st : ECtx × Nat) (memo : CallMemo) :
    elabBranchWith C stmt [d, c] sc st memo =
      (stmt d { sc with top := false } st memo).bind fun ((P, s), m) =>
        (stmt c { sc with top := false } s m).bind fun ((Q, s'), m') =>
          .ok ((P ++ (Q ++ []), (st.1, s'.2)), m') := by
  change Except.bind (Except.bind (stmt d _ st memo) _) _ = _
  cases stmt d { sc with top := false } st memo with
  | error => rfl
  | ok r =>
    change Except.bind (Except.bind (Except.bind (stmt c _ r.1.2 r.2) _) _) _ = _
    cases h : stmt c { sc with top := false } r.1.2 r.2 <;> simp only [Except.bind, h] <;> rfl

variable [FreshNames] {st st₁ : ECtx × Nat} {memo m₁ : CallMemo} {ss : List RawStmt} {Γ : ECtx}

omit [FreshNames] in
private theorem declare_run (x : Name) (T : LocalTy) (st : ECtx × Nat) (memo : CallMemo) :
    declare C x T sc st memo =
      (checkFresh C st.1 x).bind fun _ => .ok (((), ((x, T) :: st.1, st.2)), memo) := by
  unfold declare
  rw [bind_val (x := get) (a := st) (st' := st) (memo' := memo) (by rfl)]
  cases h : checkFresh C st.1 x <;> dsimp only <;> rw [h] <;> rfl

/-- The context `Γ` captures `e` as a callee in the scope `sc`: `e` has the function type `ty`, is
no function member `r.g` and no name that is called directly, and a new result local is fresh. -/
structure Selects (C : Contract) (sc : ElabScope) (e : RawExpr) (res : Option (Var × PrimTy))
    (rn : Bool) (Γ : ECtx) (ty : String) : Prop where
  typed : fnTyOfExpr C Γ e = some ty
  member : extMember? C Γ e = none
  name : ∀ g, e = .name g → sc.funs.any (·.1 == g) = false ∧ fnTyOf? C Γ g = none
  result : ∀ x q, rn = true → res = some (x, q) → checkFresh C Γ (toString x) = .ok ()

/-- The locals a branch starts in: `Γ`, with the result local if it is new. -/
def branchLocals (res : Option (Var × PrimTy)) (w : Nat) (rn : Bool) (Γ : ECtx) : ECtx :=
  match rn, res with
  | true, some (x, q) => (toString x, .val q w) :: Γ
  | _, _ => Γ

/-- The selection at a callee that is no function member and not called directly. -/
private theorem select_eq (member : extMember? C st.1 e = none)
    (name : ∀ g, e = .name g → sc.funs.any (·.1 == g) = false ∧ fnTyOf? C st.1 g = none) :
    callValueSelect C e as res w rn sc st memo = match fnTyOfExpr C st.1 e with
      | none => .error s!"{e.toStr}(…): the callee is not a function value"
      | some ty => ((match rn, res with
          | true, some (x, q) => declare C (toString x) (.val q w)
          | _, _ => pure ()) >>= fun _ => pure (Sum.inr ([RawStmt.decl (.named ty) (seName st.2)
            (some e), candidateCall res as (seName st.2)], st.1))) sc (st.1, st.2 + 1) memo := by
  unfold callValueSelect; dsimp only; split
  all_goals
    try
      rw [read_bind, ctx_bind, if_neg (by simp [name _ rfl])]
    rw [pure_bind, ctx_bind, member]
    dsimp only
    cases fnTyOfExpr C st.1 _ with
    | none => rfl
    | some ty => rcases res with _ | ⟨x, q⟩ <;> cases rn <;> rfl

/-- **Every selection that generates a branch**, with its state: the capture of `e` under the
fresh name of the *current* counter and the call through it, or one external call. -/
theorem selection_run
    (run : Returned (callValueSelect C e as res w rn) sc st memo (.inr (ss, Γ)) st₁ m₁) :
    (∃ ty, Selects C sc e res rn st.1 ty ∧ st₁ = (branchLocals res w rn st.1, st.2 + 1) ∧
      ss = [.decl (.named ty) (seName st.2) (some e), candidateCall res as (seName st.2)]) ∨
    (∃ r r' g s, e = .field r g ∧ (r' = r ∨ r' = .env .selfAddress) ∧
      GeneratedExtCall r' g as s ∧ ss = [s]) := by
  have name : ∀ g, e = .name g → sc.funs.any (·.1 == g) = false ∧ fnTyOf? C st.1 g = none := by
    rintro g rfl
    refine Decidable.byContradiction fun direct => ?_
    unfold Returned callValueSelect at run
    dsimp only at run
    rw [read_bind, ctx_bind, if_pos (by
      cases h : sc.funs.any (·.1 == g) <;> cases h' : fnTyOf? C st.1 g <;> simp_all)] at run
    cases run
  cases member : extMember? C st.1 e with
  | none =>
    rw [Returned, select_eq member name] at run
    split at run; · cases run
    · rename_i ty typed
      obtain ⟨_, _, _, new, run⟩ := bind_inv run
      cases run
      rcases res with _ | ⟨x, q⟩ <;> cases rn <;>
        try (cases new; exact .inl ⟨ty, ⟨typed, member, name, nofun⟩, rfl, rfl⟩)
      obtain ⟨_, fresh, new⟩ := bind_ok ((declare_run ..).symm.trans new)
      cases new
      exact .inl ⟨ty, ⟨typed, member, name, by rintro _ _ - ⟨⟩; exact fresh⟩, rfl, rfl⟩
  | some m =>
    rcases callValueSelect_out C ⟨_, _, _, _, run⟩ with ⟨ty, j, two⟩ | ext
    · unfold Returned callValueSelect at run
      dsimp only at run
      split at run
      · cases member
      rw [pure_bind, ctx_bind, member] at run
      dsimp only at run
      cases found : lookupBy m.2 C.funs <;> rw [found] at run
      · obtain ⟨_, _, _, h, _⟩ := bind_inv run; cases h
      obtain ⟨_, _, _, _, run⟩ := bind_inv run
      obtain ⟨_, _, _, _, run⟩ := bind_inv run
      rcases res with _ | ⟨x, q⟩ <;> cases rn <;> try (cases run; cases two)
      obtain ⟨_, _, _, _, run⟩ := bind_inv (x := declare C (toString x) (.val q w))
        (f := fun _ => pure _) run
      cases run; cases two
    · exact .inr ext

/-- The converse: every context that `Selects` describes captures `e`, at every counter. -/
theorem select_captures {ty : String} {n : Nat} (h : Selects C sc e res rn Γ ty) :
    Returned (callValueSelect C e as res w rn) sc (Γ, n) memo
      (.inr ([.decl (.named ty) (seName n) (some e), candidateCall res as (seName n)], Γ))
      (branchLocals res w rn Γ, n + 1) memo := by
  rw [Returned, select_eq h.member h.name]
  simp only [h.typed]
  rcases res with _ | ⟨x, q⟩ <;> cases rn <;> try rfl
  exact bind_val ((declare_run _ _ _ _).trans (by rw [h.result x q rfl rfl]; rfl))

/-- **What a parent `#callValue(e, as…)` reaches through a capture named `#callValue`**: the
clash is at the counter `st.2`, the context `st.1` captures `e`, and the branch is the capture and
the call `#callValue(as…)`, one argument less. -/
theorem self_run
    (run : Returned (callValueSelect C e as res w rn) sc st memo (.inr (ss, Γ)) st₁ m₁)
    (self : candidateCall res as callValueName ∈ ss) :
    seName st.2 = callValueName ∧ as.length < (e :: as).length ∧
    st₁ = (branchLocals res w rn st.1, st.2 + 1) ∧
    ∃ ty, Selects C sc e res rn st.1 ty ∧
      ss = [.decl (.named ty) callValueName (some e), candidateCall res as callValueName] := by
  rcases selection_run run with ⟨ty, sel, end_, rfl⟩ | ⟨_, _, _, _, _, _, ext, rfl⟩
  · have same : seName st.2 = callValueName := by
      rcases res with _ | ⟨x, q⟩ <;> simp [candidateCall] at self <;> exact self.symm
    exact ⟨same, Nat.lt_succ_self _, end_, ty, sel, by rw [same]⟩
  · cases List.mem_singleton.mp self
    rcases res with _ | ⟨x, q⟩ <;> cases ext

/-! ## The inequality -/
variable {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}

/-- The parent `#callValue(e, …)` runs the memory dispatch in the context `Γ`, not the capture:
it has no result, and `e` returns a memory reference. -/
def memoryCall (C : Contract) (Γ : ECtx) (e : RawExpr) (res : Option (Var × PrimTy)) : Bool :=
  res.isNone && ((fnTyOfExpr C Γ e).bind fnParts?).any fun (_, rs, ext) =>
    !ext && (match rs with | [r] => fnMemRet C r | _ => false)

/-- **The inequality.** Below the top, where no function in scope is named `#callValue` and the
parent captures `e` in some context, the call `#callValue(as…)`, written as a captured call is, has a smaller
potential than the parent `#callValue(e, as…)`. At the top the scope component of the rank falls
by itself. `et3r-rank-open-discharge` must discharge it at the final potential. -/
def CapturePays (C : Contract) (p : Call → ElabScope → α) : Prop :=
  ∀ (sc : ElabScope) (e : RawExpr) (as : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (rn sf : Bool), Undeclared sc → sc.top = false →
    (∃ Γ ty, Selects C sc e res rn Γ ty ∧ memoryCall C Γ e res = false) →
    WellFoundedRelation.rel (p (.stmt (candidateCall res as callValueName)) sc)
      (p (.callRet callValueName (e :: as) res w false false rn sf) sc)

variable [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The entry `i` at `sc` runs alike at the knot `k` and at its cut below the rank of `i`. -/
abbrev CutAgrees (C : Contract) (p : Call → ElabScope → α) (k : DecodeKnot C) (i : Call)
    (sc : ElabScope) : Prop :=
  Agree sc (knotF C k i) (knotF C (cut (ElabV3.weightedRank C p) (ElabV3.weightedRank C p i sc) k) i)

/-- `p` keeps the landed comparisons below the calls that are `Outside`, where the scope ranks are
equal: what `potential C` puts below such a parent, `p` does too. Sufficient, not minimal. -/
def Keeps (C : Contract) (p : Call → ElabScope → α) : Prop :=
  ∀ f args res w t rn sf sc, sc.funs.all (·.1 != f) = true →
    ∀ i sc', (ElabV3.weightedRank C p i sc').1 = sc.callRank C →
      potential C i sc' < callCost C sc f args →
      WellFoundedRelation.rel (p i sc') (p (.callRet f args res w t false rn sf) sc)

private theorem entry_run (rc : ElabRec C) :
    callValueEntry C rc (e :: as) res w false rn sc st memo =
      (if memoryCall C st.1 e res then
        match fnTyOfExpr C st.1 e with
        | some ty => rc.fnMemoryDispatch e ty as >>= fun P => pure (P.1, none, [])
        | none => throw "missing memory function type"
      else rc.callValue e as res w rn >>= fun P => pure (P, none, [])) sc st memo := by
  unfold callValueEntry
  simp only [Bool.false_eq_true, if_false, pure_bind]
  rw [ctx_bind]
  change (ite (memoryCall C st.1 e res = true) _ _ : ElabM _) sc st memo = _
  split
  · rw [ctx_bind]; cases fnTyOfExpr C st.1 e <;> rfl
  · rfl

/-- **The cut agreement at an undeclared `#callValue(…)`**, at any knot, from the landed
comparisons and, if a fresh name clashes, the inequality. -/
theorem callValue_agree (keeps : Keeps C p)
    (pays : (∃ n, seName n = callValueName) → CapturePays C p) (h : Undeclared sc)
    (k : DecodeKnot C) (args : List RawExpr) :
    CutAgrees C p k (.callRet callValueName args res w t false rn sf) sc := by
  apply elabCallRetWith_agree
  intro st memo
  rcases args with _ | ⟨e, as⟩
  · exact elabCallRetCore_callValue_agree C _ _ sc [] res w t rn sf nofun nofun st memo
  cases t with
  | true =>
    exact elabCallRetCore_callValue_agree C _ _ sc (e :: as) res w true rn sf nofun nofun st memo
  | false =>
  refine (elabCallRetCore_callValue C _ sc (e :: as) res w false rn sf st memo).trans
    (.trans ?_ (elabCallRetCore_callValue C _ sc (e :: as) res w false rn sf st memo).symm)
  have low {i} (small) (same : (ElabV3.weightedRank C p i sc).1 = sc.callRank C := by rfl) :=
    keeps callValueName (e :: as) res w false rn sf sc h i sc same small
  have out : Outside sc callValueName false := ⟨rfl, h⟩
  have room := room_outside (C := C) out (e :: as)
  rw [entry_run, entry_run]
  by_cases mem : memoryCall C st.1 e res = true
  · rw [if_pos mem, if_pos mem]
    cases fnTyOfExpr C st.1 e with
    | none => rfl
    | some ty =>
      refine bind_at (memory_cut C _ _ k sc e ty as st memo fun d st₁ m₁ ho => ?_) fun _ _ _ _ => rfl
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := memoryPrefix_out C ⟨st, memo, st₁, m₁, ho⟩
        (Operand (e :: as)) (.inl (by simp)) (fun a ha => .inl (by simp [ha])) fun z => .inr ⟨z, rfl⟩
      refine ⟨statementsDecrease_of_mem (fun s hs => weighted_rel C (.inl rfl) (fun _ => rfl)
        (low ?_)) _ _, fun _ _ _ _ => ⟨weighted_rel C (.inl rfl) (fun _ => rfl) (low ?_),
          fun _ _ _ _ => trivial⟩⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact capture room (h₁ s hs)
        · cases List.mem_singleton.mp hs; exact destination room _ _
      · refine RankClosed.memoryChain room _ h₂ h₃ h₅.1 h₅.2 ?_
        split <;> first | exact .inr rfl | exact .inl rfl
  rw [if_neg mem, if_neg mem]
  refine bind_at (value_cut C _ _ k sc e as res w rn st memo fun got st₁ m₁ ho => ?_)
    fun _ _ _ _ => rfl
  rcases got with g | ⟨ss, Γ⟩
  · obtain rfl : e = .name g := callValueSelect_out C ⟨_, _, _, _, ho⟩
    exact weighted_rel C (.inl rfl) (fun _ => rfl) (low (named out g as))
  refine statementsDecrease_of_mem (fun s hs => ?_) _ _
  cases top : sc.top with
  | true => exact .left _ _ (.left _ _ (by simp only [top]; exact Nat.zero_lt_one))
  | false =>
  refine weighted_rel C (.inr rfl) (fun _ => rfl) ?_
  rcases selection_run ho with ⟨ty, sel, -, rfl⟩ | ⟨r, r', g, s', rfl, hr, ext, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact low (capture room ⟨e, _, _, .inl List.mem_cons_self, .inl rfl⟩)
    · by_cases clash : seName st.2 = callValueName
      · rw [clash]
        exact pays ⟨_, clash⟩ sc e as res w rn sf h top ⟨_, _, sel, Bool.eq_false_iff.mpr mem⟩
      · exact low (captured out res e as clash)
  · cases List.mem_singleton.mp hs; exact low (member room rfl hr ext)

/-- **`OutsideAgree` for every `FreshNames`, from the inequality.** The other callees come from
`call_cut_agree_outside`: it holds at any knot, so at the knot cut by `p`, whose landed cut is that
of the whole knot. `et3r-rank-open-discharge` must discharge both hypotheses. -/
theorem outsideAgree_of_keeps (keeps : Keeps C p)
    (pays : (∃ n, seName n = callValueName) → CapturePays C p) : OutsideAgree C p := by
  intro f args res w t rn sf sc h
  by_cases hf : f = callValueName
  · subst hf; exact callValue_agree keeps pays h _ args
  intro st memo
  have at' (k : DecodeKnot C) := call_cut_agree_outside k f args res w t false rn sf ⟨rfl, h⟩
    (fun self => absurd self hf) st memo
  refine (at' _).trans (.trans ?_ (at' _).symm)
  refine congrArg (fun k => knotF C k (.callRet f args res w t false rn sf) sc st memo) ?_
  refine cut_congr fun i sc' low => (if_pos (Prod.lex_def.mpr ?_)).symm
  exact (Prod.lex_def.mp low).imp_right fun low =>
    ⟨low.1, keeps f args res w t rn sf sc h i sc' low.1 low.2⟩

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
/-- The weight and the hoist of an undeclared `#callValue(as…)` cost one more than the call. -/
private theorem self_costs (h : Undeclared sc) (as : List RawExpr) :
    weight C (.call callValueName as) = callCost C sc callValueName as + 1 ∧
      hoistCost C (.call callValueName as) = callCost C sc callValueName as + 1 := by
  have := weight_pos (C := C) (.call callValueName as)
  have cost := callCost_outside (C := C) (c := false) ⟨rfl, h⟩ as
  have : hoistCost C (.call callValueName as) = weight C (.call callValueName as) := by
    rw [hoistCost, if_neg fun h => h.elim (by decide) nofun]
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

/-- The new places are at most the old ones. -/
theorem refined_le (i : Call) (sc : ElabScope) : refined C i sc ≤ 4 * potential C i sc := by
  cases i with
  | hoist e =>
    simp only [refined, potential]
    split <;> (try split) <;> try exact Nat.le_refl _
    obtain ⟨rfl, h⟩ := ‹_ ∧ _›
    have := (self_costs (C := C) h ‹_›).2; omega
  | stmt s =>
    simp only [refined, potential]
    split <;> (try split) <;> try exact Nat.le_refl _
    have := self_stmt (C := C) ‹_› ‹_›; omega
  | callRet => exact Nat.le_refl _

private theorem candidate_self [FreshNames] (res : Option (Var × PrimTy)) (as : List RawExpr) :
    selfCall? (candidateCall res as callValueName) = some as := by
  rcases res with _ | ⟨x, q⟩ <;> simp [candidateCall, selfCall?]

/-- `refined C` keeps the landed comparisons below every call. -/
theorem refined_keeps (C : Contract) : Keeps C (refined C) :=
  fun _ _ _ _ _ _ _ _ _ i sc' _ low =>
    Nat.lt_of_le_of_lt (refined_le i sc') (Nat.mul_lt_mul_of_pos_left low (by decide))

/-- The inequality holds at `refined C`, in every contract and for every callee. -/
theorem refined_pays [FreshNames] (C : Contract) : CapturePays C (refined C) := by
  intro sc e as res w rn sf h _ _
  have one := (self_costs (C := C) h as).1
  have more := (self_costs (C := C) h (e :: as)).1
  show refined C (.stmt _) sc < refined C (.callRet ..) sc
  simp only [refined, candidate_self res as, if_pos h]
  simp only [weight, weights, callReserve, if_true, List.length_cons] at one more
  omega
end Refined

/-- **The Call arm's cut agreement at every `Outside` parent, for every `FreshNames`**, at
`refined C`. That the other arms descend there too is not proved. -/
theorem outsideAgree_refined (C : Contract) : OutsideAgree C (refined C) :=
  outsideAgree_of_keeps (refined_keeps C) fun _ => refined_pays C

/-! ## The inequality is needed -/
/-- A knot whose callbacks all succeed and generate nothing. -/
private def quiet (C : Contract) : DecodeKnot C
  | .hoist e => pure ([], e)
  | .stmt _ => pure []
  | .callRet .. => pure ([], none, [])

/-- **A parent that captures its callee runs that branch**, at any knot. -/
theorem parent_run (k : DecodeKnot C) (h : Undeclared sc) {n : Nat} {ty : String}
    (sel : Selects C sc e res rn Γ ty) (scalar : memoryCall C Γ e res = false) :
    knotF C k (.callRet callValueName (e :: as) res w false false rn sf) sc (Γ, n) memo =
      (elabBranchWith C (fun s => k (.stmt s)) [.decl (.named ty) (seName n) (some e),
        candidateCall res as (seName n)] sc (branchLocals res w rn Γ, n + 1) memo).bind
        fun ((P, s), m) => .ok (((P, none, []), (Γ, s.2)), m) := by
  have none : sc.funs.find? (·.1 == callValueName) = none :=
    List.find?_eq_none.mpr fun x hx => by have := List.all_eq_true.mp h x hx; simp_all
  change (CallMemo.enter (_ && ((sc.funs.find? _).map _).getD false) _ _ >>= fun entry =>
    elabCallRetCore C (rec C k) callValueName (e :: as) res w false false rn sf >>= fun out =>
      CallMemo.leave entry >>= fun _ => pure out) sc (Γ, n) memo = _
  rw [none, Option.map_none, Option.getD_none, Bool.and_false]
  refine (congrArg (Except.bind · fun out => .ok out)
    ((elabCallRetCore_callValue C (rec C k) sc (e :: as) res w false rn sf (Γ, n) memo).trans
      (entry_run _))).trans ?_
  rw [if_neg (by simp [scalar])]
  change Except.bind (Except.bind (callValueWith C _ _ e as res w rn sc (Γ, n) memo) _) _ = _
  rw [callValueWith_eq_select, bind_val (select_captures sel)]
  change Except.bind (Except.bind (Except.bind (elabBranchWith C _ _ sc _ memo) _) _) _ = _
  cases elabBranchWith C (fun s => k (.stmt s)) _ sc (branchLocals res w rn Γ, n + 1) memo <;> rfl

/-- **The inequality is needed**: at a clash, for a callee that a context captures, the agreement
at one knot, whose callbacks all succeed, gives this parent's instance of `CapturePays`. -/
theorem pays_of_quiet {n : Nat} {ty : String} (clash : seName n = callValueName)
    (h : Undeclared sc) (top : sc.top = false) (sel : Selects C sc e res rn Γ ty)
    (scalar : memoryCall C Γ e res = false)
    (agree : CutAgrees C p (quiet C) (.callRet callValueName (e :: as) res w false false rn sf) sc) :
    WellFoundedRelation.rel (p (.stmt (candidateCall res as callValueName)) sc)
      (p (.callRet callValueName (e :: as) res w false false rn sf) sc) := by
  refine Classical.byContradiction fun high => ?_
  have off : ¬ WellFoundedRelation.rel (ElabV3.weightedRank C p (.stmt (candidateCall res as
      callValueName)) { sc with top := false }) (ElabV3.weightedRank C p
        (.callRet callValueName (e :: as) res w false false rn sf) sc) := by
    rw [show { sc with top := false } = sc by cases sc; cases top; rfl]
    exact fun low => (Prod.lex_def.mp low).elim (WellFoundedRelation.wf.induction
      (C := fun a => ¬WellFoundedRelation.rel a a) _ fun a ih h => ih a h h) fun low => high low.2
  have agree := agree (Γ, n) {}
  rw [parent_run _ h sel scalar, parent_run _ h sel scalar, branch_run, branch_run, clash,
    show cut _ _ (quiet C) (Call.stmt (candidateCall res as callValueName)) { sc with top := false } =
      throw "" from if_neg off] at agree
  generalize cut (ElabV3.weightedRank C p) _ (quiet C) _ = d at agree
  cases h : d { sc with top := false } (branchLocals res w rn Γ, n + 1) {} <;> cases h ▸ agree

/-- **`CapturePays` is the smallest inequality for this agreement**: given the landed comparisons,
at a clash it holds exactly when every undeclared parent `#callValue(…)` agrees with its cut at
every knot. At the measured knot alone only the direction of `callValue_agree` is proved. -/
theorem capturePays_iff (keeps : Keeps C p) (clash : ∃ n, seName n = callValueName) :
    CapturePays C p ↔ ∀ k args res w t rn sf sc, Undeclared sc →
      CutAgrees C p k (.callRet callValueName args res w t false rn sf) sc :=
  ⟨fun pays k args _ _ _ _ _ _ h => callValue_agree keeps (fun _ => pays) h k args,
    fun agree _ _ _ res w rn sf h top ⟨_, _, sel, scalar⟩ =>
      pays_of_quiet clash.choose_spec h top sel scalar (agree _ _ res w false rn sf _ h)⟩

/-- **The landed potential does not pay** unless the callee outweighs the arguments. -/
theorem landed_short (h : Undeclared sc) (heavy : weight C e ≤ weights C as)
    (res : Option (Var × PrimTy)) :
    callCost C sc callValueName (e :: as) < stmtCost C sc (candidateCall res as callValueName) := by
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

/-- **At the landed potential the cut agreement fails at some knot**, in every contract, once a
fresh name is `#callValue`: `call_cut_agree_outside`, which is for any knot, needs its premise. -/
theorem landed_disagrees (C : Contract) {n : Nat} (clash : seName n = callValueName)
    (r : Var × PrimTy) (w : Nat) (sf : Bool) :
    ∃ (k : DecodeKnot C) (sc : ElabScope) (args : List RawExpr), Undeclared sc ∧
      ¬ CutAgrees C (potential C) k (.callRet callValueName args (some r) w false false false sf)
        sc := by
  refine ⟨quiet C, { funs := [], top := false }, [choice, choice], rfl, fun agree => ?_⟩
  obtain ⟨ty, typed⟩ := choice_typed C
  exact Nat.lt_asymm (pays_of_quiet (rn := false) clash rfl rfl ⟨typed, rfl, nofun, nofun⟩ rfl agree)
    (landed_short rfl (by simp [weights]) _)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.FreshCallValue.outsideAgree_refined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outsideAgree_refined
/-- info: 'Solidity.ElabKnotLaws.RankClosed.FreshCallValue.capturePays_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms capturePays_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.FreshCallValue.landed_disagrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_disagrees
end Solidity.ElabKnotLaws.RankClosed.FreshCallValue
