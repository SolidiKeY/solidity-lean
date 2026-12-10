import Solidity.Interfaces.FrontendValidation

/-! The `ReaderChecks` conjunct of `frontendValidatorsExercised`: a successful
`readContract` returns the requested name and a record satisfying
`ReaderRetainsChecks`. All three clauses are read off how the reader assembles its
final record; no partial or opaque helper is unfolded. -/
namespace Solidity.Frontend.ValidatorsExercised
open Lean Solidity.Frontend Solidity.Interfaces.FrontendValidation

/-- Every successful result of `m` satisfies `P`. -/
private def Post {α} (m : Except String α) (P : α → Prop) : Prop := ∀ a, m = .ok a → P a

private theorem Post.bind {α β} {x : Except String α} {f : α → Except String β} {P : β → Prop}
    (h : ∀ a, Post (f a) P) : Post (x >>= f) P := by
  intro b hb; cases x with
  | error e => cases hb
  | ok a => exact h a b hb

private theorem Post.pure {α} {a : α} {P : α → Prop} (h : P a) : Post (Pure.pure a) P := by
  intro b hb; cases hb; exact h

private theorem Post.throw {α} {e : String} {P : α → Prop} : Post (throw e) P := by
  intro b hb; cases hb

private theorem bind_ok {ε α β} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem map_ok {ε α β} {x : Except ε α} {f : α → β} {b : β}
    (h : x.map f = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

private theorem obind_some {α β} {x : Option α} {f : α → Option β} {b : β}
    (h : (x >>= f) = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem map_some {α β} {o : Option α} {g : α → β} {b : β}
    (h : o.map g = some b) : ∃ a, o = some a ∧ g a = b := by
  cases o with
  | none => cases h
  | some a => cases h; exact ⟨a, rfl, rfl⟩

private theorem any_some {α} {o : Option α} {p : α → Bool} (h : o.any p = true) :
    ∃ a, o = some a := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl⟩

private theorem getD_cases {α} {o : Option α} {d : α} {Q : α → Prop}
    (hs : ∀ a, o = some a → Q a) (hd : Q d) : Q (o.getD d) := by
  cases o with
  | none => exact hd
  | some a => exact hs a rfl

private theorem ite_some {α} {c : Prop} [Decidable c] {o : Option α} {a f : α} {Q : α → Prop}
    (h : (if c then o else some a) = some f) (ho : ∀ f, o = some f → Q f) (ha : Q a) : Q f := by
  split at h
  · exact ho f h
  · cases h; exact ha

private theorem ensure_ok {scan : Source.ScopeScan} {u : Unit} (h : scan.ensure = .ok u) :
    scan.diagnostic? = none := by
  unfold Source.ScopeScan.ensure at h
  split at h
  · assumption
  · cases h

/-- A body that first runs an erroring step is an error. -/
private theorem bind_err {α β} {x : Except Gap α} {k : α → Except Gap β}
    (h : ∀ a, ∃ e, k a = .error e) : ∃ e, (x >>= k) = .error e := by
  cases x with
  | error e => exact ⟨e, rfl⟩
  | ok a => exact h a

private theorem ite_none_some {α} {c : Bool} {r f : α}
    (h : (if c = true then none else some r) = some f) : r = f := by
  cases c
  · exact Option.some.inj h
  · cases h

private theorem bind_err_of {α β} {x : Except Gap α} {k : α → Except Gap β}
    (h : ∃ e, x = .error e) : ∃ e, (x >>= k) = .error e := by
  obtain ⟨e, rfl⟩ := h; exact ⟨e, rfl⟩

/-- A constructor record carries no declaration, or the one of an identity-table row. -/
private def CtorOk (byId : List (Int × SolcFun)) (f : SolcFun) : Prop :=
  f.sourceDecl = none ∨ ∃ i r, (i, r) ∈ byId ∧ f.name = r.name ∧ f.sourceDecl = r.sourceDecl

private def ErrBody (f : SolcFun) : Prop := ∃ e, f.body = .error e

/-- `ReaderRetainsChecks` from the facts about the reader's identity table `byId`, its
call closure `wc` (`withCalls`) and its final constructor and initializer gap. -/
private theorem retains_of {c : SolcContract} {byId : List (Int × SolcFun)} {wc : Int → SolcFun → SolcFun}
    (hS : ∀ i r, (i, r) ∈ byId → ∀ info, r.sourceDecl = some info → (r.name, info) ∈ c.sourceDecls)
    (hB : ∀ i r, (i, r) ∈ byId → ∀ ss, r.body = .ok ss → ∃ info, r.sourceDecl = some info)
    (hW : ∀ i r, (wc i r).name = r.name ∧ (wc i r).sourceDecl = r.sourceDecl ∧
      ∀ b, (wc i r).body = .ok b → (wc i r).sourceScope.diagnostic? = none ∧ ∃ ss, r.body = .ok ss)
    (hF : ∀ f ∈ c.funs, ∃ i r, (i, r) ∈ byId ∧ f = wc i r)
    (hC : ∀ f, c.ctor = some f → CtorOk byId f)
    (hG : ∀ gap, c.initGap = some gap →
      c.initMembers = c.members ∧ ∃ ctor, c.ctor = some ctor ∧ ErrBody ctor) :
    ReaderRetainsChecks c := by
  refine ⟨?_, ?_, hG⟩
  · intro f hf body hb
    obtain ⟨i, r, hm, rfl⟩ := hF f hf
    obtain ⟨hn, hd, hw⟩ := hW i r
    obtain ⟨hscope, ss, hss⟩ := hw body hb
    obtain ⟨info, hinfo⟩ := hB i r hm ss hss
    exact ⟨hscope, info, hd.trans hinfo, hn ▸ hS i r hm info hinfo⟩
  · intro f hf info hinfo
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨i, r, hm, rfl⟩ := hF f hf
      obtain ⟨hn, hd, -⟩ := hW i r
      exact hn ▸ hS i r hm info (hd.symm.trans hinfo)
    · rcases hC f (by simpa using hf) with h | ⟨i, r, hm, hn, hd⟩
      · rw [h] at hinfo; cases hinfo
      · exact hn ▸ hS i r hm info (hd.symm.trans hinfo)

/-- What `ReaderChecks` asks of a successful reader result. -/
private def Good (name : String) (p : SolcContract × List FunctionNormalizationRowV1) : Prop :=
  p.1.name = name ∧ ReaderRetainsChecks p.1

/-- One `do` join point: prove the continuation once, then close the branches reaching it. -/
local macro "pj " n:term : tactic => `(tactic|
  (extract_lets; rename_i jp
   suffices hjp : ∀ a, Post (jp a) (Good $n) by
     first
     | exact hjp _
     | exact Post.bind hjp
     | (split <;> first | exact Post.throw | exact hjp _ | exact Post.bind hjp)
   intro _; unfold jp))
local macro "pb" : tactic => `(tactic| refine Post.bind fun _ => ?_)

/-- The reader with its normalization ledger: every successful result is `Good`. The proof
walks the reader's `do` block to its final record and reads the three clauses off how that
record is assembled; no opaque helper is unfolded. -/
private theorem readWithNormalization_good (ast name ren testing rewriteSpec rewriteLoop scanSource scanLoop
    readsSpec entrypoints viaIR compilerCode namedErrorSourceOrder compilationUnits) :
    Post (readContractWithNormalizationV1 ast name ren testing rewriteSpec rewriteLoop scanSource
      scanLoop readsSpec entrypoints viaIR compilerCode namedErrorSourceOrder compilationUnits)
      (Good name) := by
  unfold readContractWithNormalizationV1
  extract_lets
  split
  rotate_left
  · exact Post.throw
  extract_lets
  pb
  extract_lets
  pb
  split
  pj name
  pj name
  pb; pb; pb; pb
  pj name
  split
  pj name
  pb
  split
  extract_lets
  pb
  extract_lets
  pb
  extract_lets
  pb
  extract_lets scopeNodesOf specState modifierReadResults modifierReads modifierScopes modifierMembers
    readWithNormalization read byId nameAt withCalls closed initScope ctorState ctorArgs
    compositeCalls compositeReach compositeRoots compositeScope1 compositeScope compositeBody
    abiEntryIds called funMembers1 ctorHelpers funMembers initGap initMembers all ctor2 own
    sourceScope ctor1 ctor funs1 extraEntries funs internalFuns sourceDecls1 sourceDecls
  refine Post.pure ⟨rfl, ?_⟩
  have hAll : ∀ x ∈ all, ∃ i r, (i, r) ∈ byId ∧ x.2 = withCalls i r := by
    intro x hx
    obtain ⟨⟨j, r⟩, hz, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hz, hp⟩ := List.mem_filter.1 hz
    obtain ⟨i, hi⟩ := any_some hp
    refine ⟨i, r, List.mem_append_left _ (List.mem_filterMap.2 ⟨(j, r), hz, ?_⟩), ?_⟩
    · exact congrArg (Option.map fun x => (x, r)) hi
    · exact congrArg (fun o => (Option.map (fun x => withCalls x r) o).getD r) hi
  have hW : ∀ i r, (withCalls i r).name = r.name ∧ (withCalls i r).sourceDecl = r.sourceDecl ∧
      ∀ b, (withCalls i r).body = .ok b →
        (withCalls i r).sourceScope.diagnostic? = none ∧ ∃ ss, r.body = .ok ss := by
    intro i r
    refine ⟨rfl, rfl, fun b hb => ?_⟩
    obtain ⟨u, hu, hb⟩ := bind_ok hb
    obtain ⟨ss, hss, -⟩ := bind_ok hb
    exact ⟨ensure_ok hu, ss, hss⟩
  refine retains_of (byId := byId) (wc := withCalls) ?_ ?_ hW ?_ ?_ ?_
  · intro i r hm info h
    exact List.mem_append_left _ (List.mem_filterMap.2
      ⟨(i, r), hm, congrArg (Option.map fun x => (r.name, x)) h⟩)
  · intro i r hm ss hss
    rcases List.mem_append.1 hm with h | h
    · obtain ⟨⟨f, r'⟩, hz, he⟩ := List.mem_filterMap.1 h
      obtain ⟨_, _, he⟩ := map_some he
      cases he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.of_mem_zip hz).2
      obtain ⟨f', -, rfl⟩ := List.mem_map.1 hp
      obtain ⟨_, -, h1⟩ := bind_ok hss
      obtain ⟨_, -, h2⟩ := bind_ok h1
      obtain ⟨_, -, h3⟩ := bind_ok h2
      obtain ⟨br, hbr, -⟩ := bind_ok h3
      obtain ⟨_, -, h4⟩ := bind_ok hbr
      obtain ⟨info, hinfo, -⟩ := bind_ok h4
      exact ⟨info, congrArg Except.toOption hinfo⟩
    · obtain ⟨⟨id, f, ps⟩, hg, he⟩ := List.mem_map.1 h
      cases he
      obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 hg
      obtain ⟨_, -, h1⟩ := obind_some hd
      obtain ⟨_, -, h2⟩ := obind_some h1
      cases h2
      obtain ⟨_, -, h3⟩ := bind_ok hss
      obtain ⟨info, hinfo, -⟩ := bind_ok h3
      exact ⟨info, congrArg Except.toOption hinfo⟩
  · intro f hf
    rcases List.mem_append.1 hf with h | h
    · obtain ⟨⟨c, r⟩, ha, he⟩ := List.mem_filterMap.1 h
      obtain ⟨i, r0, hm, hr⟩ := hAll _ ha
      cases ite_none_some he
      exact ⟨i, r0, hm, hr⟩
    · unfold extraEntries at h
      split at h
      · obtain ⟨⟨i, g⟩, hm, he⟩ := List.mem_filterMap.1 h
        obtain ⟨_, -, he⟩ := obind_some he
        cases he
        obtain ⟨⟨i', r⟩, hb, he⟩ := List.mem_map.1 hm
        cases he
        exact ⟨_, r, hb, rfl⟩
      · cases h
  · have h2 : ∀ f, ctor2 = some f → CtorOk byId f := by
      intro f h
      obtain ⟨⟨c, r⟩, hfind, rfl⟩ := map_some h
      obtain ⟨i, r0, hm, hr⟩ := hAll _ (List.mem_of_find?_eq_some hfind)
      have hr : r = withCalls i r0 := hr
      have hn : r.name = (withCalls i r0).name := congrArg SolcFun.name hr
      have hd : r.sourceDecl = (withCalls i r0).sourceDecl := congrArg SolcFun.sourceDecl hr
      exact .inr ⟨i, r0, hm, hn, hd⟩
    have hown : CtorOk byId own := getD_cases (Q := CtorOk byId) h2 (.inl rfl)
    have h1 : ∀ f, ctor1 = some f → CtorOk byId f := fun f h => ite_some h h2 hown
    intro f h
    change ctor = some f at h
    unfold ctor at h
    rcases Option.eq_none_or_eq_some ctor1 with hc | ⟨c, hc⟩
    · rcases Option.eq_none_or_eq_some initGap with hg | ⟨g, hg⟩
      · rw [hc, hg] at h; cases h
      · rw [hc, hg] at h; cases h; exact .inl rfl
    · refine h1 f (hc.trans ?_)
      rw [hc] at h; exact h
  · intro gap hg
    change initGap = some gap at hg
    constructor
    · unfold initMembers
      rw [hg]
    · have e2 : ∀ f, ctor2 = some f → ErrBody f := by
        intro f h
        obtain ⟨⟨c, r⟩, -, rfl⟩ := map_some h
        refine bind_err fun ss => ?_
        rw [hg]; exact ⟨_, rfl⟩
      have eown : ErrBody own := by
        refine getD_cases (Q := ErrBody) e2 ?_
        unfold ErrBody
        rw [hg]; exact ⟨_, rfl⟩
      have e1 : ∀ f, ctor1 = some f → ErrBody f := fun f h =>
        ite_some h e2 (bind_err fun _ => bind_err_of eown)
      change ∃ c, ctor = some c ∧ ErrBody c
      unfold ctor
      rcases Option.eq_none_or_eq_some ctor1 with h | ⟨c, h⟩
      · rw [h, hg]; exact ⟨_, rfl, _, rfl⟩
      · refine ⟨c, ?_, e1 c h⟩
        rw [h]

/-- The `ReaderChecks` conjunct of `frontendValidatorsExercised`. -/
theorem readerChecks : ReaderChecks := by
  intro ast name ren testing rewriteSpec rewriteLoop scanSource scanLoop readsSpec entrypoints viaIR
    compilerCode namedErrorSourceOrder compilationUnits result h
  obtain ⟨p, hp, rfl⟩ := map_ok h
  exact readWithNormalization_good _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hp

end Solidity.Frontend.ValidatorsExercised
