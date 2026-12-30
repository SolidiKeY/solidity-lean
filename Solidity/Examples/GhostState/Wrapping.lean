import Solidity.Examples.GhostState.History

/-!
# An unchecked counter is the exact count modulo `2^256`

```solidity
contract Counter {
    uint acc;
    // ghost int exact;
    function grow(uint v) public {
        // ghost exact := exact + v;
        unchecked { acc += v; }
    }
    function since(uint mark) public view returns (uint) { unchecked { return acc - mark; } }
    function sinceChecked(uint mark) public view returns (uint) { return acc - mark; }
}
```

`acc` wraps, so it may fall although every call adds to it (`acc_falls`).  The
ghost integer `exact` does not wrap, and `acc` is `exact` modulo `2^256`:
at deployment (`deployed_inv`), after each call (`grow_keeps`), and so after any
number of them (`later_inv`).  So `since(mark)`, for a `mark` read from `acc` earlier, is the
exact growth since then if that is below `2^256`, whether or not `acc` wrapped
in between (`since_exact`).  Erasure carries this to the contract, which has no
ghost code: after any finite sequence of calls of `grow`, `since(mark)` is the sum of
their amounts, if below `2^256` (`since_sum`).  At a growth of `2^256` it is
`0` (`bound_sharp`), and `sinceChecked` reverts where `acc` fell
(`sinceChecked_reverts`).

Ghost expressions have no modulo, so the invariant is a predicate on the two
states (`Inv`), not a `GSpec`.
-/

namespace Solidity.Examples.GhostState.Wrapping

open Solidity.GhostState
open Solidity.MappingSum (readWord read_save word_bounds bounds)

/-- A counter that wraps, and its growth since an earlier reading. -/
def Counter : Contract := contract!{
  uint acc;
  function grow(uint v) public { unchecked { acc += v; } }
  function since(uint mark) public view returns (uint) { unchecked { return acc - mark; } }
  function sinceChecked(uint mark) public view returns (uint) { return acc - mark; }
}

/-- The contract's own call `grow(v)`, `v` a parameter. -/
def plainGrow : Prog Counter [.val .uint] [.val .uint] := sumCall[Counter]{ grow }

/-- `uint result = since(mark);`, `mark` a parameter. -/
def plainSince : Prog Counter [.val .uint] [.val .uint, .val .uint, .val .uint] :=
  sumCall[Counter]{ since }

/-- `uint result = sinceChecked(mark);`, `mark` a parameter. -/
def plainSinceChecked : Prog Counter [.val .uint] [.val .uint, .val .uint, .val .uint] :=
  sumCall[Counter]{ sinceChecked }

/-! ## The annotated program -/

/-- The ghost fields: `ghost int exact;`. -/
abbrev Fields : GCtx := [.int]

/-- The ghost type `int` is the unbounded integers. -/
example : GTy.int.Den = Int := rfl

/-- `acc += v;` unchecked, which the calculus writes `acc = acc +% v;`. -/
abbrev addV : Stmt Counter [.val .uint] [.val .uint] :=
  .assign (.root "acc" rfl)
    (.val (.binop .addW rfl rfl (.read (.root "acc" rfl)) (.simple (.local .here))))

/-- The body of `grow`, its first line a ghost assignment that reads `v`. -/
abbrev body : GProg Counter Fields [.val .uint] [] [.val .uint] [] :=
  .ghost (.set (.field .here)
      (.op .add (.var (.field .here)) (.toInt (.read (.val (.pvV .here))))))
    (.stmt (.code addV) .nil)

/-- The call `grow(v)`, its body annotated. -/
abbrev grow : GProg Counter Fields [.val .uint] [] [.val .uint] [] :=
  .stmt (.call "grow" (.snoc .nil .uint (.fresh "se" 1) (.simple (.local .here)))
    (.rets .nil) body) .nil

/-- **The erasure is the contract's own function.** -/
theorem erase_grow : grow.erase = plainGrow := rfl

/-! ## The invariant -/

private abbrev accAt : SRef Counter (.prim .uint) := .ofRoot "acc" rfl

/-- `acc` in a storage. -/
abbrev acc (s : Storage Counter) : Int := readWord s accAt

/-- `exact` in a ghost state. -/
abbrev exact (g : GSt Fields []) : Int := g.fields.1

/-- `acc == exact mod 2^256` -/
def Inv (s : Storage Counter) (g : GSt Fields []) : Prop := acc s = exact g % 2 ^ 256

private theorem bound_eq : Semantics.uintBound = 2 ^ 256 := by decide +kernel

/-- A wrapped number is a word. -/
private theorem wrapped (n : Int) : ∃ w : PrimTy.uint.Denote,
    PrimTy.uint.ofInt? (n % Semantics.uintBound) = some w ∧ w.val = n % 2 ^ 256 :=
  have h : PrimTy.uint.inRange (n % Semantics.uintBound) = true :=
    decide_eq_true ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  ⟨⟨_, h⟩, dif_pos h, congrArg (n % ·) bound_eq⟩

/-- `acc` as a run reads it: the slot always holds a word. -/
private theorem read_acc {Γ : Ctx} (σ : State Counter Γ) : ∃ x : PrimTy.uint.Denote,
    (Val.read (.root "acc" rfl) : Val Counter Γ .uint).evalT σ = .ok x ∧ x.val = acc σ.storage := by
  have h : ∃ x : PrimTy.uint.Denote, σ.storage.find accAt = some (.prim x) := by
    have h : σ.storage.find accAt = some (σ.storage.get accAt.hroot) := rfl
    rw [h]
    cases σ.storage.get accAt.hroot with
    | prim x => exact ⟨x, rfl⟩
  obtain ⟨x, hx⟩ := h
  refine ⟨x, ?_, by unfold acc readWord; rw [hx]⟩
  show (TRes.ofOpt (σ.storage.find accAt) >>= fun v => pure v.view) = _
  rw [hx]; rfl

/-- `acc = acc +% v;` in the frame of the call. -/
private theorem addV_run (σ : State Counter [.val .uint]) :
    ∃ t : Storage Counter, addV.runR σ = .ok ⟨σ.withStorage t, List.prefix_refl _⟩ ∧
      acc t = (acc σ.storage + σ.env.1.val) % 2 ^ 256 := by
  obtain ⟨x, hx, hv⟩ := read_acc σ
  obtain ⟨w, hw, he⟩ := wrapped (x.val + σ.env.1.val)
  obtain ⟨t, ht⟩ : ∃ t, σ.storage.save accAt (.prim w) = some t := ⟨_, rfl⟩
  refine ⟨t, ?_, by rw [← hv, ← he]; exact read_save ht⟩
  have hv : (Val.binop .addW rfl rfl (.read (.root "acc" rfl)) (.simple (.local .here)) :
      Val Counter [.val .uint] .uint).evalT σ = .ok w := by
    show ((Val.read (.root "acc" rfl)).evalT σ >>= fun x : PrimTy.uint.Denote =>
      TRes.ofOpt (PrimTy.uint.ofInt? ((x.val + σ.env.1.val) % Semantics.uintBound))) = _
    rw [hx]
    exact congrArg TRes.ofOpt hw
  show (((Val.binop .addW rfl rfl (.read (.root "acc" rfl)) (.simple (.local .here)) :
      Val Counter [.val .uint] .uint).evalT σ >>= _) >>= _) = _
  rw [hv]
  have hs : σ.storage.write accAt (.prim w) = some t := (if_pos rfl).trans ht
  show (TRes.ofOpt (σ.storage.write accAt (.prim w)) >>= fun t =>
    pure (⟨σ.withStorage t, List.prefix_refl _⟩ : Out Counter σ.H [.val .uint])) = _
  rw [hs]
  rfl

/-- `grow(v)` ends from every state: `exact` grows by `v`, `acc` by `v` modulo `2^256`. -/
theorem grow_run (σ : State Counter [.val .uint]) (g : GSt Fields []) :
    ∃ p, grow.run σ g = .ok p ∧ exact p.2 = exact g + σ.env.1.val ∧
      acc p.1.st.storage = (acc σ.storage + σ.env.1.val) % 2 ^ 256 := by
  obtain ⟨t, ht, ha⟩ := addV_run (σ.withEnv (σ.env.1, ()))
  refine ⟨(⟨σ.withStorage t, List.prefix_refl _⟩, ⟨(exact g + σ.env.1.val, ()), ()⟩), ?_, rfl, ha⟩
  show ((((addV.runR (σ.withEnv (σ.env.1, ()))).map _ >>= _) >>= _) >>= _) >>= _ = _
  rw [ht]
  rfl

/-- The invariant holds at deployment, where `acc` and `exact` are `0`. -/
theorem deployed_inv : Inv (Storage.init Counter) ⟨GEnv.dflt Fields, ()⟩ :=
  (Int.zero_emod _).symm

/-- **`grow` keeps `acc == exact mod 2^256`**, under both modalities. -/
theorem grow_keeps (m : Modality) (σ : State Counter [.val .uint]) (g : GSt Fields [])
    (h : Inv σ.storage g) :
    m.afterRunTR (fun o => Inv o.1.st.storage o.2) (grow.run σ g) := by
  obtain ⟨p, hp, he, ha⟩ := grow_run σ g
  rw [hp]
  refine ⟨?_, nofun⟩
  show acc _ = exact _ % _
  rw [ha, he, h, Int.emod_add_emod]

/-! ## The growth between two readings -/

/-- The frame `since` and `sinceChecked` run in: the return slot, then `mark`. -/
private abbrev frame (σ : State Counter [.val .uint]) : State Counter [.val .uint, .val .uint] :=
  σ.withEnv (PrimTy.dflt .uint, σ.env.1, ())

/-- `uint result = f(mark);` where the body of `f` is `return v;`. -/
private abbrev returning (f : Name) (v : Val Counter [.val .uint, .val .uint] .uint) :
    Prog Counter [.val .uint] [.val .uint, .val .uint, .val .uint] :=
  .cons (.declLocal .uint (.user "result") none)
    (.cons (.call f (.snoc .nil .uint (.fresh "se" 1) (.simple (.local (.there .here))))
        (.rets (.snoc .nil .uint (.fresh "se" 2))) (.cons (.assignLocal .here v) .nil))
      (.cons (.assignLocal (.there .here) (.simple (.local .here))) .nil))

/-- `acc ⊖ mark` in that frame. -/
private abbrev diff (op : BinOp) (h : op.accepts .uint = true) (hr : op.ret .uint = .uint) :
    Val Counter [.val .uint, .val .uint] .uint :=
  .binop op h hr (.read (.root "acc" rfl)) (.simple (.local (.there .here)))

private theorem returning_run (f : Name) (σ : State Counter [.val .uint])
    (v : Val Counter [.val .uint, .val .uint] .uint) :
    Prog.run σ (returning f v) = (v.evalT (frame σ)).map fun w =>
      ⟨σ.withEnv (w, w, σ.env.1, ()), List.prefix_refl _⟩ := by
  let τ : State Counter [.val .uint, .val .uint] := σ.push (t := .val .uint) (PrimTy.dflt .uint)
  let c : Stmt Counter [.val .uint, .val .uint] [.val .uint, .val .uint, .val .uint] :=
    .call f (.snoc .nil .uint (.fresh "se" 1) (.simple (.local (.there .here))))
      (.rets (.snoc .nil .uint (.fresh "se" 2))) (.cons (.assignLocal .here v) .nil)
  let r : Prog Counter [.val .uint, .val .uint, .val .uint] _ :=
    .cons (.assignLocal (.there .here) (.simple (.local .here))) .nil
  have hc : c.runR τ = (v.evalT (frame σ)).map fun w =>
      ⟨σ.withEnv (w, PrimTy.dflt .uint, σ.env.1, ()), List.prefix_refl _⟩ := by
    show (TRun.seq (TRun.assignLocal .here v) TRun.nil (frame σ) >>= _) = _
    unfold TRun.seq TRun.assignLocal
    cases v.evalT (frame σ) <;> rfl
  refine (Prog.run_cons_ok (σ := σ) (s := .declLocal .uint (.user "result") none)
    (o := ⟨τ, List.prefix_refl _⟩) rfl).trans ?_
  show (TRun.seq c.runR (Prog.runR r) τ).map _ = _
  unfold TRun.seq
  rw [hc]
  cases v.evalT (frame σ) <;> rfl

/-- `since(mark)` ends from every state, with `acc - mark` modulo `2^256`, and leaves the storage
as it is. -/
theorem since_run (σ : State Counter [.val .uint]) :
    ∃ o, Prog.run σ plainSince = .ok o ∧ o.st.storage = σ.storage ∧
      o.st.env.2.1.val = (acc σ.storage - σ.env.1.val) % 2 ^ 256 := by
  obtain ⟨x, hx, hv⟩ := read_acc (frame σ)
  have hv : x.val = acc σ.storage := hv
  obtain ⟨w, hw, he⟩ := wrapped (x.val - σ.env.1.val)
  have hb : (diff .subW rfl rfl).evalT (frame σ) = .ok w := by
    show ((Val.read (.root "acc" rfl)).evalT (frame σ) >>= fun x : PrimTy.uint.Denote =>
      TRes.ofOpt (PrimTy.uint.ofInt? ((x.val - σ.env.1.val) % Semantics.uintBound))) = _
    rw [hx]
    exact congrArg TRes.ofOpt hw
  exact ⟨_, (returning_run "since" σ _).trans (congrArg _ hb), rfl, by rw [← hv]; exact he⟩

/-- `sinceChecked(mark)` reverts where `acc` is below `mark`. -/
theorem sinceChecked_reverts (σ : State Counter [.val .uint])
    (h : acc σ.storage < σ.env.1.val) : Prog.run σ plainSinceChecked = .error .revert := by
  obtain ⟨x, hx, hv⟩ := read_acc (frame σ)
  have hv : x.val = acc σ.storage := hv
  have hw : PrimTy.uint.ofInt? (x.val - σ.env.1.val) = none :=
    dif_neg fun hr => absurd (of_decide_eq_true hr).1 (by omega)
  have hb : (diff .sub rfl rfl).evalT (frame σ) = .error .revert := by
    show ((Val.read (.root "acc" rfl)).evalT (frame σ) >>= fun x : PrimTy.uint.Denote =>
      TRes.ofOpt (PrimTy.uint.ofInt? (x.val - σ.env.1.val))) = _
    rw [hx]
    exact congrArg TRes.ofOpt hw
  exact (returning_run "sinceChecked" σ _).trans (congrArg _ hb)

/-- What finitely many annotated calls of `grow` reach from `s` and `g`: each
from any sender, with any amount. -/
inductive Later (s : Storage Counter) (g : GSt Fields []) :
    Storage Counter → GSt Fields [] → Prop where
  | here : Later s g s g
  | grow {σ : State Counter [.val .uint]} {h : GSt Fields []} (l : Later s g σ.storage h)
      {p : Out Counter σ.H [.val .uint] × GSt Fields []} (hr : grow.run σ h = .ok p) :
      Later s g p.1.st.storage p.2

/-- The invariant holds at every later point, and `exact` never falls. -/
theorem later_inv {s t : Storage Counter} {g h : GSt Fields []} (hi : Inv s g)
    (l : Later s g t h) : Inv t h ∧ exact g ≤ exact h := by
  induction l with
  | here => exact ⟨hi, Int.le_refl _⟩
  | @grow σ h l p hr ih =>
    have hk := (grow_keeps .box σ h ih.1).1
    obtain ⟨q, hq, he, _⟩ := grow_run σ h
    cases hq.symm.trans hr
    rw [hr] at hk
    have := (word_bounds σ.env.1).1
    exact ⟨hk, by omega⟩

/-- **The unchecked difference of two readings of `acc` is the exact growth
between them, if that is below `2^256`**: `since(mark)`, `mark` the reading at
`s`, called at any later `t`, whether or not `acc` wrapped in between. -/
theorem since_exact {s : Storage Counter} {g h : GSt Fields []} (hi : Inv s g)
    (σ : State Counter [.val .uint]) (l : Later s g σ.storage h)
    (hm : σ.env.1.val = acc s) (hb : exact h - exact g < 2 ^ 256) :
    ∃ o, Prog.run σ plainSince = .ok o ∧ o.st.env.2.1.val = exact h - exact g := by
  obtain ⟨o, ho, _, hv⟩ := since_run σ
  obtain ⟨ht, hle⟩ := later_inv hi l
  refine ⟨o, ho, hv.trans ?_⟩
  unfold Inv at hi ht
  rw [hm, hi, ht, Int.emod_sub_emod, Int.sub_emod_emod]
  exact Int.emod_eq_of_lt (by omega) hb

/-! ## The contract without ghost code -/

/-- What finitely many calls of the contract's own `grow` reach from `s`, with
their amounts, the last one first: each from any sender, with any amount. -/
inductive Calls (s : Storage Counter) : Storage Counter → List Int → Prop where
  | none : Calls s s []
  | grow {σ : State Counter [.val .uint]} {l : List Int} (h : Calls s σ.storage l)
      {o : Out Counter σ.H [.val .uint]} (hr : Prog.run σ plainGrow = .ok o) :
      Calls s o.st.storage (σ.env.1.val :: l)

/-- Every sequence of plain calls is one of annotated calls, whose `exact`
grows by the sum of the amounts. -/
theorem calls_later {s t : Storage Counter} {l : List Int} (c : Calls s t l)
    (g : GSt Fields []) : ∃ h, Later s g t h ∧ exact h = exact g + l.sum := by
  induction c with
  | none => exact ⟨g, .here, (Int.add_zero _).symm⟩
  | @grow σ l c o hr ih =>
    obtain ⟨h, hl, he⟩ := ih
    obtain ⟨p, hp, hx, _⟩ := grow_run σ h
    have hf := grow.run_erase σ h
    rw [erase_grow, hr, hp] at hf
    cases Except.ok.inj hf
    refine ⟨p.2, .grow hl hp, ?_⟩
    rw [hx, he, List.sum_cons]
    omega

/-- A storage's own `acc` as the exact count so far. -/
private def start (s : Storage Counter) : GSt Fields [] := ⟨(acc s, ()), ()⟩

private theorem start_inv (s : Storage Counter) : Inv s (start s) := by
  have h := bounds s accAt
  rw [bound_eq] at h
  exact (Int.emod_eq_of_lt h.1 h.2).symm

/-- `acc` after any calls is its first value plus their amounts, modulo `2^256`. -/
theorem calls_acc {s t : Storage Counter} {l : List Int} (c : Calls s t l) :
    acc t = (acc s + l.sum) % 2 ^ 256 := by
  obtain ⟨h, hl, he⟩ := calls_later c (start s)
  exact (later_inv (start_inv s) hl).1.trans (congrArg (· % 2 ^ 256) he)

/-- **After any finite sequence of calls of `grow`, `since(mark)` is the sum of their
amounts, if that is below `2^256`**, `mark` being `acc` before them: a
statement about the contract's own runs, from any storage, proved with the
ghost count. -/
theorem since_sum {s : Storage Counter} {l : List Int} (σ : State Counter [.val .uint])
    (c : Calls s σ.storage l) (hm : σ.env.1.val = acc s) (hb : l.sum < 2 ^ 256) :
    ∃ o, Prog.run σ plainSince = .ok o ∧ o.st.env.2.1.val = l.sum := by
  obtain ⟨h, hl, he⟩ := calls_later c (start s)
  have hd : exact h - exact (start s) = l.sum := by omega
  obtain ⟨o, ho, hv⟩ := since_exact (start_inv s) σ hl hm (hd ▸ hb)
  exact ⟨o, ho, hv.trans hd⟩

/-! ## Controls -/

/-- A state to call from: storage `s`, one argument. -/
private def callAt (s : Storage Counter) (v : Int) (h : PrimTy.uint.inRange v = true) :
    State Counter [.val .uint] :=
  ((State.init Counter).withStorage s).push (t := .val .uint) ⟨v, h⟩

/-- A state at `t` whose argument is `acc` as read at `s`. -/
private theorem reader (s t : Storage Counter) :
    ∃ σ : State Counter [.val .uint], σ.storage = t ∧ σ.env.1.val = acc s :=
  ⟨callAt t (acc s) (decide_eq_true (bounds s accAt)), rfl, rfl⟩

/-- A call of `grow` can be added to any sequence. -/
private theorem call_more {s t : Storage Counter} {l : List Int} (c : Calls s t l) (v : Int)
    (h : PrimTy.uint.inRange v = true) : ∃ t', Calls s t' (v :: l) := by
  obtain ⟨p, hp, _⟩ := grow_run (callAt t v h) (start t)
  have hf := grow.run_erase (callAt t v h) (start t)
  rw [erase_grow, hp] at hf
  exact ⟨_, .grow (σ := callAt t v h) c hf.symm⟩

/-- `grow(2^256 - 1); grow(2);` from deployment: `acc` falls, `exact` grows, from
`2^256 - 1` to `2^256 + 1`; `since` is still the growth, and `sinceChecked` reverts. -/
theorem acc_falls : ∃ s t : Storage Counter,
    Calls (Storage.init Counter) s [2 ^ 256 - 1] ∧ Calls s t [2] ∧ acc t < acc s ∧
      (∃ g h, Later (Storage.init Counter) ⟨GEnv.dflt Fields, ()⟩ s g ∧ Later s g t h ∧
        exact g = 2 ^ 256 - 1 ∧ exact h = 2 ^ 256 + 1) ∧
      ∃ σ : State Counter [.val .uint], σ.storage = t ∧ σ.env.1.val = acc s ∧
        (∃ o, Prog.run σ plainSince = .ok o ∧ o.st.env.2.1.val = 2) ∧
          Prog.run σ plainSinceChecked = .error .revert := by
  obtain ⟨s, hs⟩ := call_more .none (2 ^ 256 - 1) (by decide +kernel)
  obtain ⟨t, ht⟩ := call_more (s := s) .none 2 (by decide +kernel)
  have h₀ : acc (Storage.init Counter) = 0 := rfl
  have as := calls_acc hs
  have at' := calls_acc ht
  rw [h₀] at as
  simp only [List.sum_cons, List.sum_nil] at as at'
  have hlt : acc t < acc s := by omega
  obtain ⟨g, hg, eg⟩ := calls_later hs ⟨GEnv.dflt Fields, ()⟩
  obtain ⟨h, hh, eh⟩ := calls_later ht g
  simp only [List.sum_cons, List.sum_nil] at eg eh
  have eg : exact g = 0 + (2 ^ 256 - 1 + 0) := eg
  refine ⟨s, t, hs, ht, hlt, ⟨g, h, hg, hh, by omega, by omega⟩, ?_⟩
  obtain ⟨σ, rfl, hm⟩ := reader s t
  exact ⟨σ, rfl, hm, since_sum σ ht hm (by decide +kernel), sinceChecked_reverts σ (hm ▸ hlt)⟩

/-- The bound is needed: `grow(2^255); grow(2^255);` adds `2^256`, and `since` returns `0`. -/
theorem bound_sharp (s : Storage Counter) : ∃ t, Calls s t [2 ^ 255, 2 ^ 255] ∧
    ∃ σ : State Counter [.val .uint], σ.storage = t ∧ σ.env.1.val = acc s ∧
      ∃ o, Prog.run σ plainSince = .ok o ∧ o.st.env.2.1.val = 0 := by
  obtain ⟨_, h₁⟩ := call_more (s := s) .none (2 ^ 255) (by decide +kernel)
  obtain ⟨t, h₂⟩ := call_more h₁ (2 ^ 255) (by decide +kernel)
  obtain ⟨σ, rfl, hm⟩ := reader s t
  obtain ⟨o, ho, _, hv⟩ := since_run σ
  have ha := calls_acc h₂
  simp only [List.sum_cons, List.sum_nil] at ha
  exact ⟨_, h₂, σ, rfl, hm, o, ho, by omega⟩

/-- info: 'Solidity.Examples.GhostState.Wrapping.grow_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms grow_keeps

/-- info: 'Solidity.Examples.GhostState.Wrapping.since_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms since_exact

/-- info: 'Solidity.Examples.GhostState.Wrapping.since_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms since_sum

/-- info: 'Solidity.Examples.GhostState.Wrapping.acc_falls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms acc_falls

/-- info: 'Solidity.Examples.GhostState.Wrapping.bound_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bound_sharp

end Solidity.Examples.GhostState.Wrapping
