import Solidity.Backend.InternalDispatch
import Solidity.Backend.InternalDispatch.Controls
import Solidity.Backend.InternalFlow.RuntimeFrameV4TrivialFamily
import Solidity.Source.WellFormed

/-!
# Red-team hunt: internal function dispatch

Attacks on `Solidity/Backend/InternalDispatch/`. solc 0.8.30 (legacy and via-IR, optimizer off), run
on `@ethereumjs/evm`, is the outside source. The semantics of a function *value* is not judged here.

## Defect: a depth budget hides a wrong recursion (`Trap`)

**Claim.** `Solidity/Backend/InternalDispatch/FrozenV2.lean`: `recursive_claims` keeps "one code
image, a successful entry obligation, source coherence, and every finite-unroll return/bare-revert
claim".

**Culprit.** `RecursiveEmission.need` depends on the depth, and V2 asks for an entry at one depth
only. A budget no other depth can meet makes the claims at the other depths empty.

**Witness.** `recursion_lost`: for `if (n > 0) { trap(n - 1); revert(); }` dispatch selects a
producer whose code is *empty*. On solc `trap(1)` reverts, as the source does at depth `2`; the
empty code succeeds. `v1_any_code`: under V1, any code serves a function that recurses for ever.
No theorem is false: the interface docstrings of V1 and V2 say that an entry is not coverage.
**Suggested fix.** Dispatch on recursive families through V4: with a domain that has the deep call,
its coverage refuses the empty code (`coverage_refuses`). `FrozenV3` has ordinary calls only.

## Limits: true claims that say little

- `one_body_for_all`: a `CallSite` does not mention its candidate's body, so one producer serves the
  whole table. `FrozenV1.lean` leaves the lowering to the producer.
- `Fuel.blind_at_zero`: at fuel `0` a target blind to the function word meets the equation of
  `ObservationModel.correct`; `Fuel.blind_refuted`: not at fuel `25`.
- `Fuel.loop_timeout`: a function that calls itself for ever is a timeout at every fuel; solc's code
  overflows the stack (legacy) or runs out of gas (via-IR). The source has no call of a function
  value, so the recursion is a direct call of the selected function.
- `guard_past_stack_limit`: the machine has no stack bound; `eq_step` runs on 1,025 words.
- `Fixture.converted_unrepresented`: solc converts a `pure` function to `function(uint) internal`
  and calls it; a complete table has no word for it. The source typing refuses the conversion.
- `Fixture.one_word_two_functions`: identifiers are per table, so a word kept through such a
  conversion would name another function.
- `shared_identity_no_complete`, `Fixture.twins_no_complete`: two free functions `f(uint)` of two
  files share an identity, and no complete table exists. solc accepts them, under import aliases.
  The source refuses them (`shared_identity_clashes`, `Fixture.twins_clash`).

## Refuted

- Zero names no function (`zero_unrepresented`; solc panics with `0x51`), nor does an unknown name
  have a word (`Fixture.unknown_unrepresented`).
- In one table two functions never share a word (`word_iff_name`).
- A represented value names a program member with exactly the table's signature
  (`represented_sound`, `Fixture.wrong_signature_unrepresented`).
-/

namespace Solidity.HuntInternalDispatch
open Solidity.Backend.InternalDispatch

section Identity
open Source
variable {E : Source.Env} {ps rs : List STy} {q : Option Source.Mutability}

/-- Every represented value names a member of the program with exactly the table's signature. -/
theorem represented_sound (t : Table E ps rs q) {v : Source.Val E.layout (.fn false ps rs q)}
    {w : Fin Evm.W} (h : t.Rep v w) :
    ∃ d ∈ E.decls, functionName v = some ⟨d.scope, d.name⟩ ∧ d.fnSig E = some (ps, rs) ∧
      d.fnMut = q ∧ d.fnVis ≠ some .external := by
  obtain ⟨i, name, _⟩ := h
  exact ⟨(t.candidate i).declaration, (t.candidate i).member, name, (t.candidate i).signature,
    (t.candidate i).mutability, (t.candidate i).internal⟩

/-- Zero represents no value. -/
theorem zero_unrepresented (t : Table E ps rs q) (v : Source.Val E.layout (.fn false ps rs q)) :
    ¬ t.Rep v (Evm.wmod 0) := by
  intro h
  obtain ⟨i, h, _⟩ := t.candidate_agrees v _ h
  rw [t.decode_zero] at h
  cases h

/-- Two functions of one table never share a word, and one function never has two. -/
theorem word_iff_name (t : Table E ps rs q) {v v' : Source.Val E.layout (.fn false ps rs q)}
    {w w' : Fin Evm.W} (h : t.Rep v w) (h' : t.Rep v' w') :
    w = w' ↔ functionName v = functionName v' := by
  obtain ⟨i, name, rfl⟩ := h
  obtain ⟨j, name', rfl⟩ := h'
  rw [name, name', Option.some.injEq]
  exact ⟨fun e => by rw [t.tag_injective e], fun e => by rw [t.distinct e]⟩

/-- Two eligible declarations with one scope and name leave no complete table. -/
theorem shared_identity_no_complete {d d' : Source.Decl} (hd : d ∈ E.decls) (hd' : d' ∈ E.decls)
    (hs : d.fnSig E = some (ps, rs)) (hs' : d'.fnSig E = some (ps, rs))
    (hm : d.fnMut = q) (hm' : d'.fnMut = q)
    (hi : d.fnVis ≠ some .external) (hi' : d'.fnVis ≠ some .external)
    (scope : d.scope = d'.scope) (name : d.name = d'.name) (ne : d ≠ d')
    (t : Table E ps rs q) : ¬ t.Complete := by
  intro complete
  obtain ⟨i, rfl⟩ := complete d hd hs hm hi
  obtain ⟨j, rfl⟩ := complete d' hd' hs' hm' hi'
  refine ne (congrArg (fun k => (t.candidate k).declaration) (t.distinct ?_))
  show DeclName.mk _ _ = DeclName.mk _ _
  rw [scope, name]

/-- Such a pair fails the source's `noClash`. -/
theorem shared_identity_clashes {d d' : Source.Decl}
    (hs : d.fnSig E = some (ps, rs)) (hs' : d'.fnSig E = some (ps, rs))
    (scope : d.scope = d'.scope) (name : d.name = d'.name) (named : d.name ≠ "") :
    d.clash E d' = true := by
  have kind : ∀ {x : Source.Decl}, x.fnSig E = some (ps, rs) → x.kind = .function := by
    intro x h
    unfold Source.Decl.fnSig at h
    split at h <;> first | assumption | cases h
  simp only [Source.Decl.clash, kind hs, kind hs', BEq.rfl, Bool.and_true, scope, ← name,
    Bool.and_self, ↓reduceIte, hs, hs', STy.sameList_refl, Bool.or_eq_true, bne_iff_ne, ne_eq,
    named, not_false_eq_true, or_true]

/-- The guard step runs with 1,025 words on the stack, which no EVM stack holds. -/
theorem guard_past_stack_limit (t : Table E ps rs q) {v : Source.Val E.layout (.fn false ps rs q)}
    {w : Fin Evm.W} (h : t.Rep v w) (j : Fin t.size) (m : Evm.Machine) :
    ∃ m' m'' : Evm.Machine, m'.stack.length = 1025 ∧ Evm.Instr.step .eq m' = .ok m'' 0 :=
  ⟨{ m with stack := .val w :: .val (t.tag j) :: List.replicate 1023 (.val w) }, _,
    by simp only [List.length_cons, List.length_replicate], t.eq_step v w h j m _⟩

end Identity

namespace Fixture
open Source
abbrev uint : STy := .int IntTy.u256
def fn (scope : Option String) (name : String) (param : Option String) (v : Option Visibility)
    (m : Option Source.Mutability) : Source.Decl :=
  ⟨.function, name, scope, scope.isNone, .function (.ident name)
    (.cons (.param (.elem (.int false 256 (by decide))) none param) .nil) v m .nil false none
    .nil .none⟩
/-- `function p(uint n) internal pure`, `function trap(uint n) internal`. -/
def p : Source.Decl := fn (some "C") "p" (some "n") (some .internal) (some .pure)
def trap : Source.Decl := fn (some "C") "trap" (some "n") (some .internal) none
def E : Source.Env := ⟨[p, trap]⟩

def pure : Table E [uint] [] (some .pure) where
  size := 1
  candidate := fun _ => ⟨p, .head _, rfl, rfl, by decide⟩
  distinct := fun _ _ _ => Subsingleton.elim _ _
  capacity := by decide +kernel
def plain : Table E [uint] [] none where
  size := 1
  candidate := fun _ => ⟨trap, .tail _ (.head _), rfl, rfl, by decide⟩
  distinct := fun _ _ _ => Subsingleton.elim _ _
  capacity := by decide +kernel
theorem plain_complete : plain.Complete := by
  rintro d (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) _ hm _
  · cases hm
  · exact ⟨⟨0, by decide⟩, rfl⟩

def value (name : String) (ps : List STy) (q : Option Source.Mutability) :
    Source.Val E.layout (.fn false ps [] q) := .internalFn ⟨some "C", name⟩

/-- Per table, the identifiers start at `1`: word `1` is `p` in one table and `trap` in the other. -/
theorem one_word_two_functions :
    pure.Rep (value "p" [uint] (some .pure)) (Evm.wmod 1) ∧
      plain.Rep (value "trap" [uint] none) (Evm.wmod 1) :=
  ⟨⟨⟨0, by decide⟩, rfl, rfl⟩, ⟨⟨0, by decide⟩, rfl, rfl⟩⟩

/-- An unknown name has no word. -/
theorem unknown_unrepresented (w : Fin Evm.W) : ¬ plain.Rep (value "ghost" [uint] none) w := by
  intro h
  obtain ⟨i, name, _⟩ := h
  have : "ghost" = "trap" := congrArg DeclName.name (Option.some.inj name)
  exact absurd this (by decide)

/-- `trap` at the signature `function(bool)` has no word in any table of that signature. -/
theorem wrong_signature_unrepresented (t : Table E [.bool] [] none) (w : Fin Evm.W) :
    ¬ t.Rep (value "trap" [.bool] none) w := by
  intro h
  obtain ⟨d, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩, _, sig, _⟩ := represented_sound _ h <;> cases sig

/-- solc converts the pure `p` to `function(uint) internal`. The table of that type is complete,
yet `p` has no word in it; the source typing refuses the conversion too. -/
theorem converted_unrepresented :
    plain.Complete ∧ (∀ w, ¬ plain.Rep (value "p" [uint] none) w) ∧
      STy.implicit E.isBase E.mapFree (.fn false [uint] [] (some .pure))
        (.fn false [uint] [] none) = false := by
  refine ⟨plain_complete, fun w h => ?_, by decide⟩
  obtain ⟨i, name, _⟩ := h
  have : "p" = "trap" := congrArg DeclName.name (Option.some.inj name)
  exact absurd this (by decide)

/-- Two source files, each with a free `function f(uint)`: solc accepts both in one contract. -/
def f₁ : Source.Decl := fn none "f" (some "n") none (some .pure)
def f₂ : Source.Decl := fn none "f" none none (some .pure)
def twins : Source.Env := ⟨[f₁, f₂]⟩

theorem twins_no_complete (t : Table twins [uint] [] (some .pure)) : ¬ t.Complete :=
  shared_identity_no_complete (d := f₁) (d' := f₂) (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
    (by decide) (by decide) rfl rfl (fun h => nomatch h) t

theorem twins_clash : f₁.clash twins f₂ = true :=
  shared_identity_clashes rfl rfl rfl rfl (by decide)
end Fixture

section Frames
open Solidity.Backend.InternalFlow.RuntimeFrame Solidity.Evm.Memory
open Solidity.Backend.InternalDispatch.FrozenV1 (CallSite)

/-- A call site does not mention its candidate's body: one producer serves a whole table, with one
body and one code image for every function. -/
theorem one_body_for_all {E : Source.Env} {ps rs : List Source.STy} {q : Option Source.Mutability}
    (t : Table E ps rs q) {C : Contract} {Γ Δ : Ctx} (lowerType : Source.STy → LTy) (b : Nat)
    (F : Evm.Frag Γ) (i : Fin t.size) (site : CallSite (t.candidate i) C Γ Δ lowerType)
    (P : InterfaceV2.PendingCallProducer b F (t.candidate i).identity.name site.args site.ret
      site.body) :
    ∃ (sites : ∀ j, CallSite (t.candidate j) C Γ Δ lowerType)
      (producer : ∀ j, InterfaceV2.PendingCallProducer b F (t.candidate j).identity.name
        (sites j).args (sites j).ret (sites j).body),
      ∀ j, HEq (sites j).body site.body ∧ (producer j).plan = P.plan :=
  ⟨fun _ => ⟨site.bodyCtx, site.args, site.ret, site.body⟩,
    fun _ => ⟨P.plan, P.required_successful_entry, P.required_return, P.required_bare_revert⟩,
    fun _ => ⟨HEq.rfl, rfl⟩⟩
end Frames

namespace Trap
open Solidity.Backend.InternalFlow.RuntimeFrame
open Solidity.Evm Solidity.Evm.Memory
abbrev C := V4TrivialFamily.P.C
abbrev Γ := V4TrivialFamily.P.Γ
abbrev F := V4TrivialFamily.F
abbrev One : Ctx := [.val .uint]

def positive : Val C One .bool :=
  .binop .gt rfl rfl (.simple (.local .here)) (.simple (.lit 0 rfl))
def next : Args C One One :=
  .snoc .nil .uint (.user "n") (.binop .sub rfl rfl (.simple (.local .here)) (.simple (.lit 1 rfl)))

/-- `if (n > 0) { trap(n - 1); revert(); }` -/
def step (d : Nat) (self : Unit → Prog C One One) : Prog C One One :=
  .cons (.ite positive (.cons (.callRec "trap" d next .none self) (.cons .revert .nil)) .nil) .nil
def args : Args C Γ One := .snoc .nil .uint (.user "n") (.simple (.local .here))
abbrev source (n : Nat) : Stmt C Γ Γ := InterfaceV1.recursiveSource "trap" args .none step n

/-- The value of `n` in the callee's frame. -/
abbrev param (σ : State C One) : PrimTy.uint.Denote :=
  TEnv.get (.here : Idx One (.val .uint)) σ.env

theorem step_run (d : Nat) (self : Unit → Prog C One One) (σ : State C One) : (step d self).run σ =
    TRun.seq (TRun.ite positive .refl (TRun.seq (Stmt.callRec "trap" d next .none self).run
      (TRun.seq (fun _ => .error .revert) TRun.nil)) .refl TRun.nil) TRun.nil σ := rfl

theorem positive_run (σ : State C One) : positive.evalT σ = .ok (decide (0 < (param σ).val)) := rfl

theorem step_ok {d : Nat} {self : Unit → Prog C One One} {σ : State C One}
    {out : Solidity.Out C σ.H One} (h : (step d self).run σ = .ok out) :
    out = ⟨σ, List.prefix_refl _⟩ := by
  rw [step_run] at h
  by_cases pos : 0 < (param σ).val
  · simp only [TRun.seq, TRun.ite, positive_run, pos, decide_true, boolT, if_true, ok_bind] at h
    generalize (Stmt.callRec _ _ _ _ _).run σ = r at h
    cases r <;> cases h
  · simp only [TRun.seq, TRun.ite, positive_run, pos, decide_false, boolT, ok_bind] at h
    cases h
    rfl

theorem step_base (d : Nat) (σ : State C One) :
    (step d (fun _ => Prog.recBase)).run σ ≠ .error .revert := by
  rw [step_run]
  by_cases pos : 0 < (param σ).val
  · simp only [TRun.seq, TRun.ite, positive_run, pos, decide_true, boolT, if_true, ok_bind]
    have range : PrimTy.uint.inRange ((param σ).val - 1) = true := by
      have h := (param σ).property
      change decide (0 ≤ (param σ).val ∧ (param σ).val < (W : Int)) = true at h
      change decide (0 ≤ (param σ).val - 1 ∧ (param σ).val - 1 < (W : Int)) = true
      have := of_decide_eq_true h
      exact decide_eq_true (by omega)
    have ha : next.evalT σ = .ok (⟨(param σ).val - 1, range⟩, ()) := by
      change TRes.ofOpt (PrimTy.uint.ofInt? ((param σ).val - 1)) >>= _ = _
      rw [PrimTy.ofInt?, dif_pos range]
      rfl
    have hc : (Stmt.callRec "trap" d next .none (fun _ => Prog.recBase)).run σ =
        .error .exhausted := by
      change (next.evalT σ >>= _) = _
      rw [ha]
      rfl
    rw [hc]
    intro h
    cases h
  · simp only [TRun.seq, TRun.ite, positive_run, pos, decide_false, boolT, ok_bind]
    intro h
    cases h

/-- The callee's frame. -/
def child (σ : State C Γ) : State C One := σ.withEnv (Δ := One)
  (TEnv.get (.here : Idx Γ (.val .uint)) σ.env, ())

theorem source_succ (n : Nat) (σ : State C Γ) : (source (n + 1)).run σ = (do
    let o ← (step n (fun _ => recUnroll Prog.recBase step n)).run (child σ)
    pure ⟨o.st.withEnv (TEnv.wk (show σ.H <+: o.st.H from o.ext) Γ σ.env), o.ext⟩) := rfl

/-- Every successful run, at every depth, returns the caller unchanged. -/
theorem source_ok {n : Nat} {σ : State C Γ} {out : Solidity.Out C σ.H Γ}
    (h : (source n).run σ = .ok out) : out = ⟨σ, List.prefix_refl _⟩ := by
  cases n with
  | zero => cases h
  | succ n =>
    rw [source_succ] at h
    generalize hr : (step n _).run _ = r at h
    cases r with
    | error => cases h
    | ok o =>
      obtain rfl := step_ok hr
      cases h
      change (⟨σ.withEnv (TEnv.wk (List.prefix_refl σ.H) Γ σ.env), _⟩ : Solidity.Out C σ.H Γ) = _
      rw [TEnv.wk_self]
      rfl

/-- One level of unrolling never bare-reverts: a deeper call exhausts it. -/
theorem source_one (σ : State C Γ) : (source 1).run σ ≠ .error .revert := by
  rw [source_succ]
  have := step_base 0 (child σ)
  change (step 0 (fun _ => Prog.recBase)).run _ >>= _ ≠ _
  generalize (step 0 (fun _ => Prog.recBase)).run _ = r at this
  cases r with
  | error e => intro h; cases h; exact this rfl
  | ok => intro h; cases h

/-- A code image whose budget admits an entry at depth `1` alone. -/
def image (code : List Instr) : InterfaceV1.RecursiveEmission C Γ Γ where
  code := code
  frag := fun _ => F
  need := fun n => if n = 1 then 0 else 9
  localLimit := 8; pointerCell := 8
  arenaWords := fun _ _ => Γ.length + 1
  heapCost := fun _ _ => 0

theorem only_one {code : List Instr} {n L frame start : Nat} {σ : State C Γ}
    {base : Nat → Fin W} {m : Machine}
    (h : InterfaceV1.Entry ((image code).at n) L 0 frame F σ base m start) : n = 1 := by
  have := h.workspace
  simp only [InterfaceV1.RecursiveEmission.at, image] at this
  split at this <;> omega

theorem entry_one {code : List Instr} {L frame start : Nat} {σ : State C Γ}
    {base : Nat → Fin W} {m : Machine}
    (h : V4TrivialFamily.domain 1 L frame σ base m start) :
    InterfaceV1.Entry ((image code).at 1) L 0 frame F σ base m start := by
  obtain ⟨repr, bound, _, above, below, payload, reserve, separate, noWrap, cursor⟩ := h
  exact ⟨repr, bound, bound, Nat.zero_le 8, above, below, payload, reserve, Nat.le_refl _, separate,
    noWrap, cursor, .inl rfl⟩

def caller1 : State C Γ := V4TrivialFamily.caller0.setLocal (.here : Idx Γ (.val .uint))
  (CompileExamples.uint 1 (by decide))
def machine1 : Machine := writeMachine V4TrivialFamily.machine0 3 w[1]

theorem member1 : V4TrivialFamily.domain 1 1 16 caller1 V4TrivialFamily.P.base machine1 10 :=
  ⟨V4TrivialFamily.represented0.setVal (.here : Idx Γ (.val .uint)) _ w[1] (ReprV.uint_of rfl),
    by decide, V4TrivialFamily.room, by decide, by decide, by decide, by decide,
    .inl (by decide), by decide, by rfl⟩

/-- At depth `2`, `trap(1)` reverts. -/
theorem source_two : (source 2).run caller1 = .error .revert := by with_unfolding_all rfl

def producer : InterfaceV2.PendingRecursiveReturns 0 F "trap" args .none step where
  plan := image []
  required_successful_entry := ⟨1, 1, 16, V4TrivialFamily.caller0, V4TrivialFamily.P.base,
    V4TrivialFamily.machine0, 10, ⟨V4TrivialFamily.caller0, List.prefix_refl _⟩,
    entry_one V4TrivialFamily.member, by with_unfolding_all rfl⟩
  required_source_coherence := fun _ _ _ _ _ hl hr => (source_ok hl).trans (source_ok hr).symm
  required_return := by
    intro n L frame σ base m start h out run
    cases only_one h
    cases source_ok run
    exact ⟨m, base, rfl, h.represented, rfl, BaseExtends.refl _, fun c _ ha _ => ha, h.cursor,
      Footprint.words_refl _ _ _⟩
  required_bare_revert := by
    intro n L frame σ base m start h run
    cases only_one h
    exact (source_one σ run).elim

open Solidity.Backend.InternalDispatch.FrozenV1 (RecursiveSite select)

def site (i : Fin Fixture.plain.size) :
    RecursiveSite (Fixture.plain.candidate i) C Γ Γ (fun _ => .val .uint) := ⟨args, .none, step⟩

/-- Actual: dispatch on `trap` selects a producer whose code is empty, with every return and
bare-revert claim at every depth. Expected: `trap(1)` reverts, as its source does at depth `2`. -/
theorem recursion_lost :
    ∃ i, ∃ P : InterfaceV2.PendingRecursiveReturns 0 F "trap" args .none step,
      select Fixture.plain (fun j => InterfaceV2.PendingRecursiveReturns 0 F
        (Fixture.plain.candidate j).identity.name (site j).args (site j).ret (site j).step)
        (fun _ => producer) (Evm.wmod 1) = some ⟨i, P⟩ ∧ P.plan.code = [] ∧
      (∀ n, InterfaceV1.ReturnClaim 0 F (source n) (P.plan.at n)) ∧
      (∀ n, InterfaceV1.BareRevertClaim 0 F (source n) (P.plan.at n)) ∧
      InterfaceV1.Entry (P.plan.at 1) 1 0 16 F caller1 V4TrivialFamily.P.base machine1 10 ∧
      (source 2).run caller1 = .error .revert ∧ Evm.run P.plan.code machine1 = .ok machine1 0 := by
  obtain ⟨i, _, chosen, _, _, returns, reverts⟩ := FrozenV2.recursive_claims Fixture.plain
    (fun _ => .val .uint) 0 F site (fun _ => producer) _ _ Fixture.one_word_two_functions.2
  exact ⟨i, producer, chosen, rfl, returns, reverts, entry_one member1, source_two, rfl⟩

/-- V4 coverage of the deep call refuses the empty code. -/
theorem coverage_refuses {approved admitted : Nat → InterfaceV3.Admission C Γ}
    (P : InterfaceV4.PendingRecursiveReturns 0 F approved admitted "trap" args .none step)
    (deep : approved 2 1 16 caller1 V4TrivialFamily.P.base machine1 10) : P.plan.code ≠ [] := by
  intro empty
  have entry := P.required_coverage 2 _ _ _ _ _ _ ((P.required_profile 2 _ _ _ _ _ _).mp deep)
  have reverts := P.required_bare_revert 2 _ _ _ _ _ _ entry source_two
  change Evm.run P.plan.code machine1 = _ at reverts
  rw [empty] at reverts
  cases reverts

/-- With the V1 contract, any code serves a function that recurses for ever. V2 refuses it. -/
theorem v1_any_code (code : List Instr) :
    (∃ P : InterfaceV1.PendingRecursiveReturns 0 F "loop" (.nil : Args C Γ []) .none
      V4Migration.exhaustingStep, P.plan.code = code) ∧
    ¬ Nonempty (InterfaceV2.PendingRecursiveReturns 0 F "loop" (.nil : Args C Γ []) .none
      V4Migration.exhaustingStep) := by
  have run : ∀ n (σ : State C Γ), (InterfaceV1.recursiveSource "loop" (.nil : Args C Γ []) .none
      V4Migration.exhaustingStep n).run σ = .error .exhausted := by
    intro n σ
    rw [InterfaceV1.recursiveSource, V4Migration.exhausting_unroll]
    rfl
  constructor
  · exact ⟨⟨image code, ⟨1, 1, 16, _, _, _, 10, entry_one V4TrivialFamily.member⟩,
      fun σ n _ _ _ h => (nomatch (run n σ).symm.trans h),
      fun n _ _ σ _ _ _ _ _ h => (nomatch (run n σ).symm.trans h),
      fun n _ _ σ _ _ _ _ h => (nomatch (run n σ).symm.trans h)⟩, rfl⟩
  · rintro ⟨P⟩
    obtain ⟨n, _, _, σ, _, _, _, _, _, h⟩ := P.required_successful_entry
    cases (run n σ).symm.trans h
end Trap

namespace Fuel
open Source Lowering.V08.SourceCallableControls

def loopBody : Source.RBody E :=
  { bodyFirst with
    items := .stmt (.retVal rfl (.call functionDecl signature
      (.cons (.local (.there (.there .here))) rfl (.cons (.local (.there .here)) rfl .nil))) rfl) .nil }
/-- Every body is `return choose(first, second);`: `choose` calls itself for ever. -/
def loopGlobal (pipeline : Roadmap.Pipeline) : Source.Glob E :=
  { global pipeline with prog := { program with body := fun _ => some loopBody } }

theorem loop_step (pipeline : Roadmap.Pipeline) (n : Nat) (a b : Bool)
    (ih : sourceCall (loopGlobal pipeline) callerFrame (n + 8) Controls.first (params a b)
      populated = (.error .timeout, (Source.L0 E, populated))) :
    sourceCall (loopGlobal pipeline) callerFrame (n + 13) Controls.first (params a b)
      populated = (.error .timeout, (Source.L0 E, populated)) := by
  have call := Lowering.V08.SourceCallable.expression_failure (loopGlobal pipeline)
    { callerFrame with checked := true } (n + 8) functionDecl signature
    (.cons (.local (.there (.there .here))) rfl (.cons (.local (.there .here)) rfl .nil))
    (initial a b) (initial a b) (params a b) populated populated _ .timeout rfl ih
  refine Lowering.V08.SourceCallable.body_failure (loopGlobal pipeline) callerFrame (n + 12)
    functionDecl (params a b) loopBody rfl (.cons (.bool false) .nil) rfl populated populated _
    .timeout rfl ?_
  simp only [ExceptT.run] at call
  change Source.runMods _ _ (n + 12) loopBody [] (initial a b) none true (Source.L0 E, populated) = _
  simp only [Source.runMods, Source.execItems, Source.execS, loopBody, Source.EM.sub, bind,
    ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, StateT.bind, call]
  rfl

/-- At every fuel the source observes a timeout, so dispatch on `choose` says no more. -/
theorem loop_timeout (pipeline : Roadmap.Pipeline) (a b : Bool) : ∀ n,
    sourceCall (loopGlobal pipeline) callerFrame n Controls.first (params a b) populated =
      (.error .timeout, (Source.L0 E, populated))
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
  | n + 13 => loop_step pipeline n a b (loop_timeout pipeline a b (n + 8))

/-- One target for every function: what `ObservationModel.correct` asks with `output := Eq`, met by
a target that does not look at the function word. -/
def Blind {E : Source.Env} (global : Source.Glob E) (frame : Source.Fr) (horizon : Nat)
    (ps rs : List STy) (q : Option Source.Mutability) : Prop :=
  ∃ target : Source.Vals E.layout ps × Source.St E → SourceObservation E rs,
    ∀ (c : Candidate E ps rs q) args source,
      sourceCall global frame horizon c args source = target (args, source)

theorem blind_at_zero {E : Source.Env} (global : Source.Glob E) (frame : Source.Fr)
    (ps rs : List STy) (q : Option Source.Mutability) : Blind global frame 0 ps rs q :=
  ⟨fun x => (.error .timeout, (Source.L0 E, x.2)), fun _ _ _ => rfl⟩

/-- At fuel `25`, enough for the two bodies of `Controls`, no such target exists. -/
theorem blind_refuted (pipeline : Roadmap.Pipeline) :
    ¬ Blind (global pipeline) callerFrame 25 [.bool, .bool] [.bool] none := by
  rintro ⟨target, h⟩
  have one := Option.some.inj (Controls.actual_source_and_selected_run pipeline 0 true false)
  have two := Option.some.inj (Controls.actual_second_run pipeline)
  have := (h Controls.first _ _).symm.trans one
  have := this.symm.trans ((h Controls.second _ _).symm.trans two)
  cases this
end Fuel

/-- info: 'Solidity.HuntInternalDispatch.Trap.recursion_lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Trap.recursion_lost

open Lean Elab Command in
run_elab do
  for (target, info) in (← getEnv).constants.map₂.toList do
    if info matches .thmInfo _ then
      let dependencies ← collectAxioms target
      unless dependencies.all [``propext, ``Classical.choice, ``Quot.sound].contains do
        throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntInternalDispatch
