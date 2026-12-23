import Solidity.MachineSpec.ObligationRun.Land
import Solidity.MachineSpec.ObligationRun.LedgerRun
import Solidity.MachineSpec.ObligationRun.Clause

/-!
# A proved obligation, at a run of the function

`Runs f before start t` is a run of `f`'s call alone; `specObligation C f` states
the same call after an update with its snapshots and, for a payable function or the
constructor, the payment. `Proved.call` and `Proved.deploy` read a proved obligation
at such a run, in the forms `Interface.calls` and `Interface.deploys` give it. The
invariants hold in the committed world, as `Sat`. The ensures clauses hold as the
obligation compiles them (`HoldsN`, in `w.postContext`), in a state `ρ` that commits
to that world and holds the snapshots (`Ends`). `postContext_names` says which names
that context knows besides the state variables; what a compiled ensures clause says
of the two worlds is not worked out here.

**The payment and the snapshots.** The update is parallel, so its snapshots hold the
storage and the ledger before the payment. For the constructor they are an initial
storage and an empty ledger. `\old` redirects storage and ledger reads only: under it
`this.balance` is still read in the final state, after the payment.

**A sender the ledger does not list.** The obligation of a payable function writes
the sender's entry also for a payment of `0`; `World.enter` writes it only for
another. So with a zero payment by a sender that is not listed, the obligation's call
runs from a ledger with one more entry, `0`, and is not the run `Runs` gives;
`System.relates_of_snapshot_box` excludes that case. It needs no exclusion here: a
run and an invariant read the ledger through its entries only (`run_sameNet`,
`sat_iff`), and an address that is not listed reads `0`. For the ensures clauses `ρ`
may hold a ledger `n` other than the one committed, with the same entries
(`SameNet n t.net`). A function that is not payable books nothing.
-/

namespace Solidity.MachineSpec

open Lifetime Semantics

variable {C : Contract}

/-! ## From the obligation to a run -/

private theorem holds_mapN {Γ : NCtx} (σ : State C Γ.ctx) : ∀ (rs : List (NRead C))
    {ψs : List (Fml C Γ.ctx)}, rs.mapM (· Γ) = .ok ψs →
      ((∀ ψ ∈ ψs, holds σ ψ) ↔ ∀ r ∈ rs, HoldsN σ r)
  | [], _, h => by cases h; exact ⟨nofun, nofun⟩
  | r :: rs, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨ψ, hr, h⟩ := bind_ok h
    obtain ⟨ψs, hrs, h⟩ := bind_ok h
    cases h
    rw [List.forall_mem_cons, List.forall_mem_cons, holds_mapN σ rs hrs]
    exact and_congr_left' ⟨fun h => ⟨ψ, hr, h⟩, fun ⟨_, e, h⟩ => by cases hr.symm.trans e; exact h⟩

theorem holds_conjN {Γ : NCtx} (σ : State C Γ.ctx) (rs : List (NRead C)) {φ : Fml C Γ.ctx}
    (h : NRead.conj rs Γ = .ok φ) : holds σ φ ↔ ∀ r ∈ rs, HoldsN σ r := by
  obtain ⟨ψs, hs, h⟩ := bind_ok h
  cases h
  exact (holds_conj ψs).trans (holds_mapN σ rs hs)

/-- A state the obligation's postcondition is read in: `t` before its memory and
locals are discarded, its snapshot locals holding `s` and `n`. It does not say
what the transaction, the parameters and the results are in `ρ`. -/
structure Ends {Δ : NCtx} (ρ : State C Δ.ctx) (s : Storage C) (n : Ledger) (t : World C) : Prop where
  world : World.ofState ρ = t
  old : ∀ i : Idx Δ.ctx .old, TEnv.get i ρ.env = s
  oldNet : ∀ i : Idx Δ.ctx .oldNet, TEnv.get i ρ.env = n

/-- **A box past the snapshots, at a run without them.** -/
theorem LandsPast.box {Γ Δ : NCtx} {σ τ : State C Γ.ctx} {U : Upd C Γ.ctx Δ.ctx} {g : GlobT C σ.H}
    {s : Storage C} {n : Ledger} (hL : LandsPast σ U g s n τ) {call : SProg C}
    {posts : List (NRead C)} (m : SpecModalContextV1 C Δ call posts)
    (box : holds σ (.upd .box U m.formula)) {Γ' : Ctx} {P : Prog C Γ.ctx Γ'}
    (chain : SProg.chain Γ.names Γ.ctx call = .ok ⟨Γ', P⟩) {o : Out C τ.H Γ'}
    (run : P.run τ = .ok o) : ∃ (Δ : NCtx) (ρ : State C Δ.ctx),
      Ends ρ s n (World.ofState o.st) ∧ ∀ r ∈ posts, HoldsN ρ r := by
  obtain ⟨h, d, p, hs, hl⟩ := hL
  have box := Upd.afterT.of_lands box hl
  obtain ⟨Δ₁, P', h₁, e, p₁, hr⟩ := p.chain_run chain
  have hr := hr τ d
  rw [run] at hr
  obtain ⟨out, prog, he, names, hn, hc, post, hp, φ, hφ⟩ := m
  cases he.symm.trans e
  subst hc
  cases hφ
  cases hq : P'.run (τ.lift h d) with
  | error => rw [hq] at hr; cases hr
  | ok q =>
    rw [hq] at hr
    obtain ⟨d₁, hd, rfl⟩ := hr
    change Modality.afterRunTR .box (holds · post) (Prog.runFrames _ P' .nil) at box
    rw [show Prog.runFrames (τ.lift h d) P' .nil = .ok (o.st.lift h₁ d₁) by
      unfold Prog.runFrames; rw [hq]; rfl] at box
    have snap : ∀ {t} (ht : IsSnap t) (i : Idx names.ctx t),
        ∃ v, ⟨t, v⟩ ∈ TEnv.off h d ∧ TEnv.get i (o.st.lift h₁ d₁).env = LTy.TDenote.wk o.ext t v := by
      intro t ht i
      have hm := p₁.mem_off ht i (TEnv.put h₁ o.st.env d₁)
      rw [TEnv.off_put, hd] at hm
      obtain ⟨⟨u, v⟩, hv, e⟩ := List.mem_map.1 hm
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      exact ⟨v, hv, (eq_of_heq e).symm⟩
    refine ⟨names, o.st.lift h₁ d₁, ⟨rfl, fun i => ?_, fun i => ?_⟩, (holds_conjN _ posts hp).1 box.1⟩
    · obtain ⟨v, hv, e⟩ := snap (.inl rfl) i
      exact e.trans (hs.1 v hv)
    · obtain ⟨v, hv, e⟩ := snap (.inr rfl) i
      exact e.trans (hs.2 v hv)

/-- No parameter is a snapshot. -/
theorem specParams_noSnap {f : Name} {Γ : NCtx} (h : specParams C f = .ok Γ) {t : LTy}
    (ht : IsSnap t) (i : Idx Γ.ctx t) : False := by
  unfold specParams at h
  split at h
  · obtain ⟨E, hE, h⟩ := bind_ok h
    cases h
    obtain ⟨⟨x, u⟩, hm, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? i.getElem?_toNat)
    obtain ⟨⟨y, v⟩, hy, e⟩ := List.mem_map.1 hm
    cases e
    obtain ⟨⟨z, T⟩, -, e⟩ := (mapM_mem hE).2 _ hy
    dsimp only at e
    repeat' split at e
    all_goals cases e
    all_goals rcases ht with h | h <;> cases h
  · cases h

/-- The obligation of `f`, at the arguments and the clauses `entry` reads: an
update and the box of the call, from the facts, the requires and, except for the
constructor, the invariants. -/
theorem Proved.at {f : Name} (proved : Proved C f) {w : SpecPiecesContextV1 C f}
    (hw : specPiecesWithContextV1 C f = .ok w) {Γ : NCtx} (hΓ : specParams C f = .ok Γ)
    {σ : State C Γ.ctx} (pre : ∀ r ∈ w.legacy.1 ++ w.legacy.2.1, HoldsN σ r) :
    ∃ (Δ : NCtx) (U : Upd C Γ.ctx Δ.ctx) (m : SpecModalContextV1 C Δ w.legacy.2.2.2.1 w.legacy.2.2.2.2),
      Upd.resolveN (fun _ => none) Γ Γ .nil w.legacy.2.2.1 = .ok ⟨Δ, U⟩ ∧ holds σ (.upd .box U m.formula) := by
  obtain ⟨φ, hφ, valid⟩ := proved
  unfold specObligation at hφ
  cases ho : specObligationWithContextV1 C f with
  | error => rw [ho] at hφ; cases hφ
  | ok ob =>
    rw [ho] at hφ
    cases hφ
    unfold specObligationWithContextV1 at ho
    obtain ⟨_, e, ho⟩ := bind_ok ho
    cases hw.symm.trans e
    obtain ⟨_, e, ho⟩ := bind_ok ho
    cases hΓ.symm.trans e
    obtain ⟨φ, hp, ho⟩ := bind_ok ho
    have hv : ∀ {body}, holds (σ.withEnv (Δ := []) ()) (Fml.closeN false Γ (.imp φ body)) → holds σ body :=
      fun h => holds_closeN Γ h σ.env ((holds_conjN σ _ hp).2 pre)
    dsimp only at ho
    split at ho
    · rename_i he
      obtain ⟨m, -, ho⟩ := bind_ok ho
      cases ho
      exact ⟨Γ, .nil, m, by rw [List.isEmpty_iff.1 he]; rfl,
        fun τ hτ => hτ.eq (Upd.lands_nil σ) ▸ hv (valid _)⟩
    · obtain ⟨⟨Δ, U⟩, hU, ho⟩ := bind_ok ho
      obtain ⟨m, -, ho⟩ := bind_ok ho
      cases ho
      exact ⟨Δ, U, m, hU, hv (valid _)⟩

/-- **A proved obligation at a run of its call.** From the facts and the
requires `entry` reads and, except for the constructor, the invariants, the
invariants and the ensures clauses hold where the run ends. -/
theorem Proved.ends {f : Name} (proved : Proved C f) {w : SpecPiecesContextV1 C f}
    (hw : specPiecesWithContextV1 C f = .ok w) {Γ : NCtx} {pre : Fml C Γ.ctx} {Γ' : Ctx}
    {P : Prog C Γ.ctx Γ'} (he : entry C f = .ok ⟨Γ, pre, Γ', P⟩) {σ τ : State C Γ.ctx}
    (hpre : holds σ pre) (inv : (f == "constructor") = false → ∀ r ∈ w.invariants, HoldsN σ r)
    (enters : (∀ r ∈ w.legacy.1, HoldsN σ r) →
      Enters (f == "constructor") w.declaration.payable σ τ) {o : Out C τ.H Γ'} (run : P.run τ = .ok o) :
    ∃ (Δ : NCtx) (ρ : State C Δ.ctx), Ends ρ (if f == "constructor" then Storage.init C else σ.storage)
      (if f == "constructor" then [] else σ.net) (World.ofState o.st) ∧
      ∀ r ∈ w.invariants ++ w.ensures, HoldsN ρ r := by
  obtain ⟨w', reqs, hw', hΓ, chain, hr, hp⟩ := entry_pieces he
  cases hw.symm.trans hw'
  have hpre := (holds_conjN σ _ hp).1 hpre
  obtain ⟨Δ, U, m, hU, box⟩ := proved.at hw hΓ (σ := σ) fun r h => by
    rcases List.mem_append.1 h with h | h
    · exact hpre r (List.mem_append_left _ h)
    · rw [hr] at h
      rcases List.mem_append.1 h with h | h
      · split at h
        · cases h
        · rename_i hc; exact inv (Bool.eq_false_iff.2 hc) r h
      · exact hpre r (List.mem_append_right _ h)
  obtain ⟨old, oldNet, hu⟩ := (shape hw).update
  rw [hu] at hU
  obtain ⟨g, hL⟩ := resolve_lands (specParams_noSnap hΓ) hU
    (enters fun r h => hpre r (List.mem_append_left _ h))
  obtain ⟨Δ, ρ, he, h⟩ := hL.box m box chain run
  refine ⟨Δ, ρ, he, fun r hr => h r ?_⟩
  rw [w.postsEquation]
  exact List.mem_append_left _ hr

/-- What a successful `mapM` returns for each element. -/
theorem mapM_mem_of {α β : Type} {f : α → Except String β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = .ok ys → ∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y
  | [], _, _ => nofun
  | x :: xs, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨ys, hs, h⟩ := bind_ok h
    cases h
    refine List.forall_mem_cons.2 ⟨⟨y, List.mem_cons_self, hy⟩, fun z hz => ?_⟩
    obtain ⟨u, hu, e⟩ := mapM_mem_of hs z hz
    exact ⟨u, List.mem_cons_of_mem _ hu, e⟩

/-- A run has an obligation's pieces: `entry` reads them. -/
theorem Runs.pieces {f : Name} {before start : State C []} {t : World C} (run : Runs f before start t) :
    ∃ w, specPiecesWithContextV1 C f = .ok w := by
  obtain ⟨Γ, pre, Γ', P, he, -⟩ := run
  obtain ⟨w, -, hw, -⟩ := entry_pieces he
  exact ⟨w, hw⟩

/-- **The names an ensures clause can read besides the state variables**: the
primitive parameters, the reference parameters and the returns of the function. -/
theorem postContext_names {f : Name} {w : SpecPiecesContextV1 C f}
    (h : specPiecesWithContextV1 C f = .ok w) :
    (∀ x ∈ w.postContext.locals, x.1 ∈ w.declaration.params.map (·.1)) ∧
      (∀ x ∈ w.postContext.refs, x.1 ∈ w.declaration.params.map (·.1)) ∧
      ∀ x ∈ w.postContext.rets, x.1 ∈ w.declaration.rets.map (·.1) := by
  unfold specPiecesWithContextV1 at h
  dsimp only at h
  split at h
  · obtain ⟨_, h', _⟩ := bind_ok h; cases h'
  rename_i d hd
  obtain ⟨_, e, h⟩ := bind_ok h
  cases e
  dsimp only at h
  split at h
  · obtain ⟨_, h', _⟩ := bind_ok h; cases h'
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨Γ, hΓ, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨rets, hr, h⟩ := bind_ok h
  have tail : ∀ {α : Type} {b : Bool} {x : Except String α} {y : Except String (SpecPiecesContextV1 C f)},
      (if b = true then x >>= fun _ => y else y) = .ok w → y = .ok w := by
    intro α b x y h
    split at h
    · exact (bind_ok h).choose_spec.2
    · exact h
  replace h := tail h
  have named : w.declaration = d ∧ w.postContext.rets = rets ∧
      w.postContext.refs = Γ.filter (fun (_, t) => t matches .alias _ | .mem _) ∧
      w.postContext.locals = d.params.filterMap fun (n, T) => match T with
        | .prim p => some (n, p)
        | _ => none := by
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    generalize d.spec.assignable = assignable at h
    cases assignable
    all_goals
      repeat obtain ⟨_, -, h⟩ := bind_ok h
      cases Except.ok.inj h
      exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hd, e₁, e₂, e₃⟩ := named
  rw [hd, e₁, e₂, e₃]
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨n, T⟩, hm, e⟩ := List.mem_filterMap.1 hx
    dsimp only at e
    split at e <;> cases e
    exact List.mem_map.2 ⟨_, hm, rfl⟩
  · obtain ⟨⟨n, T⟩, hm, e⟩ := (mapM_mem hΓ).2 x (List.mem_filter.1 hx).1
    refine List.mem_map.2 ⟨_, List.mem_reverse.1 hm, ?_⟩
    dsimp only at e
    repeat' split at e
    all_goals cases e
    all_goals rfl
  · obtain ⟨⟨n, T⟩, hm, e⟩ := (mapM_mem hr).2 x hx
    refine List.mem_map.2 ⟨_, hm, ?_⟩
    dsimp only at e
    split at e <;> cases e
    rfl

/-- The ledger a payable function's obligation enters the call with has the entries of the
ledger a run is entered with, also where the first lists a new sender at `0`. -/
theorem sameNet_booked (s : World C) (tx : TTx) : SameNet (paidNet s.net tx) (s.booked tx) := by
  unfold World.booked paidNet
  split
  · rename_i h0
    intro a
    by_cases e : a = tx.msgSender
    · subst e; rw [lookupBy_setBy_self, h0, Int.add_zero]; rfl
    · rw [lookupBy_setBy_ne e]
  · exact fun _ => rfl

/-- **A proved obligation at a call.** `s` is the world before, `σ` that world
entered with `tx`, its payment booked (`World.enter`), and `t` the world the run
commits, as in `Interface.calls`. From the invariants in `s`:

* every invariant holds in `t`, under the premise that it is `Persistent`;
* every ensures clause, as the obligation compiles it (`w.postContext`), holds in
  a state `ρ` that commits to `t` but for a ledger `n` with the same entries, where
  the snapshots are the storage of `s`, its transient cells cleared, and the
  ledger of `s`, without the payment.

`w` are the pieces the obligation is built from; `Runs.pieces` gives them. -/
theorem Proved.call {f : Name} (proved : Proved C f) (fn : (f == "constructor") = false)
    {w : SpecPiecesContextV1 C f} (hw : specPiecesWithContextV1 C f = .ok w) {s t : World C} {tx : TTx}
    {σ : State C []} (address : tx.selfAddress = s.address) (enter : s.enter tx = .ok σ)
    (run : Runs f { s.observe with tx } σ t) (pers : ∀ e ∈ C.inv, Persistent C e)
    (inv : ∀ e ∈ C.inv, Sat s e) :
    (∀ e ∈ C.inv, Sat t e) ∧ ∃ (n : Ledger) (Δ : NCtx) (ρ : State C Δ.ctx), SameNet n t.net ∧
      Ends ρ (Storage.resetTransient s.storage) s.net { t with net := n } ∧
        ∀ e ∈ w.declaration.spec.ensures, ∃ r, e.fml C w.postContext = .ok r ∧ HoldsN ρ r := by
  obtain ⟨Γ, pre, Γ', P, he, H, heap, args, hpre, o, ran, rfl⟩ := run
  obtain ⟨b, hb, rfl⟩ := World.enter_ok enter
  have hi := (shape hw).invariants
  have hinv : ∀ r ∈ w.invariants, HoldsN (Γ := Γ) { s.observe with tx, H, heap, env := args } r :=
    fun r hr => by
    obtain ⟨e, hm, he⟩ := (mapM_mem hi).2 r hr
    exact (sat_iff (pers e hm) he (Storage.resetTransient_idem _) (fun _ => rfl) rfl address).1 (inv e hm)
  -- the ledger the obligation enters the call with
  obtain ⟨n, hn, enters⟩ : ∃ n, SameNet n (s.booked tx) ∧
      ((∀ r ∈ w.legacy.1, HoldsN (Γ := Γ) { s.observe with tx, H, heap, env := args } r) →
        Enters (f == "constructor") w.declaration.payable (Γ := Γ.ctx)
          { s.observe with tx, H, heap, env := args }
          { s.observe with tx, H, heap, env := args, net := n, selfBalance := b }) := by
    simp only [Enters, fn, Bool.false_eq_true, if_false]
    cases hp : w.declaration.payable with
    | true => exact ⟨_, sameNet_booked s tx, fun _ => ⟨b, hb, rfl⟩⟩
    | false =>
      refine ⟨s.booked tx, fun _ => rfl, fun facts => ?_⟩
      obtain ⟨φ, hφ, h⟩ := facts _ ((shape hw).unpaid hp)
      have h0 : tx.msgValue.1 = 0 := by
        cases hφ
        exact congrArg Subtype.val (Option.some.inj h)
      have : b = s.balance := Subtype.ext (by rw [hb, h0, Int.add_zero])
      rw [this, World.booked, if_pos h0]; rfl
  have k := run_sameNet P (σ :=
    { s.observe with tx, H, heap, env := args, net := s.booked tx, selfBalance := b }) hn
  rw [show P.run _ = _ from ran] at k
  generalize hx : P.run (State.setNet _ n) = x at k
  cases k with
  | ok e =>
    obtain ⟨m, hm, rfl⟩ := e
    obtain ⟨Δ, ρ, ends, post⟩ := proved.ends hw he hpre (fun _ => hinv) enters hx
    rw [fn] at ends
    refine ⟨fun e he => ?_, m, Δ, ρ, hm, ends, fun e he => ?_⟩
    · obtain ⟨r, hr, h⟩ := mapM_mem_of hi e he
      have hs := ends.world
      refine (sat_iff (s := World.ofState o.st) (pers e he) h (σ := ρ) ?_ ?_
        (congrArg World.balance hs) (congrArg World.address hs)).2 (post r (List.mem_append_left _ hr))
      · exact (congrArg World.storage hs).trans (Storage.resetTransient_idem _).symm
      · rw [show ρ.net = m from congrArg World.net hs]; exact hm
    · obtain ⟨r, hr, h⟩ := mapM_mem_of w.ensuresEquation e he
      exact ⟨r, h, post r (List.mem_append_right _ hr)⟩

/-- **A proved obligation at a deployment**, in the form of `Interface.deploys`.
No invariant is assumed: the invariants and the ensures clauses hold after the
constructor, the snapshots being an initial storage and an empty ledger. -/
theorem Proved.deploy (proved : Proved C "constructor") {w : SpecPiecesContextV1 C "constructor"}
    (hw : specPiecesWithContextV1 C "constructor" = .ok w) {tx : TTx} {t : World C}
    (run : Runs "constructor" (State.deploy C tx) (State.deploy C tx) t)
    (pers : ∀ e ∈ C.inv, Persistent C e) :
    (∀ e ∈ C.inv, Sat t e) ∧ ∃ (Δ : NCtx) (ρ : State C Δ.ctx), Ends ρ (Storage.init C) [] t ∧
      ∀ e ∈ w.declaration.spec.ensures, ∃ r, e.fml C w.postContext = .ok r ∧ HoldsN ρ r := by
  obtain ⟨Γ, pre, Γ', P, he, H, heap, args, hpre, o, ran, rfl⟩ := run
  obtain ⟨Δ, ρ, ends, post⟩ := proved.ends hw he (σ := { State.deploy C tx with H, heap, env := args })
    (τ := { State.deploy C tx with H, heap, env := args }) hpre (fun h => by cases h) (fun _ => rfl) ran
  refine ⟨fun e he => ?_, Δ, ρ, ends, fun e he => ?_⟩
  · obtain ⟨r, hr, h⟩ := mapM_mem_of (shape hw).invariants e he
    rw [← ends.world]
    exact (sat_ofState (pers e he) h ρ).2 (post r (List.mem_append_left _ hr))
  · obtain ⟨r, hr, h⟩ := mapM_mem_of w.ensuresEquation e he
    exact ⟨r, h, post r (List.mem_append_right _ hr)⟩

/-- info: 'Solidity.MachineSpec.Proved.ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proved.ends

/-- info: 'Solidity.MachineSpec.postContext_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms postContext_names

/-- info: 'Solidity.MachineSpec.Proved.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proved.call

/-- info: 'Solidity.MachineSpec.Proved.deploy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proved.deploy

end Solidity.MachineSpec
