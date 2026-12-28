import Solidity.Calculus.CloseFrame
import Solidity.Calculus.Sum.Syntax
import Solidity.Calculus.Sum.Update
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.GhostState.Rules

/-!
# A stored record is the maximum of all past bids

```solidity
contract HighWater {
    uint best;
    // ghost int count; ghost int last;
    function bid(uint v) public {
        // ghost count := count + 1; ghost last := v;
        if (v > best) { best = v; }
    }
}
```

`bid` keeps the ghost invariant `last <= best && 0 <= count`, and `1 <= count`
after it (`bid_keeps`).  Its ghost code erases to the contract's own function
(`erase_bid`), so what is proved of `best` with it holds without it: by
`bid_raises`, after any calls from deployment `best` is the maximum of the
arguments, `0` if there were none (`best_is_max`), and it never falls
(`never_falls`).

The invariant alone does not give the maximum, nor that `best` never falls: a
bid that always writes `best` keeps it too (`overwrite_keeps`), and after
`2`, `1` its `best` is `1` (`overwrite_two`), which is not the maximum
(`overwrite_not_max`) and is a fall (`overwrite_falls`).  `bid_raises` compares
`best` after the call with its value before and with the ghost `last`.
-/

namespace Solidity.Examples.GhostState.HighWater

open Solidity.GhostState
open Solidity.MappingSum (Word readWord read_save word_bounds)

/-- The record: `best` is written when the bid is larger. -/
def HighWater : Contract := contract!{
  uint best;
  function bid(uint v) public { if (v > best) { best = v; } }
}

/-- The control: `best` is always written. -/
def Overwrite : Contract := contract!{
  uint best;
  function bid(uint v) public { best = v; }
}

/-- The contract's own call `bid(v)`, `v` a parameter. -/
def plainBid : Prog HighWater [.val .uint] [.val .uint] := sumCall[HighWater]{ bid }

/-- The control's own call `bid(v)`. -/
def plainOverwrite : Prog Overwrite [.val .uint] [.val .uint] := sumCall[Overwrite]{ bid }

/-! ## The annotated programs -/

/-- `ghost int count; ghost int last;` -/
abbrev Fields : GCtx := [.int, .int]

abbrev count {Δ : GCtx} : GVar Fields Δ .int := .field .here
abbrev last {Δ : GCtx} : GVar Fields Δ .int := .field (.there .here)

section
variable {C : Contract} (hb : C.rootType "best" = some (.prim .uint))

/-- The slot of `best`. -/
abbrev bestAt : SRef C (.prim .uint) := .ofRoot "best" hb

/-- `best`, read by ghost code. -/
abbrev best {Γ : Ctx} {Δ : GCtx} : GExp (Read C Γ) Fields Δ .int :=
  .toInt (.read (.val (p := .uint) (.app2 .find (.app0 .storage) (.app0 (.root "best" hb)))))

/-- `last <= best && 0 <= count` -/
abbrev inv {Γ : Ctx} {Δ : GCtx} : GSpec C Fields Γ Δ :=
  dl{ ghostAnd dl{ ghostLe .var last , best hb } , dl{ ghostLe .num 0 , .var count } }

/-- `best = v;` -/
abbrev write : Stmt C [.val .uint] [.val .uint] :=
  .assign (.root "best" hb) (.val (.simple (.local .here)))

/-- The call `bid(v)` with body `s`, annotated:
`ghost count := count + 1; ghost last := v; s`. -/
abbrev noted (s : Stmt C [.val .uint] [.val .uint]) :
    GProg C Fields [.val .uint] [] [.val .uint] [] :=
  gp{ (.call "bid" (.snoc .nil .uint (.fresh "se" 1) (.simple (.local .here))) (.rets .nil)
    gp{ ghost count := (.op .add (.var count) (.num 1)) ;
      gp{ ghost last := (.toInt (.read (.val (.pvV .here)))) ; gp{ (.code s) ; gp{ } } } }) ;
    gp{ } }

end

/-- `if (v > best) { best = v; }` -/
abbrev raise : Stmt HighWater [.val .uint] [.val .uint] :=
  .ite (.binop .gt rfl rfl (.simple (.local .here)) (.read (.root "best" rfl)))
    (.cons (write rfl) .nil) .nil

/-- `bid(v)` with its ghost code. -/
abbrev bid : GProg HighWater Fields [.val .uint] [] [.val .uint] [] := noted raise

/-- The control's `bid(v)` with the same ghost code. -/
abbrev overwrite : GProg Overwrite Fields [.val .uint] [] [.val .uint] [] := noted (write rfl)

/-- **The erasure is the contract's own function.** -/
theorem erase_bid : bid.erase = plainBid := rfl

/-- So it is for the control. -/
theorem erase_overwrite : overwrite.erase = plainOverwrite := rfl

/-! ## What a call does -/

section
variable {C : Contract} {hb : C.rootType "best" = some (.prim .uint)}

/-- Ghost code reads `best` as `readWord` does. -/
theorem best_eval {Γ : Ctx} {Δ : GCtx} (σ : State C Γ) (g : GSt Fields Δ) :
    (best hb).eval (Read.eval σ) g = readWord σ.storage (bestAt hb) := by
  show toInt (p := .uint) (((σ.storage.find (bestAt hb)).map SVal.view).getD (PrimTy.dflt .uint)) = _
  unfold readWord
  cases σ.storage.find (bestAt hb) with
  | none => rfl
  | some x => cases x; rfl

/-- A call whose body stores `t` ends in `t`, one bid more counted, its
argument the last. -/
theorem noted_run {s : Stmt C [.val .uint] [.val .uint]} {σ : State C [.val .uint]}
    {t : Storage C} (g : GSt Fields [])
    (h : s.runR σ = .ok ⟨σ.withStorage t, List.prefix_refl _⟩) :
    (noted s).run σ g = .ok (⟨σ.withStorage t, List.prefix_refl _⟩,
      ⟨((show Int from g.fields.1) + 1, σ.env.1.val, ()), ()⟩) := by
  have hbody : (gp{ ghost count := (.op .add (.var count) (.num 1)) ;
      gp{ ghost last := (.toInt (.read (.val (.pvV .here)))) ; gp{ (.code s) ; gp{ } } } } :
        GProg C Fields [.val .uint] [] [.val .uint] []).run
        (σ.withEnv (σ.env.1, ())) ⟨g.fields, ()⟩ = .ok (⟨σ.withStorage t, List.prefix_refl _⟩,
          ⟨((show Int from g.fields.1) + 1, σ.env.1.val, ()), ()⟩) := by
    rw [run_ghost, run_ghost]
    show (((s.runR σ).map _ >>= _ : TRes _)) = _
    rw [h]
    rfl
  show ((GProg.run (Δ := []) _ (σ.withEnv (Δ := [.val .uint]) (σ.env.1, ()))
    ⟨g.fields, ()⟩ >>= _ : TRes _) >>= _ : TRes _) = _
  rw [hbody]
  rfl

/-- `best = v;` ends, `v` in `best`. -/
theorem write_run (σ : State C [.val .uint]) : ∃ t,
    (write hb).runR σ = .ok ⟨σ.withStorage t, List.prefix_refl _⟩ ∧
      readWord t (bestAt hb) = σ.env.1.val := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp
    (σ.storage.save_ne_none_total (bestAt hb) rfl (.prim σ.env.1))
  refine ⟨t, ?_, read_save ht⟩
  show (TRes.ofOpt (σ.storage.save (bestAt hb) (.prim σ.env.1)) >>= fun st =>
    (.ok ⟨σ.withStorage st, List.prefix_refl _⟩ : TRes (Out C σ.H [.val .uint]))) = _
  rw [ht]
  rfl

end

/-- `if (v > best) { best = v; }` ends, the larger of the two in `best`. -/
theorem raise_run (σ : State HighWater [.val .uint]) : ∃ t,
    raise.runR σ = .ok ⟨σ.withStorage t, List.prefix_refl _⟩ ∧
      readWord t (bestAt rfl) = max (readWord σ.storage (bestAt rfl)) σ.env.1.val := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp
    (σ.storage.find_ne_none_total (bestAt (C := HighWater) rfl) rfl)
  cases x with
  | prim x =>
    have hr : readWord σ.storage (bestAt (C := HighWater) rfl) = x.val := by
      unfold readWord; rw [hx]
    have hc : raise.runR σ = if decide (σ.env.1.val > x.val) then
        ((write rfl).runR σ) else .ok ⟨σ, List.prefix_refl _⟩ := by
      show (Val.evalT σ (.binop .gt rfl rfl (.simple (.local .here))
        (.read (.root "best" rfl))) >>= _ : TRes _) = _
      have hv : Val.evalT σ (.binop .gt rfl rfl (.simple (.local .here))
          (.read (.root "best" rfl)) : Val HighWater _ .bool) =
          ((TRes.ofOpt (σ.storage.find (bestAt rfl)) >>= fun v => pure v.view) >>=
            fun x : Word => TRes.ofOpt (some (show PrimTy.bool.Denote from
              decide (σ.env.1.val > x.val)))) := rfl
      rw [hv, hx]
      show (if decide (σ.env.1.val > x.val) then _ else _ : TRes _) = _
      cases decide (σ.env.1.val > x.val) with
      | false => rfl
      | true =>
        obtain ⟨t, ht, _⟩ := write_run (hb := rfl) σ
        rw [if_pos rfl, if_pos rfl]
        show (TRun.seq (write rfl).runR TRun.nil σ).map _ = _
        unfold TRun.seq
        rw [ht]
        rfl
    rw [hc, hr]
    by_cases hv : σ.env.1.val > x.val
    · obtain ⟨t, ht, hw⟩ := write_run (hb := rfl) σ
      exact ⟨t, by rw [if_pos (decide_eq_true hv), ht], by omega⟩
    · exact ⟨σ.storage, by rw [if_neg (by simpa using hv)]; rfl, by omega⟩

/-! ## The ghost invariant -/

section
variable {C : Contract} {hb : C.rootType "best" = some (.prim .uint)}

/-- The invariant, read in the runtime storage and the ghost fields. -/
theorem inv_sat {Γ : Ctx} {Δ : GCtx} (σ : State C Γ) (g : GSt Fields Δ) :
    (inv (Γ := Γ) (Δ := Δ) hb).sat σ g ↔
      (show Int from g.fields.2.1) ≤ readWord σ.storage (bestAt hb) ∧
        0 ≤ (show Int from g.fields.1) := by
  rw [← best_eval σ g]
  rfl

/-- A body that leaves `best` at least `v` keeps the invariant, and the count
is positive after it. -/
theorem noted_keeps {s : Stmt C [.val .uint] [.val .uint]} {σ : State C [.val .uint]}
    {t : Storage C} (m : Modality) (g : GSt Fields [])
    (h : s.runR σ = .ok ⟨σ.withStorage t, List.prefix_refl _⟩)
    (ht : σ.env.1.val ≤ readWord t (bestAt hb)) :
    (GSpec.imp (inv hb) dl{ ghostRun[m] noted s ;
      dl{ ghostAnd inv hb , dl{ ghostLe .num 1 , .var count } } }).sat σ g := by
  intro hi
  have hc := ((inv_sat σ g).mp hi).2
  show m.afterRunTR _ ((noted s).run σ g)
  rw [noted_run g h]
  refine ⟨⟨(inv_sat _ _).mpr ⟨ht, ?_⟩, ?_⟩, nofun⟩
  · show (0 : Int) ≤ (show Int from g.fields.1) + 1
    omega
  · show (1 : Int) ≤ (show Int from g.fields.1) + 1
    omega

end

/-- The invariant holds at deployment, no bid counted. -/
theorem inv_deployed : (inv (Γ := []) (Δ := []) (C := HighWater) rfl).sat (State.init HighWater)
    (⟨GEnv.dflt Fields, ()⟩ : GSt Fields []) := (inv_sat _ _).mpr ⟨by decide +kernel, by decide⟩

/-- **`bid` keeps `last <= best && 0 <= count`, and `1 <= count` after it**,
from every runtime and every ghost state that satisfies the invariant, under
both modalities. -/
theorem bid_keeps (m : Modality) (σ : State HighWater [.val .uint]) (g : GSt Fields []) :
    (GSpec.imp (inv rfl) dl{ ghostRun[m] bid ;
      dl{ ghostAnd inv rfl , dl{ ghostLe .num 1 , .var count } } }).sat σ g := by
  obtain ⟨t, h, ht⟩ := raise_run σ
  exact noted_keeps m g h (by omega)

/-- The ghost expression `last <= b ? b : last`, evaluated. -/
private theorem ite_le_eq_max (a b : Int) : (if decide (b ≤ a) = true then a else b) = max a b := by
  simp only [decide_eq_true_eq]
  omega

/-- **`best` after `bid(n)` is the larger of `n`, which `last` holds, and the
`best == b` before it.** -/
theorem bid_raises (m : Modality) (b n : Int) (σ : State HighWater [.val .uint])
    (g : GSt Fields []) :
    (GSpec.imp dl{ ghostAnd dl{ ghostEq best rfl , .num b } ,
        dl{ ghostEq .toInt (.read (.val (.pvV .here))) , .num n } }
      dl{ ghostRun[m] bid ; dl{ ghostAnd dl{ ghostEq .var last , .num n } ,
        dl{ ghostEq best rfl , .ite (.le (.var last) (.num b)) (.num b) (.var last) } } }).sat σ g := by
  rintro ⟨hb, hn⟩
  replace hb := (best_eval σ g).symm.trans hb
  replace hn : σ.env.1.val = n := hn
  obtain ⟨t, h, ht⟩ := raise_run σ
  show m.afterRunTR _ (bid.run σ g)
  rw [noted_run g h]
  refine ⟨⟨hn, (best_eval _ _).trans (ht.trans ?_)⟩, nofun⟩
  rw [hb]
  exact (ite_le_eq_max b _).symm

/-! ## The contract without ghost code -/

/-- The calls of `P` one after the other, from any sender each, with their
arguments, between two storages. -/
inductive Calls {C : Contract} (P : Prog C [.val .uint] [.val .uint]) :
    Storage C → List Int → Storage C → Prop where
  | nil (s : Storage C) : Calls P s [] s
  | cons {σ : State C [.val .uint]} {o : Out C σ.H [.val .uint]} {l : List Int} {t : Storage C}
      (hr : Prog.run σ P = .ok o) (h : Calls P o.st.storage l t) :
      Calls P σ.storage (σ.env.1.val :: l) t

/-- `best` is the maximum of the arguments of the calls made since deployment,
`0` if there were none. -/
def IsMax {C : Contract} (hb : C.rootType "best" = some (.prim .uint))
    (P : Prog C [.val .uint] [.val .uint]) : Prop :=
  ∀ l t, Calls P (Storage.init C) l t → readWord t (bestAt hb) = l.max?.getD 0

/-- One call of the contract's own function, from `bid_raises` by erasure. -/
theorem plainBid_best {σ : State HighWater [.val .uint]} {o : Out HighWater σ.H [.val .uint]}
    (hr : Prog.run σ plainBid = .ok o) :
    readWord o.st.storage (bestAt rfl) = max (readWord σ.storage (bestAt rfl)) σ.env.1.val := by
  let g : GSt Fields [] := ⟨GEnv.dflt Fields, ()⟩
  have hk := bid_raises .box (readWord σ.storage (bestAt rfl)) σ.env.1.val σ g
  have he := bid.run_erase σ g
  rw [erase_bid, hr] at he
  change _ → Modality.box.afterRunTR _ (bid.run σ g) at hk
  replace hk := hk ⟨best_eval σ g, rfl⟩
  cases hp : bid.run σ g with
  | error e => rw [hp] at he; exact nomatch he
  | ok p =>
    rw [hp] at he hk
    cases Except.ok.inj he
    obtain ⟨⟨hl, hm⟩, _⟩ := hk
    replace hm := (best_eval _ _).symm.trans hm
    replace hl : p.2.fields.2.1 = σ.env.1.val := hl
    refine hm.trans ?_
    show (if decide ((show Int from p.2.fields.2.1) ≤ readWord σ.storage (bestAt rfl)) = true then
      readWord σ.storage (bestAt rfl) else (show Int from p.2.fields.2.1)) = _
    rw [hl]
    exact ite_le_eq_max _ _

/-- After any calls `best` is the maximum of its first value and the arguments. -/
theorem calls_best {s t : Storage HighWater} {l : List Int} (h : Calls plainBid s l t) :
    readWord t (bestAt rfl) = l.foldl max (readWord s (bestAt rfl)) := by
  induction h with
  | nil => rfl
  | cons hr _ ih => rw [ih, plainBid_best hr]; rfl

/-- **After any calls from deployment `best` is the maximum of the arguments**,
and `0` after none. -/
theorem best_is_max : IsMax (C := HighWater) rfl plainBid := by
  intro l t h
  rw [calls_best h, show readWord (Storage.init HighWater) (bestAt rfl) = 0 by rfl]
  generalize Storage.init HighWater = s at h
  cases h with
  | nil => rfl
  | @cons σ _ l _ _ _ =>
    have := (word_bounds σ.env.1).1
    rw [List.max?_cons', List.foldl_cons, Int.max_eq_right this]
    rfl

/-- **`best` never falls**, over any calls from any storage.  From
`bid_raises`: the invariant does not give it (`overwrite_keeps`,
`overwrite_falls`). -/
theorem never_falls {s t : Storage HighWater} {l : List Int} (h : Calls plainBid s l t) :
    readWord s (bestAt rfl) ≤ readWord t (bestAt rfl) := by
  induction h with
  | nil => exact Int.le_refl _
  | cons hr _ ih => have := plainBid_best hr; omega

section
variable {C : Contract}

/-- Where the body ends in `t`, so does the call without its ghost code. -/
theorem erased_run {s : Stmt C [.val .uint] [.val .uint]} {σ : State C [.val .uint]}
    {t : Storage C} (h : s.runR σ = .ok ⟨σ.withStorage t, List.prefix_refl _⟩) :
    Prog.run σ (noted s).erase = .ok ⟨σ.withStorage t, List.prefix_refl _⟩ := by
  rw [← (noted s).run_erase σ ⟨GEnv.dflt Fields, ()⟩, noted_run _ h]
  rfl

/-- A state about to run `bid(v)` in the storage `s`. -/
def calling (s : Storage C) (v : Word) : State C [.val .uint] :=
  ((State.init C).withStorage s).push (t := .val .uint) v

end

/-- Every sequence of bids runs to its end: `best_is_max` is not vacuous. -/
theorem bids_end (l : List Word) (s : Storage HighWater) :
    ∃ t, Calls plainBid s (l.map (·.val)) t := by
  induction l generalizing s with
  | nil => exact ⟨s, .nil s⟩
  | cons v l ih =>
    obtain ⟨u, h, _⟩ := raise_run (calling s v)
    obtain ⟨t, ht⟩ := ih u
    exact ⟨t, .cons (σ := calling s v) (erased_run h) ht⟩

/-! ## Control: a bid that always writes -/

/-- Always writing `best` keeps the same ghost invariant. -/
theorem overwrite_keeps (m : Modality) (σ : State Overwrite [.val .uint]) (g : GSt Fields []) :
    (GSpec.imp (inv rfl) dl{ ghostRun[m] overwrite ;
      dl{ ghostAnd inv rfl , dl{ ghostLe .num 1 , .var count } } }).sat σ g := by
  obtain ⟨t, h, ht⟩ := write_run (hb := rfl) σ
  exact noted_keeps m g h (Int.le_of_eq ht.symm)

/-- `bid(2); bid(1);` of the control: `best` is `2`, then `1`. -/
theorem overwrite_two : ∃ s t, Calls plainOverwrite (Storage.init Overwrite) [2] s ∧
    Calls plainOverwrite s [1] t ∧ Calls plainOverwrite (Storage.init Overwrite) [2, 1] t ∧
    readWord s (bestAt rfl) = 2 ∧ readWord t (bestAt rfl) = 1 := by
  obtain ⟨s, hs, h2⟩ := write_run (C := Overwrite) (hb := rfl) (calling (Storage.init _) ⟨2, rfl⟩)
  obtain ⟨t, ht, h1⟩ := write_run (C := Overwrite) (hb := rfl) (calling s ⟨1, rfl⟩)
  have second : Calls plainOverwrite s [1] t :=
    .cons (σ := calling s ⟨1, rfl⟩) (erased_run ht) (.nil t)
  exact ⟨s, t, .cons (σ := calling (Storage.init _) ⟨2, rfl⟩) (erased_run hs) (.nil s), second,
    .cons (σ := calling (Storage.init _) ⟨2, rfl⟩) (erased_run hs) second, h2, h1⟩

/-- **The control is not the maximum**: after `bid(2); bid(1);`. -/
theorem overwrite_not_max : ¬ IsMax (C := Overwrite) rfl plainOverwrite := by
  intro h
  obtain ⟨_, t, _, _, hc, _, h1⟩ := overwrite_two
  have h2 : readWord t (bestAt rfl) = 2 := h _ t hc
  omega

/-- Its `best` falls. -/
theorem overwrite_falls : ∃ s l t, Calls plainOverwrite s l t ∧
    readWord t (bestAt rfl) < readWord s (bestAt rfl) := by
  obtain ⟨s, t, _, hc, _, h2, h1⟩ := overwrite_two
  exact ⟨s, _, t, hc, by omega⟩

/-! ## Checks -/

/-- `count`, `last` after `bid(v)` from deployment. -/
private def noteAfter (v : Word) : Option (Int × Int) :=
  (bid.run (calling (Storage.init _) v) ⟨GEnv.dflt Fields, ()⟩).toOption.map
    fun o => (o.2.fields.1, o.2.fields.2.1)

#guard noteAfter ⟨3, rfl⟩ = some (1, 3)

/-- info: 'Solidity.Examples.GhostState.HighWater.erase_bid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms erase_bid

/--
info: 'Solidity.Examples.GhostState.HighWater.bid_keeps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bid_keeps

/--
info: 'Solidity.Examples.GhostState.HighWater.bid_raises' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bid_raises

/--
info: 'Solidity.Examples.GhostState.HighWater.best_is_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms best_is_max

/--
info: 'Solidity.Examples.GhostState.HighWater.never_falls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms never_falls

/--
info: 'Solidity.Examples.GhostState.HighWater.bids_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bids_end

/--
info: 'Solidity.Examples.GhostState.HighWater.overwrite_keeps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms overwrite_keeps

/--
info: 'Solidity.Examples.GhostState.HighWater.overwrite_not_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms overwrite_not_max

/--
info: 'Solidity.Examples.GhostState.HighWater.overwrite_falls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms overwrite_falls

end Solidity.Examples.GhostState.HighWater
