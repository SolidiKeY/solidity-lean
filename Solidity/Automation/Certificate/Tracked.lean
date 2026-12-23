import Solidity.Automation.Certificate.Basic
import Solidity.Automation.Certificate.TrackedLand
import Solidity.Automation.Certificate.TrackedRead

/-!
# Certificates over a tracked state (U04)

`Cert.check` replays a walk, but a split's refuted branch and a check's
condition are still leaves over the whole context: closing one pushes every
update of the context in again, so a leaf late in a walk costs as much as
the walk before it.  Here the walk carries the state its updates have left
(`Decide.SymS`, the reduction's own symbolic state), advanced by each
update's element once (`Upd.toLS`).  A leaf is then **local**: its condition
is read in that state and closed there (`closedAt`), whatever the length of
the context behind it.

A certificate (`List TEntry`) names the selected rule at each goal, in
pre-order, and the leaf witnesses: which branch of a split is live, the
other one refuted at the tracked state (`live`); that a check's condition
holds there (`holds`); or a decider over the sequent (`leaf`).  `stop` leaves
the sequent reached, its state and its largest index, as a goal
(`TSeq`): the next segment of the walk starts there, and only its
`closeTrue` and `leaf` entries read the context before it.
`Certificate/TrackedSound.lean` proves an accepted segment a derivation.

An update outside the reduction's fragment, or a premise with a modality,
loses the state (`none`): the walk goes on and only the `leaf` deciders are
left.  A formula or a rule of a kind `twalk` and `tpremise` do not list
(`havoc`, `anon`, a loop's invariant) refuses the certificate.
-/

namespace Solidity.Automation.Certificate

open Solidity Decide Seq

variable {C : Contract}

/-- One entry of a tracked certificate. -/
inductive TEntry where
  /-- The rule applied, every goal of its premise walked. -/
  | rule (r : RuleName)
  /-- A `split` whose other branch is refuted at the tracked state; `true`
  walks the first branch. -/
  | live (thn : Bool)
  /-- A `check` whose condition is closed at the tracked state. -/
  | holds
  /-- A goal closed at the tracked state, every diamond update behind it
  known to land. -/
  | here
  /-- A goal closed by a decider over its whole sequent. -/
  | leaf (w : Witness)
  /-- The sequent is left as a goal. -/
  | stop
  deriving DecidableEq, Repr

/-- The state a context leaves, and whether every diamond update of the
context is known to land (`updLands`). -/
structure Tracked (C : Contract) (Γ : Ctx) where
  sym : SymS C Γ
  lands : Bool

/-- The state tracked past a context, or that it is lost. -/
abbrev Track (C : Contract) (Γ : Ctx) := Option (Tracked C Γ)

/-- The outer state, before any context. -/
def Track.init : Track C [] := some ⟨.init, true⟩

/-- A sequent of the outer scope with its tracked state and the largest
index its context binds. -/
structure TSeq (C : Contract) where
  Γ : Ctx
  H : Hyps C [] Γ
  ρ : Track C Γ
  k : Nat
  φ : Fml C Γ

namespace Track

/-- Past a premise: the state stands; a premise with a modality loses it
(no leaf behind one is modality-free). -/
def pre {Γ : Ctx} (ρ : Track C Γ) (a : Fml C Γ) : Track C Γ := cond a.modalFree ρ none

/-- `UpdElem.toLS`'s state alone.  The guard a memory write leaves
(`seqMemL`) reads the whole memory; the walk never asks for it, so the kernel
never forms it, and compiled code, which would, takes this twin. -/
def elemM {Γ Δ : Ctx} (ρ₀ : SymS C Γ) (e : UpdElem C Γ Δ) (ρ : SymS C Δ) : Option (SymS C Δ) :=
  match e with
  | .memory m => (m.toL ρ₀).map fun m' => ⟨ρ.loc, ρ.stor, m', ρ.bal, ρ.next, ρ.netW⟩
  | e => (e.toLS ρ₀ ρ).map Prod.fst

theorem elemM_eq {Γ Δ : Ctx} (ρ₀ : SymS C Γ) (e : UpdElem C Γ Δ) (ρ : SymS C Δ) :
    elemM ρ₀ e ρ = (e.toLS ρ₀ ρ).map Prod.fst := by
  cases e with
  | memory m =>
    show (m.toL ρ₀).map _ = ((m.toL ρ₀).map _).map Prod.fst
    rw [Option.map_map]; rfl
  | _ => rfl

/-- `Upd.toLS`'s state alone (`elemM`). -/
def stateM {Γ : Ctx} (ρ₀ : SymS C Γ) : {Δ : Ctx} → Upd C Γ Δ → Option (SymS C Δ)
  | _, .nil => some ρ₀
  | _, .snoc U e => (stateM ρ₀ U).bind (elemM ρ₀ e)
  | _, .decl U _ r => (stateM ρ₀ U).bind fun ρ => (r.toL ρ₀).map fun b => ρ.push (some b.1)
  | _, .pop U h => (stateM ρ₀ U).map fun ρ =>
    ⟨ρ.loc.drop h, ρ.stor, ρ.mem, ρ.bal, ρ.next, ρ.netW⟩
  | _, .drop U h => (stateM ρ₀ U).map fun ρ =>
    ⟨ρ.loc.thin h, ρ.stor, ρ.mem, ρ.bal, ρ.next, ρ.netW⟩

theorem stateM_eq {Γ Δ : Ctx} (ρ₀ : SymS C Γ) (U : Upd C Γ Δ) :
    stateM ρ₀ U = (U.toLS ρ₀).map Prod.fst := by
  rw [Upd.toLS_eq_toLSM]
  induction U with
  | nil => rfl
  | snoc U e ih | decl U _ r ih | pop U h ih | drop U h ih =>
    simp only [stateM, Upd.toLSM, ih, funext (elemM_eq ρ₀ _)]
    cases U.toLSM ρ₀ <;> simp only [Option.map_none, Option.map_some, Option.bind_none,
      Option.bind_some, Option.map_map] <;> rfl

/-- `sym`'s compiled twin. -/
def symM {Γ Δ : Ctx} (ρ : SymS C Γ) (U : Upd C Γ Δ) : Option (SymS C Δ) :=
  match readUpd ρ U with
  | some ρ' => some ρ'
  | none => stateM ρ U

/-- The state past an update: the update pushed in, a read of the memory
bound without the guards of the writes it walks past (`readUpd`). -/
@[implemented_by symM]
def sym {Γ Δ : Ctx} (ρ : SymS C Γ) (U : Upd C Γ Δ) : Option (SymS C Δ) :=
  match readUpd ρ U with
  | some ρ' => some ρ'
  | none => match U.toLS ρ with
    | some (ρ', _) => some ρ'
    | none => none

/-- The compiled twin computes `sym`. -/
theorem sym_eq_symM {Γ Δ : Ctx} (ρ : SymS C Γ) (U : Upd C Γ Δ) : sym ρ U = symM ρ U := by
  unfold sym symM
  split
  · rfl
  · rw [stateM_eq]
    cases U.toLS ρ <;> rfl

/-- Whether an update lands: under a box it owes nothing. -/
def updOk {Γ Δ : Ctx} (ρ : SymS C Γ) (m : Modality) (U : Upd C Γ Δ) : Bool :=
  match m with
  | .box => true
  | .diamond => updLands ρ U

/-- Past an update.  Whether it lands is settled here, so that nothing later
reads the state before it. -/
def upd {Γ Δ : Ctx} (ρ : Track C Γ) (m : Modality) (U : Upd C Γ Δ) : Track C Δ :=
  match ρ with
  | some ⟨ρ, l⟩ => match sym ρ U with
    | some ρ' => cond (l && updOk ρ m U) (some ⟨ρ', true⟩) (some ⟨ρ', false⟩)
    | none => none
  | none => none

/-- Past a quantifier. -/
def all {Γ : Ctx} (p : PrimTy) (ρ : Track C Γ) : Track C (.val p :: Γ) :=
  match ρ with
  | some ρ => some ⟨ρ.sym.pushQ p, ρ.lands⟩
  | none => none

/-- Past a hidden binder. -/
def bind {Γ : Ctx} (t : LTy) (ρ : Track C Γ) : Track C (t :: Γ) :=
  match ρ with
  | some ρ => some ⟨ρ.sym.pushB t, ρ.lands⟩
  | none => none

/-- `φ` read in the tracked state and closed there: a condition's leaf,
beside a goal that is derived. -/
def closedAt {Γ : Ctx} (ρ : Track C Γ) (φ : Fml C Γ) : Bool :=
  match ρ with
  | some ρ => φ.modalFree && match φ.toLS true ρ.sym with
    | some l => l.decideLift
    | none => false
  | none => false

/-- Whether every update of the context is known to land. -/
def lands {Γ : Ctx} (ρ : Track C Γ) : Bool :=
  match ρ with
  | some ρ => ρ.lands
  | none => false

end Track

/-- What a segment leaves, and the entries it has not read. -/
abbrev TRes (C : Contract) := Option (List (TSeq C) × List TEntry)

/-- Two goals in turn, the entries the first leaves handed to the second. -/
def tboth (r r' : List TEntry → TRes C) (cs : List TEntry) : TRes C :=
  match r cs with
  | some (l, cs') => match r' cs' with
    | some (l', cs'') => some (l ++ l', cs'')
    | none => none
  | none => none

/-- The goals of a rule's premise (`Seq.premise`), the state tracked past
what each adds to the context, checked against the entry `st`.  The kinds a
loop-free or unrolled program reaches; any other refuses. -/
def tpremise (r : {Γ : Ctx} → Hyps C [] Γ → Track C Γ → Nat → Fml C Γ → List TEntry → TRes C)
    (st : TEntry) {Γ Γ' Γ₁ Γ₂ : Ctx} (H : Hyps C [] Γ) (ρ : Track C Γ) (k : Nat) (m : Modality)
    (ω : Prog C Γ' Γ₁) (κ : Frames C Γ₁ Γ₂) (φ : Fml C Γ₂) (p : Premise C Γ Γ')
    (cs : List TEntry) : TRes C :=
  Premise.casesOn (motive := fun Γ' _ => Prog C Γ' Γ₁ → TRes C) p
    (fun U ω => cond (st == .rule .update)
      (r (H.upd m U) (ρ.upd m U) (max k U.maxIdx) (.modalK m ω κ φ) cs) none)
    (fun U V ω => cond (st == .rule .updates)
      (r ((H.upd m U).upd m V) ((ρ.upd m U).upd m V) (max (max k U.maxIdx) V.maxIdx)
        (.modalK m ω κ φ) cs) none)
    (fun P e ω => cond (st == .rule .unfold)
      (r H ρ k (.modal m P (.pop .capture e (.seq ω κ)) φ) cs) none)
    (fun x t P ω => cond (st == .rule .bind)
      (r (H.bind m x t) (ρ.bind t) (max k x.idx) (.modal m P (.seq ω κ) φ) cs) none)
    (fun bk c c' P Q ω =>
      let thn := r (H.pre c) (ρ.pre c) (max k c.maxIdx) (.modalK m P (.pop bk P.ext (.seq ω κ)) φ)
      let els := r (H.pre c') (ρ.pre c') (max k c'.maxIdx)
        (.modalK m Q (.pop bk Q.ext (.seq ω κ)) φ)
      match st with
      | .live true => cond (ρ.closedAt (.imp c' .ff)) (thn cs) none
      | .live false => cond (ρ.closedAt (.imp c .ff)) (els cs) none
      | .rule .split => tboth thn els cs
      | _ => none)
    (fun c ω =>
      let rest := r (H.pre c) (ρ.pre c) (max k c.maxIdx) (.modalK m ω κ φ)
      match st with
      | .holds => cond (ρ.closedAt c) (rest cs) none
      | .rule .check => tboth rest (r H ρ k c) cs
      | _ => none)
    (fun bo _ => cond (st == .rule .done) (r H ρ k (if bo then .tt else .ff) cs) none)
    (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ _ _ _ _ _ _ _ _ => none)
    (fun P e ω => cond (st == .rule .inline) (r H ρ k (.modal m P (.drop e (.seq ω κ)) φ) cs) none)
    (fun _ _ _ _ => none) (fun _ _ _ _ _ _ _ => none) ω

/-- **The tracked walk**: the certificate's next entry is the rule applied to
`H ⊢ φ`, `ρ` the state past `H` and `k` its largest index.  `n` bounds the
depth; nothing is searched, and `H` is read by `closeTrue` and `leaf` entries alone. -/
def twalk (R : RuleSet) : Nat → {Γ : Ctx} → Hyps C [] Γ → Track C Γ → Nat → Fml C Γ →
    List TEntry → TRes C
  | 0, _, _, _, _, _, _ => none
  | n + 1, _, H, ρ, k, φ, cs => match cs with
    | [] => none
    | st :: cs => match st with
      | .stop => some ([⟨_, H, ρ, k, φ⟩], cs)
      | .here => cond (ρ.lands && ρ.closedAt φ) (some ([], cs)) none
      | .leaf w => cond (w.decide H φ) (some ([], cs)) none
      | st =>
        Fml.casesOn (motive := fun Γ _ => Hyps C [] Γ → Track C Γ → TRes C) φ
          (tt := fun H _ => cond (st == .rule .closeTrue && H.boxOnly) (some ([], cs)) none)
          (eq := fun _ _ _ _ => none) (wellFormed := fun _ _ _ => none) (not := fun _ _ _ => none)
          (and := fun ψ χ H ρ => cond (st == .rule .andIntro)
            (tboth (twalk R n H ρ k ψ) (twalk R n H ρ k χ) cs) none)
          (imp := fun a ψ H ρ => cond (st == .rule .intro)
            (twalk R n (H.pre a) (ρ.pre a) (max k a.maxIdx) ψ cs) none)
          (upd := fun m U ψ H ρ => cond (st == .rule .updIntro)
            (twalk R n (H.upd m U) (ρ.upd m U) (max k U.maxIdx) ψ cs) none)
          (modal := fun m P κ ψ H ρ =>
            Prog.casesOn (motive_2 := fun Γ Γ₁ _ => Frames C Γ₁ _ → Hyps C [] Γ → Track C Γ →
                TRes C) P
              (fun κ H ρ => cond (st == .rule .empty) (twalk R n H ρ k (κ.exit m ψ) cs) none)
              (fun s ω κ H ρ =>
                match s.stepIn R (freshK k (.modal m (.cons s ω) κ ψ)) m with
                | some p => tpremise (fun H ρ k φ cs => twalk R n H ρ k φ cs) st H ρ k m ω κ ψ p cs
                | none => none) κ H ρ)
          (havoc := fun _ _ _ => none)
          (all := fun x p ψ H ρ => cond (st == .rule .allIntro)
            (twalk R n (H.all x p) (ρ.all p) (max k x.idx) ψ cs) none)
          (bind := fun m x t ψ H ρ => cond (st == .rule .bindIntro)
            (twalk R n (H.bind m x t) (ρ.bind t) (max k x.idx) ψ cs) none)
          (anon := fun _ _ _ _ => none)
          (allocAll := fun _ _ _ _ _ => none)
          (grow := fun _ _ _ => none) H ρ

/-- **A segment's check**: the goals the certificate leaves of the sequent
`s`, once it has read every entry. -/
def segment (R : RuleSet) (s : TSeq C) (cs : List TEntry) : Option (List (TSeq C)) :=
  match twalk R (cs.length + 1) s.H s.ρ s.k s.φ cs with
  | some (ls, []) => some ls
  | _ => none

end Solidity.Automation.Certificate
