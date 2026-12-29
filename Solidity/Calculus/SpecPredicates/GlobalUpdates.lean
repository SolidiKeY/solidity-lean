import Solidity.Calculus.SpecPredicates.Lemmas
import Solidity.Calculus.RewritePast.Apply

/-!
# Closed predicate calls through updates of memory, the balance and the ledger

`applyOnPred` refuses an update that writes memory, the contract's balance or
the ledger, since a `Binding` has no place for them.  Here every update is
carried, under the box:

* `Form.reads`: which of the three a specification reads, the bodies of the
  predicates it calls included, one `Bool` each.
* `split k U`: `U` as a residual update, its elements that write a part in
  `k` (or in memory, where `pins` needs it), and a binding for the storage and
  the locals.  A term of the binding that reads a part the residual writes would
  be read after the write, so the residual also saves its value in a new local,
  as it does what no argument names (`place`).
* `applyOnPredGlobal`: `{U} φ` from `{residual} φ[binding]`, for any `k` that
  has what `φ` reads; every call stays closed.
-/

namespace Solidity.SpecPred

open Solidity

variable {C : Contract} {Γ Δ Θ : Ctx}

/-! ## What a specification reads -/

/-- Parts of the state no binding can set: memory, the contract's balance and
the current ledger. -/
structure Globs where
  mem : Bool := false
  bal : Bool := false
  net : Bool := false
  deriving DecidableEq, Repr

namespace Globs

def all : Globs := ⟨true, true, true⟩
def or (a b : Globs) : Globs := ⟨a.mem || b.mem, a.bal || b.bal, a.net || b.net⟩
def meets (a b : Globs) : Bool := a.mem && b.mem || a.bal && b.bal || a.net && b.net

instance : LE Globs := ⟨fun a b => a.mem ≤ b.mem ∧ a.bal ≤ b.bal ∧ a.net ≤ b.net⟩
instance (a b : Globs) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.mem ≤ b.mem ∧ a.bal ≤ b.bal ∧ a.net ≤ b.net))

theorem le_all (a : Globs) : a ≤ all := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem le_left (a b : Globs) : a ≤ a.or b := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp only [or, h, Bool.true_or]
theorem le_right (a b : Globs) : b ≤ a.or b := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp only [or, h, Bool.or_true]

end Globs

def reads0 {s : Srt} : Op0 C s → Globs
  | .memory => { mem := true }
  | .env .selfBalance => { bal := true }
  | _ => {}

def reads1 {a s : Srt} : Op1 C a s → Globs
  | .net => { net := true }
  | _ => {}

/-- What a term reads: only `memory`, `address(this).balance` and `net` read
a part themselves. -/
def readsTm : {s : Srt} → Tm C Γ s → Globs
  | _, .pvV _ | _, .pvP _ | _, .pvS _ | _, .pvI _ | _, .pvZ _ => {}
  | _, .netOf _ a => readsTm a
  | _, .app0 o => reads0 o
  | _, .app1 o x => (reads1 o).or (readsTm x)
  | _, .app2 _ x y => (readsTm x).or (readsTm y)
  | _, .app3 _ x y z => (readsTm x).or ((readsTm y).or (readsTm z))

def Arg.reads : {t : LTy} → Arg C Γ t → Globs
  | _, .val t => readsTm t
  | _, .path p => readsTm p
  | _, .mref i => readsTm i
  | _, .store s => readsTm s
  | _, .net => { net := true }
  | _, .oldNet _ => {}
  | _, .int t => readsTm t

def ArgList.reads : {ps : Ctx} → ArgList C Γ ps → Globs
  | _, .nil => {}
  | _, .cons a as => a.reads.or as.reads

/-- **What a specification reads**, a call's body included.  `net` in a body
is the call's ledger: the current one only where the call binds that. -/
def Form.reads : {Γ : Ctx} → Form C Γ → Globs
  | _, .tt => {}
  | _, .eq a b => (readsTm a).or (readsTm b)
  | _, .wellFormed s => readsTm s
  | _, .not φ => φ.reads
  | _, .and φ ψ | _, .imp φ ψ => φ.reads.or ψ.reads
  | _, .all _ _ φ => φ.reads
  | _, .call _ body θ => ((readsTm θ.st).or θ.args.reads).or
      { body.reads with net := body.reads.net && θ.net.reads.net }

/-! ## Two readings alike in what is read -/

/-- A local's reading does not depend on the heap typing. -/
def RdV.out {H : HTy} : (t : LTy) → RdV C H t → RdV C [] t
  | .val _, x | .alias _, x | .mem _, x | .old, x | .oldNet, x | .kint, x => x

def RdE.out {H : HTy} : (Γ : Ctx) → RdE C H Γ → RdE C [] Γ
  | [], _ => ()
  | t :: Γ, e => (RdV.out t e.1, RdE.out Γ e.2)

theorem RdE.out_get {H : HTy} : {Γ : Ctx} → {t : LTy} → (e : RdE C H Γ) → (i : Idx Γ t) →
    (RdE.out Γ e).get i = RdV.out t (e.get i)
  | _, _, _, .here => rfl
  | _ :: _, _, e, .there i => RdE.out_get e.2 i

def Rd.Same {H H' : HTy} (s : Srt) (x : Rd C H s) (y : Rd C H' s) : Prop :=
  Srt.SameO s x.1 y.1 ∧ x.2 = y.2

/-- Two global parts and readings that differ only outside `r`. -/
structure Alike (r : Globs) (b b' : State C []) (R : Reading C b.H Γ)
    (R' : Reading C b'.H Γ) : Prop where
  storage : b'.storage = b.storage
  ledger : b'.net = b.net
  tx : b'.tx = b.tx
  mem : r.mem = true → Srt.forget (C := C) .mem b'.memT = Srt.forget .mem b.memT
  bal : r.bal = true → b'.selfBalance = b.selfBalance
  st : R.st = R'.st
  net : r.net = true → R.net = R'.net
  env : RdE.out Γ R.env = RdE.out Γ R'.env

section Alike

variable {b b' : State C []} {R : Reading C b.H Γ} {R' : Reading C b'.H Γ}

theorem Alike.mono {r r' : Globs} (h : Alike r b b' R R') (hr : r' ≤ r) : Alike r' b b' R R' :=
  { h with mem := h.mem ∘ hr.1, bal := h.bal ∘ hr.2.1, net := h.net ∘ hr.2.2 }

theorem Alike.get {r : Globs} (h : Alike r b b' R R') {t : LTy} (i : Idx Γ t) :
    RdV.out t (R.env.get i) = RdV.out t (R'.env.get i) := by
  rw [← RdE.out_get, ← RdE.out_get, h.env]

/-- The balance is read by `address(this).balance` alone, so the symbols
applied can take it equal. -/
theorem rest_with (hn : b'.net = b.net) (ht : b'.tx = b.tx) :
    b.SameRest { b' with selfBalance := b.selfBalance } := ⟨hn, rfl, ht⟩

theorem rd1_same {a s : Srt} (o : Op1 C a s) (h : Alike (reads1 o) b b' R R') {x : Rd C b.H a}
    {y : Rd C b'.H a} (hx : Rd.Same a x y) : Rd.Same s (rd1 b R o x) (rd1 b' R' o y) := by
  rcases x with ⟨x, dx⟩; rcases y with ⟨y, dy⟩; rcases hx with ⟨hx, hd⟩
  dsimp only at hx hd
  subst hd
  have he := fun hs => Op1.eval_sameP o (rest_with h.ledger h.tx) (.inr hs) hx
  have hd := fun hs => Op1.denote_congrP o (rest_with h.ledger h.tx) (.inr hs) dx
  cases o with
  | net =>
    cases Srt.sameO_val.1 hx
    show Rd.Same _ (rdNet R.net _) (rdNet R'.net _)
    rw [h.net rfl]
    exact ⟨rfl, rfl⟩
  | next =>
    cases Srt.sameO_path.1 hx
    show Rd.Same _ (Op2.nextIn.eval b R.st.1 _, _) (Op2.nextIn.eval b' R'.st.1 _, _)
    rw [h.st]
    exact ⟨rfl, rfl⟩
  | _ => exact ⟨he rfl, hd rfl⟩

theorem rd2_same {a c s : Srt} (o : Op2 C a c s) (h : Alike {} b b' R R') {x : Rd C b.H a}
    {x' : Rd C b'.H a} {y : Rd C b.H c} {y' : Rd C b'.H c} (hx : Rd.Same a x x')
    (hy : Rd.Same c y y') :
    Rd.Same s (rd2 b R o x y) (rd2 b' R' o x' y') := by
  rcases x with ⟨x, dx⟩; rcases x' with ⟨x', dx'⟩; rcases y with ⟨y, dy⟩; rcases y' with ⟨y', dy'⟩
  rcases hx with ⟨hx, hd⟩; rcases hy with ⟨hy, he⟩
  dsimp only at hx hd hy he
  subst hd he
  have he := fun hs => Op2.eval_sameP o (rest_with h.ledger h.tx) (.inr hs) hx hy
  have hd := Op2.denote_congrP o (rest_with h.ledger h.tx) hx hy dx dy
  cases o with
  | «at» it =>
    cases Srt.sameO_path.1 hx
    cases Srt.sameO_val.1 hy
    show Rd.Same _ ((Op3.atIn it).eval b R.st.1 _ _, _) ((Op3.atIn it).eval b' R'.st.1 _ _, _)
    rw [h.st]
    exact ⟨rfl, rfl⟩
  | copyMem =>
    refine ⟨he rfl, hd.trans ?_⟩
    have e : Op2.eval { b' with selfBalance := b.selfBalance } .copyMem x' y' =
      Op2.eval b' .copyMem x' y' := rfl
    simp only [rd2, Op2.denote, e]
    cases Op2.eval b' .copyMem x' y' <;> rfl
  | anon _ => exact ⟨he rfl, hd.trans (by cases x' <;> cases y' <;> rfl)⟩
  | _ => exact ⟨he rfl, hd⟩

/-- **A term reads alike where the state is alike in what it reads.** -/
theorem rd_same : {s : Srt} → (t : Tm C Γ s) →
    Alike (readsTm t) b b' R R' → Rd.Same s (rd b R t) (rd b' R' t)
  | _, .pvV i, h => ⟨Srt.sameO_val.2 (congrArg (·.1) (h.get i)), congrArg (·.2) (h.get i)⟩
  | _, .pvP i, h => ⟨Srt.sameO_path.2 (congrArg (·.1) (h.get i)), congrArg (·.2) (h.get i)⟩
  | _, .pvS i, h => ⟨Srt.sameO_st.2 (congrArg (·.1) (h.get i)), congrArg (·.2) (h.get i)⟩
  | _, .pvI i, h => ⟨Srt.sameO_ident.2 (congrArg (·.1) (h.get i)), rfl⟩
  | _, .pvZ i, h => ⟨Srt.sameO_kint.2 (congrArg (·.1) (h.get i)), congrArg (·.2) (h.get i)⟩
  | _, .netOf i a, h => by
    have ha := rd_same a h
    show Rd.Same _ (rdNet (R.env.get i) (rd b R a)) (rdNet (R'.env.get i) (rd b' R' a))
    rw [show R.env.get i = R'.env.get i from h.get i, show rd b R a = rd b' R' a from
      Prod.ext (Srt.sameO_val.1 ha.1) ha.2]
    exact ⟨rfl, rfl⟩
  | _, .app0 o, h => by
    have he := fun hs hm => Op0.eval_sameP o (rest_with h.ledger h.tx) (.inr hs) (.inr hm)
    have hd := fun hs => Op0.denote_congrP o (rest_with h.ledger h.tx) (.inr hs)
    cases o with
    | storage => show Rd.Same _ R.st R'.st; rw [h.st]; exact ⟨rfl, rfl⟩
    | «memory» => exact ⟨congrArg some (h.mem rfl).symm, rfl⟩
    | env k =>
      cases k with
      | selfBalance =>
        have e : b'.selfBalance = b.selfBalance := h.bal rfl
        exact ⟨congrArg some e.symm, congrArg some e.symm⟩
      | _ => exact ⟨he rfl rfl, hd rfl⟩
    | _ => exact ⟨he rfl rfl, hd rfl⟩
  | _, .app1 o x, h =>
    rd1_same o (h.mono (Globs.le_left _ _)) (rd_same x (h.mono (Globs.le_right _ _)))
  | _, .app2 o x y, h =>
    rd2_same o (h.mono ⟨nofun, nofun, nofun⟩) (rd_same x (h.mono (Globs.le_left _ _)))
      (rd_same y (h.mono (Globs.le_right _ _)))
  | _, .app3 o x y z, h => by
    have h' := h.mono (Globs.le_right _ _)
    have hx := rd_same x (h.mono (Globs.le_left _ _))
    have hy := rd_same y (h'.mono (Globs.le_left _ _))
    have hz := rd_same z (h'.mono (Globs.le_right _ _))
    refine ⟨Op3.eval_sameP o hx.1 hy.1 hz.1, ?_⟩
    show o.denote _ _ _ = o.denote _ _ _
    rw [hx.2, hy.2, hz.2]

theorem rdArg_same {t : LTy} (a : Arg C Γ t) (h : Alike a.reads b b' R R') :
    RdV.out t (rdArg b R a) = RdV.out t (rdArg b' R' a) := by
  cases a with
  | net => exact h.net rfl
  | oldNet i => exact h.get i
  | val t => have e := rd_same t h; exact Prod.ext (Srt.sameO_val.1 e.1) e.2
  | path t => have e := rd_same t h; exact Prod.ext (Srt.sameO_path.1 e.1) e.2
  | mref t => have e := rd_same t h; exact Prod.ext (Srt.sameO_ident.1 e.1) e.2
  | store t => have e := rd_same t h; exact Prod.ext (Srt.sameO_st.1 e.1) e.2
  | int t => have e := rd_same t h; exact Prod.ext (Srt.sameO_kint.1 e.1) e.2

theorem rdArgs_same : {ps : Ctx} → (as : ArgList C Γ ps) → Alike as.reads b b' R R' →
    RdE.out ps (rdArgs b R as) = RdE.out ps (rdArgs b' R' as)
  | _, .nil, _ => rfl
  | _, .cons a as, h => Prod.ext (rdArg_same a (h.mono (Globs.le_left _ _)))
      (rdArgs_same as (h.mono (Globs.le_right _ _)))

/-- **A specification means the same in two states alike in what it reads**,
its calls closed. -/
theorem Form.sem_same : {Γ : Ctx} → (φ : Form C Γ) → {R : Reading C b.H Γ} →
    {R' : Reading C b'.H Γ} → Alike φ.reads b b' R R' → (φ.sem b R ↔ φ.sem b' R')
  | _, .tt, _, _, _ => Iff.rfl
  | _, .eq x y, _, _, h => by
    simp only [Form.sem, (rd_same x (h.mono (Globs.le_left _ _))).2,
      (rd_same y (h.mono (Globs.le_right _ _))).2]
  | _, .wellFormed s, _, _, h => by
    simp only [Form.sem, Srt.sameO_st.1 (rd_same s h).1]
  | _, .not φ, _, _, h => not_congr (φ.sem_same h)
  | _, .and φ ψ, _, _, h => and_congr (φ.sem_same (h.mono (Globs.le_left _ _)))
      (ψ.sem_same (h.mono (Globs.le_right _ _)))
  | _, .imp φ ψ, _, _, h => imp_congr (φ.sem_same (h.mono (Globs.le_left _ _)))
      (ψ.sem_same (h.mono (Globs.le_right _ _)))
  | _, .all _ _ φ, _, _, h => forall_congr' fun _ =>
      φ.sem_same { h with env := Prod.ext rfl h.env }
  | _, .call _ body θ, R, R', h => by
    have hθ := h.mono (Globs.le_left _ _)
    have hb := h.mono (Globs.le_right _ _)
    have hs := rd_same θ.st (hθ.mono (Globs.le_left _ _))
    refine body.sem_same { hb with
      st := Prod.ext (Srt.sameO_st.1 hs.1) hs.2
      net := fun hn => rdArg_same (t := .oldNet) θ.net { hb with
        mem := ?_, bal := ?_, net := fun hc => hb.net (by simp only [hn, hc, Bool.true_and]) }
      env := rdArgs_same θ.args (hθ.mono (Globs.le_right _ _)) }
    all_goals cases θ.net <;> exact nofun

end Alike

/-! ## The residual update -/

def writesE : UpdElem C Γ Δ → Globs
  | .local .. | .storage _ => {}
  | .memory _ => { mem := true }
  | .selfBalance .. | .setBalance _ => { bal := true }
  | .net .. | .netMt .. => { net := true }
  | .pay .. => { bal := true, net := true }

/-- An element that writes memory, the balance or the ledger, without the
locals its update leaves. -/
def globE : UpdElem C Γ Δ → Option (UpdElem C Γ Γ)
  | .local .. | .storage _ => none
  | .memory m => some (.memory m)
  | .selfBalance op a => some (.selfBalance op a)
  | .net r op a => some (.net r op a)
  | .pay r a => some (.pay r a)
  | .netMt r a => some (.netMt r a)
  | .setBalance a => some (.setBalance a)

/-- The elements of `U` that write a part in `k`, in order. -/
def rest (k : Globs) : {Δ : Ctx} → Upd C Γ Δ → Upd C Γ Γ
  | _, .nil => .nil
  | _, .snoc U e => match globE e with
    | some e' => bif (writesE e).meets k then .snoc (rest k U) e' else rest k U
    | none => rest k U
  | _, .decl U _ _ | _, .pop U _ | _, .drop U _ => rest k U

/-- What an update writes. -/
def writes : {Δ : Ctx} → Upd C Γ Δ → Globs
  | _, .nil => {}
  | _, .snoc U e => (writes U).or (writesE e)
  | _, .decl U _ _ | _, .pop U _ | _, .drop U _ => writes U

/-- The storage an update leaves, whatever else it writes. -/
def lastSt : {Δ : Ctx} → Upd C Γ Δ → Tm C Γ .st
  | _, .nil => .app0 .storage
  | _, .snoc _ (.storage s) => s
  | _, .snoc U _ | _, .decl U _ _ | _, .pop U _ | _, .drop U _ => lastSt U

/-- Two global parts alike in the parts in `k`. -/
structure Keep (k : Globs) (g g' : State C []) : Prop where
  tx : g'.tx = g.tx
  mem : k.mem = true → Srt.forget (C := C) .mem g'.memT = Srt.forget .mem g.memT
  bal : k.bal = true → g'.selfBalance = g.selfBalance
  net : k.net = true → g'.net = g.net

/-- What `r` does not write. -/
def Globs.compl (r : Globs) : Globs := ⟨!r.mem, !r.bal, !r.net⟩

theorem Keep.mono {k k' : Globs} {g g' : State C []} (h : Keep k g g') (hk : k' ≤ k) :
    Keep k' g g' :=
  ⟨h.tx, h.mem ∘ hk.1, h.bal ∘ hk.2.1, h.net ∘ hk.2.2⟩

theorem Keep.trans {k : Globs} {g₀ g₁ g₂ : State C []} (h : Keep k g₀ g₁) (h' : Keep k g₁ g₂) :
    Keep k g₀ g₂ :=
  ⟨h'.tx.trans h.tx, fun e => (h'.mem e).trans (h.mem e), fun e => (h'.bal e).trans (h.bal e),
    fun e => (h'.net e).trans (h.net e)⟩

theorem Globs.compl_le {a b : Globs} (h : a ≤ b) : b.compl ≤ a.compl := by
  rcases a with ⟨a₁, a₂, a₃⟩; rcases b with ⟨b₁, b₂, b₃⟩; revert h
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

theorem Globs.le_compl {a b : Globs} (h : a.meets b = false) : a ≤ b.compl := by
  rcases a with ⟨a₁, a₂, a₃⟩; rcases b with ⟨b₁, b₂, b₃⟩; revert h
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

section Elem

variable {k : Globs} {e : UpdElem C Γ Δ} {e' : UpdElem C Γ Γ} {σ : State C Γ}
  {g g' g₁ : GlobT C σ.H}

/-- A kept element writes the residual state as `U` does its own. -/
theorem globE_lands (he : globE e = some e') (hg : e.globT σ g = some g')
    (hk : Keep k g₁.1 g.1) : ∃ g₁', e'.globT σ g₁ = some g₁' ∧ Keep k g₁'.1 g'.1 := by
  cases e with
  | «local» | storage => cases he
  | «memory» | setBalance =>
    cases he
    obtain ⟨_, h, hg⟩ := Option.bind_eq_some_iff.1 hg
    cases hg
    refine ⟨_, Option.bind_eq_some_iff.2 ⟨_, h, rfl⟩, hk.tx, ?_, ?_, hk.net⟩ <;>
      first | exact fun _ => rfl | exact hk.mem | exact hk.bal
  | selfBalance | net | netMt | pay =>
    cases he
    obtain ⟨_, h, hg⟩ := Option.bind_eq_some_iff.1 hg
    obtain ⟨_, h', hg⟩ := Option.bind_eq_some_iff.1 hg
    cases hg
    refine ⟨_, Option.bind_eq_some_iff.2 ⟨_, h, Option.bind_eq_some_iff.2 ⟨_, h', rfl⟩⟩,
      hk.tx, hk.mem, ?_, fun hn => ?_⟩ <;>
      first
      | exact hk.bal
      | exact fun _ => rfl
      | simp only [GlobT.paid, GlobT.withNet, GlobT.withBalance, hk.net hn]

/-- An element changes only what `writesE` names, and the storage if it
writes that. -/
theorem globT_frame (e : UpdElem C Γ Δ) (hg : e.globT σ g = some g') :
    Keep (writesE e).compl g.1 g'.1 ∧ (globE e ≠ none → g'.1.storage = g.1.storage) := by
  cases e with
  | «local» | storage | «memory» | setBalance =>
    obtain ⟨_, _, hg⟩ := Option.bind_eq_some_iff.1 hg
    cases hg
    refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_⟩ <;> intro h <;>
      first | rfl | exact absurd h Bool.false_ne_true | exact absurd rfl h
  | selfBalance | net | netMt | pay =>
    obtain ⟨_, _, hg⟩ := Option.bind_eq_some_iff.1 hg
    obtain ⟨_, _, hg⟩ := Option.bind_eq_some_iff.1 hg
    cases hg
    refine ⟨⟨rfl, ?_, ?_, ?_⟩, fun _ => rfl⟩ <;> intro h <;>
      first | rfl | exact absurd h Bool.false_ne_true

end Elem

/-- Where `U` lands so does its residual, on the same parts in `k`. -/
theorem rest_lands (k : Globs) {σ : State C Γ} : {Δ : Ctx} → (U : Upd C Γ Δ) →
    {g : GlobT C σ.H} → U.globT σ = some g →
    ∃ g₁, (rest k U).globT σ = some g₁ ∧ Keep k g₁.1 g.1
  | _, .nil, _, h => ⟨_, h, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | _, .snoc U e, g, h => by
    obtain ⟨g₀, h₀, hg⟩ := Option.bind_eq_some_iff.1 (show (U.globT σ).bind _ = some g from h)
    obtain ⟨g₁, h₁, hk⟩ := rest_lands k U h₀
    have skip (hw : (writesE e).meets k = false) : Keep k g₁.1 g.1 := by
      refine hk.trans ((globT_frame e hg).1.mono (Globs.le_compl ?_))
      rw [← hw]; simp only [Globs.meets, Bool.and_comm]
    unfold rest
    split
    · rename_i e' he
      cases hw : (writesE e).meets k with
      | false => exact ⟨g₁, h₁, skip hw⟩
      | true =>
        obtain ⟨g₁', h', hk'⟩ := globE_lands he hg hk
        exact ⟨g₁', Option.bind_eq_some_iff.2 ⟨_, h₁, h'⟩, hk'⟩
    · rename_i he
      exact ⟨g₁, h₁, skip (by cases e <;> first | rfl | cases he)⟩
  | _, .decl U _ _, _, h => by
    obtain ⟨g₀, h₀, h⟩ := Option.bind_eq_some_iff.1 (show (U.globT σ).bind _ = some _ from h)
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact rest_lands k U h₀
  | _, .pop U _, _, h | _, .drop U _, _, h => rest_lands k U (show U.globT σ = _ from h)

/-- What a residual update leaves: no local or storage changed, nor a part it
does not write; it writes memory only where `k` asks for it. -/
theorem rest_frame (k : Globs) {σ : State C Γ} : {Δ : Ctx} → (U : Upd C Γ Δ) →
    (∀ {t : LTy} (i : Idx Γ t), (rest k U).held i = .pos i) ∧
    ((writes (rest k U)).mem = true → k.mem = true) ∧
    ∀ {g : GlobT C σ.H}, (rest k U).globT σ = some g →
      Keep (writes (rest k U)).compl σ.glob g.1 ∧ g.1.storage = σ.storage
  | _, .nil => ⟨fun _ => rfl, nofun, fun h => by
      cases h; exact ⟨⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩⟩
  | _, .snoc U e => by
    have ih := rest_frame k (σ := σ) U
    unfold rest
    split
    · rename_i e' he
      cases hw : (writesE e).meets k with
      | false => exact ih
      | true =>
        refine ⟨fun i => ?_, fun hm => ?_, fun {g} h => ?_⟩
        · refine Eq.trans ?_ (ih.1 i)
          cases e <;> cases he <;> rfl
        · rcases Bool.or_eq_true_iff.1 (show ((writes (rest k U)).mem || (writesE e').mem) = true
            from hm) with h | h
          · exact ih.2.1 h
          · cases e <;> cases he <;> first
              | (simpa only [Globs.meets, writesE, Bool.true_and, Bool.false_and, Bool.or_false] using hw)
              | cases h
        · obtain ⟨g₀, h₀, hg⟩ :=
            Option.bind_eq_some_iff.1 (show ((rest k U).globT σ).bind _ = some g from h)
          obtain ⟨hk, hs⟩ := ih.2.2 h₀
          obtain ⟨hk', hs'⟩ := globT_frame e' hg
          refine ⟨(hk.mono (Globs.compl_le (Globs.le_left _ _))).trans
            (hk'.mono (Globs.compl_le (Globs.le_right _ _))), (hs' ?_).trans hs⟩
          cases e <;> cases he <;> exact nofun
    · exact ih
  | _, .decl U _ _ | _, .pop U _ | _, .drop U _ => rest_frame k U

/-! ## A write that is not read -/

theorem rdLocal_out {H H' : HTy} : {t : LTy} → {v : t.TDenote C H} → {v' : t.TDenote C H'} →
    LTy.VDen.ofT t v = LTy.VDen.ofT t v' → RdV.out t (rdLocal t v) = RdV.out t (rdLocal t v')
  | .mem _, _, _, h => Prod.ext h rfl
  | .alias _, v, _, h => by cases h; cases v <;> rfl
  | .val _, _, _, h | .old, _, _, h | .oldNet, _, _, h | .kint, _, _, h => by
    cases h; rfl

theorem rdEnv_out {H H' : HTy} : {Γ : Ctx} → {e : TEnv C H Γ} → {e' : TEnv C H' Γ} →
    (∀ {t : LTy} (i : Idx Γ t), LTy.VDen.ofT t (TEnv.get i e) = LTy.VDen.ofT t (TEnv.get i e')) →
    RdE.out Γ (rdEnv Γ e) = RdE.out Γ (rdEnv Γ e')
  | [], _, _, _ => rfl
  | _ :: _, _, _, h => Prod.ext (rdLocal_out (h .here)) (rdEnv_out fun i => h (.there i))

/-- A state a residual update leaves is alike in all that it does not write. -/
theorem alike_rest {w r : Globs} {σ σ₁ : State C Γ} (hk : Keep w.compl σ.glob σ₁.glob)
    (hs : σ₁.storage = σ.storage) (he : ∀ {t : LTy} (i : Idx Γ t), σ₁.getV i = σ.getV i)
    (hr : r.meets w = false) : Alike r (base σ) (base σ₁) (.of σ) (.of σ₁) := by
  have hk := hk.mono (Globs.le_compl hr)
  refine ⟨rfl, rfl, hk.tx, hk.mem, hk.bal, ?_, fun h => (hk.net h).symm,
    rdEnv_out fun i => (he i).symm⟩
  show _ = ((some σ₁.storage, σ₁.storage.obs) : Rd C _ .st)
  rw [hs]
  rfl

/-- **A residual that writes only parts that are not read can be dropped**: the
specification, its calls closed, is then used with no update in front. -/
theorem drop_unread {k : Globs} {U : Upd C Γ Δ} {σ : State C Γ} (φ : Form C Γ)
    (hr : φ.reads.meets (writes (rest k U)) = false)
    (h : holds σ φ.toFml) : holds σ (.upd .box (rest k U) φ.toFml) :=
  Upd.afterT_intro (fun _ => trivial) fun g₁ σ₁ hL => by
    obtain ⟨hp, -, hf⟩ := rest_frame k (σ := σ) U
    obtain ⟨hk, hs⟩ := hf hL.1
    rw [← hL.2.1] at hk hs
    have he {t : LTy} (i : Idx Γ t) : σ₁.getV i = σ.getV i := by
      have := hL.2.2 i
      rwa [hp] at this
    exact (φ.holds_toFml σ₁).2 ((φ.sem_same (alike_rest hk hs he hr)).1 ((φ.holds_toFml σ).1 h))

/-! ## The binding, and what the residual saves -/

theorem lastSt_eval {σ : State C Γ} : {Δ : Ctx} → (U : Upd C Γ Δ) → {g : GlobT C σ.H} →
    U.globT σ = some g → (lastSt U).eval σ = some g.1.storage
  | _, .nil, _, h => by cases h; rfl
  | _, .snoc U e, g, h => by
    obtain ⟨g₀, h₀, hg⟩ := Option.bind_eq_some_iff.1 (show (U.globT σ).bind _ = some g from h)
    have ih := lastSt_eval U h₀
    cases e with
    | storage s =>
      obtain ⟨_, hs, hg⟩ := Option.bind_eq_some_iff.1 hg
      cases hg
      exact hs
    | «local» i r =>
      obtain ⟨_, _, hg⟩ := Option.bind_eq_some_iff.1 hg
      cases hg
      exact ih
    | _ => exact ih.trans (congrArg some ((globT_frame _ hg).2 nofun).symm)
  | _, .decl U _ _, _, h => by
    obtain ⟨g₀, h₀, h⟩ := Option.bind_eq_some_iff.1 (show (U.globT σ).bind _ = some _ from h)
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact lastSt_eval U h₀
  | _, .pop U _, _, h | _, .drop U _, _, h => lastSt_eval U (show U.globT σ = _ from h)

/-- What a local holds after an update, as an argument read behind a residual
that writes `w`; a right-hand side to save first where it reads a part in `w`
or no argument names it (an unset alias, an empty ledger). -/
def place (w : Globs) {t : LTy} : Held C Γ t → Arg C Γ t ⊕ Rhs C Γ t
  | .pos i => .inl (.var i)
  | .rhs r => match rhsArg r with
    | some a => bif a.reads.meets w then .inr r else .inl a
    | none => .inr r

/-- An argument read behind the saved locals `cs`. -/
def Arg.past : (cs : Ctx) → {t : LTy} → Arg C Γ t → Arg C (cs ++ Γ) t
  | [], _, a => a
  | _ :: cs, _, a => (a.past cs).wk (.drop .refl)

/-- A residual update that also saves the locals `cs`, and arguments behind it. -/
structure Saved (C : Contract) (Γ Θ : Ctx) where
  cs : Ctx
  upd : Upd C Γ (cs ++ Γ)
  args : ArgList C (cs ++ Γ) Θ

/-- One more local in front: its argument, or the right-hand side saved. -/
def Saved.push {t : LTy} (c : Saved C Γ Θ) : Arg C Γ t ⊕ Rhs C Γ t → Saved C Γ (t :: Θ)
  | .inl a => ⟨c.cs, c.upd, .cons (a.past c.cs) c.args⟩
  | .inr r => ⟨t :: c.cs, .decl c.upd (.user "saved") r,
      .cons (.var .here) (c.args.map (Arg.wk (.drop .refl)))⟩

def save (V : Upd C Γ Γ) : (Θ : Ctx) → ((t : LTy) → Idx Θ t → Arg C Γ t ⊕ Rhs C Γ t) →
    Saved C Γ Θ
  | [], _ => ⟨[], V, .nil⟩
  | _ :: Θ, f => (save V Θ fun _ i => f _ (.there i)).push (f _ .here)

/-- An identity read at an address or a length that depends on the balance or
the ledger.  Saving it needs the memory it is an identity in. -/
def pin : {t : LTy} → Held C Γ t → Bool
  | _, .rhs (.mref i) => (readsTm i).bal || (readsTm i).net
  | _, _ => false

def pins : (Δ : Ctx) → ((t : LTy) → Idx Δ t → Held C Γ t) → Bool
  | [], _ => false
  | t :: Δ, f => pin (f t .here) || pins Δ fun _ i => f _ (.there i)

/-- The storage in front of the locals as a binding, the ledger the current one. -/
def ArgList.binding (as : ArgList C Γ (.old :: Δ)) : Binding C Γ Δ :=
  { st := (as.get .here).tmS, args := match as with | .cons _ as => as }

/-- A residual update from `Γ` and a binding read behind it. -/
structure Split (C : Contract) (Γ Δ : Ctx) where
  cs : Ctx
  upd : Upd C Γ (cs ++ Γ)
  η : Binding C (cs ++ Γ) Δ

/-- The parts whose writers `split k U` keeps, each element whole. -/
def kept (k : Globs) (U : Upd C Γ Δ) : Globs :=
  { k with mem := k.mem || pins Δ fun _ i => U.held i }

/-- **`U` as a residual update and a binding.**  Total: the residual has `U`'s
elements that write a part in `k`, in order (a payment whole, and memory
wherever `pins` asks for it), and what `save` keeps; the binding has the
storage and the locals `U` leaves.  The binding is read behind the residual. -/
def split (k : Globs) (U : Upd C Γ Δ) : Split C Γ Δ :=
  let V := rest (kept k U) U
  let c := save V (.old :: Δ) fun _ i =>
    place (writes V) (Subst.cons (t := .old) U.held (.rhs (.store (lastSt U))) i)
  ⟨c.cs, c.upd, c.args.binding⟩

/-- `{U} φ`, and `φ` where `U` is empty. -/
def front : {Δ : Ctx} → Upd C Γ Δ → Fml C Δ → Fml C Γ
  | _, .nil, φ => φ
  | _, U, φ => .upd .box U φ

/-- `{residual} φ[binding]`, `φ[binding]` where nothing is left to write. -/
def Split.front (s : Split C Γ Δ) (φ : Form C Δ) : Fml C Γ :=
  SpecPred.front s.upd (φ.inst s.η).toFml

theorem holds_front {U : Upd C Γ Δ} {φ : Fml C Δ} {σ : State C Γ} (h : holds σ (front U φ))
    {g : GlobT C σ.H} {σ' : State C Δ} (hL : U.Lands σ g σ') : holds σ' φ := by
  cases U <;> first | exact Upd.afterT.of_lands h hL | rwa [hL.eq (Upd.lands_nil σ)]

/-! ### Soundness -/

/-- A value over another heap typing: any but an identity, or the same typing. -/
theorem retype {H H' : HTy} : (t : LTy) → ((∃ R, t = .mem R) → H = H') → (v : t.TDenote C H) →
    ∃ v' : t.TDenote C H', LTy.VDen.ofT t v' = LTy.VDen.ofT t v
  | .mem R, h, v => by cases h ⟨R, rfl⟩; exact ⟨v, rfl⟩
  | .val _, _, v | .alias _, _, v | .old, _, v | .oldNet, _, v | .kint, _, v => ⟨v, rfl⟩

/-- `rdArg_heldArg` for a value typed in the state the update leaves, whose
heap may have grown. -/
theorem rdArg_held {σ : State C Γ} {H : HTy} {t : LTy} {v : t.TDenote C H} {x : Held C Γ t}
    {a : Arg C Γ t} (ha : heldArg x = some a) (hx : Held.OKV σ (LTy.VDen.ofT t v) x) :
    RdV.out t (rdArg (base σ) (.of σ) a) = RdV.out t (rdLocal t v) := by
  cases t with
  | mem R =>
    cases x with
    | pos i =>
      cases ha
      exact (congrArg (RdV.out _) (rdEnv_get σ.env i)).trans (Prod.ext hx.symm rfl)
    | rhs r =>
      cases r with
      | mref i =>
        cases ha
        obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 hx
        have e : rdArg (base σ) (.of σ) (.mref i) = (some n, ()) :=
          (rd_of σ i).trans (Prod.ext hn rfl)
        rw [e]
        exact Prod.ext (Option.some.inj h) rfl
  | val _ | alias _ | old | oldNet | kint =>
    obtain ⟨v', hv⟩ := retype (H' := σ.H) _ (fun ⟨_, h⟩ => nomatch h) v
    rw [rdArg_heldArg x ha (v := v') (hv ▸ hx)]
    exact rdLocal_out hv

theorem get_under {σ : State C Γ} (g : GlobT C σ.H) {t : LTy} (i : Idx Γ t) :
    LTy.VDen.ofT t (TEnv.get i (TEnv.wk g.2 Γ σ.env)) = σ.getV i :=
  (congrArg (LTy.VDen.ofT _) (TEnv.get_wk g.2 i σ.env)).trans (LTy.VDen.ofT_wk g.2 _ _)

/-- The state a residual update leaves, the locals `Γ` alone. -/
def under {σ : State C Γ} (g : GlobT C σ.H) : State C Γ := g.1.withEnv (TEnv.wk g.2 Γ σ.env)

/-- What `save` is given for a local fits the value `v` the update leaves in it. -/
def Fits {σ : State C Γ} (g : GlobT C σ.H) {H : HTy} {t : LTy} (v : t.TDenote C H) :
    Arg C Γ t ⊕ Rhs C Γ t → Prop
  | .inl a => RdV.out t (rdArg (base (under g)) (.of (under g)) a) = RdV.out t (rdLocal t v)
  | .inr r => ∃ v' : t.TDenote C g.1.H,
      r.eval σ = some (LTy.VDen.ofT t v') ∧ LTy.VDen.ofT t v' = LTy.VDen.ofT t v

theorem save_lands {σ : State C Γ} {V : Upd C Γ Γ} {g : GlobT C σ.H} {H : HTy}
    (hV : V.globT σ = some g) (hp : ∀ {t : LTy} (i : Idx Γ t), V.held i = .pos i) :
    (Θ : Ctx) → (f : (t : LTy) → Idx Θ t → Arg C Γ t ⊕ Rhs C Γ t) → (u : TEnv C H Θ) →
    (∀ (t : LTy) (i : Idx Θ t), Fits g (TEnv.get i u) (f t i)) →
    ∃ e : TEnv C g.1.H ((save V Θ f).cs ++ Γ), (save V Θ f).upd.Lands σ g (g.1.withEnv e) ∧
      (∀ {t : LTy} (a : Arg C Γ t), rdArg (base (g.1.withEnv e)) (.of (g.1.withEnv e))
        (a.past (save V Θ f).cs) = rdArg (base (under g)) (.of (under g)) a) ∧
      RdE.out Θ (rdArgs (base (g.1.withEnv e)) (.of (g.1.withEnv e)) (save V Θ f).args) =
        RdE.out Θ (rdEnv Θ u)
  | [], _, _, _ => by
    refine ⟨TEnv.wk g.2 Γ σ.env, ⟨hV, rfl, fun i => ?_⟩, fun _ => rfl, rfl⟩
    exact (hp i : V.held i = _) ▸ get_under g i
  | t :: Θ, f, u, hf => by
    obtain ⟨e, hL, ha, hr⟩ := save_lands hV hp Θ (fun _ i => f _ (.there i)) u.2
      fun _ i => hf _ (.there i)
    have h := hf t .here
    cases hx : f t .here with
    | inl a =>
      have hs : save V (t :: Θ) f = Saved.push _ _ := congrArg (Saved.push _) hx
      rw [hx] at h
      rw [hs]
      exact ⟨e, hL, ha, Prod.ext ((congrArg (RdV.out t) (ha a)).trans h) hr⟩
    | inr r =>
      have hs : save V (t :: Θ) f = Saved.push _ _ := congrArg (Saved.push _) hx
      rw [hx] at h
      rw [hs]
      obtain ⟨v, hv, hv'⟩ := h
      have hw : ∀ {t' : LTy} (a : Arg C _ t'), rdArg (base (g.1.withEnv (Δ := t :: _) (v, e)))
          (.of (g.1.withEnv (Δ := t :: _) (v, e))) (a.wk (.drop .refl)) =
          rdArg (base (g.1.withEnv e)) (.of (g.1.withEnv e)) a := fun a =>
        rdArg_wk (Reading.of (g.1.withEnv e)) (rdLocal t v) a
      refine ⟨(v, e), Upd.lands_decl hL _ hv, fun a => (hw _).trans (ha a), Prod.ext ?_ ?_⟩
      · refine Eq.trans (congrArg (RdV.out t) ?_) (rdLocal_out hv')
        cases t <;> rfl
      · exact (congrArg (RdE.out Θ)
          (rdArgs_wk (Reading.of (g.1.withEnv e)) (rdLocal t v) _)).trans hr

theorem pins_get : {Δ : Ctx} → {f : (t : LTy) → Idx Δ t → Held C Γ t} → {t : LTy} →
    (j : Idx Δ t) → pin (f _ j) = true → pins Δ f = true
  | _, _, _, .here, h => Bool.or_eq_true_iff.2 (.inl h)
  | _, f, _, .there j, h =>
    Bool.or_eq_true_iff.2 (.inr (pins_get (f := fun _ i => f _ (.there i)) j h))

section Split

variable {k : Globs} {U : Upd C Γ Δ} {σ : State C Γ} {g g₁ : GlobT C σ.H} {σ' : State C Δ}

/-- **What the split leaves**: where `U` lands on `σ'` so does the residual on
a state in which the binding reads as `σ'`, but for the parts not in `k`. -/
theorem split_lands (hL : U.Lands σ g σ') : ∃ (g₁ : GlobT C σ.H)
    (e : TEnv C g₁.1.H ((split k U).cs ++ Γ)), (split k U).upd.Lands σ g₁ (g₁.1.withEnv e) ∧
      Alike k (base (g₁.1.withEnv e)) (base σ')
        ((split k U).η.rd (base (g₁.1.withEnv e)) (.of (g₁.1.withEnv e))) (.of σ') := by
  obtain ⟨g₁, h₁, hk⟩ := rest_lands (kept k U) U hL.1
  obtain ⟨hp, hm, hf⟩ := rest_frame (kept k U) (σ := σ) U
  obtain ⟨hc, hs⟩ := hf h₁
  rw [← hL.2.1] at hk
  have hst : (lastSt U).eval σ = some σ'.storage := by
    rw [lastSt_eval U hL.1, ← hL.2.1]; rfl
  have hfit : ∀ (t : LTy) (i : Idx (.old :: Δ) t),
      Fits g₁ (TEnv.get (Γ := .old :: Δ) i (σ'.storage, σ'.env))
        (place (writes (rest (kept k U) U))
          (Subst.cons (t := .old) U.held (.rhs (.store (lastSt U))) i)) := by
    intro t i
    have hx : Held.OKV σ (LTy.VDen.ofT t (TEnv.get (Γ := .old :: Δ) i (σ'.storage, σ'.env)))
        (Subst.cons (t := .old) U.held (.rhs (.store (lastSt U))) i) := by
      cases i with
      | here => show ((lastSt U).eval σ).bind _ = _; rw [hst]; rfl
      | there i => exact (Held.OK_iff_OKV σ σ' i _).1 (hL.2.2 i)
    have hpin : pin (Subst.cons (t := .old) U.held (.rhs (.store (lastSt U))) i) = true →
        (kept k U).mem = true := by
      cases i with
      | here => exact nofun
      | there i => exact fun h => Bool.or_eq_true_iff.2 (.inr (pins_get i h))
    revert hx hpin
    generalize Subst.cons (t := .old) U.held (.rhs (.store (lastSt U))) i = x
    generalize TEnv.get (Γ := .old :: Δ) i (σ'.storage, σ'.env) = v
    intro hx hpin
    have direct {a : Arg C Γ t} (ha : heldArg x = some a)
        (hr : a.reads.meets (writes (rest (kept k U) U)) = false) : Fits g₁ v (.inl a) :=
      (rdArg_same (R := .of σ) (R' := .of (under g₁)) a
        (alike_rest hc hs (get_under g₁) hr)).symm.trans (rdArg_held ha hx)
    have saved {r : Rhs C Γ t} (hr : x = .rhs r)
        (hH : (∃ R, t = .mem R) → σ'.H = g₁.1.H) : Fits g₁ v (.inr r) := by
      obtain ⟨v', hv⟩ := retype t hH v
      subst hr
      exact ⟨v', hv ▸ hx, hv⟩
    have hH (h : (kept k U).mem = true) : σ'.H = g₁.1.H :=
      congrArg Sigma.fst (hk.mem h)
    cases x with
    | pos i => exact direct rfl (by cases t <;> rfl)
    | rhs r =>
      show Fits g₁ v (match rhsArg r with | some a => _ | none => _)
      cases ha : rhsArg r with
      | none => exact saved rfl fun ⟨_, h⟩ => by subst h; cases r; cases ha
      | some a =>
        cases hr : a.reads.meets (writes (rest (kept k U) U)) with
        | false => simp only [hr, cond_false]; exact direct ha hr
        | true =>
          simp only [hr, cond_true]
          refine saved rfl fun ⟨_, h⟩ => ?_
          subst h
          cases r with
          | mref i =>
            cases ha
            have hr : ((readsTm i).mem && _ || (readsTm i).bal && _ || (readsTm i).net && _) =
              true := hr
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hr
            exact hH (hr.elim (·.elim (fun h => hm h.2) fun h => hpin (Bool.or_eq_true_iff.2
              (.inl h.1))) fun h => hpin (Bool.or_eq_true_iff.2 (.inr h.1)))
  obtain ⟨e, he, -, hr⟩ := save_lands h₁ hp (.old :: Δ) _ _ hfit
  have hk := hk.mono (k' := k) ⟨fun h => Bool.or_eq_true_iff.2 (.inl h), id, id⟩
  refine ⟨g₁, e, he, rfl, rfl, hk.tx, hk.mem, hk.bal, ?_, fun h => (hk.net h).symm, ?_⟩
  · refine Eq.trans ?_ (congrArg (·.1) hr)
    show rd _ _ (ArgList.binding (save _ _ _).args).st = _
    generalize (save _ _ _).args = as
    cases as with | cons a _ => cases a; rfl
  · refine Eq.trans ?_ (congrArg (·.2) hr)
    show RdE.out Δ (rdArgs _ _ (ArgList.binding (save _ _ _).args).args) = _
    generalize (save _ _ _).args = as
    cases as; rfl

/-- **`{U} φ` from `{residual} φ[binding]`**, under the box, for every update:
`applyOnPred` without its refusals; the calls stay closed.  `k` is any set of
parts with what `φ` reads, `.all` if a body is not known.  An element of `U`
that writes a part in `kept k U` stays in front whole: with `k := φ.reads` a
payment still books the ledger where `φ` reads the balance alone.  Other writes
of the three parts are left out; `split_unread` has nothing at all in front. -/
theorem applyOnPredGlobal {k : Globs} (U : Upd C Γ Δ) (φ : Form C Δ) (hk : φ.reads ≤ k)
    (σ : State C Γ) (h : holds σ ((split k U).front φ)) : holds σ (.upd .box U φ.toFml) :=
  Upd.afterT_intro (fun _ => trivial) fun _ σ' hL => by
    obtain ⟨g₁, e, he, ha⟩ := split_lands (k := k) hL
    have h := holds_front h he
    rw [Form.holds_toFml, Form.sem_inst] at h
    exact (φ.holds_toFml σ').2 ((φ.sem_same (ha.mono hk)).1 h)

end Split

/-! ### Nothing in front, and agreement with `applyOnPred` -/

theorem Globs.meets_of_le {a b : Globs} (h : a ≤ b.compl) : a.meets b = false := by
  rcases a with ⟨a₁, a₂, a₃⟩; rcases b with ⟨b₁, b₂, b₃⟩; revert h
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

instance : Trans (α := Globs) (· ≤ ·) (· ≤ ·) (· ≤ ·) :=
  ⟨fun h h' => ⟨h'.1 ∘ h.1, h'.2.1 ∘ h.2.1, h'.2.2 ∘ h.2.2⟩⟩

theorem rest_unread (k : Globs) : {Δ : Ctx} → (U : Upd C Γ Δ) → writes U ≤ k.compl →
    rest k U = .nil
  | _, .nil, _ => rfl
  | _, .snoc U e, h => by
    unfold rest
    rw [Globs.meets_of_le (trans (Globs.le_right _ _) h), rest_unread k U (trans (Globs.le_left _ _) h)]
    cases globE e <;> rfl
  | _, .decl U _ _, h | _, .pop U _, h | _, .drop U _, h => rest_unread k U h

theorem writes_of_stOf : {Δ : Ctx} → (U : Upd C Γ Δ) → {S : Tm C Γ .st} → stOf U = some S →
    writes U = {} ∧ lastSt U = S
  | _, .nil, _, h => by cases h; exact ⟨rfl, rfl⟩
  | _, .snoc U (.local _ _), _, h =>
    ⟨congrArg (Globs.or · {}) (writes_of_stOf U h).1, (writes_of_stOf U h).2⟩
  | _, .snoc U (.storage _), _, h => by
    obtain ⟨_, h', rfl⟩ := Option.map_eq_some_iff.1 (show (stOf U).map _ = _ from h)
    exact ⟨congrArg (Globs.or · {}) (writes_of_stOf U h').1, rfl⟩
  | _, .decl U _ _, _, h | _, .pop U _, _, h | _, .drop U _, _, h =>
    writes_of_stOf U (show stOf U = _ from h)

theorem place_heldArg {t : LTy} {x : Held C Γ t} {a : Arg C Γ t} (h : heldArg x = some a) :
    place {} x = .inl a := by
  cases x with
  | pos i => cases h; rfl
  | rhs r =>
    show (match rhsArg r with | some a => _ | none => _) = _
    rw [show rhsArg r = some a from h]
    simp only [Globs.meets, Bool.and_false, Bool.or_false, cond_false]

theorem save_tab (V : Upd C Γ Γ) : (Θ : Ctx) → (f : {t : LTy} → Idx Θ t → Held C Γ t) →
    {as : ArgList C Γ Θ} → (ArgList.tab Θ fun i => heldArg (f i)) = some as →
    save V Θ (fun _ i => place {} (f i)) = ⟨[], V, as⟩
  | [], _, _, h => by cases h; rfl
  | _ :: Θ, f, _, h => by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.1 h
    show Saved.push _ _ = _
    rw [save_tab V Θ (fun i => f (.there i)) has]
    exact congrArg (Saved.push _) (place_heldArg ha)

/-- **Nothing in front**: where `U` writes no part kept and leaves each local an
argument, the split is a binding alone. -/
theorem split_unread {U : Upd C Γ Δ} {as : ArgList C Γ Δ} {k : Globs}
    (hw : (writes U).meets (kept k U) = false)
    (has : (ArgList.tab Δ fun i => heldArg (U.held i)) = some as) :
    split k U = ⟨[], .nil, ⟨lastSt U, .net, as⟩⟩ := by
  unfold split
  rw [rest_unread _ U (Globs.le_compl hw)]
  dsimp only
  rw [show writes (.nil : Upd C Γ Γ) = {} from rfl,
    save_tab .nil (.old :: Δ) (Subst.cons (t := .old) U.held (.rhs (.store (lastSt U))))
      (as := .cons (.store (lastSt U)) as)
      (Option.bind_eq_some_iff.2 ⟨_, rfl, Option.map_eq_some_iff.2 ⟨_, has, rfl⟩⟩)]
  rfl

/-- **On an update `applyOnPred` accepts the split is its binding**, nothing
saved and nothing in front: the two rules ask for the same formula. -/
theorem split_of_updBinding {U : Upd C Γ Δ} {η : Binding C Γ Δ} (hη : updBinding? U = some η)
    (k : Globs) : split k U = ⟨[], .nil, η⟩ ∧
      ∀ φ : Form C Δ, (split k U).front φ = (φ.inst η).toFml := by
  obtain ⟨S, hS, h⟩ := Option.bind_eq_some_iff.1 hη
  obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hw, rfl⟩ := writes_of_stOf U hS
  rw [split_unread (k := k) (by rw [hw]; rfl) has]
  exact ⟨rfl, fun _ => rfl⟩

end Solidity.SpecPred
