import Solidity.MachineSpec.LifetimeCompose
import Solidity.MachineSpec.ObligationRun.Pieces
import Solidity.Semantics.Surface.LowerCorrect.TurnMatch

/-!
# Terms of a clause, read past more locals

An obligation reads its clauses past the snapshots its update declares, and from a
ledger that lists the sender of a payment of `0`; `MachineSpec.entry` and `stateFml`
do neither. `Good`: a term a clause is compiled to reads the same either way.
-/

namespace Solidity.MachineSpec.Call

open Lifetime Semantics

variable {C : Contract}

/-! ## States a clause cannot tell apart -/

/-- Two ledgers with one entry for every address, `0` where it is unlisted. -/
def Booked (N N' : Ledger) : Prop := ∀ a, (lookupBy a N).getD 0 = (lookupBy a N').getD 0

/-- The state with another ledger. -/
abbrev swap {Γ : Ctx} (σ : State C Γ) (N : Ledger) : State C Γ := { σ with net := N }

section Terms

variable {Γ : Ctx}

theorem eval_swap (σ : State C Γ) {N : Ledger} (e : Booked σ.net N) :
    {s : Srt} → (x : Tm C Γ s) → x.eval (swap σ N) = x.eval σ
  | _, .pvV _ | _, .pvP _ | _, .pvS _ | _, .pvI _ | _, .pvZ _ => rfl
  | _, .netOf i a => congrArg (Option.bind · (Tm.netOfT (TEnv.get i σ.env))) (eval_swap σ e a)
  | _, .app0 o => by cases o <;> first | rfl | (rename_i k; cases k <;> rfl)
  | _, .app1 o a => by
    show o.eval (swap σ N).glob (a.eval (swap σ N)) = o.eval σ.glob (a.eval σ)
    rw [eval_swap σ e a]
    cases o <;> first
      | rfl
      | exact congrArg (Option.map · (a.eval σ)) (funext fun n => (e n).symm)
  | _, .app2 o a b =>
    (congr (congrArg (o.eval (swap σ N).glob) (eval_swap σ e a)) (eval_swap σ e b)).trans
      (by cases o <;> rfl)
  | _, .app3 o a b c =>
    (congr (congr (congrArg (o.eval (swap σ N).glob) (eval_swap σ e a)) (eval_swap σ e b))
      (eval_swap σ e c)).trans (by cases o <;> rfl)

/-- The term reads no memory. -/
def Dry : {s : Srt} → Tm C Γ s → Prop
  | _, .netOf _ a | _, .app1 _ a => Dry a
  | _, .app2 o a b => (match o with
    | .read | .mlen | .hash _ | .copyMem | .anon _ => False
    | _ => True) ∧ Dry a ∧ Dry b
  | _, .app3 _ a b c => Dry a ∧ Dry b ∧ Dry c
  | _, _ => True

/-- The states differ in how the ledger lists a `0`, and in the memory if `D`. -/
structure Near (D : Prop) (σ τ : State C Γ) : Prop where
  storage : σ.storage = τ.storage
  net : Booked σ.net τ.net
  balance : σ.selfBalance = τ.selfBalance
  tx : σ.tx = τ.tx
  locals : ∀ {t} (i : Idx Γ t), σ.getV i = τ.getV i
  mem : D ∨ ∃ N, τ = swap σ N

variable {D : Prop} {σ τ : State C Γ}

theorem Near.denote (n : Near D σ τ) : {s : Srt} → (x : Tm C Γ s) → (D → Dry x) →
    x.denote σ = x.denote τ
  | _, .pvV i, _ | _, .pvZ i, _ => congrArg some (n.locals i)
  | _, .pvP i, _ => by
    have e : (TEnv.get i σ.env : Option (SRef C _)) = TEnv.get i τ.env := n.locals i
    simp only [Tm.denote, e]; split <;> rfl
  | _, .pvS i, _ => congrArg Storage.obs (n.locals i)
  | _, .pvI _, _ => rfl
  | _, .netOf i a, d => by
    have e : (TEnv.get i σ.env : Ledger) = TEnv.get i τ.env := n.locals i
    simp only [Tm.denote, e, n.denote a d]
  | _, .app0 o, d => by
    clear d
    show o.denote σ.glob = o.denote τ.glob
    cases o <;> first | rfl | exact congrArg Storage.obs n.storage | skip
    rename_i k
    cases k <;> first
      | exact congrArg some n.balance
      | exact congrArg (fun t => some (TTx.msgSender t)) n.tx
      | exact congrArg (fun t => some (TTx.msgValue t)) n.tx
      | exact congrArg (fun t => some (TTx.timestamp t)) n.tx
      | exact congrArg (fun t => some (TTx.selfAddress t)) n.tx
  | _, .app1 o a, d => by
    show o.denote σ.glob _ = o.denote τ.glob _
    rw [n.denote a d]
    cases o <;> first
      | rfl
      | exact congrArg (Option.map · (a.denote τ)) (funext n.net)
      | exact congrArg (fun st : Storage C =>
          ObsLoc.app (a.denote τ) (.at (uintOfNat (st.obs.len (a.denote τ))) .nil)) n.storage
  | _, .app2 o a b, d => by
    show o.denote σ.glob _ _ _ _ = o.denote τ.glob _ _ _ _
    rw [n.denote a fun h => (d h).2.1, n.denote b fun h => (d h).2.2]
    rcases n.mem with h | ⟨N, rfl⟩
    · have := (d h).1
      cases o <;> first | rfl | exact this.elim
    · rw [eval_swap σ n.net a, eval_swap σ n.net b]
      clear d
      cases o <;> first | rfl | skip
      · simp only [Op2.denote]
        have e : Op2.eval (swap σ N).glob .copyMem (a.eval σ) (b.eval σ) =
          Op2.eval σ.glob .copyMem (a.eval σ) (b.eval σ) := rfl
        cases c : Op2.eval σ.glob .copyMem (a.eval σ) (b.eval σ) <;> rw [e.trans c]
      · rename_i L; cases a.eval σ <;> cases b.eval σ <;> rfl
  | _, .app3 o a b c, d => by
    show o.denote _ _ _ = o.denote _ _ _
    rw [n.denote a fun h => (d h).1, n.denote b fun h => (d h).2.1, n.denote c fun h => (d h).2.2]

theorem Near.push (n : Near D σ τ) {p : PrimTy} (v : p.Denote) :
    Near D (σ.push (t := .val p) v) (τ.push (t := .val p) v) where
  storage := n.storage
  net := n.net
  balance := n.balance
  tx := n.tx
  locals i := by cases i with
    | here => rfl
    | there i => exact n.locals i
  mem := n.mem.imp id fun ⟨N, h⟩ => ⟨N, by subst h; rfl⟩

end Terms

/-! ## A clause read past more locals -/

section Clauses

/-- What `x` returns, `y` returns too, related by `R`. -/
def Lift {α β : Type} (R : α → β → Prop) (x : Except String α) (y : Except String β) : Prop :=
  ∀ a, x = .ok a → ∃ b, y = .ok b ∧ R a b

theorem Lift.ok {α β : Type} {R : α → β → Prop} {a b} (h : R a b) : Lift R (.ok a) (.ok b) := by
  rintro _ ⟨⟩; exact ⟨_, rfl, h⟩

theorem Lift.error {α β : Type} {R : α → β → Prop} {e : String} {y} : Lift R (.error e) y := nofun

theorem Lift.bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {x y} {f : α → Except String γ}
    {g : β → Except String δ} (h : Lift R x y) (k : ∀ a b, R a b → Lift S (f a) (g b)) :
    Lift S (x >>= f) (y >>= g) := fun c e => by
  obtain ⟨a, rfl, e⟩ := bind_ok e
  obtain ⟨b, rfl, r⟩ := h a rfl
  exact k a b r c e

theorem Lift.same {α γ δ : Type} {S : γ → δ → Prop} {f : α → Except String γ}
    {g : α → Except String δ} (x : Except String α) (k : ∀ a, Lift S (f a) (g a)) :
    Lift S (x >>= f) (x >>= g) :=
  Lift.bind (R := Eq) (fun a e => ⟨a, e, rfl⟩) fun a _ e => e ▸ k a

/-- Pairs with one first component, their second components related. -/
inductive Both {ι : Type} {A B : ι → Type} (R : ∀ i, A i → B i → Prop) : Sigma A → Sigma B → Prop
  | mk {i a b} : R i a b → Both R ⟨i, a⟩ ⟨i, b⟩

theorem Lift.both {ι γ δ : Type} {A B : ι → Type} {R : ∀ i, A i → B i → Prop} {S : γ → δ → Prop}
    {x y} {f : Sigma A → Except String γ} {g : Sigma B → Except String δ} (h : Lift (Both R) x y)
    (k : ∀ i a b, R i a b → Lift S (f ⟨i, a⟩) (g ⟨i, b⟩)) : Lift S (x >>= f) (y >>= g) :=
  h.bind fun _ _ ⟨r⟩ => k _ _ _ r

/-- Every name of `Γ` is found in `Δ` too, at the place `h` puts it. -/
def Into (Γ Δ : NCtx) (h : Thin Γ.ctx Δ.ctx) : Prop :=
  ∀ x, Lift (Both fun _ i j => j = i.wk h) (Γ.findAny x) (Δ.findAny x)

variable {D : Prop} {Γ Δ : NCtx} {h : Thin Γ.ctx Δ.ctx}

theorem Into.cons (i : Into Γ Δ h) (x : Var) (t : LTy) : Into ((x, t) :: Γ) ((x, t) :: Δ) h.keep := by
  intro y
  unfold NCtx.findAny
  split
  · exact .ok ⟨rfl⟩
  · refine (i y).both ?_
    rintro _ _ _ rfl
    exact .ok ⟨rfl⟩

/-- `y` is `x` read past more locals; it reads no memory if `D`. -/
def Wk (D : Prop) (h : Thin Γ.ctx Δ.ctx) (s : Srt) (x : Tm C Γ.ctx s) (y : Tm C Δ.ctx s) : Prop :=
  y = x.wk h ∧ (D → Dry x)

/-- The named term reads the same past more locals. -/
structure Good (D : Prop) {k : SrtK} (t : NTm C k) : Prop where
  syn : ∀ {Γ Δ h}, Into Γ Δ h → Lift (Both (Wk D h)) (t.resolve Γ) (t.resolve Δ)
  chk : ∀ {f}, t.checkAt? = some f → ∀ {Γ Δ h}, Into Γ Δ h → ∀ s, Lift (Wk D h s) (f s Γ) (f s Δ)

theorem Good.of_syn {k : SrtK} {t : NTm C k} (e : t.checkAt? = none)
    (g : ∀ {Γ Δ h}, Into Γ Δ h → Lift (Both (Wk D h)) (t.resolve Γ) (t.resolve Δ)) : Good D t :=
  ⟨g, fun f => by cases e.symm.trans f⟩

theorem widen_self {text : String} {Γ : Ctx} {s : Srt} (x : Tm C Γ s) :
    NTm.widen text s s x = .ok x := by
  cases s
  case val p => cases p <;> (unfold NTm.widen; exact dif_pos rfl)
  case sv T =>
    rcases T with _ | R
    · unfold NTm.widen; exact dif_pos rfl
    · cases R <;> (unfold NTm.widen; exact dif_pos rfl)
  all_goals unfold NTm.widen; exact dif_pos rfl

theorem widen_lift {text : String} {s' s : Srt} {x : Tm C Γ.ctx s'} {y} (w : Wk D h s' x y) :
    Lift (Wk D h s) (NTm.widen text s' s x) (NTm.widen text s' s y) := by
  obtain ⟨rfl, d⟩ := w
  by_cases e : s' = s
  · cases e; rw [widen_self, widen_self]; exact .ok ⟨rfl, d⟩
  · unfold NTm.widen
    split
    · exact .ok ⟨rfl, d⟩
    · split
      · rename_i e'; cases e'; exact (e rfl).elim
      · split
        · exact .ok ⟨rfl, d⟩
        · nofun
    · rw [dif_neg e]; nofun

theorem Good.check {k : SrtK} {t : NTm C k} (g : Good D t) (i : Into Γ Δ h) (s : Srt) :
    Lift (Wk D h s) (t.check s Γ) (t.check s Δ) := by
  unfold NTm.check
  cases e : t.checkAt? with
  | some f => exact g.chk e i s
  | none => exact (g.syn i).both fun _ _ _ w => widen_lift w

theorem Good.valueV {t : NTerm C} (g : Good D t) (i : Into Γ Δ h) :
    Lift (Both fun v : NTm.VSort => Wk D h v.srt) (t.resolveV Γ) (t.resolveV Δ) :=
  (g.syn i).both fun s _ _ w => by
    cases s
    case val => rename_i p _ _; rintro _ ⟨⟩; exact ⟨⟨.prim p, _⟩, rfl, ⟨w⟩⟩
    case kint => rintro _ ⟨⟩; exact ⟨⟨.kint, _⟩, rfl, ⟨w⟩⟩
    all_goals nofun

theorem Good.valueVal {t : NTerm C} (g : Good D t) (i : Into Γ Δ h) :
    Lift (Both fun p => Wk D h (.val p)) (t.resolveVal Γ) (t.resolveVal Δ) :=
  (g.syn i).both fun s _ _ w => by cases s <;> first | exact .ok ⟨w⟩ | nofun

theorem Good.pair {a b : NTerm C} (ga : Good D a) (gb : Good D b) (i : Into Γ Δ h) :
    Lift (Both (ι := NTm.VSort) fun v x y => Wk D h v.srt x.1 y.1 ∧ Wk D h v.srt x.2 y.2)
      (NTm.resolvePairV a b Γ) (NTm.resolvePairV a b Δ) := by
  unfold NTm.resolvePairV
  split
  · exact (gb.valueV i).both fun v _ _ w => (ga.check i v.srt).bind fun _ _ w' => .ok ⟨w', w⟩
  · refine (ga.valueV i).both fun v x _ w => ?_
    dsimp only
    split
    · exact (gb.check i _).bind fun _ _ w' => .ok ⟨w, w'⟩
    · refine (gb.syn i).both fun q z _ w' => ?_
      dsimp only
      obtain ⟨rfl, d⟩ := w
      obtain ⟨rfl, d'⟩ := w'
      cases v with
      | kint => exact (widen_lift ⟨rfl, d'⟩).bind fun _ _ w' => .ok ⟨⟨rfl, d⟩, w'⟩
      | prim p => cases p <;> cases q <;> first
          | exact (widen_lift ⟨rfl, d'⟩).bind fun _ _ w' => .ok ⟨⟨rfl, d⟩, w'⟩
          | exact .ok ⟨⟨rfl, d⟩, ⟨rfl, d'⟩⟩

/-! ### Every term a clause is compiled to is good -/

section Terms

theorem good_num (n : Int) : Good D (NTerm.num (C := C) n) where
  syn _ := Lift.same _ fun _ => .ok ⟨⟨rfl, fun _ => trivial⟩⟩
  chk e _ _ _ _ s := by
    cases e
    cases s <;> first
      | exact Lift.same _ fun _ => .ok ⟨rfl, fun _ => trivial⟩
      | exact .ok ⟨rfl, fun _ => trivial⟩
      | exact .error

theorem good_app0 {s : Srt} (o : Op0 C s) (x : String) : Good D (NTm.app0 o x) :=
  .of_syn rfl fun _ => .ok ⟨⟨rfl, fun _ => trivial⟩⟩

theorem good_net {a : NTerm C} (g : Good D a) (x : String) : Good D (NTm.app1 .net a x) :=
  .of_syn rfl fun i => (g.check i _).bind fun _ _ w => .ok ⟨⟨by rw [w.1]; rfl, w.2⟩⟩

theorem good_sub {a b : NTerm C} (ga : Good D a) (gb : Good D b) (x : String) :
    Good D (NTm.app2 (.zbin .sub rfl) a b x) :=
  .of_syn rfl fun i => (ga.check i _).bind fun _ _ w => (gb.check i _).bind fun _ _ w' =>
    .ok ⟨⟨by rw [w.1, w'.1]; rfl, fun d => ⟨trivial, w.2 d, w'.2 d⟩⟩⟩

/-- The names of `Γ` alone: an index and its type. -/
local macro "good_var" : tactic => `(tactic|
  exact .of_syn rfl fun i => (i _).both fun t _ _ w => by
    subst w; cases t <;> first | exact .ok ⟨⟨rfl, fun _ => trivial⟩⟩ | exact .error)

theorem good_pvV (x : Var) (k : Bool) : Good D (NTm.pvV (C := C) x k) := by good_var
theorem good_pvP (x : Var) : Good D (NTm.pvP (C := C) x) := by good_var
theorem good_pvS (x : Var) : Good D (NTm.pvS (C := C) x) := by good_var
theorem good_pvI (x : Var) : Good D (NTm.pvI (C := C) x) := by good_var

theorem good_netOf {a : NTerm C} (g : Good D a) (x : Var) : Good D (NTm.netOf x a) :=
  .of_syn rfl fun i => (g.check i _).bind fun _ _ w => (i x).both fun t _ _ e => by
    subst e; cases t <;> first | exact .ok ⟨⟨by rw [w.1]; rfl, w.2⟩⟩ | exact .error

theorem good_binop (op : BinOp) {a b : NTerm C} (ga : Good D a) (gb : Good D b) :
    Good D (NTerm.binop op a b) :=
  .of_syn rfl fun i => (ga.pair gb i).both fun v ⟨_, _⟩ ⟨_, _⟩ w => by
    obtain ⟨⟨rfl, d⟩, ⟨rfl, d'⟩⟩ := w
    cases v <;> dsimp only <;> repeat' split
    all_goals first | exact .ok ⟨⟨rfl, fun h => ⟨trivial, d h, d' h⟩⟩⟩ | exact .error

theorem good_unop (op : UnOp) {a : NTerm C} (g : Good D a) : Good D (NTerm.unop op a) :=
  .of_syn rfl fun i => by
    refine (g.valueVal i).both fun p _ _ w => ?_
    dsimp only
    split
    · exact .ok ⟨⟨by rw [w.1]; rfl, w.2⟩⟩
    · exact .error

theorem good_find {s : NSTerm C} {p : NPTerm C} (gs : Good D s) (gp : Good D p) :
    Good D (NTerm.find s p) :=
  .of_syn rfl fun i => (gs.syn i).both fun s _ _ w => (gp.syn i).both fun q _ _ w' => by
    obtain ⟨rfl, d⟩ := w
    obtain ⟨rfl, d'⟩ := w'
    split <;> first | exact .error | (rename_i e e'; cases e; cases e'; dsimp only)
    · exact .ok ⟨⟨rfl, fun h => ⟨trivial, d h, d' h⟩⟩⟩
    · split
      · subst_vars; exact .ok ⟨⟨rfl, fun h => ⟨trivial, d h, d' h⟩⟩⟩
      · exact .error

theorem good_len {s : NSTerm C} {p : NPTerm C} (gs : Good D s) (gp : Good D p) :
    Good D (NTerm.len s p) :=
  .of_syn rfl fun i => (gs.check i _).bind fun _ _ w => by
    refine Lift.both (R := fun E => Wk D _ (.path (.ref (.array E)))) ?_ fun _ _ _ w' =>
      .ok ⟨⟨by rw [w.1, w'.1]; rfl, fun h => ⟨trivial, w.2 h, w'.2 h⟩⟩⟩
    refine (gp.syn i).both fun s _ _ w => ?_
    obtain ⟨rfl, d⟩ := w
    split <;> first | exact .error | (rename_i e; cases e; dsimp only)
    · exact .ok ⟨⟨rfl, d⟩⟩

/-- A memory and what is read of it, read in turn. -/
local macro "good_mem" gm:ident ga:ident : tactic => `(tactic|
  exact .of_syn rfl fun i => (Good.check $gm i _).bind fun _ _ w => (Good.syn $ga i).both fun s _ _ w' => by
    obtain ⟨e, d⟩ := w; obtain ⟨e', d'⟩ := w'; subst e; subst e'
    split <;> first | exact .error | (rename_i e; cases e; dsimp only)
    · exact .ok ⟨⟨rfl, fun h => ⟨by first | trivial | contradiction, d h, d' h⟩⟩⟩)

theorem good_read (no : ¬ D) {m : NMTerm C} {a : NMAddr C} (gm : Good D m) (ga : Good D a) :
    Good D (NTerm.read m a) := by good_mem gm ga
theorem good_mlen (no : ¬ D) {m : NMTerm C} {a : NITerm C} (gm : Good D m) (ga : Good D a) :
    Good D (NTerm.mlen m a) := by good_mem gm ga
theorem good_iread {m : NMTerm C} {a : NMAddr C} (gm : Good D m) (ga : Good D a) :
    Good D (NITerm.read m a) := by good_mem gm ga

theorem good_root (r : Name) : Good D (NPTerm.root (C := C) r) :=
  .of_syn rfl fun _ => by
    dsimp only [NPTerm.root, NTm.syn]; split <;> first | exact .ok ⟨⟨rfl, fun _ => trivial⟩⟩ | exact .error

/-- A field of a path. -/
local macro "under_field" g:ident : tactic => `(tactic|
  exact .of_syn rfl fun i => (Good.syn $g i).both fun s _ _ w => by
    obtain ⟨e, d⟩ := w; subst e
    split <;> first | exact .error | (rename_i e; cases e; dsimp only)
    all_goals exact Lift.same _ fun _ => .ok ⟨⟨rfl, d⟩⟩)

/-- An index into a path. -/
local macro "under_index" g:ident gk:ident : tactic => `(tactic|
  exact .of_syn rfl fun i => (Good.syn $g i).both fun s _ _ w => by
    obtain ⟨e, d⟩ := w; subst e
    split <;> first | exact .error | (rename_i e; cases e; dsimp only)
    split
    · exact (Good.check $gk i _).bind fun _ _ w =>
        .ok ⟨⟨by rw [w.1]; rfl, fun h => ⟨trivial, d h, w.2 h⟩⟩⟩
    · exact .error)

theorem good_field {p : NPTerm C} (g : Good D p) (f : Name) : Good D (NPTerm.field p f) := by
  under_field g
theorem good_mfield {p : NITerm C} (g : Good D p) (f : Name) : Good D (NMAddr.field p f) := by
  under_field g
theorem good_at {p : NPTerm C} {k : NTerm C} (g : Good D p) (gk : Good D k) : Good D (p.at k) := by
  under_index g gk
theorem good_mat {p : NITerm C} {k : NTerm C} (g : Good D p) (gk : Good D k) :
    Good D (NMAddr.at p k) := by under_index g gk

end Terms

end Clauses

end Solidity.MachineSpec.Call
