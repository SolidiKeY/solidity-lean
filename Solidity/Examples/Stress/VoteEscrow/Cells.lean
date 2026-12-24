import Solidity.Examples.Stress.VoteEscrow.Run
import Solidity.Calculus.Lands

/-! The storage of the contract as a tuple, `locks[a].amount` and `locks[a].end` as functions of
the key, and the formulas of its specifications read on them. -/
namespace Solidity.Examples.Stress.VoteEscrow
open MappingSum
local instance : InContract := ⟨VoteEscrowTry⟩
open scoped Scoped
/-- `struct Lock` -/ abbrev Lock : Ty := .ref (.struct "Lock{amount:uint;end:uint}")
/-- `mapping(address => Lock)` -/ abbrev Locks := SVal (.ref (.mapping .uint Lock))
/-- The storage: `token`, `owner`, `paused`, `entered`, `totalLocked`, `locks`. -/ abbrev S (t o : Word) (p e : Bool) (n : Word) (L : Locks) : Storage VoteEscrowTry :=
  .cons (.prim t) (.cons (.prim o) (.cons (.prim (p : PrimTy.bool.Denote)) (.cons (.prim (e : PrimTy.bool.Denote)) (.cons (.prim n) (.cons L .nil)))))
/-- `locks[a]` -/ abbrev lockRef (a : Word) : SRef VoteEscrowTry Lock := ⟨"locks", rfl, .key a .nil⟩
/-- `locks[a].amount` -/ abbrev amtRef (a : Word) : SRef VoteEscrowTry (.prim .uint) := ⟨"locks", rfl, .key a (.field (f := "amount") rfl .nil)⟩
/-- `locks[a].end` -/ abbrev endRef (a : Word) : SRef VoteEscrowTry (.prim .uint) := ⟨"locks", rfl, .key a (.field (f := "end") rfl .nil)⟩
/-- The word at `q`. -/ def wordOf (L : Locks) (q : Path (.ref (.mapping .uint Lock)) (.prim .uint)) : Word := ((L.find q).getD (.prim (PrimTy.dflt .uint))).view
/-- The value of `locks[a].amount`. -/ def am (L : Locks) (a : Word) : Word := wordOf L (amtRef a).path
/-- The value of `locks[a].end`. -/ def en (L : Locks) (a : Word) : Word := wordOf L (endRef a).path
variable {t o n : Word} {p e : Bool} {L : Locks}
/-- Every storage is such a tuple. -/ theorem storage_eq (s : Storage VoteEscrowTry) : ∃ t o p e n L, s = S t o p e n L := by
  rcases s with _|⟨⟨t⟩, _|⟨⟨o⟩, _|⟨⟨p⟩, _|⟨⟨e⟩, _|⟨⟨n⟩, _|⟨L, _|_⟩⟩⟩⟩⟩⟩; exact ⟨t, o, p, e, n, L, rfl⟩
/-- Every lock cell is read. -/ theorem find_path {q : Path (.ref (.mapping .uint Lock)) (.prim .uint)} (h : q.total = true) : L.find q = some (.prim (wordOf L q)) := by
  unfold wordOf; cases hf : L.find q with
  | none => exact absurd hf (Storage.find_ne_none_total (S (PrimTy.dflt .uint) (PrimTy.dflt .uint) false false (PrimTy.dflt .uint) L) ⟨"locks", rfl, q⟩ h)
  | some v => cases v; rfl
/-- `locks[a].amount` -/ theorem find_am {a} : (S t o p e n L).find (amtRef a) = some (.prim (am L a)) := find_path rfl
/-- `locks[a].end` -/ theorem find_en {a} : (S t o p e n L).find (endRef a) = some (.prim (en L a)) := find_path rfl
/-- The amount a read gives. -/ theorem am_eq {a v} (h : (S t o p e n L).find (amtRef a) = some (.prim v)) : am L a = v := by
  rw [find_am] at h; cases h; rfl
/-- The end a read gives. -/ theorem en_eq {a v} (h : (S t o p e n L).find (endRef a) = some (.prim v)) : en L a = v := by
  rw [find_en] at h; cases h; rfl
/-- `L'` is `L` with `locks[a]` set to `(x, y)`. -/ def Cells (L L' : Locks) (a x y : Word) : Prop :=
  (am L' a = x ∧ en L' a = y) ∧ ∀ b, b ≠ a → am L' b = am L b ∧ en L' b = en L b
/-- A write under `locks` keeps the other variables. -/ theorem save_locks {T : Ty} {q : Path _ T} {v : SVal T} {s'} (h : (S t o p e n L).save ⟨"locks", rfl, q⟩ v = some s') :
    ∃ L', s' = S t o p e n L' := by
  obtain ⟨x', hs, rfl⟩ := Storage.save_some h; exact ⟨x', rfl⟩
/-- A write under `locks[a]` keeps the other keys. -/ theorem frame {T : Ty} {a : Word} {q : Path Lock T} {v : SVal T} {L'} (h : (S t o p e n L).save ⟨"locks", rfl, .key a q⟩ v = some (S t o p e n L')) :
    ∀ b, b ≠ a → am L' b = am L b ∧ en L' b = en L b := fun b hb => by
  have hd : ∀ q', Theory.diverges (SRef.labels (C := VoteEscrowTry) ⟨"locks", rfl, .key a q⟩) (SRef.labels (C := VoteEscrowTry) (T := .prim .uint) ⟨"locks", rfl, .key b q'⟩) = true := by
    intro q'; simp [SRef.labels, Path.labels, Theory.diverges, Ne.symm hb]
  exact ⟨am_eq ((Storage.find_save_frame (hd _) h).trans find_am), en_eq ((Storage.find_save_frame (hd _) h).trans find_en)⟩
/-- `locks[a].end = x;` -/ theorem save_en {a x : Word} {s'} (h : (S t o p e n L).save (endRef a) (.prim x) = some s') :
    ∃ L', s' = S t o p e n L' ∧ Cells L L' a (am L a) x := by
  obtain ⟨L', rfl⟩ := save_locks h
  refine ⟨L', rfl, ⟨am_eq ((Storage.find_save_frame ?_ h).trans find_am), en_eq (Storage.find_save_same h)⟩, frame h⟩
  simp [SRef.labels, Path.labels, Theory.diverges]
/-- `entered = b;` -/ theorem save_e {b : Bool} {s'} (h : (S t o p e n L).save (.ofRoot "entered" rfl) (.prim (b : PrimTy.bool.Denote)) = some s') : s' = S t o p b n L :=
  (Option.some.inj h).symm
/-- The body of the call an obligation makes. -/ def callee {C : Contract} {Γ Δ : Ctx} : Prog C Γ Δ → (ps : Ctx) × (Γf : Ctx) × TStep C ps Γf
  | .cons (.call _ _ _ b) _ => ⟨_, _, b.runC⟩
  | .cons _ (.cons (.call _ _ _ b) _) => ⟨_, _, b.runC⟩
  | _ => ⟨[], [], fun _ => .error .revert⟩
/-- A checked sum. -/ theorem add_val {a b x : Word} (h : TRes.ofOpt (BinOp.evalT .add (p := .uint) rfl a b) = .ok x) : x.val = a.val + b.val :=
  Solidity.Examples.SumInvariants.Accounting.checked (TRes.ofOpt_ok h)
/-- The body of `f`, as its obligation runs it. -/ macro "body!{" f:ident "}" : term => `((callee sumCall[VoteEscrowTry]{ $f }).2.2)
/-- Evaluate a read by computation. -/ macro "ev" : term => `(by with_unfolding_all rfl)
/-- `MAX_TIME` -/ abbrev N : Word := ⟨126144000, by decide⟩
section
variable {Γ : Ctx}
/-- A key. -/ abbrev Key (Γ : Ctx) := Tm VoteEscrowTry Γ (.val .uint)
/-- `locks[i].amount` in `s`. -/ abbrev amT {Γ : Ctx} (s : Tm VoteEscrowTry Γ .st) (i : Key Γ) {h : VoteEscrowTry.fieldType "Lock{amount:uint;end:uint}" "amount" = some (.prim .uint)} {h' : VoteEscrowTry.rootType "locks" = some (.ref (.mapping .uint Lock))} : Tm VoteEscrowTry Γ (.val .uint) :=
  .app2 .find s (.app1 (.field (s := "Lock{amount:uint;end:uint}") (f := "amount") (T := .prim .uint) h) (.app2 (.at .map) (.app0 (.root "locks" h')) i))
/-- `locks[i].end` in `s`. -/ abbrev enT {Γ : Ctx} (s : Tm VoteEscrowTry Γ .st) (i : Key Γ) {h : VoteEscrowTry.fieldType "Lock{amount:uint;end:uint}" "end" = some (.prim .uint)} {h' : VoteEscrowTry.rootType "locks" = some (.ref (.mapping .uint Lock))} : Tm VoteEscrowTry Γ (.val .uint) :=
  .app2 .find s (.app1 (.field (s := "Lock{amount:uint;end:uint}") (f := "end") (T := .prim .uint) h) (.app2 (.at .map) (.app0 (.root "locks" h')) i))
/-- A one-word variable of `s`. -/ theorem den_root {σ : State VoteEscrowTry Γ} {f : Name} {T : PrimTy} {h : VoteEscrowTry.rootType f = some (.prim T)} {s st} (hs : s.denote σ = Storage.obs st) :
    (.app2 .find s (.app0 (.root f h)) : Tm VoteEscrowTry Γ (.val T)).denote σ = some (st.get h).view := by
  with_unfolding_all show some ((s.denote σ).word (.ref (SRef.ofRoot f h))) = _
  rw [hs]; show some (SVal.wordOf ((st.get h).findM .nil)) = _
  rw [← SVal.find_eq_findM, SVal.find_nil]; cases st.get h; rfl
/-- `locks[i].amount` of `s`. -/ theorem den_am {σ : State VoteEscrowTry Γ} {s i h h' st} (hs : s.denote σ = Storage.obs st) :
    (amT s i (h := h) (h' := h')).denote σ = some (am (st.get h') ((i.denote σ).getD (PrimTy.dflt _))) := by
  with_unfolding_all show some ((s.denote σ).word (.ref (amtRef ((i.denote σ).getD (PrimTy.dflt _))))) = _
  rw [hs]; show some (SVal.wordOf ((st.get h').findM (amtRef _).path)) = _
  rw [← SVal.find_eq_findM, find_path rfl]; rfl
/-- `locks[i].end` of `s`. -/ theorem den_en {σ : State VoteEscrowTry Γ} {s i h h' st} (hs : s.denote σ = Storage.obs st) :
    (enT s i (h := h) (h' := h')).denote σ = some (en (st.get h') ((i.denote σ).getD (PrimTy.dflt _))) := by
  with_unfolding_all show some ((s.denote σ).word (.ref (endRef ((i.denote σ).getD (PrimTy.dflt _))))) = _
  rw [hs]; show some (SVal.wordOf ((st.get h').findM (endRef _).path)) = _
  rw [← SVal.find_eq_findM, find_path rfl]; rfl
variable {σ : State VoteEscrowTry Γ} {j : Idx Γ .old} {i : Key Γ} {f : Name} {T : PrimTy} {h : VoteEscrowTry.rootType f = some (.prim T)} {h₁ h₂ h'}
/-- `x` -/ theorem root_new : (Tm.app2 .find (.app0 .storage) (.app0 (.root f h))).denote σ = some (σ.storage.get h).view := den_root rfl
/-- `\old(x)` -/ theorem root_old : (Tm.app2 .find (.pvS j) (.app0 (.root f h))).denote σ = some (SFields.get (TEnv.get j σ.env) h).view := den_root rfl
/-- `locks[i].amount` -/ theorem am_new : (amT (.app0 .storage) i (h := h₁) (h' := h')).denote σ = some (am (σ.storage.get h') ((i.denote σ).getD (PrimTy.dflt _))) := den_am rfl
/-- `\old(locks[i].amount)` -/ theorem am_old : (amT (.pvS j) i (h := h₁) (h' := h')).denote σ = some (am (SFields.get (TEnv.get j σ.env) h') ((i.denote σ).getD (PrimTy.dflt _))) := den_am rfl
/-- `locks[i].end` -/ theorem en_new : (enT (.app0 .storage) i (h := h₂) (h' := h')).denote σ = some (en (σ.storage.get h') ((i.denote σ).getD (PrimTy.dflt _))) := den_en rfl
/-- `\old(locks[i].end)` -/ theorem en_old : (enT (.pvS j) i (h := h₂) (h' := h')).denote σ = some (en (SFields.get (TEnv.get j σ.env) h') ((i.denote σ).getD (PrimTy.dflt _))) := den_en rfl
end
/-- `locks` -/ theorem get_L {h} : (S t o p e n L).get (f := "locks") h = L := rfl
/-- `token` -/ theorem get_t {h} : (S t o p e n L).get (f := "token") h = .prim t := rfl
/-- `owner` -/ theorem get_o {h} : (S t o p e n L).get (f := "owner") h = .prim o := rfl
/-- `paused` -/ theorem get_p {h : VoteEscrowTry.rootType "paused" = some (.prim .bool)} : (S t o p e n L).get (f := "paused") h = .prim (p : PrimTy.bool.Denote) := rfl
/-- `entered` -/ theorem get_e {h : VoteEscrowTry.rootType "entered" = some (.prim .bool)} : (S t o p e n L).get (f := "entered") h = .prim (e : PrimTy.bool.Denote) := rfl
/-- `totalLocked` -/ theorem get_n {h} : (S t o p e n L).get (f := "totalLocked") h = .prim n := rfl
/-- `2^256` -/ abbrev B : Int := 115792089237316195423570985008687907853269984665640564039457584007913129639936
/-- A checked result in range is itself. -/ theorem uintOf_val {k : Int} (h : 0 ≤ k ∧ k < B) : (CloseS.uintOf k).val = k := by
  unfold CloseS.uintOf; exact congrArg Subtype.val (dif_pos (decide_eq_true h))
/-- `k <= c`, `k` checked. -/ theorem chk_le {k c : Int} : (((if 0 ≤ k ∧ k < B then some (CloseS.uintOf k) else none).bind fun x => some (decide (x.val ≤ c) : PrimTy.bool.Denote)) =
    some (true : PrimTy.bool.Denote)) ↔ (0 ≤ k ∧ k < B) ∧ k ≤ c := by
  split
  · rename_i h; rw [Option.bind_some, uintOf_val h]; exact Iff.intro (fun e => ⟨h, of_decide_eq_true (Option.some.inj e)⟩) (fun e => congrArg some (decide_eq_true e.2))
  · rename_i h; exact Iff.intro (fun e => by cases e) (fun e => absurd e.1 h)
/-- `c <= k`, `k` checked. -/ theorem chk_ge {k c : Int} : (((if 0 ≤ k ∧ k < B then some (CloseS.uintOf k) else none).bind fun x => some (decide (c ≤ x.val) : PrimTy.bool.Denote)) =
    some (true : PrimTy.bool.Denote)) ↔ (0 ≤ k ∧ k < B) ∧ c ≤ k := by
  split
  · rename_i h; rw [Option.bind_some, uintOf_val h]; exact Iff.intro (fun e => ⟨h, of_decide_eq_true (Option.some.inj e)⟩) (fun e => congrArg some (decide_eq_true e.2))
  · rename_i h; exact Iff.intro (fun e => by cases e) (fun e => absurd e.1 h)
/-- `v == k`, `k` checked. -/ theorem sum_eq {k : Int} {v : Word} (h : v.val = k) : some v = (if 0 ≤ k ∧ k < B then some (CloseS.uintOf k) else none) := by
  have hb : 0 ≤ k ∧ k < B := h ▸ word_bounds v
  rw [if_pos hb]; exact congrArg some (Subtype.ext (h.trans (uintOf_val hb).symm))
/-- Read the formulas of a specification on the tuple. -/
macro "reads" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (config := { maxSteps := 400000 }) only [close_rw_s, close_rw_s_last, State.push, State.locV, TEnv.get, root_new, root_old, am_new, am_old, en_new, en_old,
    get_L, get_t, get_o, get_p, get_e, get_n, SVal.view_prim] $(l)?)
/-- `\old` is the storage of the call. -/ theorem old_box {C : Contract} {Γ : Ctx} {σ : State C Γ} {x : Var} {φ : Fml C (.old :: Γ)}
    (h : holds (σ.push (t := .old) σ.storage) φ) : holds σ (.upd .box (Upd.nil.decl x (.store (.app0 .storage))) φ) := by
  refine Upd.afterT_introX (fun hU => ?_) fun g σ' hL => ?_
  · cases hU
  · rw [hL.eq (g' := σ.globG) (σ'' := σ.push (t := .old) σ.storage) ⟨rfl, rfl, fun i => by cases i <;> rfl⟩]; exact h
end Solidity.Examples.Stress.VoteEscrow
