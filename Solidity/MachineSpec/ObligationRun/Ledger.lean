import Solidity.Calculus.KIntBinder

/-!
# A step reads the ledger through its entries

Two ledgers have the same entries (`SameNet`) if every address reads the same in
them, an address that is not listed counting as `0`. No expression reads the
ledger (`val_net` and the others). A step that reads it through its entries only
(`ByEntry`) ends alike from two such ledgers; here the assignments, the array
operations and the payments, in `ObligationRun/LedgerRun.lean` the other
statements and the programs.
-/

namespace Solidity.MachineSpec

open Semantics TRun

variable {C : Contract} {Γ Γ' : Ctx} {H : HTy}

/-! ## Two ledgers with the same entries -/

/-- The same entry at every address, an address that is not listed counting as `0`. -/
def SameNet (n m : Ledger) : Prop := ∀ a, (lookupBy a n).getD 0 = (lookupBy a m).getD 0

/-! ## Expressions do not read the ledger -/

section Expr

theorem bind_eq {α β : Type} {x y : TRes α} {f g : α → TRes β} (h : x = y) (k : ∀ a, f a = g a) :
    x >>= f = y >>= g := by rw [h, funext k]

variable (σ : State C Γ) (n : Ledger)

theorem simple_net {p : PrimTy} (v : Simple C Γ p) : v.evalT (σ.setNet n) = v.evalT σ := by
  cases v with
  | env k hp => cases k <;> rfl
  | _ => rfl

theorem alias_net {R : RefTy} (i : Idx Γ (.alias R)) :
    (SPath.alias i : SPath C Γ _).resolveT (σ.setNet n) = (SPath.alias i).resolveT σ := by
  simp only [SPath.resolveT]
  generalize TEnv.get i σ.env = x
  cases x <;> rfl

theorem var_net {R : RefTy} (i : Idx Γ (.mem R)) (hm : (Ty.ref R).mapFree = true) :
    (MPath.var i hm : MPath C Γ _).mvalT (σ.setNet n) = (MPath.var i hm).mvalT σ := by
  simp only [MPath.mvalT]
  generalize TEnv.get i σ.env = x
  cases x <;> rfl

mutual

theorem spath_net : {T : Ty} → (p : SPath C Γ T) → p.resolveT (σ.setNet n) = p.resolveT σ
  | _, .alias i => alias_net σ n i
  | _, .loc l => loc_net l

theorem loc_net : {T : Ty} → (p : Loc C Γ T) → p.resolveT (σ.setNet n) = p.resolveT σ
  | _, .root .. => rfl
  | _, .field b _ h => by simp only [Loc.resolveT]; rw [spath_net b]
  | _, .index it b i => by
    simp only [Loc.resolveT]
    rw [spath_net b, val_net i]

theorem mpath_net : {T : Ty} → (p : MPath C Γ T) → p.mvalT (σ.setNet n) = p.mvalT σ
  | _, .var i hm => var_net σ n i hm
  | _, .loc l => congrArg (· >>= fun a => TRes.ofOpt (σ.heap.readAddr a)) (mloc_net l)

theorem mloc_net : {T : Ty} → (p : MLoc C Γ T) → p.addrT (σ.setNet n) = p.addrT σ
  | _, .field b _ h => congrArg (· >>= fun r => pure (MAddr.field r h)) (mpath_net b)
  | _, .index a b i => by
    simp only [MLoc.addrT]
    rw [mpath_net b, val_net i]

theorem val_net : {p : PrimTy} → (v : Val C Γ p) → v.evalT (σ.setNet n) = v.evalT σ
  | _, .simple s => congrArg Except.ok (simple_net σ n s)
  | _, .read l => by simp only [Val.evalT]; rw [loc_net l]
  | _, .binop op h hq a b => by simp only [Val.evalT]; rw [val_net a, val_net b]
  | _, .unop op h hq a => by simp only [Val.evalT]; rw [val_net a]
  | _, .ternary c a b => by simp only [Val.evalT]; rw [val_net c, val_net a, val_net b]
  | _, .readMem l => congrArg (· >>= fun a => TRes.ofOpt (σ.heap.readAddr a)) (mloc_net l)
  | _, .len b hp => by simp only [Val.evalT]; rw [spath_net b]
  | _, .mlen b hp => bind_eq (mpath_net b) fun _ => rfl
  | _, .modular op a b k => by simp only [Val.evalT]; rw [val_net a, val_net b, val_net k]
  | _, .hash k b hp => bind_eq (mpath_net b) fun _ => rfl

end

theorem src_net {T : Ty} (r : Src C Γ T) : r.valueT (σ.setNet n) = r.valueT σ := by
  cases r <;> simp only [Src.valueT, val_net, spath_net, mpath_net] <;> rfl

theorem msrc_net {T : Ty} (r : MSrc C Γ T) : r.mvalT (σ.setNet n) = r.mvalT σ := by
  cases r with
  | val v => exact val_net σ n v
  | ref p => exact mpath_net σ n p

theorem arhs_net {R : RefTy} (r : ARhs C Γ R) : r.evalT (σ.setNet n) = r.evalT σ := by
  cases r <;> simp only [ARhs.evalT, spath_net] <;> rfl

theorem args_net : {ps : Ctx} → (as : Args C Γ ps) → as.evalT (σ.setNet n) = as.evalT σ
  | _, .nil => rfl
  | _, .snoc as _ _ e => bind_eq (args_net as) fun _ => bind_eq (val_net σ n e) fun _ => rfl
  | _, .snocStorage as _ _ e => bind_eq (args_net as) fun _ => bind_eq (spath_net σ n e) fun _ => rfl
  | _, .snocMemory as _ _ e => bind_eq (args_net as) fun _ => bind_eq (mpath_net σ n e) fun _ => rfl

theorem part_net (r : RevPart C Γ) : r.evalT (σ.setNet n) = r.evalT σ := by
  cases r <;> simp only [RevPart.evalT, val_net, mpath_net] <;> rfl

theorem key_net (c : ExtCall C Γ) : c.keyT (σ.setNet n) = c.keyT σ := by
  simp only [ExtCall.keyT, simple_net]

end Expr

theorem SameNet.setBy {n m : Ledger} (h : SameNet n m) (a : PrimTy.uint.Denote) (x : Int) :
    SameNet (setBy a x n) (setBy a x m) := fun b => by
  by_cases e : b = a
  · subst e; rw [lookupBy_setBy_self, lookupBy_setBy_self]
  · rw [lookupBy_setBy_ne e, lookupBy_setBy_ne e]; exact h b

/-- Both runs halt alike, or both return and the results are related. -/
inductive Both {α β : Type} (R : α → β → Prop) : TRes α → TRes β → Prop
  | ok {a : α} {b : β} : R a b → Both R (.ok a) (.ok b)
  | error (e : THalt) : Both R (.error e) (.error e)

/-- The state `o'` ends in is that of `o` but for a ledger with the same entries. -/
def Near (o o' : Out C H Γ) : Prop := ∃ m, SameNet m o.st.net ∧ o' = ⟨o.st.setNet m, o.ext⟩

theorem Both.bind {α β α' β' : Type} {R : α → β → Prop} {R' : α' → β' → Prop} {r : TRes α} {r' : TRes β}
    {f : α → TRes α'} {g : β → TRes β'} (h : Both R r r') (k : ∀ a b, R a b → Both R' (f a) (g b)) :
    Both R' (r >>= f) (r' >>= g) := by
  cases h with
  | ok h => exact k _ _ h
  | error e => exact .error e

theorem Both.same {α α' β' : Type} {R' : α' → β' → Prop} (r : TRes α)
    {f : α → TRes α'} {g : α → TRes β'} (k : ∀ a, Both R' (f a) (g a)) :
    Both R' (r >>= f) (r >>= g) := by
  cases r <;> first | exact k _ | exact .error _

theorem Both.map {α β α' β' : Type} {R : α → β → Prop} {R' : α' → β' → Prop} {r : TRes α} {r' : TRes β}
    {f : α → α'} {g : β → β'} (h : Both R r r') (k : ∀ a b, R a b → R' (f a) (g b)) :
    Both R' (r.map f) (r'.map g) := by
  cases h with
  | ok h => exact .ok (k _ _ h)
  | error e => exact .error e

/-- A step that reads the ledger through its entries only. -/
def ByEntry (f : TStep C Γ Γ') : Prop :=
  ∀ (σ : State C Γ) (n : Ledger), SameNet n σ.net → Both Near (f σ) (f (σ.setNet n))

theorem assign_net {T : Ty} (l : Loc C Γ T) (r : Src C Γ T) : ByEntry (assign l r) := fun σ n h => by
  unfold assign; rw [src_net σ n, loc_net σ n]
  exact .same _ fun _ => .same _ fun _ => .same _ fun _ => .ok ⟨n, h, rfl⟩

theorem rebind_net {R : RefTy} (i : Idx Γ (.alias R)) (r : ARhs C Γ R) : ByEntry (rebind i r) :=
  fun σ n h => by unfold rebind; rw [arhs_net σ n]; exact .same _ fun _ => .ok ⟨n, h, rfl⟩

theorem assignLocal_net {p : PrimTy} (i : Idx Γ (.val p)) (r : Val C Γ p) : ByEntry (assignLocal i r) :=
  fun σ n h => by unfold assignLocal; rw [val_net σ n]; exact .same _ fun _ => .ok ⟨n, h, rfl⟩

theorem declLocal_net (p : PrimTy) (init : Option (Val C Γ p)) : ByEntry (declLocal p init) :=
  fun σ n h => by
    cases init with
    | none => exact .ok ⟨n, h, rfl⟩
    | some v => simp only [declLocal, val_net σ n]; exact .same _ fun _ => .ok ⟨n, h, rfl⟩

theorem declStorage_net (R : RefTy) (init : Option (ARhs C Γ R)) : ByEntry (declStorage R init) :=
  fun σ n h => by
    cases init with
    | none => exact .ok ⟨n, h, rfl⟩
    | some v => simp only [declStorage, arhs_net σ n]; exact .same _ fun _ => .ok ⟨n, h, rfl⟩

theorem opStore_net {σ : State C Γ} {n : Ledger} (h : SameNet n σ.net) (op : BinOp) {p : PrimTy}
    (r : SRef C (.prim p)) (v : p.Denote) : Both Near (opStoreT σ op r v) (opStoreT (σ.setNet n) op r v) :=
  .same _ fun _ => .same _ fun _ => .same _ fun _ => .ok ⟨n, h, rfl⟩

theorem opMem_net {σ : State C Γ} {n : Ledger} (h : SameNet n σ.net) (op : BinOp) {p : PrimTy}
    (r : MAddr σ.H (.prim p)) (v : p.Denote) :
    Both Near (opMemT σ op r v) (opMemT (σ.setNet n) op r v) :=
  .same _ fun _ => .same _ fun _ => .same _ fun _ => .ok ⟨n, h, rfl⟩

theorem opAssign_net {p : PrimTy} (op : BinOp) (l : OpLoc C Γ p) (r : Val C Γ p) :
    ByEntry (opAssign op l r) := fun σ n h => by
  unfold opAssign; rw [val_net σ n]
  refine .same _ fun v => ?_
  cases l <;> simp only [OpLoc.storeT, loc_net σ n, mloc_net σ n]
  · exact .same _ fun _ => .ok ⟨n, h, rfl⟩
  · exact opStore_net h ..
  · exact .same _ fun _ => opStore_net h ..
  · exact .same _ fun _ => opStore_net h ..
  · exact .same _ fun _ => opMem_net h ..
  · exact .same _ fun _ => opMem_net h ..

/-- `Near`, with the same value. -/
def NearV {α : Type} (x y : Out C H Γ × α) : Prop := Near x.1 y.1 ∧ x.2 = y.2

theorem bumpStore_net {σ : State C Γ} {n : Ledger} (h : SameNet n σ.net) (op : IncDec) {p : PrimTy}
    (r : SRef C (.prim p)) : Both NearV (bumpStoreT σ op r) (bumpStoreT (σ.setNet n) op r) :=
  .same _ fun _ => .same _ fun _ => .same _ fun _ => .ok ⟨⟨n, h, rfl⟩, rfl⟩

theorem bumpMem_net {σ : State C Γ} {n : Ledger} (h : SameNet n σ.net) (op : IncDec) {p : PrimTy}
    (r : MAddr σ.H (.prim p)) : Both NearV (bumpMemT σ op r) (bumpMemT (σ.setNet n) op r) :=
  .same _ fun _ => .same _ fun _ => .same _ fun _ => .ok ⟨⟨n, h, rfl⟩, rfl⟩

theorem bump_net {σ : State C Γ} {n : Ledger} (h : SameNet n σ.net) (op : IncDec) {p : PrimTy}
    (l : OpLoc C Γ p) : Both NearV (l.bumpT σ op) (l.bumpT (σ.setNet n) op) := by
  cases l <;> simp only [OpLoc.bumpT, loc_net σ n, mloc_net σ n]
  · exact .same _ fun _ => .ok ⟨⟨n, h, rfl⟩, rfl⟩
  · exact bumpStore_net h ..
  · exact .same _ fun _ => bumpStore_net h ..
  · exact .same _ fun _ => bumpStore_net h ..
  · exact .same _ fun _ => bumpMem_net h ..
  · exact .same _ fun _ => bumpMem_net h ..

theorem incDec_net {p : PrimTy} (op : IncDec) (l : OpLoc C Γ p) : ByEntry (incDec op l) :=
  fun _ _ h => (bump_net h op l).bind fun _ _ k => .ok k.1

theorem assignIncDec_net {p : PrimTy} (i : Idx Γ (.val p)) (op : IncDec) (l : OpLoc C Γ p) :
    ByEntry (assignIncDec i op l) := fun _ _ h => (bump_net h op l).bind fun (a, v) (b, w) k => by
  obtain ⟨⟨m, hm, rfl⟩, rfl⟩ := k
  exact .ok ⟨m, hm, rfl⟩

theorem push_net {E : Ty} (b : SPath C Γ (.array E)) (v : Option (Src C Γ E)) : ByEntry (push b v) :=
  fun σ n h => by
    have tail : ∀ ref (x : Option (SVal E)), Both Near
        (if σ.storage.full ref then .error .exhausted else
          TRes.ofOpt (σ.storage.push ref fun slot => some (x.getD slot)) >>= fun st =>
            pure (⟨σ.withStorage st, List.prefix_refl _⟩ : Out C σ.H Γ))
        (if σ.storage.full ref then .error .exhausted else
          TRes.ofOpt (σ.storage.push ref fun slot => some (x.getD slot)) >>= fun st =>
            pure ⟨(σ.setNet n).withStorage st, List.prefix_refl _⟩) := fun ref x => by
      split
      · exact .error _
      · exact .same _ fun _ => .ok ⟨n, h, rfl⟩
    cases v <;> simp only [push, spath_net σ n, src_net σ n]
    · exact .same _ fun ref => tail ref none
    · exact .same _ fun ref => .same _ fun x => tail ref (some x.strip)

theorem assignLocalPush_net {p : PrimTy} (i : Idx Γ (.val p)) (b : SPath C Γ (.array (.prim p))) :
    ByEntry (assignLocalPush i b) := fun σ n h => (push_net b none σ n h).bind fun _ _ k => by
  obtain ⟨m, hm, rfl⟩ := k; exact .ok ⟨m, hm, rfl⟩

theorem pushOpAssign_net {p : PrimTy} (op : BinOp) (b : SPath C Γ (.array (.prim p))) (r : Val C Γ p) :
    ByEntry (pushOpAssign op b r) := fun σ n h => by
  unfold pushOpAssign; rw [val_net σ n, spath_net σ n]
  refine .same _ fun _ => .same _ fun ref => ?_
  dsimp only
  split
  · exact .error _
  · exact .same _ fun x => opStore_net (σ := σ.withStorage x.1) h ..

theorem pushIncDec_net {p : PrimTy} (op : IncDec) (b : SPath C Γ (.array (.prim p))) :
    ByEntry (pushIncDec op b) := fun σ n h => by
  unfold pushIncDec; rw [spath_net σ n]
  refine .same _ fun ref => ?_
  dsimp only
  split
  · exact .error _
  · exact .same _ fun x => (bumpStore_net (σ := σ.withStorage x.1) h ..).bind fun _ _ k => .ok k.1

theorem pop_net {E : Ty} (b : SPath C Γ (.array E)) : ByEntry (pop b) := fun σ n h => by
  unfold pop; rw [spath_net σ n]
  exact .same _ fun _ => .same _ fun _ => .ok ⟨n, h, rfl⟩

theorem pay_net {σ : State C Γ} {n : Ledger} (h : SameNet n σ.net) (a : PrimTy.uint.Denote) (x : Int) :
    SameNet ((σ.setNet n).pay a x).net (σ.pay a x).net := by
  unfold State.pay
  dsimp only
  split
  · exact h
  · rw [h a]; exact h.setBy _ _

theorem transfer_net (r a : Val C Γ .uint) : ByEntry (transfer r a) := fun σ n h => by
  unfold transfer; rw [val_net σ n, val_net σ n]
  refine .same _ fun x => .same _ fun y => ?_
  show Both Near (if σ.canPay x y then _ else _) (if σ.canPay x y then _ else _)
  split
  · exact .ok ⟨_, pay_net h x y.1, rfl⟩
  · exact .error _

theorem send_net (pv : Idx Γ (.val .bool)) (r a : Val C Γ .uint) : ByEntry (send pv r a) :=
  fun σ n h => by
    unfold send; rw [val_net σ n, val_net σ n]
    refine .same _ fun x => .same _ fun y => .ok ⟨if σ.canPay x y then ((σ.setNet n).pay x y.1).net else n, ?_, rfl⟩
    show SameNet _ (if σ.canPay x y then _ else _)
    split
    · exact pay_net h x y.1
    · exact h

end Solidity.MachineSpec
