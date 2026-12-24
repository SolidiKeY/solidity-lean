import Solidity.Examples.Stress.SignatureMultisig.Loop
import Solidity.Calculus.RunFrameOwn

/-!
# A checker for programs that write only their own fresh buffers
-/

namespace Solidity.SignatureMultisig
variable {C : Contract}

/-- The local a memory path is. -/
def pathBase {Γ : Ctx} : {T : Ty} → MPath C Γ T → Option Nat
  | _, .var i _ => some i.toNat
  | _, .loc _ => none
def locBase {Γ : Ctx} : {T : Ty} → MLoc C Γ T → Option Nat
  | _, .index _ b _ => pathBase b
  | _, .field _ _ _ => none
def isNewArr {Γ : Ctx} {R : RefTy} : Option (MRhs C Γ R) → Bool
  | some (.newArr _ _) => true
  | _ => false
def isValRet {Γ rs Γ' : Ctx} : CallRet Γ rs Γ' → Bool
  | .val _ _ _ => true
  | _ => false

mutual
/-- A statement that writes memory only through a local marked in `own` (newest first), a buffer it
allocated; the marks after it. -/
def fresh (own : List Bool) : {Γ Γ' : Ctx} → Stmt C Γ Γ' → Option (List Bool)
  | _, _, .declLocal _ _ _ => some (false :: own)
  | _, _, .assignLocal _ _ => some own
  | _, _, .declMem _ _ init _ _ => if isNewArr init then some (true :: own) else none
  | _, _, .assignMem l _ => match locBase l with
    | some i => if own.getD i false then some own else none
    | none => none
  | _, _, .call _ _ ret body => if isValRet ret then (freshP [] body).map fun _ => own else none
  | _, _, _ => none
  termination_by structural _ _ s => s
def freshP (own : List Bool) : {Γ Γ' : Ctx} → Prog C Γ Γ' → Option (List Bool)
  | _, _, .nil => some own
  | _, _, .cons s P => match fresh own s with
    | some own' => freshP own' P
    | none => none
  termination_by structural _ _ P => P
end

/-- The marked memory locals name objects from `b` on. -/
def Marked (b : Nat) (own : List Bool) {Γ : Ctx} (σ : State C Γ) : Prop :=
  ∀ {R : RefTy} (i : Idx Γ (.mem R)), own.getD i.toNat false = true →
    ∀ r, TEnv.get i σ.env = some r → b ≤ r.id

theorem get_set_mem {H : HTy} {p : PrimTy} {R : RefTy} (v) : {Γ : Ctx} → (i : Idx Γ (.val p)) →
    (j : Idx Γ (.mem R)) → (e : TEnv C H Γ) → TEnv.get j (TEnv.set i v e) = TEnv.get j e
  | _, .here, .there _, _ => rfl
  | _, .there _, .here, _ => rfl
  | _, .there i, .there j, e => get_set_mem v i j e.2

theorem Marked.val {b : Nat} {own : List Bool} {Γ : Ctx} {σ : State C Γ} (h : Marked b own σ) {p : PrimTy}
    (v : p.Denote) : Marked b (false :: own) (σ.push (t := .val p) v)
  | _, .there i, hi, r, hr => h i hi r hr

end Solidity.SignatureMultisig

namespace Solidity.SignatureMultisig
variable {C : Contract}

/-- What a program with fresh writes leaves: the storage and every object below `b`. -/
structure Left (b : Nat) {Γ Δ : Ctx} (own : List Bool) (σ : State C Γ) (τ : State C Δ) (e : σ.H <+: τ.H) : Prop where
  storage : τ.storage = σ.storage
  tx : τ.tx = σ.tx
  keeps : Heap.KeepsBelow b e σ.heap τ.heap
  marked : Marked b own τ

theorem Marked.push {b : Nat} {own : List Bool} {Γ : Ctx} {σ : State C Γ} (h : Marked b own σ) {p : PrimTy}
    {v : p.Denote} : Marked b (false :: own) (σ.push (t := .val p) v)
  | _, .there i, hi, r, hr => h i hi r hr

theorem write_below {b : Nat} {Γ : Ctx} {σ : State C Γ} {T : Ty} (l : MLoc C Γ T) {n : Nat}
    (hn : locBase l = some n)
    (hm : ∀ (R : RefTy) (i : Idx Γ (.mem R)), i.toNat = n → ∀ r, TEnv.get i σ.env = some r → b ≤ r.id)
    {a : MAddr σ.H T} (ha : l.addrT σ = .ok a) {v : MVal σ.H T} {hp : Heap σ.H}
    (hw : σ.heap.writeAddr a v = some hp) : Heap.KeepsBelow b (List.prefix_refl σ.H) σ.heap hp := by
  match l, hn, ha with
  | .index ar (.var i _) j, hn, ha =>
    obtain ⟨r, hr, ha⟩ := tbind_ok_inv ha
    obtain ⟨k, hk, ha⟩ := tbind_ok_inv ha
    cases ha
    have hr : TEnv.get i σ.env = some r := by
      simp only [MPath.mvalT] at hr
      split at hr
      · rename_i e; cases hr; exact e
      · cases hr
    simp only [Heap.writeAddr, Heap.setIndex] at hw
    split at hw
    · cases hw
      exact fun {_} r' hr' => Heap.KeepsBelow.set _ r _ (hm _ i (Option.some.inj hn) r hr) r' hr'
    · cases hw

theorem left_decl {b : Nat} {Γ : Ctx} {p : PrimTy} {x : Var} {init : Option (Val C Γ p)} {own : List Bool}
    {σ : State C Γ} {o : Out C σ.H (.val p :: Γ)} (h : Stmt.run σ (.declLocal p x init) = .ok o)
    (hm : Marked b own σ) : Left b (false :: own) σ o.st o.ext := by
  cases init with
  | none => cases h; exact ⟨rfl, rfl, Heap.KeepsBelow.refl _, hm.push⟩
  | some e =>
    obtain ⟨v, -, rfl⟩ := decl_inv h
    exact ⟨rfl, rfl, Heap.KeepsBelow.refl _, hm.push⟩

theorem left_set {b : Nat} {Γ : Ctx} {p : PrimTy} {i : Idx Γ (.val p)} {e : Val C Γ p} {own : List Bool}
    {σ : State C Γ} {o : Out C σ.H Γ} (h : Stmt.run σ (.assignLocal i e) = .ok o)
    (hm : Marked b own σ) : Left b own σ o.st o.ext := by
  obtain ⟨v, -, rfl⟩ := set_inv h
  exact ⟨rfl, rfl, Heap.KeepsBelow.refl _, fun i hi r hr => hm i hi r ((get_set_mem v _ i σ.env).symm.trans hr)⟩

theorem left_new {b : Nat} {Γ : Ctx} {R : RefTy} {x : Var} {init : Option (MRhs C Γ R)} {hd hf} {own : List Bool}
    {σ : State C Γ} {o : Out C σ.H (.mem R :: Γ)} (h : Stmt.run σ (.declMem R x init hd hf) = .ok o)
    (hi : isNewArr init = true) (hb : b ≤ σ.H.length) (hm : Marked b own σ) :
    Left b (true :: own) σ o.st o.ext := by
  match init, hd, hi, h with
  | some (.newArr n hk), _, _, h =>
    cases (show _ = _ from h)
    have hg := SVal.own_copyStToM (newArrT R (n.evalT σ) hk) (RefTy.mapFree_of_newArrOk hk) σ.heap
    refine ⟨rfl, rfl, Heap.Keeps.keepsBelow (State.keeps_copyStToMG σ _ _), ?_⟩
    intro R i hi r hr
    cases i with
    | here => cases hr; exact Nat.le_trans hb hg.2
    | there i =>
      have hr := (TEnv.get_wk _ i _).symm.trans hr
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hr
      exact hm i hi r' hr'

theorem left_write {b : Nat} {Γ : Ctx} {T : Ty} {l : MLoc C Γ T} {r : MSrc C Γ T} {own : List Bool} {i : Nat}
    {σ : State C Γ} {o : Out C σ.H Γ} (h : Stmt.run σ (.assignMem l r) = .ok o) (hi : locBase l = some i)
    (ho : own.getD i false = true) (hm : Marked b own σ) : Left b own σ o.st o.ext := by
  obtain ⟨mv, hmv, h⟩ := tbind_ok_inv (show TRun.assignMem _ _ σ = _ from h)
  obtain ⟨ad, had, h⟩ := tbind_ok_inv h
  obtain ⟨hp, hhp, h⟩ := tbind_ok_inv h
  cases h
  exact ⟨rfl, rfl, write_below l hi (fun R j hj r hr => hm j (hj ▸ ho) r hr) had (TRes.ofOpt_ok hhp), hm⟩

theorem left_call {b : Nat} {Γ Γ' ps rs Γf : Ctx} {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {own own'' : List Bool} {σ : State C Γ} {o : Out C σ.H Γ'}
    (h : Stmt.run σ (.call f args ret body) = .ok o) (hret : isValRet ret = true)
    (hl : ∀ {τ : State C (rs ++ ps)} {o' : Out C τ.H Γf}, Prog.run τ body = .ok o' → b ≤ τ.H.length →
      Marked b [] τ → Left b own'' τ o'.st o'.ext)
    (hb : b ≤ σ.H.length) (hm : Marked b own σ) : Left b own σ o.st o.ext := by
  cases ret <;> try (cases hret; done)
  case val p x res =>
    obtain ⟨a, ha, h⟩ := tbind_ok_inv (show TRun.call args (.val p x res) body.ext body.runR σ = _ from h)
    obtain ⟨o₁, ho, h⟩ := tbind_ok_inv h
    have hl := hl (show Prog.run _ body = .ok o₁ from ho) hb (fun i hi => by simp at hi)
    cases h
    refine ⟨hl.storage, hl.tx, hl.keeps, fun i hi r hr => ?_⟩
    have hr : TEnv.get i (TEnv.wk (show σ.H <+: o₁.st.H from o₁.ext) _ σ.env) = some r := by
      cases res with
      | none => exact hr
      | some j => exact (get_set_mem _ j i _).symm.trans hr
    have hr := (TEnv.get_wk _ i _).symm.trans hr
    obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hr
    exact hm i hi r' hr'

mutual
theorem fresh_run {b : Nat} : {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') → {own own' : List Bool} →
    fresh own s = some own' → {σ : State C Γ} → {o : Out C σ.H Γ'} → Stmt.run σ s = .ok o →
    b ≤ σ.H.length → Marked b own σ → Left b own' σ o.st o.ext
  | _, _, s, own, own', hs, σ, o, h, hb, hm => by
    cases s
    case declLocal p x init => cases hs; exact left_decl h hm
    case assignLocal p i r => cases hs; exact left_set h hm
    case declMem R hf x init hd =>
      change (if isNewArr init then some (true :: own) else none) = _ at hs
      split at hs
      · rename_i hi; cases hs; exact left_new h hi hb hm
      · cases hs
    case assignMem T l r =>
      change (match locBase l with | some i => if own.getD i false then some own else none | none => none) = _ at hs
      split at hs
      · split at hs
        · rename_i i hi ho; cases hs; exact left_write h hi ho hm
        · cases hs
      · cases hs
    case call ps rs Γf f body args ret =>
      change (if isValRet ret then (freshP [] body).map fun _ => own else none) = _ at hs
      split at hs
      · rename_i hret
        obtain ⟨own'', hbody, rfl⟩ := Option.map_eq_some_iff.1 hs
        exact left_call h hret (freshP_run body hbody) hb hm
      · cases hs
    all_goals exact nomatch (show (none : Option (List Bool)) = some own' from hs)
theorem freshP_run {b : Nat} : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → {own own' : List Bool} →
    freshP own P = some own' → {σ : State C Γ} → {o : Out C σ.H Γ'} → Prog.run σ P = .ok o →
    b ≤ σ.H.length → Marked b own σ → Left b own' σ o.st o.ext
  | _, _, .nil, _, _, hs, _, _, h, _, hm => by
    cases hs; cases h; exact ⟨rfl, rfl, Heap.KeepsBelow.refl _, hm⟩
  | _, _, .cons s P, own, own', hs, σ, o, h, hb, hm => by
    simp only [freshP] at hs
    split at hs
    · rename_i own₁ hs₁
      change TRun.seq s.runR P.runR σ = .ok o at h
      unfold TRun.seq at h
      split at h
      · rename_i o₁ h₁
        obtain ⟨o₂, h₂, rfl⟩ := tmap_ok_inv h
        have l₁ := fresh_run s hs₁ (show Stmt.run σ s = _ from h₁) hb hm
        have l₂ := freshP_run P hs (show Prog.run o₁.st P = _ from h₂) (Nat.le_trans hb (List.IsPrefix.length_le o₁.ext)) l₁.marked
        exact ⟨l₂.storage.trans l₁.storage, l₂.tx.trans l₁.tx, Heap.KeepsBelow.trans l₁.keeps l₂.keeps, l₂.marked⟩
      · cases h
    · cases hs
end
end Solidity.SignatureMultisig
