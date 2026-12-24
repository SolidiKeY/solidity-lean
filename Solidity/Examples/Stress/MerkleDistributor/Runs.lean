import Solidity.Frontend.Testing
import Solidity.Calculus.RunFrameOwn
import Solidity.Calculus.SoundKit

/-!
# `MerkleDistributor`: the adapted contract, and inverting its runs

`Adapted.MerkleDistributor` is `MerkleDistributorTry.sol`: `MerkleDistributor.sol` with its three
token calls inside `try`, the form the frontend accepts, each `catch` reverting with the token's own
data (`sweep` declares `amount` before its `try`). Nothing else differs.

`view_ok` is `Prog.run_frameW` from bound `0`: a completed run of a program that writes no storage
keeps it. It covers the loop of `_verify`, whose body allocates and which the loop rule refuses.

The other `*_ok` lemmas read a successful typed run of one statement backwards: a guard's condition
was false, a called body ran from its arguments. They are for proofs about whole runs of `claim`;
no result of `MerkleDistributor.lean` uses them.
-/

solc_import "MerkleDistributorTry.ast.json" hash 0x7a63998163571898
  as Solidity.Examples.Stress.MerkleDistributor.Adapted.MerkleDistributor testing

namespace Solidity.Examples.Stress.MerkleDistributor

variable {C : Contract} {Γ Γ₁ Γ₂ : Ctx}

abbrev A := Adapted.MerkleDistributor

/-! ## Inverting a successful run -/

/-- `P`, then `Q`. -/
def app {Γ₁ Γ₂ : Ctx} : {Γ : Ctx} → Prog C Γ Γ₁ → Prog C Γ₁ Γ₂ → Prog C Γ Γ₂
  | _, .nil, Q => Q
  | _, .cons s P, Q => .cons s (app P Q)

theorem bind_ok {α β : Type} {x : TRes α} {f : α → TRes β} {b : β} (h : Except.bind x f = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := tbind_ok_inv h

theorem cons_ok {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} {σ : State C Γ} {τ : State C Γ₂}
    (h : Prog.runSt σ (.cons s P) = .ok τ) :
    ∃ ρ, Stmt.runSt σ s = .ok ρ ∧ Prog.runSt ρ P = .ok τ :=
  bind_ok ((Prog.runSt_cons σ s P).symm.trans h)

theorem app_ok : {Γ : Ctx} → (P : Prog C Γ Γ₁) → {Q : Prog C Γ₁ Γ₂} → {σ : State C Γ} →
    {τ : State C Γ₂} → Prog.runSt σ (app P Q) = .ok τ →
    ∃ ρ, Prog.runSt σ P = .ok ρ ∧ Prog.runSt ρ Q = .ok τ
  | _, .nil, _, _, _, h => ⟨_, rfl, h⟩
  | _, .cons s P, _, σ, _, h => by
    obtain ⟨ρ, h₁, h⟩ := cons_ok h
    obtain ⟨ρ', h₂, h⟩ := app_ok P h
    exact ⟨ρ', by rw [Prog.runSt_cons, h₁]; exact h₂, h⟩

/-- A declaration `T x = e;` that ran. -/
theorem decl_ok {p : PrimTy} {x : Var} {e : Val C Γ p} {P : Prog C (.val p :: Γ) Γ₁} {σ : State C Γ}
    {τ} (h : Prog.runSt σ (.cons (.declLocal p x (some e)) P) = .ok τ) :
    ∃ v, e.evalT σ = .ok v ∧ Prog.runSt (σ.push (t := .val p) v) P = .ok τ := by
  obtain ⟨ρ, h₁, h⟩ := cons_ok h
  rw [Stmt.runSt_declLocal] at h₁
  obtain ⟨v, hv, rfl⟩ := tmap_ok_inv h₁
  exact ⟨v, hv, h⟩

/-- A program that never completes: a branch that reverts. -/
def Halts (P : Prog C Γ Γ₁) : Prop := ∀ σ τ, Prog.runSt σ P ≠ .ok τ

theorem halts_revert : Halts (.cons .revert .nil : Prog C Γ Γ) := fun σ _ h => by
  rw [Prog.runSt_single] at h; cases h

theorem halts_decl {p : PrimTy} {x : Var} {e : Val C Γ p} :
    Halts (.cons (.declLocal p x (some e)) (.cons .revert .nil)) := fun _ _ h =>
  let ⟨_, _, h⟩ := decl_ok h; halts_revert _ _ h

/-- A guard `if (c) { … revert … }` passed: `c` was false and nothing changed. -/
theorem guard_ok {c : Val C Γ .bool} {P : Prog C Γ Γ₁} {Q : Prog C Γ Γ₂} {σ : State C Γ} {τ}
    (hP : Halts P) (h : Prog.runSt σ (.cons (.ite c P .nil) Q) = .ok τ) :
    c.evalT σ = .ok false ∧ Prog.runSt σ Q = .ok τ := by
  obtain ⟨ρ, h₁, h⟩ := cons_ok h
  rw [Stmt.runSt_ite] at h₁
  obtain ⟨v, hv, h₁⟩ := bind_ok h₁
  cases v with
  | true => obtain ⟨_, h₂, -⟩ := tmap_ok_inv h₁; exact absurd h₂ (hP _ _)
  | false => cases h₁; exact ⟨hv, h⟩

/-- An internal call that ran: its body ran from the arguments, and the caller's locals are back. -/
theorem call_ok {Γ' ps rs Γf : Ctx} {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {P : Prog C Γ' Γ₁} {σ : State C Γ} {τ : State C Γ₁}
    (h : Prog.runSt σ (.cons (.call f args ret body) P) = .ok τ) :
    ∃ a, ∃ o : Out C (ret.enterT (σ.withEnv a)).st.H Γf,
      args.evalT σ = .ok a ∧ Prog.runSt (ret.enterT (σ.withEnv a)).st body = .ok o.st ∧
      Prog.runSt (o.st.withEnv (ret.leaveT
        (TEnv.wk ((ret.enterT (σ.withEnv a)).ext.trans o.ext) Γ σ.env)
        (TEnv.take rs (TEnv.drop body.ext o.st.env)))) P = .ok τ := by
  obtain ⟨ρ, h₁, h⟩ := cons_ok h
  obtain ⟨o, h₂, rfl⟩ := tmap_ok_inv h₁
  obtain ⟨a, ha, h₃⟩ := bind_ok h₂
  obtain ⟨o', ho, h₄⟩ := bind_ok h₃
  cases h₄
  exact ⟨a, o', ha, congrArg (Except.map fun o : Out C _ _ => o.st) ho, h⟩

theorem read_ok {p : PrimTy} {l : Loc C Γ (.prim p)} {σ : State C Γ} {v : p.Denote}
    (h : (Val.read l).evalT σ = .ok v) :
    ∃ r, l.resolveT σ = .ok r ∧ (σ.storage.find r).map (·.view) = some v := by
  obtain ⟨r, hr, h⟩ := bind_ok h
  obtain ⟨s, hs, h⟩ := bind_ok h
  cases h
  exact ⟨r, hr, by rw [TRes.ofOpt_ok hs]; rfl⟩

/-- A strict operator that ran: both operands read, then the operator. -/
theorem bin_ok {σ : State C Γ} {p : PrimTy} (op : BinOp) {h : op.accepts p = true} {a b : Val C Γ p}
    {z : (op.ret p).Denote} (hs : ∀ x : p.Denote, op.shortT x = none)
    (H : (Val.binop op h rfl a b).evalT σ = .ok z) :
    ∃ x y, a.evalT σ = .ok x ∧ b.evalT σ = .ok y ∧ op.evalT h x y = some z := by
  obtain ⟨x, hx, H⟩ := bind_ok H
  rw [hs x] at H
  obtain ⟨y, hy, H⟩ := bind_ok H
  exact ⟨x, y, hx, hy, TRes.ofOpt_ok H⟩

/-! ## What a view-only program keeps (`Prog.run_frameW` from bound `0`) -/

theorem val_own {H : HTy} : (T : Ty) → (v : MVal H T) → MVal.Own 0 T v
  | .prim _, _ => trivial
  | .ref _, _ => Nat.zero_le _

theorem fields_own {H : HTy} : (fs : List (Name × Ty)) → (x : MFields H fs) → MFields.Own 0 fs x
  | [], _ => trivial
  | (_, T) :: fs, x => ⟨val_own T x.1, fields_own fs x.2⟩

theorem obj_own {H : HTy} : (R : RefTy) → (o : MObj H R) → MObj.Own 0 R o
  | .struct _, o => fields_own _ o
  | .array _, _ | .fixed _ _, _ => fun _ _ => val_own _ _
  | .mapping _ _, _ => trivial

/-- A completed view-only program keeps storage and every value local it does not assign. -/
theorem view_ok {P : Prog C Γ Γ₁} (hw : P.withinW .view = true) {σ : State C Γ} {τ}
    (h : Prog.runSt σ P = .ok τ) : τ.storage = σ.storage ∧
      ∀ {p : PrimTy} (i : Idx Γ (.val p)), (LTy.val p, i.toNat) ∉ P.writesAt 0 →
        TEnv.get (i.ext P.ext) τ.env = TEnv.get i σ.env := by
  obtain ⟨o, ho, rfl⟩ := tmap_ok_inv h
  obtain ⟨hg, ha, -, -⟩ := Prog.run_frameW P hw 0 0 ho (Nat.zero_le _) (fun _ _ _ => Nat.zero_le _)
    (fun _ _ => obj_own _ _)
  exact ⟨(hg.keepsSt (by decide)).1, fun i hi => by
    rw [TEnv.get_ext_drop]; exact ha _ i (Nat.zero_le _) hi⟩

theorem view_step {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} {σ : State C Γ} {τ}
    (hs : s.withinW .view = true) (h : Prog.runSt σ (.cons s P) = .ok τ) :
    ∃ ρ, ρ.storage = σ.storage ∧ Prog.runSt ρ P = .ok τ := by
  obtain ⟨ρ, h₁, h⟩ := cons_ok h
  exact ⟨ρ, (view_ok (P := .cons s .nil) (by simp [Prog.withinW, hs])
    ((Prog.runSt_single σ s).trans h₁)).1, h⟩

/-! ## A `try` whose catch passes the revert data on -/

/-- `catch (bytes memory r) { assembly { revert(add(r, 32), mload(r)) } }`. -/
abbrev bubble {ρ : Ctx} (c : ExtCall C Γ) (b : Binders ρ) (k : CatchKind) (z : Var)
    (d : List (RevPart C (.mem bytesR :: Γ))) : Prog C Γ Γ :=
  .cons (.catchData c b (ps := []) .nil .nil false k z (.cons (.revertData d) .nil)) .nil

theorem seq_ne {s : TStep C Γ Γ₁} {k : TStep C Γ₁ Γ₂} (hk : ∀ a o, k a ≠ .ok o) (a o) :
    TRun.seq s k a ≠ .ok o := by
  unfold TRun.seq
  split
  · exact fun h => let ⟨_, h, _⟩ := tmap_ok_inv h; hk _ _ h
  · nofun

theorem litWrites_ne {k : TStep C (.mem bytesR :: Γ) Γ₁} (hk : ∀ a o, k a ≠ .ok o) :
    (bs : List UInt8) → (n : Nat) → ∀ a o, TRun.litWritesT bs n k a ≠ .ok o
  | [], _ => hk
  | _ :: bs, n => by
    unfold TRun.litWritesT
    split
    · exact seq_ne (litWrites_ne hk bs (n + 1))
    · exact hk

theorem halts_bubble {ρ : Ctx} {c : ExtCall C Γ} {b : Binders ρ} {k : CatchKind} {z : Var}
    {d : List (RevPart C (.mem bytesR :: Γ))} : Halts (bubble c b k z d) := fun σ τ h => by
  rw [Prog.runSt_single] at h
  obtain ⟨o, h₀, -⟩ := tmap_ok_inv h
  obtain ⟨b, -, h₁⟩ := bind_ok h₀
  split at h₁
  · cases h₁
  obtain ⟨o', h₂, -⟩ := tmap_ok_inv h₁
  have hd : ∀ a o, TRun.seq (TRun.revertData d) TRun.nil a ≠ .ok o := fun a o h => by
    unfold TRun.seq at h
    split at h
    · next e => obtain ⟨_, _, h⟩ := bind_ok e; cases h
    · cases h
  unfold TRun.litBytesT at h₂
  split at h₂
  · exact seq_ne (litWrites_ne hd _ 0) _ _ h₂
  · exact seq_ne hd _ _ h₂

/-- Such a `try` that ran keeps storage, if its success branch does. -/
theorem try_ok {ρ ps Γf Γ₃ : Ctx} {sargs : Args C Γ ps} {sbody : Prog C (ρ ++ ps) Γf} {c c₁ c₂ c₃ : ExtCall C Γ} {b b₁ b₂ b₃ : Binders ρ}
    {ok : Prog C (ρ ++ Γ) Γ₁} {k₁ k₂ k₃ z₁ z₂ z₃ d₁ d₂ d₃} {P : Prog C Γ Γ₃} {σ : State C Γ} {τ}
    (hok : ok.withinW .view = true)
    (h : Prog.runSt σ (.cons (.tryCall c b ok (bubble c₁ b₁ k₁ z₁ d₁) .none (bubble c₂ b₂ k₂ z₂ d₂)
      (bubble c₃ b₃ k₃ z₃ d₃) sargs sbody false) P) = .ok τ) :
    ∃ ρ, ρ.storage = σ.storage ∧ Prog.runSt ρ P = .ok τ := by
  obtain ⟨ρ', h', h⟩ := cons_ok h
  refine ⟨ρ', ?_, h⟩
  obtain ⟨o, h₀, rfl⟩ := tmap_ok_inv h'
  have run {Δ Δ' : Ctx} {P : Prog C Δ Δ'} {a : State C Δ} {o : Out C a.H Δ'}
      (e : P.runR a = .ok o) : Prog.runSt a P = .ok o.st :=
    congrArg (Except.map fun o : Out C a.H Δ' => o.st) e
  change TRun.tryCall c b ok.ext ok.runR _ (bubble c₁ b₁ k₁ z₁ d₁).runR .none _
    (bubble c₂ b₂ k₂ z₂ d₂).runR _ (bubble c₃ b₃ k₃ z₃ d₃).runR sargs sbody.ext sbody.runR false σ = _ at h₀
  unfold TRun.tryCall at h₀
  split at h₀
  · cases h₀
  rw [if_neg (by simp)] at h₀
  split at h₀
  · cases h₀
  · obtain ⟨⟨r, _⟩, _, h⟩ := bind_ok h₀
    obtain ⟨o', h₁, rfl⟩ := tmap_ok_inv h
    exact (view_ok hok (run h₁)).1
  all_goals
    obtain ⟨o', h, -⟩ := tmap_ok_inv h₀
    exact absurd (run h) (halts_bubble _ _)

end Solidity.Examples.Stress.MerkleDistributor
