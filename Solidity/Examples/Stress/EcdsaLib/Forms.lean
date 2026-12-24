import Solidity.Examples.Stress.EcdsaLib.Contract
import Solidity.Calculus.RunFrameOwn
import Solidity.Tools.Run

/-!
# EcdsaLib: both signature forms recover the same address

`forms`: from every state, `recoverCompact(d, r, vs)` and `recover(d, v, r, s)` have the same
outcome (the same halt, or the same address, storage, ledger and balance) when `s` is `vs`
without its top bit and `v` is 27 plus that bit. The proof runs both bodies up to the library's
`recover`, whose 208 statements it never opens.
-/

namespace Solidity.Examples.Stress.EcdsaLib
noncomputable section
abbrev W := PrimTy.uint.Denote
abbrev Words (n : Nat) : Ctx := List.replicate n (.val .uint)
/-- A word literal. -/
def U (z : Int) (h : PrimTy.uint.inRange z = true := by decide +kernel) : W := ⟨z, h⟩

/-! ## Runs, one statement at a time -/

variable {Γ Γ' ps Γf : Ctx} {σ : State EcdsaLib Γ} {x r : Var} {f : Name}

theorem run_step {Δ : Ctx} {s : Stmt EcdsaLib Γ Δ} {e : TEnv EcdsaLib σ.H Δ}
    (h : Stmt.run σ s = .ok ⟨σ.withEnv e, List.prefix_refl _⟩) (P : Prog EcdsaLib Δ Γ') :
    Prog.run σ (.cons s P) = Prog.run (σ.withEnv e) P := by
  rw [Prog.run_cons_ok h]
  exact (by cases Prog.run (σ.withEnv e) P <;> rfl)
theorem run_decl {p : PrimTy} {e : Val EcdsaLib Γ p} {v : p.Denote} (h : e.evalT σ = .ok v)
    (P : Prog EcdsaLib (.val p :: Γ) Γ') :
    Prog.run σ (.cons (.declLocal p x (some e)) P) = Prog.run (σ.push (t := .val p) v) P :=
  run_step (Δ := .val p :: Γ) (e := (v, σ.env)) (by
    show (Val.evalT σ e >>= _) = _
    rw [h]; rfl) P
theorem run_decl0 {p : PrimTy} (P : Prog EcdsaLib (.val p :: Γ) Γ') :
    Prog.run σ (.cons (.declLocal p x none) P) =
      Prog.run (σ.push (t := .val p) (PrimTy.dflt p)) P :=
  run_step (Δ := .val p :: Γ) (e := (PrimTy.dflt p, σ.env)) rfl P
theorem run_assign {p : PrimTy} {i : Idx Γ (.val p)} {e : Val EcdsaLib Γ p} {v : p.Denote}
    (h : e.evalT σ = .ok v) (P : Prog EcdsaLib Γ Γ') :
    Prog.run σ (.cons (.assignLocal i e) P) = Prog.run (σ.withEnv (TEnv.set i v σ.env)) P :=
  run_step (by
    show (Val.evalT σ e >>= _) = _
    rw [h]; rfl) P
theorem run_call {Γ₁ rs : Ctx} {args : Args EcdsaLib Γ ps} {ret : CallRet Γ rs Γ₁} {B : Prog EcdsaLib (rs ++ ps) Γf}
    {a : TEnv EcdsaLib σ.H ps} (h : args.evalT σ = .ok a) (P : Prog EcdsaLib Γ₁ Γ') :
    Prog.run σ (.cons (.call f args ret B) P) =
      (Prog.run (ret.enterT (σ.withEnv a)).st B).bind fun o =>
        (Prog.run (o.st.withEnv (ret.leaveT
            (TEnv.wk ((ret.enterT (σ.withEnv a)).ext.trans o.ext) Γ σ.env)
            (TEnv.take rs (TEnv.drop B.ext o.st.env)))) P).map
          fun o' => ⟨o'.st, ((ret.enterT (σ.withEnv a)).ext.trans o.ext).trans o'.ext⟩ := by
  show TRun.seq (TRun.call args ret B.ext B.runR) P.runR σ = _
  unfold TRun.seq TRun.call Prog.run
  rw [h]
  dsimp only [bind, Except.bind]
  cases B.runR (ret.enterT (σ.withEnv a)).st <;> rfl
theorem run_call_ok {Γ₁ rs : Ctx} {args : Args EcdsaLib Γ ps} {ret : CallRet Γ rs Γ₁} {B : Prog EcdsaLib (rs ++ ps) Γf}
    {a : TEnv EcdsaLib σ.H ps} (h : args.evalT σ = .ok a)
    {o : Out EcdsaLib (ret.enterT (σ.withEnv a)).st.H Γf}
    (hB : Prog.run (ret.enterT (σ.withEnv a)).st B = .ok o) {r : TEnv EcdsaLib o.st.H rs}
    (hr : TEnv.take rs (TEnv.drop B.ext o.st.env) = r) (P : Prog EcdsaLib Γ₁ Γ') :
    Prog.run σ (.cons (.call f args ret B) P) =
      (Prog.run (o.st.withEnv (ret.leaveT
          (TEnv.wk ((ret.enterT (σ.withEnv a)).ext.trans o.ext) Γ σ.env) r)) P).map
        fun o' => ⟨o'.st, ((ret.enterT (σ.withEnv a)).ext.trans o.ext).trans o'.ext⟩ := by
  subst hr
  rw [run_call h, hB]
  rfl
/-- A body that ends in a call whose result goes to the local `i`. -/
theorem run_tail {args : Args EcdsaLib Γ ps} {i : Idx Γ (.val .uint)} {B : Prog EcdsaLib (.val .uint :: ps) Γf}
    {a : TEnv EcdsaLib σ.H ps} (h : args.evalT σ = .ok a) :
    Prog.run σ (.cons (.call f args (.val .uint r (some i)) B) .nil) =
      (Prog.run (σ.withEnv (Δ := .val .uint :: ps) (PrimTy.dflt .uint, a)) B).map fun o =>
        ⟨o.st.withEnv (TEnv.set i (TEnv.drop B.ext o.st.env).1 (TEnv.wk o.ext Γ σ.env)), o.ext⟩ :=
  (run_call (rs := [.val .uint]) h .nil).trans (by
    change Except.bind (Prog.run (σ.withEnv (Δ := .val .uint :: ps) (PrimTy.dflt .uint, a)) B) _ = _
    cases Prog.run (σ.withEnv (Δ := .val .uint :: ps) (PrimTy.dflt .uint, a)) B <;> rfl)
theorem map_map {ε α β γ : Type} (x : Except ε α) (f : α → β) (g : β → γ) :
    Except.map g (Except.map f x) = Except.map (fun a => g (f a)) x := by cases x <;> rfl

/-! ## The word arithmetic of `unpack` -/

theorem ofInt_eq {z : Int} {w : W} (h : z = w.1) :
    (some z).bind PrimTy.uint.ofInt? = some w := by
  subst h
  show (if h : PrimTy.uint.inRange w.1 = true then some (⟨w.1, h⟩ : W) else none) = _
  rw [dif_pos w.2]; rfl
theorem word_bounds (w : W) : 0 ≤ w.1 ∧ w.1 < 2 ^ 256 := by
  have h := w.2
  simp only [PrimTy.inRange, decide_eq_true_eq] at h
  omega
theorem exists_word {z : Int} (h : 0 ≤ z ∧ z < 2 ^ 256) : ∃ w : W, w.1 = z :=
  ⟨⟨z, by simp only [PrimTy.inRange, decide_eq_true_eq]; omega⟩, rfl⟩
theorem exists_top (w : W) : ∃ t : W, t.1 = w.1 / 2 ^ 255 := by
  have hb := word_bounds w
  have hk : (0 : Int) ≤ 2 ^ 255 := by omega
  exact exists_word ⟨Int.ediv_nonneg hb.1 hk, Int.lt_of_le_of_lt (Int.ediv_le_self _ hb.1) hb.2⟩
variable {vs v s : W}
theorem shr_max : BinOp.evalT .shr (p := .uint) rfl (U 115792089237316195423570985008687907853269984665640564039457584007913129639935) (U 1) = some (U 57896044618658097711785492504343953926634992332820282019728792003956564819967) := by
  decide +kernel
theorem band_low (h : s.1 = vs.1 % 2 ^ 255) :
    BinOp.evalT .band (p := .uint) rfl vs (U 57896044618658097711785492504343953926634992332820282019728792003956564819967) = some s := by
  show (some (Semantics.uintBitwise (fun a b : Nat => a &&& b) vs.1 57896044618658097711785492504343953926634992332820282019728792003956564819967)).bind
    PrimTy.uint.ofInt? = _
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (word_bounds vs).1
  refine ofInt_eq ?_
  rw [hn] at h ⊢
  show ((n &&& 57896044618658097711785492504343953926634992332820282019728792003956564819967 : Nat) : Int) = _
  rw [show (n &&& 57896044618658097711785492504343953926634992332820282019728792003956564819967 : Nat) = n % 2 ^ 255 from Nat.and_two_pow_sub_one_eq_mod n 255]
  omega
theorem shr_top {t : W} (h : t.1 = vs.1 / 2 ^ 255) :
    BinOp.evalT .shr (p := .uint) rfl vs (U 255) = some t :=
  ofInt_eq (z := if (255 : Int) < 256 then vs.1 / 2 ^ (255 : Int).toNat
    else if vs.1 < 0 then -1 else 0) h.symm
theorem add_27 {t u : W} (h : u.1 = t.1 + 27) :
    BinOp.evalT .addW (p := .uint) rfl t (U 27) = some u := by
  refine ofInt_eq (z := (t.1 + 27) % Semantics.uintBound) ?_
  unfold Semantics.uintBound
  have := word_bounds u
  omega
theorem mod_256 {u : W} (h : u.1 < 256) : BinOp.evalT .mod (p := .uint) rfl u (U 256) = some u := by
  refine ofInt_eq (z := Int.tmod u.1 256) ?_
  rw [Int.tmod_eq_emod_of_nonneg (word_bounds u).1]
  have := word_bounds u
  omega

/-! ## The two functions -/

/-- The word in the local that `e` leaves on top, and what the run leaves to its caller. -/
def left {Δ : Ctx} {H : HTy} (e : Ext (.val .uint :: Γ) Δ) (o : Out EcdsaLib H Δ) :
    W × Storage EcdsaLib × Ledger × W :=
  ((TEnv.drop e o.st.env).1, o.st.storage, o.st.net, o.st.selfBalance)
/-- `recover(d, v, r, s)`, run from `σ`: how it halts, or its result and what it leaves. -/
def callRecover (σ : State EcdsaLib []) (d v r s : W) :=
  (Prog.run (σ.withEnv (Δ := Words 4) (s, r, v, d, ())) EcdsaLib.recover).map (left .refl)
/-- `recoverCompact(d, r, vs)`, run from `σ`. -/
def callCompact (σ : State EcdsaLib []) (d r vs : W) :=
  (Prog.run (σ.withEnv (Δ := Words 3) (vs, r, d, ())) EcdsaLib.recoverCompact).map (left .refl)
/-- `callee_of% P`: the body that the first call of the program `P` runs
(the call after `n` others). -/
elab "callee_of% " P:ident n:(num)? : term => do
  let mut e ← Lean.Meta.whnf (← Lean.Elab.Term.elabTerm P none)
  let mut n := (n.map (·.getNat)).getD 0
  while e.isAppOf ``Prog.cons do
    let s := e.appFn!.appArg!
    if s.isAppOf ``Stmt.call then
      if n == 0 then return s.appArg!
      n := n - 1
    e := e.appArg!
  throwError "no call"
def recoverBody := callee_of% EcdsaLib.recover
def compactBody := callee_of% EcdsaLib.recoverCompact
def recoverBody' := callee_of% compactBody 1
def unpackBody := callee_of% compactBody
theorem recoverBody_run (τ : State EcdsaLib (Words 5)) :
    Prog.run τ recoverBody' = Prog.run τ recoverBody := rfl
theorem unpack_run (τ : State EcdsaLib (Words 3)) {x h1 : W}
    (hx : TEnv.get (.there (.there .here)) τ.env = x)
    (hs : s.1 = x.1 % 2 ^ 255) (h1h : h1.1 = x.1 / 2 ^ 255)
    (hv : v.1 = h1.1 + 27) : ∃ e, Prog.run τ unpackBody = .ok ⟨τ.withEnv e, List.prefix_refl _⟩ ∧
      TEnv.drop (Prog.ext unpackBody) e = (s, v, τ.env.2.2) := by
  have hm : v.1 < 256 := by have := word_bounds x; omega
  unfold unpackBody
  rw [run_decl (v := U 115792089237316195423570985008687907853269984665640564039457584007913129639935) rfl]
  rw [run_decl (v := x) (by exact congrArg Except.ok hx)]
  rw [run_decl (v := s) ?hs]
  case hs =>
    show (TRes.ofOpt (BinOp.evalT .shr (p := .uint) rfl (U 115792089237316195423570985008687907853269984665640564039457584007913129639935) (U 1)) >>= fun y =>
      TRes.ofOpt (BinOp.evalT .band (p := .uint) rfl x y)) = _
    rw [shr_max]
    show TRes.ofOpt (BinOp.evalT .band (p := .uint) rfl x (U 57896044618658097711785492504343953926634992332820282019728792003956564819967)) = _
    rw [band_low hs]; rfl
  rw [run_assign (v := s) rfl]
  rw [run_decl (v := x) (by exact congrArg Except.ok hx)]
  rw [run_decl (v := v) ?hv]
  case hv =>
    show ((TRes.ofOpt (BinOp.evalT .shr (p := .uint) rfl x (U 255)) >>= fun y =>
      TRes.ofOpt (BinOp.evalT .addW (p := .uint) rfl y (U 27))) >>= fun y =>
      TRes.ofOpt (BinOp.evalT .mod (p := .uint) rfl y (U 256))) = _
    rw [shr_top h1h]
    show (TRes.ofOpt (BinOp.evalT .addW (p := .uint) rfl h1 (U 27)) >>= fun y =>
      TRes.ofOpt (BinOp.evalT .mod (p := .uint) rfl y (U 256))) = _
    rw [add_27 hv]
    show TRes.ofOpt (BinOp.evalT .mod (p := .uint) rfl v (U 256)) = _
    rw [mod_256 hm]; rfl
  rw [run_assign (v := v) rfl, Prog.run_nil]
  exact ⟨_, rfl, rfl⟩
/-- A function that returns what its only call returns. -/
theorem call_left {args : Args EcdsaLib (.val .uint :: Γ) ps} {B : Prog EcdsaLib (.val .uint :: ps) Γf}
    {a : TEnv EcdsaLib σ.H ps} (h : args.evalT (σ.push (t := .val .uint) (PrimTy.dflt .uint)) = .ok a) :
    (Prog.run σ (.cons (.declLocal .uint x none)
      (.cons (.call f args (.val .uint r (some .here)) B) .nil))).map (left .refl) =
      (Prog.run (σ.withEnv (Δ := .val .uint :: ps) (PrimTy.dflt .uint, a)) B).map (left B.ext) := by
  rw [run_decl0, run_tail h, map_map]
  rfl
/-- The end of the library's `recoverCompact`: `(v, s)` stored, then its call of `recover`. -/
theorem tail3 {ρ : State EcdsaLib (Words 8)} {i j : Idx (Words 8) (.val .uint)}
    {a b : Val EcdsaLib (Words 8) .uint} {x y : W}
    {args : Args EcdsaLib (Words 8) (Words 4)} {B : Prog EcdsaLib (Words 5) Γf}
    {w : TEnv EcdsaLib ρ.H (Words 4)} (h₁ : a.evalT ρ = .ok x)
    (h₂ : b.evalT (ρ.withEnv (TEnv.set i x ρ.env)) = .ok y)
    (h : args.evalT (ρ.withEnv (TEnv.set j y (TEnv.set i x ρ.env))) = .ok w) :
    (Prog.run ρ (.cons (.assignLocal i a) (.cons (.assignLocal j b)
      (.cons (.call f args (.val .uint r (some (.there (.there (.there (.there .here)))))) B)
        .nil)))).map (left (Γ := Words 3) compactBody.ext) =
      (Prog.run (ρ.withEnv (Δ := Words 5) (PrimTy.dflt .uint, w)) B).map
        (left (Γ := Words 4) B.ext) := by
  refine (congrArg _ ((run_assign h₁ _).trans ((run_assign h₂ _).trans (run_tail h)))).trans ?_
  rw [map_map]
  rfl
theorem left_congr {Δ : Ctx} {τ : State EcdsaLib ps} {e e' : Ext (.val .uint :: Γ) Δ}
    {x y : TRes (Out EcdsaLib τ.H Δ)} (h : x = y) : x.map (left e) = y.map (left e') := by
  rw [h, Subsingleton.elim e e']
theorem compact_run (τ : State EcdsaLib (Words 4)) {x h1 : W} (hx : τ.env.2.1 = x)
    (hs : s.1 = x.1 % 2 ^ 255) (h1h : h1.1 = x.1 / 2 ^ 255) (hv : v.1 = h1.1 + 27) :
    (Prog.run τ compactBody).map (left (Γ := Words 3) compactBody.ext) =
      (Prog.run (τ.withEnv (Δ := Words 5)
        (PrimTy.dflt .uint, s, τ.env.2.2.1, v, τ.env.2.2.2.1, ())) recoverBody).map
        (left (Γ := Words 4) recoverBody.ext) := by
  obtain ⟨e, he, hd⟩ := unpack_run (v := v) (s := s)
    ((τ.push (t := .val .uint) (PrimTy.dflt .uint)).push (t := .val .uint) (PrimTy.dflt .uint)
      |>.withEnv (Δ := Words 3) (PrimTy.dflt .uint, PrimTy.dflt .uint, τ.env.2.1, ())) (x := x) (h1 := h1) hx hs h1h hv
  refine (congrArg (Except.map (left compactBody.ext)) ((run_decl0 _).trans ((run_decl0 _).trans
    (run_call_ok (ps := Words 1) (rs := Words 2) (B := unpackBody) (r := (s, v, ())) (by rfl)
      (by exact he) (by exact congrArg (TEnv.take (Words 2)) hd) _)))).trans ?_
  refine (map_map _ _ _).trans ?_
  refine (tail3 (x := v) (y := s) (w := (s, τ.env.2.2.1, v, τ.env.2.2.2.1, ())) (B := recoverBody')
    (by rfl) (by rfl) (by rfl)).trans ?_
  exact left_congr (recoverBody_run _)
theorem callRecover_eq (σ : State EcdsaLib []) (d v r s : W) : callRecover σ d v r s =
    (Prog.run (σ.withEnv (Δ := Words 5) (PrimTy.dflt .uint, s, r, v, d, ())) recoverBody).map
      (left (Γ := Words 4) recoverBody.ext) :=
  call_left (ps := Words 4) (B := recoverBody) rfl
theorem callCompact_eq (σ : State EcdsaLib []) (d r vs : W) : callCompact σ d r vs =
    (Prog.run (σ.withEnv (Δ := Words 4) (PrimTy.dflt .uint, vs, r, d, ())) compactBody).map
      (left (Γ := Words 3) compactBody.ext) :=
  call_left (ps := Words 3) (B := compactBody) rfl
/-- **Both forms recover the same address.** -/
theorem forms (σ : State EcdsaLib []) (d r : W) {vs v s : W} (hs : s.1 = vs.1 % 2 ^ 255)
    (hv : v.1 = vs.1 / 2 ^ 255 + 27) : callCompact σ d r vs = callRecover σ d v r s := by
  obtain ⟨h1, hh⟩ := exists_top vs
  rw [callCompact_eq, callRecover_eq]
  exact compact_run (σ.withEnv (Δ := Words 4) (PrimTy.dflt .uint, vs, r, d, ())) rfl hs hh
    (by rw [hv, hh])

end
end Solidity.Examples.Stress.EcdsaLib
