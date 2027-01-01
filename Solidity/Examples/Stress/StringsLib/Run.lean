import Solidity.Calculus.MemSwap
import Solidity.Examples.Stress.StringsLib.Digits
import Solidity.Examples.Stress.StringsLib.Words
import Solidity.Examples.SumInvariants.FeeOnTransfer
import Solidity.Theory.Typed.Mem

/-!
# StringsLib: runs of the statements that build a string

Rules for `Runs` (`Examples/SumInvariants/FeeOnTransfer.lean`: the step returns, in a state with
a property) at the statements the string loops are made of: a loop along given states, `new bytes`,
a byte written, a string variable bound to a string, and a call.
-/

namespace Solidity.StringsLib
export Examples.SumInvariants.FeeOnTransfer (Runs runs_seq runs_nil runs_none)
export Examples.TotalSpecs.SliceCopy (ofInt?_nat)
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ}

/-- An arithmetic operator on `uint`, its checks decided. -/
abbrev bin (o : BinOp) (a b : Val C Γ .uint) (h : o.accepts .uint = true := by rfl)
    (hq : o.ret .uint = .uint := by rfl) : Val C Γ .uint := .binop o h hq a b

/-- The words of a `bytes` object. -/
def wordsAt {H : HTy} (hp : Heap H) (r : HRef H bytesR) : List PrimTy.uint.Denote :=
  MObj.elems .dyn (hp.get r)

theorem wordsAt_lt {H : HTy} (hp : Heap H) (r : HRef H bytesR) : (wordsAt hp r).length < 2 ^ 256 :=
  hp.len_dyn_lt r

/-- A new object holds the words it was made of. -/
theorem wordsAt_new {H : HTy} (hp : Heap H) (w : List PrimTy.uint.Denote) (hw : w.length < 2 ^ 256) :
    wordsAt (hp.alloc (wordsObj H w hw)).1 (hp.alloc (wordsObj H w hw)).2 = w := by
  rw [wordsAt, Heap.get_alloc_self, MObj.elems_wk_prim, MObj.elems_dyn]

theorem run_seq {s : TStep C Γ Δ} {P : TStep C Δ Ξ} {Q : State C Ξ → Prop}
    (h : Runs σ s fun τ => Runs τ P Q) : Runs σ (TRun.seq s P) Q := runs_seq.2 h

/-- Wrapping leaves a word. -/
theorem wrap_U {z : Int} {n : Nat} (e : z = n) (hn : n < 2 ^ 256) : z % Semantics.uintBound = n := by
  subst e; exact Int.emod_eq_of_lt (Int.natCast_nonneg n) (Int.ofNat_lt.2 hn)

theorem run_mono {P : TStep C Γ Δ} {Q R : State C Δ → Prop} (h : Runs σ P Q) (hQ : ∀ τ, Q τ → R τ) :
    Runs σ P R := h.imp fun _ h => ⟨h.1, hQ _ h.2⟩

theorem run_decl {p : PrimTy} {v : Val C Γ p} {w : p.Denote} {Q} (h : v.evalT σ = .ok w)
    (hQ : Q (σ.push (t := .val p) w)) : Runs σ (TRun.declLocal p (some v)) Q :=
  ⟨⟨σ.push (t := .val p) w, List.prefix_refl _⟩, by simp only [TRun.declLocal, h]; rfl, hQ⟩

theorem run_set {p : PrimTy} {i : Idx Γ (.val p)} {v : Val C Γ p} {w : p.Denote} {Q}
    (h : v.evalT σ = .ok w) (hQ : Q (σ.setLocal i w)) : Runs σ (TRun.assignLocal i v) Q :=
  ⟨⟨σ.setLocal i w, List.prefix_refl _⟩, by simp only [TRun.assignLocal, h]; rfl, hQ⟩

/-- `x op= v;` on a `uint` local. -/
theorem run_opSet {op : BinOp} {i : Idx Γ (.val .uint)} {v : Val C Γ .uint} {x y n : Nat} {z : Int} {Q}
    (hi : TEnv.get i σ.env = U x) (h : v.evalT σ = .ok (U y))
    (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (hz : op.arithInt x y = some z) (e : z = n) (hn : n < 2 ^ 256)
    (hQ : Q (σ.setLocal i (U n))) : Runs σ (TRun.opAssign op (.local i) v) Q := by
  have hc : compoundT op .uint (PrimTy.key (TEnv.get i σ.env)) (PrimTy.key (U y)) = some (U n) := by
    rw [hi, compoundT]
    show (op.arithInt (U x).1 (U y).1).bind _ = _
    rw [uintOfNat_val hx, uintOfNat_val hy, hz, Option.bind_some, ofInt?_nat e hn]
  refine ⟨⟨σ.setLocal i (U n), List.prefix_refl _⟩, ?_, hQ⟩
  simp only [TRun.opAssign, h, bind, Except.bind, OpLoc.storeT, hc, TRes.ofOpt, pure, Except.pure]

/-- A loop along the states `f 0, …, f K`: its condition holds before `K` and fails there. -/
theorem run_loop {c : Val C Γ .bool} {h : Ext Γ Δ} {body : TStep C Γ Δ} {Q} (f : Nat → State C Γ) (K : Nat)
    (h0 : σ = f 0) (hc : ∀ k, k < K → c.evalT (f k) = .ok (true : Bool)) (hK : c.evalT (f K) = .ok (false : Bool))
    (hb : ∀ k, k < K → Runs (f k) body fun τ => τ.drop h = f (k + 1)) (hQ : Q (f K)) :
    Runs σ (TRun.loop c h body) Q := by
  subst h0
  have go : ∀ m j (o : Out C (f 0).H Γ), j + m = K → o.st = f j → ∃ o' : Out C (f 0).H Γ, o'.st = f K ∧
      TLoop.iterN (fun o : Out C (f 0).H Γ => (body o.st).map fun o' => ⟨o'.st.drop h, o.ext.trans o'.ext⟩)
        (fun o => c.evalT o.st) (m + 1) o = .inr (.ok o') := by
    intro m
    induction m with
    | zero =>
      intro j o hj ho
      obtain rfl : j = K := hj
      exact ⟨o, ho, by simp only [TLoop.iterN, TLoop.step, ho, hK]⟩
    | succ m ih =>
      intro j o hj ho
      have h1 := hb j (by omega)
      rw [← ho] at h1
      obtain ⟨o2, h2, h1⟩ := h1
      obtain ⟨o', h3, h4⟩ := ih (j + 1) ⟨o2.st.drop h, o.ext.trans o2.ext⟩ (by omega) h1
      refine ⟨o', h3, ?_⟩
      rw [TLoop.iterN]
      simp only [TLoop.step, ho, hc j (by omega)]
      rw [h2]
      exact h4
  obtain ⟨o, h1, h2⟩ := go K 0 ⟨f 0, List.prefix_refl _⟩ (Nat.zero_add K) rfl
  exact ⟨o, TLoop.run_of_iterN h2, h1 ▸ hQ⟩

theorem write_run {τ : State C Γ} {i : Idx Γ (.mem bytesR)} {r : HRef τ.H bytesR} {k v : Val C Γ .uint}
    {m : Nat} {c : PrimTy.uint.Denote} (hr : TEnv.get i τ.env = some r) (hk : k.evalT τ = .ok (U m))
    (hv : v.evalT τ = .ok c) (hm : m < (wordsAt τ.heap r).length) :
    TRun.assignMem (.index .dyn (.var i rfl) k) (.val v) τ =
      .ok ⟨τ.withHeap (τ.heap.set r (MObj.setElem .dyn (τ.heap.get r) m c)), List.prefix_refl _⟩ := by
  have hr' : (MPath.var i rfl : MPath C Γ (.ref bytesR)).mvalT τ = .ok r := by
    simp only [MPath.mvalT, hr]
  have hm' := Nat.lt_trans hm (wordsAt_lt _ r)
  simp only [TRun.assignMem, MSrc.mvalT, hv, MLoc.addrT, hr', hk, bind, Except.bind, pure, Except.pure,
    Heap.writeAddr, Heap.setIndex, U_toNat hm', TRes.ofOpt]
  rw [if_pos (show m < (MObj.elems .dyn (τ.heap.get r)).length from hm)]

/-- A byte of the object allocated last is written: it holds the list with that byte set. -/
theorem run_write {τ : State C Γ} {w : List PrimTy.uint.Denote} {hw : w.length < 2 ^ 256}
    {ρ : TEnv C (τ.H ++ [bytesR]) Δ} {i : Idx Δ (.mem bytesR)} {k v : Val C Δ .uint} {m : Nat}
    {c : PrimTy.uint.Denote} {Q : State C Δ → Prop}
    (hr : TEnv.get i ρ = some (τ.heap.alloc (wordsObj τ.H w hw)).2)
    (hk : k.evalT ((τ.allocPush (wordsObj τ.H w hw)).withEnv ρ) = .ok (U m))
    (hv : v.evalT ((τ.allocPush (wordsObj τ.H w hw)).withEnv ρ) = .ok c) (hm : m < w.length)
    (hQ : ∀ hw', Q ((τ.allocPush (wordsObj τ.H (w.set m c) hw')).withEnv ρ)) :
    Runs ((τ.allocPush (wordsObj τ.H w hw)).withEnv ρ) (TRun.assignMem (.index .dyn (.var i rfl) k) (.val v)) Q := by
  have hw' : (w.set m c).length < 2 ^ 256 := by rw [List.length_set]; exact hw
  have hl : m < (wordsAt (τ.heap.alloc (wordsObj τ.H w hw)).1 (τ.heap.alloc (wordsObj τ.H w hw)).2).length :=
    Nat.lt_of_lt_of_eq hm (congrArg List.length (wordsAt_new τ.heap w hw)).symm
  have hs : MObj.setElem .dyn (wordsObj τ.H w hw) m c = wordsObj τ.H (w.set m c) hw' := MObj.setElem_dyn ..
  have e : ((τ.heap.alloc (wordsObj τ.H w hw)).1.set (τ.heap.alloc (wordsObj τ.H w hw)).2
      (MObj.setElem .dyn ((τ.heap.alloc (wordsObj τ.H w hw)).1.get (τ.heap.alloc (wordsObj τ.H w hw)).2) m c)) =
      (τ.heap.alloc (wordsObj τ.H (w.set m c) hw')).1 := by
    rw [Heap.get_alloc_self, MObj.setElem_wk_bytes, Heap.set_alloc_self, hs]
  exact ⟨_, write_run hr hk hv hl,
    (congrArg (fun h => Q (((τ.allocPush (wordsObj τ.H w hw)).withEnv ρ).withHeap h)) e).mpr (hQ hw')⟩

theorem run_newBytes {i : Idx Γ (.val .uint)} {n : Nat} {h hm} {Q} (hn : n < 2 ^ 256)
    (hi : TEnv.get i σ.env = U n)
    (hQ : ∀ hw, Q (σ.allocPush (wordsObj σ.H (List.replicate n (U 0)) hw))) :
    Runs σ (TRun.declMem bytesR (some (.newArr (.local i) h)) hm) Q := by
  have hz : ∀ l (h : l = List.replicate n (U 0)) hl, wordsObj σ.H l hl =
      wordsObj σ.H (List.replicate n (U 0)) (h ▸ hl) := by rintro _ rfl _; rfl
  have hd : PrimTy.dflt .uint = U 0 := Subtype.ext (uintOfNat_val (by decide)).symm
  have e : Simple.evalT σ (.local i : Simple C Γ .uint) =
      Simple.evalT σ (.lit (n : Int) (PrimTy.inRange_uint_of_lt hn)) := by
    show TEnv.get i σ.env = _
    rw [hi]; exact Subtype.ext (uintOfNat_val hn)
  refine ⟨⟨σ.allocPush (zerosObj σ.H n hn), List.prefix_append _ _⟩, ?_, 
    (congrArg (fun o => Q (σ.allocPush o)) (hz _ (by rw [hd]) _)).mpr (hQ _)⟩
  rw [← TRun.declMem_newArr_bytes σ n hn]
  exact congrArg (fun u => (.ok ⟨(σ.copyStToMG (newArrT bytesR u h) hm).st.push (t := .mem bytesR)
    (some (σ.copyStToMG (newArrT bytesR u h) hm).val), (σ.copyStToMG (newArrT bytesR u h) hm).ext⟩ :
      TRes (Out C σ.H (.mem bytesR :: Γ)))) e

/-- A string variable is bound to the string of another. -/
theorem run_rebind {i j : Idx Γ (.mem bytesR)} {r : HRef σ.H bytesR} {h} {Q : State C Γ → Prop}
    (hr : TEnv.get j σ.env = some r) (hQ : Q (σ.setLocal (t := .mem bytesR) i (some r))) :
    Runs σ (TRun.rebindMem i (.alias (.var j h))) Q := by
  refine ⟨⟨σ.setLocal (t := .mem bytesR) i (some r), List.prefix_refl _⟩, ?_, hQ⟩
  have h1 : (MPath.var j h : MPath C Γ (.ref bytesR)).mvalT σ = .ok r := by simp only [MPath.mvalT, hr]
  simp only [TRun.rebindMem, MRhs.evalT, h1]
  rfl

/-- A call: its body run in the frame it enters, then left. -/
theorem run_call {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ} {ext : Ext (rs ++ ps) Γf}
    {body : TStep C (rs ++ ps) Γf} {Q : State C Δ → Prop} {a : TEnv C σ.H ps} (ha : args.evalT σ = .ok a)
    (h : Runs (ret.enterT (σ.withEnv a)).st body fun τ => ∀ e : σ.H <+: τ.H,
      Q (τ.withEnv (ret.leaveT (TEnv.wk e Γ σ.env) (TEnv.take rs (TEnv.drop ext τ.env))))) :
    Runs σ (TRun.call args ret ext body) Q := by
  obtain ⟨o, h1, h2⟩ := h
  have hx := (ret.enterT (σ.withEnv a)).ext.trans o.ext
  refine ⟨⟨o.st.withEnv (ret.leaveT (TEnv.wk hx Γ σ.env) (TEnv.take rs (TEnv.drop ext o.st.env))), hx⟩, ?_, h2 hx⟩
  unfold TRun.call; rw [ha]
  simp only [bind, Except.bind, h1, pure, Except.pure]

/-- `i` is bound to a string that holds the words `w`. -/
def Holds (i : Idx Γ (.mem bytesR)) (w : List PrimTy.uint.Denote) (σ : State C Γ) : Prop :=
  ∃ r, TEnv.get i σ.env = some r ∧ wordsAt σ.heap r = w

/-- `i = f(args);`, as the import writes it: the string `f` returns is bound to `i`. -/
theorem run_result {ps Γf : Ctx} {args : Args C Γ ps} {y : Var} {ext : Ext (.mem bytesR :: ps) Γf}
    {body : TStep C (.mem bytesR :: ps) Γf} {i : Idx Γ (.mem bytesR)} {w : List PrimTy.uint.Denote} {a : TEnv C σ.H ps}
    {hd hm h} (ha : args.evalT σ = .ok a)
    (hb : Runs ((CallRet.mem bytesR y hd hm : CallRet Γ _ _).enterT (σ.withEnv a)).st body fun τ =>
      Holds .here w (τ.drop ext)) :
    Runs σ (TRun.seq (TRun.call args (.mem bytesR y hd hm) ext body)
      (TRun.seq (TRun.rebindMem (.there i) (.alias (.var .here h))) TRun.nil)) (Holds (.there i) w) := by
  refine run_seq (run_call ha (run_mono hb ?_))
  rintro τ ⟨r, h1, h2⟩ _
  refine run_seq ?_
  refine run_rebind h1 (runs_nil.2 ⟨r, ?_, h2⟩)
  exact TEnv.get_set (t := .mem bytesR) i _ _

end Solidity.StringsLib
