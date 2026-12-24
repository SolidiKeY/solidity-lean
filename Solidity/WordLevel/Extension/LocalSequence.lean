import Solidity.WordLevel.Extension.LocalArithmetic

/-!
Straight-line sequences of the local assignments of `LocalArithmetic`: `x = y op z` for the
operators of `Evm.binInFrag` other than `&&` and `||`, and the signed `x = -y`. The typed run,
the word run and the EVM code of a sequence are folds of the single steps, and agree from
related states.
-/

namespace Solidity.WordLevel

variable {C : Contract} {H : HTy} {Γ : Ctx}

/-- One assignment between typed locals; operands may alias the destination. -/
inductive LocalStep (Γ : Ctx) where
  | bin {p : PrimTy} {op : BinOp} (hop : Evm.binInFrag op p = true) (hand : op ≠ .and)
      (hor : op ≠ .or) (hacc : op.accepts p = true) (dst : Idx Γ (.val (op.ret p)))
      (lhs rhs : Idx Γ (.val p))
  | neg (dst src : Idx Γ (.val .int))

namespace LocalStep

/-- The position of the local the step writes. -/
def dst : LocalStep Γ → Nat
  | .bin _ _ _ _ d _ _ => d.toNat
  | .neg d _ => d.toNat

/-- The memory cell the step writes. -/
def cell (base : Nat) : LocalStep Γ → Nat
  | .bin _ _ _ _ d _ _ => Evm.lvl base d
  | .neg d _ => Evm.lvl base d

def typedRun (env : TEnv C H Γ) : LocalStep Γ → Option (TEnv C H Γ)
  | .bin (op := op) _ _ _ hacc d l r =>
    (op.evalT hacc (TEnv.get l env) (TEnv.get r env)).map fun v => TEnv.set d v env
  | .neg d s => (UnOp.neg.evalT rfl (TEnv.get s env)).map fun v => TEnv.set d v env

def wordRun (base : Nat) (ws : WState) : LocalStep Γ → Option WState
  | .bin (p := p) (op := op) _ _ _ hacc d l r =>
    runLocalBin p op hacc (Evm.lvl base d) (Evm.lvl base l) (Evm.lvl base r) ws
  | .neg d s => runLocalNeg (Evm.lvl base d) (Evm.lvl base s) ws

def code (base : Nat) : LocalStep Γ → List Evm.Instr
  | .bin (p := p) (op := op) _ _ _ _ d l r =>
    localBinCode p op (Evm.lvl base d) (Evm.lvl base l) (Evm.lvl base r)
  | .neg d s => localNegCode (Evm.lvl base d) (Evm.lvl base s)

/-- `local_bin_assign` and `local_neg_assign`, for either kind of step. -/
theorem assign {base : Nat} {env : TEnv C H Γ} {ws : WState} {m : Evm.Machine}
    (hl : LocalRel base env ws) (hm : SimB ws m) (s : LocalStep Γ) :
    match s.typedRun env with
    | none => s.wordRun base ws = none ∧ Evm.run (s.code base) m = .revert
    | some env' => ∃ ws' m', s.wordRun base ws = some ws' ∧
        Evm.run (s.code base) m = .ok m' 0 ∧ Assigned base env' (s.cell base) ws ws' m m' := by
  cases s with
  | bin hop hand hor hacc d l r =>
    have h := local_bin_assign hl hm hop hand hor hacc d l r
    simp only [typedRun]
    split at h <;> rename_i hv <;> simp only [hv] <;> exact h
  | neg d r =>
    have h := local_neg_assign hl hm d r
    simp only [typedRun]
    split at h <;> rename_i hv <;> simp only [hv] <;> exact h

theorem typedRun_frame {env env' : TEnv C H Γ} {s : LocalStep Γ} (h : s.typedRun env = some env')
    {t : LTy} (i : Idx Γ t) (hi : s.dst ≠ i.toNat) : TEnv.get i env' = TEnv.get i env := by
  cases s <;> obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp h <;>
    exact TEnv.get_set_ne _ i v env hi

end LocalStep

/-- A straight-line program over the locals of `Γ`. -/
abbrev LocalSeq (Γ : Ctx) := List (LocalStep Γ)

namespace LocalSeq

def typedRun (prog : LocalSeq Γ) (env : TEnv C H Γ) : Option (TEnv C H Γ) :=
  prog.foldlM LocalStep.typedRun env

def wordRun (base : Nat) (prog : LocalSeq Γ) (ws : WState) : Option WState :=
  prog.foldlM (LocalStep.wordRun base) ws

def code (base : Nat) (prog : LocalSeq Γ) : List Evm.Instr :=
  prog.flatMap (LocalStep.code base)

/-- What a completed program leaves: related locals, the physical storage, the EVM store and
the EVM stack unchanged, and every cell that no step writes unchanged. -/
abbrev Ran (base : Nat) (prog : LocalSeq Γ) (env' : TEnv C H Γ) (ws ws' : WState)
    (m m' : Evm.Machine) : Prop :=
  LocalRel base env' ws' ∧ SimB ws' m' ∧ ws'.phys = ws.phys ∧ m'.store = m.store ∧
    m'.stack = m.stack ∧ ∀ x, (∀ s ∈ prog, x ≠ s.cell base) →
      ws'.locals x = ws.locals x ∧ m'.mem x = m.mem x

/-- From related states the typed run decides both executions: they fail and revert when it
fails, and otherwise end related to its result. -/
theorem simulates {base : Nat} (prog : LocalSeq Γ) {env : TEnv C H Γ} {ws : WState}
    {m : Evm.Machine} (hl : LocalRel base env ws) (hm : SimB ws m) :
    match prog.typedRun env with
    | none => prog.wordRun base ws = none ∧ Evm.run (prog.code base) m = .revert
    | some env' => ∃ ws' m', prog.wordRun base ws = some ws' ∧
        Evm.run (prog.code base) m = .ok m' 0 ∧ Ran base prog env' ws ws' m m' := by
  induction prog generalizing env ws m with
  | nil => exact ⟨ws, m, rfl, rfl, hl, hm, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | cons s prog ih =>
    have h := s.assign hl hm
    simp only [typedRun, wordRun, code, List.foldlM_cons, List.flatMap_cons] at ih ⊢
    cases hs : s.typedRun env with
    | none =>
      simp only [hs] at h
      simp only [h.1]
      exact ⟨rfl, Evm.run_append_revert h.2⟩
    | some env₁ =>
      simp only [hs] at h
      obtain ⟨ws₁, m₁, hw, he, hl₁, hm₁, hp, hst, hsk, hf⟩ := h
      have h₂ := ih hl₁ hm₁
      simp only [hw, Evm.run_append_ok he, Option.bind_eq_bind, Option.bind_some]
      split at h₂
      · exact h₂
      · obtain ⟨ws₂, m₂, hw₂, he₂, hl₂, hm₂, hp₂, hst₂, hsk₂, hf₂⟩ := h₂
        refine ⟨ws₂, m₂, hw₂, he₂, hl₂, hm₂, hp₂.trans hp, hst₂.trans hst, hsk₂.trans hsk,
          fun x hx => ?_⟩
        have h₁ := hf x (hx s List.mem_cons_self)
        have h₃ := hf₂ x fun s' hs' => hx s' (List.mem_cons_of_mem _ hs')
        exact ⟨h₃.1.trans h₁.1, h₃.2.trans h₁.2⟩

/-- From related states either all three executions end with related locals, or the typed and
word runs fail and the EVM code reverts. -/
theorem all_or_revert {base : Nat} (prog : LocalSeq Γ) {env : TEnv C H Γ} {ws : WState}
    {m : Evm.Machine} (hl : LocalRel base env ws) (hm : SimB ws m) :
    (∃ env' ws' m', prog.typedRun env = some env' ∧ prog.wordRun base ws = some ws' ∧
      Evm.run (prog.code base) m = .ok m' 0 ∧ Ran base prog env' ws ws' m m') ∨
    (prog.typedRun env = none ∧ prog.wordRun base ws = none ∧
      Evm.run (prog.code base) m = .revert) := by
  have h := prog.simulates hl hm
  split at h <;> rename_i ht
  · exact .inr ⟨ht, h⟩
  · exact .inl ⟨_, h.choose, h.choose_spec.choose, ht, h.choose_spec.choose_spec⟩

/-- A typed local, of any type, that no step writes keeps its value. -/
theorem typedRun_frame {prog : LocalSeq Γ} {env env' : TEnv C H Γ}
    (h : prog.typedRun env = some env') {t : LTy} (i : Idx Γ t)
    (hi : ∀ s ∈ prog, s.dst ≠ i.toNat) : TEnv.get i env' = TEnv.get i env := by
  induction prog generalizing env with
  | nil => cases h; rfl
  | cons s prog ih =>
    simp only [typedRun, List.foldlM_cons] at h
    obtain ⟨env₁, hs, ht⟩ := Option.bind_eq_some_iff.mp h
    exact (ih ht fun s' hs' => hi s' (List.mem_cons_of_mem _ hs')).trans
      (LocalStep.typedRun_frame hs i (hi s List.mem_cons_self))

/-! Running two programs in sequence is running their concatenation. -/

theorem typedRun_append (a b : LocalSeq Γ) (env : TEnv C H Γ) :
    typedRun (a ++ b) env = (a.typedRun env).bind b.typedRun := List.foldlM_append

theorem wordRun_append (base : Nat) (a b : LocalSeq Γ) (ws : WState) :
    wordRun base (a ++ b) ws = (a.wordRun base ws).bind (b.wordRun base) := List.foldlM_append

theorem code_append (base : Nat) (a b : LocalSeq Γ) :
    code base (a ++ b) = a.code base ++ b.code base := List.flatMap_append

/-- On any machine; a jump pending after `a` would skip into the code of `b`. -/
theorem code_append_run (base : Nat) (a b : LocalSeq Γ) (m : Evm.Machine) :
    Evm.run (code base (a ++ b)) m =
      (Evm.run (a.code base) m).bind fun m' k => Evm.exec (b.code base) k m' := by
  rw [code_append]; exact Evm.exec_append _ _ 0 m

end LocalSeq
end Solidity.WordLevel
