import Solidity.Backend.CompilerTotalWideStructuralCoreOperands
import Solidity.Backend.CompilerTotalWideStructuralMemorySyntax
import Solidity.Evm.MemoryCompile

/-! Exact finite-memory value recognition, preserving arbitrary source alias knowledge. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Backend.AbiWorld.PublicCompilerTotal (binInFrag_of unInFrag_of)
variable {C : Contract} {Γ : Ctx} {K : AliasEnv}

/-- The returned value certificate reconstructs independent source syntax. -/
theorem finiteMemoryValSyntax_of_cert {b : Nat} {p : PrimTy} {v : Val C Γ p}
    {code : List Evm.Instr}
    (h : Evm.Memory.ValFrag b (AliasEnv.toFrag Γ K) v code) : FiniteMemoryValSyntax K v := by
  induction h with
  | core e he => exact .core (coreValSyntax_of e he)
  | read src hm i index hi ih => exact .readArray (.local src hm) ih
  | length src hm => exact .length rfl (.local src hm)
  | field src hm hf => exact .field _ hf (.local src hm)
  | pathRead src pointer hp i index hi ih => exact .readArray (pointerSyntax_of_cert hp) ih
  | pathLength src pointer hp => exact .length rfl (pointerSyntax_of_cert hp)
  | pathField src hf pointer hp => exact .field _ hf (pointerSyntax_of_cert hp)
  | binary op hop hacc x y left right hx hy ihx ihy => exact .binop op hacc rfl ihx ihy
  | unary op hop hacc x code hx ih => exact .unop op hacc rfl ih
  | conditional c x y cond left right hc hx hy ihc ihx ihy => exact .ternary ihc ihx ihy

/-- The memory selector also accepts every core value, including recursive operators. -/
theorem CoreValSyntax.memory_accepts (b : Nat) : {p : PrimTy} → (v : Val C Γ p) →
    CoreValSyntax K v → ∃ out, Evm.Memory.compileVal b (AliasEnv.toFrag Γ K) v = some out
  | _, .simple s, .simple h => by
    change ∃ out, (if he : Evm.valIn (AliasEnv.toFrag Γ K) (.simple s) = true then
      some (⟨Evm.compileVal b (.simple s), .core (.simple s) he⟩ : Evm.Memory.CompiledVal b (AliasEnv.toFrag Γ K) (.simple s)) else none) = some out
    rw [dif_pos (CoreValSyntax.simple h).accepts]
    exact ⟨_, rfl⟩
  | _, .read l, .read h => by
    change ∃ out, (if he : Evm.valIn (AliasEnv.toFrag Γ K) (.read l) = true then
      some (⟨Evm.compileVal b (.read l), .core (.read l) he⟩ : Evm.Memory.CompiledVal b (AliasEnv.toFrag Γ K) (.read l)) else none) = some out
    rw [dif_pos (CoreValSyntax.read h).accepts]
    exact ⟨_, rfl⟩
  | _, .len q hp, .len _ h => by
    cases hp
    change ∃ out, (if he : Evm.valIn (AliasEnv.toFrag Γ K) (.len q rfl) = true then
      some (⟨Evm.compileVal b (.len q rfl), .core (.len q rfl) he⟩ : Evm.Memory.CompiledVal b (AliasEnv.toFrag Γ K) (.len q rfl)) else none) = some out
    rw [dif_pos (CoreValSyntax.len rfl h).accepts]
    exact ⟨_, rfl⟩
  | _, .binop op ha hr x y, .binop _ _ _ hx hy => by
    cases hr
    obtain ⟨left, hl⟩ := CoreValSyntax.memory_accepts b x hx
    obtain ⟨right, hr⟩ := CoreValSyntax.memory_accepts b y hy
    change ∃ out, (if hop : Evm.binInFrag op _ = true then do
      let l ← Evm.Memory.compileVal b (AliasEnv.toFrag Γ K) x
      let r ← Evm.Memory.compileVal b (AliasEnv.toFrag Γ K) y
      pure (⟨_, .binary op hop ha x y l.code r.code l.cert r.cert⟩ :
        Evm.Memory.CompiledVal b (AliasEnv.toFrag Γ K) (.binop op ha rfl x y))
      else none) = some out
    rw [dif_pos (binInFrag_of ha), hl, hr]
    exact ⟨_, rfl⟩
  | _, .unop op ha hr x, .unop _ _ _ hx => by
    cases hr
    obtain ⟨operand, ho⟩ := CoreValSyntax.memory_accepts b x hx
    change ∃ out, (if hop : Evm.unInFrag op _ = true then do
      let v ← Evm.Memory.compileVal b (AliasEnv.toFrag Γ K) x
      pure (⟨_, .unary op hop ha x v.code v.cert⟩ :
        Evm.Memory.CompiledVal b (AliasEnv.toFrag Γ K) (.unop op ha rfl x))
      else none) = some out
    rw [dif_pos (unInFrag_of ha), ho]
    exact ⟨_, rfl⟩
  | _, .ternary c x y, .ternary hc hx hy => by
    obtain ⟨cond, hc⟩ := CoreValSyntax.memory_accepts b c hc
    obtain ⟨left, hl⟩ := CoreValSyntax.memory_accepts b x hx
    obtain ⟨right, hr⟩ := CoreValSyntax.memory_accepts b y hy
    change ∃ out, (do
      let c' ← Evm.Memory.compileVal b (AliasEnv.toFrag Γ K) c
      let x' ← Evm.Memory.compileVal b (AliasEnv.toFrag Γ K) x
      let y' ← Evm.Memory.compileVal b (AliasEnv.toFrag Γ K) y
      pure (⟨_, .conditional c x y c'.code x'.code y'.code c'.cert x'.cert y'.cert⟩ :
        Evm.Memory.CompiledVal b (AliasEnv.toFrag Γ K) (.ternary c x y))) = some out
    rw [hc, hl, hr]
    exact ⟨_, rfl⟩

/-- Every finite-memory value produces an actual selector result. -/
theorem FiniteMemoryValSyntax.accepts {p : PrimTy} {v : Val C Γ p}
    (h : FiniteMemoryValSyntax K v) (b : Nat) :
    ∃ out, Evm.Memory.compileVal b (AliasEnv.toFrag Γ K) v = some out := by
  induction h with
  | core h => exact CoreValSyntax.memory_accepts b _ h
  | readArray hp hi ih =>
    obtain ⟨index, hi⟩ := ih
    cases hp with
    | «local» src hm =>
      refine ⟨⟨_, .read src hm _ index.code index.cert⟩, ?_⟩
      change Option.bind _ _ = _
      rw [hi]
      rfl
    | field parent hf hp =>
      obtain ⟨ptr, hptr⟩ := (MemoryPointerSyntax.field parent hf hp).accepts b
      refine ⟨⟨_, .pathRead _ ptr.code ptr.cert _ index.code index.cert⟩, ?_⟩
      change Option.bind _ _ = _
      rw [hptr]
      dsimp only [Option.bind]
      change Option.bind _ _ = _
      rw [hi]
      rfl
  | length he hp =>
    cases he
    cases hp with
    | «local» src hm => exact ⟨_, rfl⟩
    | field parent hf hp =>
      obtain ⟨ptr, hptr⟩ := (MemoryPointerSyntax.field parent hf hp).accepts b
      refine ⟨⟨_, .pathLength _ ptr.code ptr.cert⟩, ?_⟩
      change Option.bind _ _ = _
      rw [hptr]
      rfl
  | field f hf hp =>
    cases hp with
    | «local» src hm => exact ⟨_, rfl⟩
    | field parent hg hp =>
      obtain ⟨ptr, hptr⟩ := (MemoryPointerSyntax.field parent hg hp).accepts b
      refine ⟨⟨_, .pathField _ hf ptr.code ptr.cert⟩, ?_⟩
      change Option.bind _ _ = _
      rw [hptr]
      rfl
  | binop op ha hr hx hy ihx ihy =>
    cases hr
    obtain ⟨left, hl⟩ := ihx
    obtain ⟨right, hr⟩ := ihy
    refine ⟨⟨_, .binary op (binInFrag_of ha) ha _ _ left.code right.code left.cert right.cert⟩, ?_⟩
    change (if hop : Evm.binInFrag op _ = true then _ else none) = _
    rw [dif_pos (binInFrag_of ha)]
    change Option.bind _ _ = _
    rw [hl]
    dsimp only [Option.bind]
    change Option.bind _ _ = _
    rw [hr]
    rfl
  | unop op ha hr hx ih =>
    cases hr
    obtain ⟨operand, ho⟩ := ih
    refine ⟨⟨_, .unary op (unInFrag_of ha) ha _ operand.code operand.cert⟩, ?_⟩
    change (if hop : Evm.unInFrag op _ = true then _ else none) = _
    rw [dif_pos (unInFrag_of ha)]
    change Option.bind _ _ = _
    rw [ho]
    rfl
  | ternary hc hx hy ihc ihx ihy =>
    obtain ⟨cond, hc⟩ := ihc
    obtain ⟨left, hl⟩ := ihx
    obtain ⟨right, hr⟩ := ihy
    refine ⟨⟨_, .conditional _ _ _ cond.code left.code right.code cond.cert left.cert right.cert⟩, ?_⟩
    change Option.bind _ _ = _
    rw [hc]
    dsimp only [Option.bind]
    change Option.bind _ _ = _
    rw [hl]
    dsimp only [Option.bind]
    change Option.bind _ _ = _
    rw [hr]
    rfl

/-- Exact executable value boundary; neither direction assumes numeric resources. -/
theorem finiteMemoryValSyntax_iff (b : Nat) {p : PrimTy} (v : Val C Γ p) :
    FiniteMemoryValSyntax K v ↔
      ∃ out, Evm.Memory.compileVal b (AliasEnv.toFrag Γ K) v = some out := by
  constructor
  · exact fun h => h.accepts b
  · rintro ⟨out, _⟩
    exact finiteMemoryValSyntax_of_cert out.cert

end Solidity.Backend.CompilerTotalWide.Structural
