import Solidity.Source.Value

/-! Experimental scalar and raw-value carriers; no complete pending-state projection or evaluator claim. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

def native256 (signed : Bool) : Source.IntTy := ⟨signed, 256, by decide⟩

inductive SVal (D : Source.Layout) : Source.STy → Type where
  | original {τ} : Source.Val D τ → SVal D τ
  | wideInt {declared : Source.IntTy} (signed : Bool) :
      Source.Val D (.int (native256 signed)) → SVal D (.int declared)
  | udvt {d} : SVal D (D.underlying d) → SVal D (.udvt d)

def embed (v : Source.Val D τ) : SVal D τ := .original v

def project : {τ : Source.STy} → SVal D τ → Option (Source.Val D τ)
  | _, .original v => some v
  | .int t, .wideInt _ (.int z _) =>
      if h : t.lo ≤ z ∧ z ≤ t.hi then some (.int z h) else none
  | .udvt _, .udvt v => (project v).map Source.Val.udvt

/-- Original values round-trip without inspecting or changing their contents. -/
theorem project_embed (v : Source.Val D τ) : project (embed v) = some v := by
  cases τ <;> rfl

/-- Projection preserves the mathematical integer when its declared bounds hold. -/
theorem project_wide_in_range (t : Source.IntTy) (signed : Bool) (z : Int)
    (native : (native256 signed).lo ≤ z ∧ z ≤ (native256 signed).hi)
    (declared : t.lo ≤ z ∧ z ≤ t.hi) :
    project (.wideInt (declared := t) signed (.int (D := D) z native)) =
      some (.int z declared) := by
  simp only [project, dif_pos declared]

/-- Failure to project is not annotation refusal, timeout or an input exclusion. -/
theorem project_wide_out_of_range (t : Source.IntTy) (signed : Bool) (z : Int)
    (native : (native256 signed).lo ≤ z ∧ z ≤ (native256 signed).hi)
    (outside : ¬ (t.lo ≤ z ∧ z ≤ t.hi)) :
    project (.wideInt (declared := t) signed (.int (D := D) z native)) = none := by
  simp only [project, dif_neg outside]

/- Raw values preserve literal forms and indexed tuple spines separately from scalars. -/
mutual
inductive SRVal (D : Source.Layout) : Source.STy → Type where
  | val {τ} : SVal D τ → SRVal D τ
  | const (q : Source.Q) : SRVal D (.rational q)
  | strLit (bs : List UInt8) : SRVal D (.stringLit bs)
  | hex (q : Source.Q) (len : Nat) : SRVal D (.hexConst q len)
  | tuple {τs} : SRVals D τs → SRVal D (.tuple τs)
inductive SRVals (D : Source.Layout) : List Source.STy → Type where
  | nil : SRVals D []
  | cons {τ τs} : SRVal D τ → SRVals D τs → SRVals D (τ :: τs)
end
mutual
def embedR : Source.RVal D τ → SRVal D τ
  | .val v => .val (embed v)
  | .const q => .const q
  | .strLit bs => .strLit bs
  | .hex q len => .hex q len
  | .tuple vs => .tuple (embedRs vs)
def embedRs : Source.RVals D τs → SRVals D τs
  | .nil => .nil
  | .cons v vs => .cons (embedR v) (embedRs vs)
end
mutual
def projectR : SRVal D τ → Option (Source.RVal D τ)
  | .val v => (project v).map Source.RVal.val
  | .const q => some (.const q)
  | .strLit bs => some (.strLit bs)
  | .hex q len => some (.hex q len)
  | .tuple vs => (projectRs vs).map Source.RVal.tuple
def projectRs : SRVals D τs → Option (Source.RVals D τs)
  | .nil => some .nil
  | .cons v vs => do
      let v ← projectR v
      let vs ← projectRs vs
      pure (.cons v vs)
end
mutual
theorem projectR_embedR (v : Source.RVal D τ) :
    projectR (embedR v) = some v := by
  cases v with
  | val v => simp only [embedR, projectR, project_embed, Option.map_some]
  | const q => rfl
  | strLit bs => rfl
  | hex q len => rfl
  | tuple vs => simp only [embedR, projectR, projectRs_embedRs vs, Option.map_some]
theorem projectRs_embedRs (vs : Source.RVals D τs) :
    projectRs (embedRs vs) = some vs := by
  cases vs with
  | nil => rfl
  | cons v vs => simp only [embedRs, projectRs, projectR_embedR v, projectRs_embedRs vs,
      bind, Option.bind, pure, Pure.pure]
end

def get : SRVal D τ → Source.R (SVal D τ)
  | .val v => .ok v
  | _ => Source.stuck "not a plain value"

def amount : SRVal D τ → Source.R Nat
  | .val (.original v) => Source.RVal.amount (.val v)
  | .val (.wideInt _ (.int z _)) => .ok z.toNat
  | .const q | .hex q _ => .ok q.toInt.toNat
  | _ => Source.stuck "not an amount"

theorem get_embedR (v : Source.RVal D τ) :
    get (embedR v) = v.get.map embed := by
  cases v <;> rfl

theorem amount_embedR (v : Source.RVal D τ) :
    amount (embedR v) = v.amount := by
  cases v with
  | val v => cases τ <;> rfl
  | const q => rfl
  | strLit bs => rfl
  | hex q len => rfl
  | tuple vs => rfl


/- Typed local and parameter spines retain pending values without projecting them. -/

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
