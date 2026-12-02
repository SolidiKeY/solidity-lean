import Solidity.Syntax.Elab.KnotV2
import Solidity.Syntax.Elab.MeasureV3
import Solidity.Correctness.Elab.CallValueCongruence
import Solidity.Correctness.Elab.Total
import Solidity.Correctness.Lowering.Sim.Expr.Operand

/-!
# Actual callback boundary of the elaborator knot

These equations concern the bodies of `knotF`, before any measure cut. They
assert neither stability of the knot nor a decrease for every recursive call.
-/
namespace Solidity.ElabAgree

open Semantics

private theorem byteBind_ok {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (run : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error err => cases run
  | ok a => exact ⟨a, rfl, run⟩

private theorem implicitByteCast_height [FreshNames] (C : Contract) (Γ : ECtx)
    (n : Option Nat) (original e out : RawExpr) (run : toBytesAt? C Γ n original e = .ok out) :
    ElabCallHeight.height out ≤ ElabCallHeight.height e + 10 := by
  cases n with
  | none => cases run; omega
  | some n =>
    unfold toBytesAt? toBytesAt at run
    cases literal : original.bytesLit? with
    | some bs =>
      cases aligned : bytesAlign n bs with
      | error err => simp only [literal, aligned, bind, Except.bind] at run; cases run
      | ok k =>
        simp only [literal, aligned, bind, Except.bind, pure, Except.pure] at run
        cases run
        simp only [ElabCallHeight.height]
        omega
    | none =>
      simp only [literal, pure_bind] at run
      cases width : bytesOf? C Γ original with
      | none => simp only [width] at run; cases run; omega
      | some m =>
        simp only [width] at run
        split at run
        · cases run; omega
        · split at run
          · cases run; exact ElabV3.widenBytes_height m n e
          · cases run

section BytePreprocessing

open ElabV3 (widenBytes_height bytesAt_height bytes_marked_args_height prefix_rebuild_height
  mapM_height_limit call_cost_le)

variable [FreshNames]

/-- The byte binary arm pays for both implicit widenings with one source level. -/
private theorem bytesPure_binop_height_step (C : Contract) (Γ : ECtx) (op : BinOp) (a b out : RawExpr)
    (ha : ∀ a', bytesPure C Γ a = .ok a' → ElabCallHeight.height a' ≤ 16 * ElabCallHeight.height a)
    (hb : ∀ b', bytesPure C Γ b = .ok b' → ElabCallHeight.height b' ≤ 16 * ElabCallHeight.height b)
    (h : bytesPure C Γ (.binop op a b) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.binop op a b) := by
  rw [bytesPure_binop] at h
  cases ea : bytesPure C Γ a with
  | error err => simp only [ea, bind, Except.bind] at h; cases h
  | ok a' =>
    cases eb : bytesPure C Γ b with
    | error err => simp only [ea, eb, bind, Except.bind] at h; cases h
    | ok b' =>
      have hna := ha a' ea
      have hnb := hb b' eb
      simp only [ea, eb, bind, Except.bind] at h
      have hwide (hw : (do
          let a'' ← toBytesAt? C Γ (joinBytes (bytesOf? C Γ a) (bytesOf? C Γ b)) a a'
          let b'' ← toBytesAt? C Γ (joinBytes (bytesOf? C Γ a) (bytesOf? C Γ b)) b b'
          pure (RawExpr.binop op a'' b'')) = .ok out) :
          ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.binop op a b) := by
        cases ca : toBytesAt? C Γ (joinBytes (bytesOf? C Γ a) (bytesOf? C Γ b)) a a' with
        | error err => simp only [ca, bind, Except.bind] at hw; cases hw
        | ok a'' =>
          cases cb : toBytesAt? C Γ (joinBytes (bytesOf? C Γ a) (bytesOf? C Γ b)) b b' with
          | error err => simp only [ca, cb, bind, Except.bind] at hw; cases hw
          | ok b'' =>
            simp only [ca, cb, bind, Except.bind, pure, Except.pure] at hw
            cases hw
            have hca := implicitByteCast_height C Γ _ a a' a'' ca
            have hcb := implicitByteCast_height C Γ _ b b' b'' cb
            simp only [ElabCallHeight.height]
            omega
      cases op <;> simp only [Bool.false_eq_true, if_true, if_false] at h
      all_goals first
        | exact hwide h
        | (cases h; simp only [ElabCallHeight.height]; omega)

/-- The byte index arm transports its actual operand height bounds. -/
private theorem bytesPure_index_height_step (C : Contract) (Γ : ECtx) (b i out : RawExpr)
    (hb : ∀ b', bytesPure C Γ b = .ok b' → ElabCallHeight.height b' ≤ 16 * ElabCallHeight.height b)
    (hi : ∀ i', bytesPure C Γ i = .ok i' → ElabCallHeight.height i' ≤ 16 * ElabCallHeight.height i)
    (h : bytesPure C Γ (.index b i) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.index b i) := by
  have hk := call_cost_le "keccak256"
  rw [bytesPure_index] at h
  cases eb : bytesPure C Γ b with
  | error err => simp only [eb, bind, Except.bind] at h; cases h
  | ok b' =>
    cases ei : bytesPure C Γ i with
    | error err => simp only [eb, ei, bind, Except.bind] at h; cases h
    | ok i' =>
      have hnb := hb b' eb
      have hni := hi i' ei
      simp only [eb, ei, bind, Except.bind, pure, Except.pure] at h
      cases ew : bytesOf? C Γ b with
      | some n =>
        simp only [ew] at h
        split at h
        · cases h
        · cases ea : bytesAt n b' i' with
          | error err => simp only [ea] at h; cases h
          | ok a =>
            simp only [ea] at h
            have hn := bytesAt_height n b' i' a ea
            cases h
            simp only [ElabCallHeight.height]
            omega
      | none =>
        simp only [ew] at h
        split at h <;> split at h
        all_goals first
          | (cases h; simp only [ElabCallHeight.height, ElabCallHeight.heights]; omega)
          | skip
        all_goals
          split at h
          · cases h
          · rename_i v he
            have hn := implicitByteCast_height C Γ _ i i' v he
            cases h
            simp only [ElabCallHeight.height]
            omega


/-- The byte ternary arm transports its actual operand height bounds. -/
private theorem bytesPure_ternary_height_step (C : Contract) (Γ : ECtx) (c a b out : RawExpr)
    (hc : ∀ c', bytesPure C Γ c = .ok c' → ElabCallHeight.height c' ≤ 16 * ElabCallHeight.height c)
    (ha : ∀ a', bytesPure C Γ a = .ok a' → ElabCallHeight.height a' ≤ 16 * ElabCallHeight.height a)
    (hb : ∀ b', bytesPure C Γ b = .ok b' → ElabCallHeight.height b' ≤ 16 * ElabCallHeight.height b)
    (h : bytesPure C Γ (.ternary c a b) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.ternary c a b) := by
  rw [bytesPure_ternary] at h
  obtain ⟨c', ec, h⟩ := byteBind_ok h
  obtain ⟨a', ea, h⟩ := byteBind_ok h
  obtain ⟨a'', eaa, h⟩ := byteBind_ok h
  obtain ⟨b', eb, h⟩ := byteBind_ok h
  obtain ⟨b'', ebb, h⟩ := byteBind_ok h
  have hnc := hc c' ec
  have hna := ha a' ea
  have hnb := hb b' eb
  have hnwa := implicitByteCast_height C Γ _ a a' a'' eaa
  have hnwb := implicitByteCast_height C Γ _ b b' b'' ebb
  cases h
  simp only [ElabCallHeight.height]
  omega

/-- The byte assignment arm transports its actual operand height bounds. -/
private theorem bytesPure_assignment_height_step (C : Contract) (Γ : ECtx) (l r : RawExpr)
    (hl : ∀ l', bytesPure C Γ l = .ok l' → ElabCallHeight.height l' ≤ 16 * ElabCallHeight.height l)
    (hr : ∀ r', bytesPure C Γ r = .ok r' → ElabCallHeight.height r' ≤ 16 * ElabCallHeight.height r) :
    (∀ out, bytesPure C Γ (.assign l r) = .ok out →
      ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.assign l r)) ∧
    (∀ op out, bytesPure C Γ (.opAssign op l r) = .ok out →
      ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.opAssign op l r)) := by
  constructor
  · intro out h
    rw [bytesPure_assign] at h
    obtain ⟨l', el, h⟩ := byteBind_ok h
    obtain ⟨r', er, h⟩ := byteBind_ok h
    obtain ⟨r'', err, h⟩ := byteBind_ok h
    have hnl := hl l' el
    have hnr := hr r' er
    have hnwr := implicitByteCast_height C Γ _ r r' r'' err
    cases h
    simp only [ElabCallHeight.height]
    omega
  · intro op out h
    rw [bytesPure_opAssign] at h
    obtain ⟨l', el, h⟩ := byteBind_ok h
    obtain ⟨r', er, h⟩ := byteBind_ok h
    obtain ⟨r'', err, h⟩ := byteBind_ok h
    have hnl := hl l' el
    have hnr := hr r' er
    have hnwr := implicitByteCast_height C Γ _ r r' r'' err
    cases h
    simp only [ElabCallHeight.height]
    omega

/-- The byte unop arm transports its actual operand height bounds. -/
private theorem bytesPure_unop_height_step (C : Contract) (Γ : ECtx) (op : UnOp) (a out : RawExpr)
    (ha : ∀ a', bytesPure C Γ a = .ok a' → ElabCallHeight.height a' ≤ 16 * ElabCallHeight.height a)
    (h : bytesPure C Γ (.unop op a) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.unop op a) := by
  rw [bytesPure_unop] at h
  obtain ⟨a', ea, h⟩ := byteBind_ok h
  have hn := ha a' ea
  split at h
  · split at h <;> cases h <;> simp only [ElabCallHeight.height] <;> omega
  · cases h; simp only [ElabCallHeight.height]; omega

/-- The byte field arm transports its actual operand height bounds. -/
private theorem bytesPure_field_height_step (C : Contract) (Γ : ECtx) (b out : RawExpr) (f : String)
    (hb : ∀ b', bytesPure C Γ b = .ok b' → ElabCallHeight.height b' ≤ 16 * ElabCallHeight.height b)
    (h : bytesPure C Γ (.field b f) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.field b f) := by
  have hfield (h : (do pure (RawExpr.field (← bytesPure C Γ b) f)) = .ok out) :
      ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.field b f) := by
    obtain ⟨b', eb, h⟩ := byteBind_ok h
    have hn := hb b' eb
    cases h
    simp only [ElabCallHeight.height]
    omega
  by_cases hf : f = "length"
  · subst f
    rw [bytesPure_field_length] at h
    split at h
    · split at h
      · cases h
      · cases h; simp only [ElabCallHeight.height]; omega
    · exact hfield h
  · rw [bytesPure_field C Γ b f hf] at h
    exact hfield h


/-- A rewritten tuple retains nine levels for later ABI argument markers. -/
private theorem bytesPure_tuple_height_reserve (C : Contract) (Γ : ECtx)
    (args : List RawExpr) (out : RawExpr)
    (hb : ∀ a, a ∈ args → ∀ b, bytesPure C Γ a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a)
    (h : bytesPure C Γ (.tuple args) = .ok out) :
    ElabCallHeight.height out + 9 ≤ 16 * ElabCallHeight.height (.tuple args) := by
  rw [bytesPure_tuple] at h
  obtain ⟨bs, hs, h⟩ := byteBind_ok h
  have hm := mapM_height_limit (bytesPure C Γ) args bs (16 * ElabCallHeight.heights args) (by
    intro a ha b eb
    exact Nat.le_trans (hb a ha b eb)
      (Nat.mul_le_mul_left 16 (ElabCallHeight.mem_height_le ha))) hs
  cases h
  simp only [ElabCallHeight.height]
  omega

/-- Function-parameter byte conversions fit a sixteenfold source-call bound. -/
private theorem bytesPure_call_args_height {α : Type} (C : Contract) (Γ : ECtx)
    (f : String) (params : List α) (width : α → Option Nat)
    (args outs converted : List RawExpr)
    (hb : ∀ a, a ∈ args → ∀ b, bytesPure C Γ a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a)
    (hs : args.mapM (bytesPure C Γ) = .ok outs)
    (hc : ((params.zip args).zip outs).mapM (fun p =>
      toBytesAt? C Γ (width p.1.1) p.1.2 p.2) = .ok converted) :
    ElabCallHeight.height (.call f converted) ≤ 16 * ElabCallHeight.height (.call f args) := by
  have hn := mapM_height_limit _ args outs (16 * ElabCallHeight.heights args) (by
    intro a ha b eb
    exact Nat.le_trans (hb a ha b eb) (Nat.mul_le_mul_left 16 (ElabCallHeight.mem_height_le ha))) hs
  have hw := mapM_height_limit _ _ converted (ElabCallHeight.heights outs + 10) (by
    intro p hp b eb
    have := implicitByteCast_height C Γ (width p.1.1) p.1.2 p.2 b eb
    have := ElabCallHeight.mem_height_le (List.of_mem_zip hp).2
    omega) hc
  have hp := ElabCallHeight.height_pos (.call f [])
  simp only [ElabCallHeight.height, ElabCallHeight.heights, Nat.add_zero] at hp ⊢
  omega

/-- A validated byte-prefix call rewrites only its witness's backing expression. -/
private theorem bytesPure_prefix_height_step (C : Contract) (Γ : ECtx) (f : String)
    (args : List RawExpr) (out : RawExpr)
    (ih : ∀ a, a.nodes < (RawExpr.call f args).nodes → ∀ b,
      bytesPure C Γ a = .ok b → ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a)
    (h : (do
      let [witness] := args | throw "a fixed byte prefix takes one bytes argument"
      unless dynamicBytesExpr C Γ witness do
        throw "a fixed byte prefix takes bytes, not another reference type"
      let backing ← match witness with
        | .call "bytes" [value] => bytesPure C Γ value
        | value => bytesPure C Γ value
      pure (RawExpr.call f [.call "bytes" [backing]])) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) := by
  split at h
  · extract_lets rebuild go at h
    split at h
    · simp only [pure_bind] at h
      dsimp only [go] at h
      split at h <;> obtain ⟨b, eb, hb⟩ := byteBind_ok h
      all_goals
        cases hb
        apply prefix_rebuild_height f _ _ b ?_ (ih _ ?_ b eb) <;>
          simp only [RawExpr.nodes, RawExpr.nodesList, ElabCallHeight.height, ElabCallHeight.heights] <;> omega
    · cases h
  · cases h

/-- Every non-array byte call transports the weighted-height induction bound. -/
private theorem bytesPure_call_nonarray_height_step (C : Contract) (Γ : ECtx) (f : String)
    (args : List RawExpr) (out : RawExpr) (hf : f ≠ "#array")
    (ih : ∀ a, a.nodes < (RawExpr.call f args).nodes → ∀ b,
      bytesPure C Γ a = .ok b → ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a)
    (h : bytesPure C Γ (.call f args) = .ok out) :
    ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) := by
  have hcp : 0 < ElabCallHeight.cost f := by
    simpa only [ElabCallHeight.height, ElabCallHeight.heights, Nat.add_zero] using
      ElabCallHeight.height_pos (.call f [])
  have hbc : ElabCallHeight.cost "bytes" ≤ 2 := by
    change (if "bytes".startsWith "#bytesPrefix" then 2 else 1) ≤ 2
    split <;> decide
  have hargs (a : RawExpr) (ha : a ∈ args) := ih a (by
    have := RawExpr.nodes_lt_of_mem ha
    simp only [RawExpr.nodes]
    omega)
  rw [bytesPure_call C Γ f args hf] at h
  extract_lets mark body erc isBytes bytes strings rebuild prefixStep at h
  have hbody (u : PUnit) (hh : body u = .ok out) :
      ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) := by
    dsimp -zeta only [body] at hh
    obtain ⟨outs, hs, htail⟩ := byteBind_ok hh
    have hn := mapM_height_limit (bytesPure C Γ) args outs (16 * ElabCallHeight.heights args) (by
      intro a ha b eb
      exact Nat.le_trans (hargs a ha b eb)
        (Nat.mul_le_mul_left 16 (ElabCallHeight.mem_height_le ha))) hs
    extract_lets user abi dyn at htail
    have hplain : ElabCallHeight.height (.call f outs) ≤ 16 * ElabCallHeight.height (.call f args) := by
      simp only [ElabCallHeight.height]
      omega
    have huser (u : PUnit) (hu : user u = .ok out) :
        ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) := by
      dsimp -zeta only [user] at hu
      split at hu
      · rename_i d hd
        extract_lets convert at hu
        split at hu
        · cases hu; exact hplain
        · simp only [pure_bind] at hu
          dsimp only [convert] at hu
          obtain ⟨converted, hc, hu⟩ := byteBind_ok hu
          have hw := bytesPure_call_args_height C Γ f d.params
            (fun p => lookupBy (p.1 ++ "#bytes") d.widths) args outs converted hargs hs hc
          cases hu
          exact hw
      · cases hu; exact hplain
    have habi (u : PUnit) (hb : abi u = .ok out) :
        ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) := by
      dsimp -zeta only [abi] at hb
      split at hb
      · have hm (a b : RawExpr) : ElabCallHeight.height (mark a b) ≤ ElabCallHeight.height b + 9 := by
          dsimp only [mark]
          split
          · rename_i n he
            have := call_cost_le (abiBytesMark n)
            simp only [ElabCallHeight.height, ElabCallHeight.heights]; omega
          · omega
        have hw := bytes_marked_args_height mark hm args outs
        cases hb
        simp only [ElabCallHeight.height]
        calc
          _ ≤ ElabCallHeight.cost f + (ElabCallHeight.heights outs + 9) :=
            Nat.add_le_add_left hw _
          _ ≤ _ := by omega
      · simp only [pure_bind] at hb
        exact huser PUnit.unit hb
    have hdyn (u : PUnit) (hd : dyn u = .ok out) :
        ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) := by
      dsimp -zeta only [dyn] at hd
      split at hd
      · split at hd
        · cases hd
          simp only [ElabCallHeight.heights, Nat.max_zero] at hn
          simp only [ElabCallHeight.height]
          omega
        · cases hd
      · simp only [pure_bind] at hd
        exact habi PUnit.unit hd
    split at htail
    · rename_i n hnbytes
      have hty := call_cost_le (tyName .uint (8 * n))
      have hprefixCost := call_cost_le ("#bytesPrefix" ++ toString n)
      split at htail
      · rename_i o a heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        extract_lets cast dynamic at htail
        have hcast (u : PUnit) (hc : cast u = .ok out) :
            ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f [o]) := by
          dsimp only [cast] at hc
          repeat' first
            | (cases hc; simp only [ElabCallHeight.height, ElabCallHeight.heights, Nat.max_zero] at hn ⊢; omega)
            | (cases hc; apply Nat.le_trans (widenBytes_height _ _ _) ?_
               simp only [ElabCallHeight.height, ElabCallHeight.heights, Nat.max_zero] at hn ⊢; omega)
            | split at hc
        have hdynamic (u : PUnit) (hd : dynamic u = .ok out) :
            ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f [o]) := by
          dsimp -zeta only [dynamic] at hd
          split at hd
          · cases hd
            simp only [ElabCallHeight.heights, Nat.max_zero] at hn
            simp only [ElabCallHeight.height, ElabCallHeight.heights]
            omega
          · simp only [pure_bind] at hd
            exact hcast PUnit.unit hd
        split at htail
        · obtain ⟨k, _, hk⟩ := byteBind_ok htail
          cases hk
          simp only [ElabCallHeight.height, ElabCallHeight.heights]
          omega
        · simp only [pure_bind] at htail
          exact hdynamic PUnit.unit htail
      · cases htail
    · simp only [pure_bind] at htail
      exact hdyn PUnit.unit htail
  have herc (u : PUnit) (he : erc u = .ok out) :
      ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) := by
    dsimp -zeta only [erc] at he
    repeat' first
      | exact hbody PUnit.unit he
      | simp only [pure_bind] at he
      | split at he
      | cases he
  have hbytes (u : PUnit) (he : bytes u = .ok out) :
      ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) := by
    dsimp -zeta only [bytes] at he
    repeat' first
      | exact herc PUnit.unit he
      | simp only [pure_bind] at he
      | split at he
      | cases he
  have hstrings (u : PUnit) (he : strings u = .ok out) :
      ElabCallHeight.height out ≤ 16 * ElabCallHeight.height (.call f args) := by
    dsimp -zeta only [strings] at he
    repeat' first
      | exact hbytes PUnit.unit he
      | simp only [pure_bind] at he
      | split at he
      | cases he
  split at h
  · split at h
    · split at h
      · simp only [pure_bind] at h
        exact bytesPure_prefix_height_step C Γ f args out ih h
      · cases h
    · cases h
  · simp only [pure_bind] at h
    exact hstrings PUnit.unit h


/-- Successful byte preprocessing multiplies weighted height by at most sixteen
for any fresh-name spelling, including calls of arbitrary arity. -/
theorem bytesPure_weighted_height_fresh (C : Contract) (Γ : ECtx) (e out : RawExpr)
    (h : bytesPure C Γ e = .ok out) : ElabCallHeight.height out ≤ 16 * ElabCallHeight.height e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr)
      (hb : bytesPure C Γ a = .ok b) := bytesPure_weighted_height_fresh C Γ a b hb
  cases e <;> simp only [RawExpr.nodes] at ih
  case num n => rw [(bytesPure_other C Γ).1 n] at h; cases h; simp only [ElabCallHeight.height]; decide
  case name x => rw [(bytesPure_other C Γ).2.1 x] at h; cases h; simp only [ElabCallHeight.height]; decide
  case bool b => rw [(bytesPure_other C Γ).2.2.1 b] at h; cases h; simp only [ElabCallHeight.height]; decide
  case env k => rw [(bytesPure_other C Γ).2.2.2 k] at h; cases h; simp only [ElabCallHeight.height]; decide
  case call f args =>
    by_cases hf : f = "#array"
    · subst f; rw [bytesPure_call_array] at h; cases h; omega
    · exact bytesPure_call_nonarray_height_step C Γ f args out hf ih h
  case field a f => exact bytesPure_field_height_step C Γ a out f (ih a (by omega)) h
  case index a b => exact bytesPure_index_height_step C Γ a b out (ih a (by omega)) (ih b (by omega)) h
  case binop op a b => exact bytesPure_binop_height_step C Γ op a b out (ih a (by omega)) (ih b (by omega)) h
  case unop op a => exact bytesPure_unop_height_step C Γ op a out (ih a (by omega)) h
  case ternary c a b =>
    exact bytesPure_ternary_height_step C Γ c a b out
      (ih c (by omega)) (ih a (by omega)) (ih b (by omega)) h
  case assign l r =>
    exact (bytesPure_assignment_height_step C Γ l r (ih l (by omega)) (ih r (by omega))).1 out h
  case opAssign op l r =>
    exact (bytesPure_assignment_height_step C Γ l r (ih l (by omega)) (ih r (by omega))).2 op out h
  case tuple args =>
    have ht := bytesPure_tuple_height_reserve C Γ args out (fun a ha => ih a (by
      have := RawExpr.nodes_lt_of_mem ha; omega)) h
    omega
  case named f ns args =>
    rw [bytesPure_named] at h
    obtain ⟨bs, hs, h⟩ := byteBind_ok h
    have hn := mapM_height_limit (bytesPure C Γ) args bs (16 * ElabCallHeight.heights args) (by
      intro a ha b eb
      have hi := ih a (by have := RawExpr.nodes_lt_of_mem ha; omega) b eb
      have hh := ElabCallHeight.mem_height_le ha
      omega) hs
    cases h
    simp only [ElabCallHeight.height]
    omega
  all_goals
    first | rw [bytesPure_incDec] at h | rw [bytesPure_newArr] at h | rw [bytesPure_modular] at h
    repeat' (obtain ⟨b, eb, h⟩ := byteBind_ok h; have hn := ih _ (by omega) b eb)
    cases h
    simp only [ElabCallHeight.height]
    omega
termination_by e.nodes
decreasing_by assumption

end BytePreprocessing

private theorem bytesStmt_own_height [FreshNames] (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (run : bytesStmt C Γ s = .ok out)
    (byteHeight : ∀ a b, bytesPure C Γ a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a) :
    ElabCallHeight.heights out.exprs ≤ 16 * ElabCallHeight.heights s.exprs + 10 := by
  unfold bytesStmt at run
  obtain ⟨mapped, step, finish⟩ := byteBind_ok run
  have beforeCast := ElabV3.mapExprsM_weighted_height 16 (by decide)
    (bytesPure C Γ) byteHeight s mapped step
  split at finish
  case h_5 => cases finish; omega
  all_goals
    obtain ⟨converted, cast, finish⟩ := byteBind_ok finish
    cases finish
    have castHeight := implicitByteCast_height C Γ _ _ _ converted cast
    simp only [RawStmt.exprs, ElabCallHeight.heights, Option.toList_some] at beforeCast ⊢
    omega

/-- At the actual byte and narrow preprocessing boundary before hoisting, the
recursive byte-expression bound suffices for the whole statement. Child blocks
remain unchanged, and the bound includes the outgoing direct callee's cost. -/
theorem bytesStmt_narrow_stmtHeight_of_byteHeight [FreshNames]
    (C : Contract) (Γb Γn : ECtx) (unc : Bool) (s mid out : RawStmt)
    (bytes : bytesStmt C Γb s = .ok mid)
    (narrow : mid.mapExprsM (narrowPure C unc Γn) = .ok out)
    (byteHeight : ∀ a b, bytesPure C Γb a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a) :
    ElabV2.stmtHeight out ≤ 176 * ElabV2.stmtHeight s + 119 := by
  have afterBytes := bytesStmt_own_height C Γb s mid bytes byteHeight
  have narrowHeight (a b : RawExpr) (run : narrowPure C unc Γn a = .ok b) :
      ElabCallHeight.height b ≤ 11 * ElabCallHeight.height a :=
    ElabNarrowBounds.narrowPure_height_le_fresh C unc Γn a b run
  have afterNarrow := ElabV3.mapExprsM_weighted_height 11 (by decide)
    (narrowPure C unc Γn) narrowHeight mid out narrow
  have own := ElabV2.exprs_le_stmtHeight s
  have blocks := (RawStmt.mapExprsM_blocks (narrowPure C unc Γn) mid out narrow).trans
    (RawStmt.bytesStmt_blocks C Γb s mid bytes)
  have bound : ElabV2.stmtHeight out ≤ (176 * ElabV2.stmtHeight s + 110) + 9 :=
    RawStmt.stmtHeight_le_of_blocks_eq blocks (by omega) (by omega)
  omega

/-- Successful byte and narrow preprocessing bounds the whole statement
before hoisting for any fresh-name spelling. -/
theorem bytesStmt_narrow_stmtHeight_fresh [FreshNames]
    (C : Contract) (Γb Γn : ECtx) (unc : Bool) (s mid out : RawStmt)
    (bytes : bytesStmt C Γb s = .ok mid)
    (narrow : mid.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabV2.stmtHeight out ≤ 176 * ElabV2.stmtHeight s + 119 :=
  bytesStmt_narrow_stmtHeight_of_byteHeight C Γb Γn unc s mid out bytes narrow
    (bytesPure_weighted_height_fresh C Γb)

/-- The same statement-height bound for the default fresh-name spelling. -/
theorem bytesStmt_narrow_stmtHeight (C : Contract) (Γb Γn : ECtx) (unc : Bool) (s mid out : RawStmt)
    (bytes : bytesStmt C Γb s = .ok mid)
    (narrow : mid.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabV2.stmtHeight out ≤ 176 * ElabV2.stmtHeight s + 119 :=
  bytesStmt_narrow_stmtHeight_fresh C Γb Γn unc s mid out bytes narrow

variable [FreshNames] (C : Contract)

omit [FreshNames] in
private theorem lift_ok {α : Type} (a : α) :
    ElabM.lift (pure a) = (pure a : ElabM α) := rfl

omit [FreshNames] in
private theorem liftM_ok {α : Type} (a : α) :
    (liftM (pure a : Except String α) : ElabM α) = pure a := rfl

attribute [local simp] lift_ok liftM_ok

omit [FreshNames] in
/-- Named-argument ordering leaves the three atomic inputs unchanged. -/
theorem orderNamed_leaves (fs : List (Name × FunDecl)) :
    (∀ n, RawExpr.orderNamed fs (.num n) = pure (.num n)) ∧
    (∀ x, RawExpr.orderNamed fs (.name x) = pure (.name x)) ∧
    (∀ b, RawExpr.orderNamed fs (.bool b) = pure (.bool b)) :=
by
  refine ⟨?_, ?_, ?_⟩ <;> intro a
  all_goals
    unfold RawExpr.orderNamed RawExpr.mapM
    cases h : RawExpr.mapMSlack + _ with
    | zero => simp [RawExpr.mapMSlack] at h
    | succ fuel => rfl

/-- Byte preprocessing cannot widen a numeric assignment's right-hand side. -/
theorem bytesStmt_assign_num (Γ : ECtx) (x : String) (n : Nat) :
    bytesStmt C Γ (.assign (.name x) (.num n)) =
      pure (.assign (.name x) (.num n)) := by
  have hb (w : Option Nat) : toBytesAt? C Γ w (.num n) (.num n) = pure (.num n) := by
    cases w <;> simp [toBytesAt?, toBytesAt, RawExpr.bytesLit?, (bytesOf?_other C Γ).1]
  simp [bytesStmt, RawStmt.mapExprsM, bytesPure_other, hb]

omit [FreshNames] in
private theorem map_block {m : Type → Type} [Monad m] (f : RawExpr → m RawExpr)
    (ss : List RawStmt) : RawStmt.mapExprsM f (.block ss) = pure (.block ss) := rfl

omit [FreshNames] in
private theorem map_eval_nil {m : Type → Type} [Monad m] [LawfulMonad m] (f : RawExpr → m RawExpr) :
    RawStmt.mapExprsM f (.eval []) = pure (.eval []) := by simp [RawStmt.mapExprsM]

omit [FreshNames] in
private theorem map_loop_nil {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : RawExpr → m RawExpr) :
    RawStmt.mapExprsM f (.loop {} (.bool true) []) =
      (do let c ← f (.bool true); pure (.loop {} c [])) := by
  simp [RawStmt.mapExprsM, RawLoopSpec.mapM]

private theorem bytes_block (Γ : ECtx) (ss : List RawStmt) :
    bytesStmt C Γ (.block ss) = pure (.block ss) := rfl

private theorem bytes_eval_nil (Γ : ECtx) :
    bytesStmt C Γ (.eval []) = pure (.eval []) := rfl

private theorem bytes_loop_nil (Γ : ECtx) :
    bytesStmt C Γ (.loop {} (.bool true) []) = pure (.loop {} (.bool true) []) := by
  simp [bytesStmt, map_loop_nil, bytesPure_other]

attribute [local simp] map_block map_eval_nil map_loop_nil bytes_block bytes_eval_nil bytes_loop_nil

private theorem stmtP_block (rc : ElabRec C) (ss : List RawStmt) (sc : ElabScope)
    (hh : rc.hoistStmt (.block ss) = pure ([], .block ss)) :
    Agree sc (elabStmtPWith C rc (.block ss)) (rc.elabStmt1 (.block ss)) := by
  intro st m
  simp [elabStmtPWith, RawStmt.mapExprsM, bytesStmt, RawStmt.exprs, hh]
  rfl

/-- A block enters its real children through the supplied statement callbacks,
with the branch's reader and local restoration discipline. -/
theorem knotF_block (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (ss : List RawStmt) (sc : ElabScope) :
    Agree (α := SProg C) sc (knotF C k (.stmt (.block ss)))
      (elabBranchWith C (fun s => k (.stmt s)) ss) := by
  unfold knotF elabStmtPClosedWith
  exact stmtP_block C _ ss sc (by rfl)

/-- Structural numeric leaves never consult the knot callbacks. -/
theorem hoistWithCallbacks_num
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (n : Nat) :
    hoistWithCallbacks C (fun e => k (.hoist e)) (fun s => k (.stmt s))
      (fun f args res w t c rn sf => k (.callRet f args res w t c rn sf)) (.num n) =
      pure ([], .num n) := by
  unfold hoistWithCallbacks
  rw [ElabHoist.namedStructural_eq]
  exact Solidity.Correctness.Lowering.Sim.hoist_num C _ n

/-- Structural name leaves never consult the knot callbacks. -/
theorem hoistWithCallbacks_name
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (x : String) :
    hoistWithCallbacks C (fun e => k (.hoist e)) (fun s => k (.stmt s))
      (fun f args res w t c rn sf => k (.callRet f args res w t c rn sf)) (.name x) =
      pure ([], .name x) := by
  unfold hoistWithCallbacks
  rw [ElabHoist.namedStructural_eq]
  exact Solidity.Correctness.Lowering.Sim.hoist_name C _ x

/-- Structural Boolean leaves never consult the knot callbacks. -/
theorem hoistWithCallbacks_bool
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (b : Bool) :
    hoistWithCallbacks C (fun e => k (.hoist e)) (fun s => k (.stmt s))
      (fun f args res w t c rn sf => k (.callRet f args res w t c rn sf)) (.bool b) =
      pure ([], .bool b) := by
  unfold hoistWithCallbacks
  rw [ElabHoist.namedStructural_eq]
  exact Solidity.Correctness.Lowering.Sim.hoist_bool C _ b

private theorem stmtP_eval (rc : ElabRec C) (sc : ElabScope)
    (hh : rc.hoistStmt (.eval []) = pure ([], .eval [])) :
    Agree sc (elabStmtPWith C rc (.eval [])) (rc.elabStmt1 (.eval [])) := by
  intro st m
  simp [elabStmtPWith, RawStmt.mapExprsM, bytesStmt, RawStmt.exprs, hh]
  rfl

/-- The empty evaluation leaf does not call any supplied callback. -/
theorem knotF_eval_nil (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) : Agree (α := SProg C) sc (knotF C k (.stmt (.eval []))) (pure []) := by
  unfold knotF elabStmtPClosedWith
  exact stmtP_eval C _ sc (by rfl)

omit [FreshNames] in
private theorem exprs_loop_nil :
    RawStmt.exprs (.loop {} (.bool true) []) = [.bool true] := rfl

private theorem stmtP_loop_agree (rc rd : ElabRec C) (sc : ElabScope)
    (hh : rc.hoistStmt (.loop {} (.bool true) []) = pure ([], .loop {} (.bool true) []))
    (hh' : rd.hoistStmt (.loop {} (.bool true) []) = pure ([], .loop {} (.bool true) []))
    (h1 : Agree sc (rc.elabStmt1 (.loop {} (.bool true) []))
      (rd.elabStmt1 (.loop {} (.bool true) []))) :
    Agree sc (elabStmtPWith C rc (.loop {} (.bool true) []))
      (elabStmtPWith C rd (.loop {} (.bool true) [])) := by
  simp [elabStmtPWith, exprs_loop_nil,
    orderNamed_leaves, fnPure_other, narrowPure_other,
    narrowWholeUse?_other, hh, hh']
  agree_run
  all_goals exact h1

private theorem stmt1_loop_agree (rc rd : ElabRec C) (sc : ElabScope)
    (hc : ∀ Γ, Agree sc (rc.loopExpr Γ .bool (.bool true) "condition")
      (rd.loopExpr Γ .bool (.bool true) "condition"))
    (hb : ∀ Γ, Agree sc (rc.elabScope Γ []) (rd.elabScope Γ [])) :
    Agree sc (elabStmt1With C rc (.loop {} (.bool true) []))
      (elabStmt1With C rd (.loop {} (.bool true) [])) := by
  unfold elabStmt1With
  dsimp only
  agree_run
  all_goals first | exact hc _ | exact hb _

omit [FreshNames] in
/-- An empty branch has no statement callback, and leaves both states intact. -/
theorem elabBranchWith_nil (stmt : RawStmt → ElabM (SProg C)) :
    elabBranchWith C stmt [] = pure [] := rfl

/-- The empty true-loop leaf elaborates without consulting supplied callbacks. -/
theorem knotF_loop_nil (k k' : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) :
    Agree (α := SProg C) sc (knotF C k (.stmt (.loop {} (.bool true) [])))
      (knotF C k' (.stmt (.loop {} (.bool true) []))) := by
  unfold knotF elabStmtPClosedWith
  apply stmtP_loop_agree C _ _ sc (by rfl) (by rfl)
  dsimp only [elabRecWithProducers, elabRecWithCallbacks]
  unfold elabStmt1ClosedWith
  apply stmt1_loop_agree C _ _ sc
  · intro Γ
    dsimp only [elabRecWithProducers, elabRecWithCallbacks]
    unfold loopExprWith
    simp only [hoistWithCallbacks_bool]
    exact agree_refl _ _
  · intro Γ
    dsimp only [elabRecWithProducers, elabRecWithCallbacks]
    unfold elabScopeWith
    simp only [elabBranchWith_nil]
    exact agree_refl _ _

private theorem hoistAssignWith_zero (H : RawExpr → ElabM (SProg C × RawExpr))
    (h0 : H (.num 0) = pure ([], .num 0))
    (hx : H (.name "x") = pure ([], .name "x")) :
    hoistAssignWith C H (.name "x") (.num 0) = pure ([], .assign (.name "x") (.num 0)) := by
  have ht : hoistTopWith C H (.num 0) = pure ([], .num 0) := by
    change H (.num 0) = _
    exact h0
  change (do
    let (P, l, r) ← (do
      let (P, r) ← hoistTopWith C H (.num 0)
      let (P, r) ← do
        let Γ ← nctx
        match synth C Γ (.name "x"), synth C Γ r with
        | .ok (.mpath (.ref _) (.loc _)), .ok (.path (.ref R) sp) =>
          match hm : (Ty.ref R).mapFree with
          | true => do
            let y ← captureRef C "mv" (.mem R) r
            pure (P ++ [SStmt.of Γ (.declMem R y (some (.copy sp hm)) rfl hm)], RawExpr.name (toString y))
          | false => throw "a copy into memory of a type that holds a mapping"
        | _, _ => pure (P, r)
      let (Pc, r) ← if (RawExpr.name "x").hasIncDec then captureExpr C r else pure ([], r)
      let (Q, l) ← H (.name "x")
      pure (P ++ Pc ++ Q, l, r))
    pure (P, RawStmt.assign l r)) = _
  simp only [ht, hx, pure_bind, RawExpr.hasIncDec, RawExpr.any, List.append_nil, List.nil_append]
  have hs (Γ : NCtx) : synth C Γ (.num 0) =
      .ok (.val .uint (.simple (.lit 0 (by decide)))) := by
    rw [synth]
    rfl
  simp [hs]
  funext sc st m
  rfl

omit [FreshNames] in
private theorem map_assign_zero {m : Type → Type} [Monad m] (f : RawExpr → m RawExpr) :
    RawStmt.mapExprsM f (.assign (.name "x") (.num 0)) =
      (do let l ← f (.name "x"); let r ← f (.num 0); pure (.assign l r)) := rfl

private theorem stmtP_assign_agree (rc rd : ElabRec C) (sc : ElabScope)
    (hh : rc.hoistStmt (.assign (.name "x") (.num 0)) = pure ([], .assign (.name "x") (.num 0)))
    (hh' : rd.hoistStmt (.assign (.name "x") (.num 0)) = pure ([], .assign (.name "x") (.num 0)))
    (h1 : Agree sc (rc.elabStmt1 (.assign (.name "x") (.num 0)))
      (rd.elabStmt1 (.assign (.name "x") (.num 0)))) :
    Agree sc (elabStmtPWith C rc (.assign (.name "x") (.num 0)))
      (elabStmtPWith C rd (.assign (.name "x") (.num 0))) := by
  simp [elabStmtPWith, map_assign_zero, orderNamed_leaves, fnPure_other,
    bytesStmt_assign_num, narrowPure_other, hh, hh']
  agree_run
  all_goals exact h1

/-- The actual `x = 0;` entry is independent of every supplied callback.
This includes a replacement at any statement entry, including a custom revert. -/
theorem knotF_assign_zero (k k' : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) :
    Agree (α := SProg C) sc (knotF C k (.stmt (.assign (.name "x") (.num 0))))
      (knotF C k' (.stmt (.assign (.name "x") (.num 0)))) := by
  unfold knotF elabStmtPClosedWith
  apply stmtP_assign_agree C _ _ sc
  · change (do let _ ← nctx; hoistAssignWith C _ (.name "x") (.num 0)) = _
    rw [hoistAssignWith_zero C _ (hoistWithCallbacks_num C k 0) (hoistWithCallbacks_name C k "x")]
    rfl
  · change (do let _ ← nctx; hoistAssignWith C _ (.name "x") (.num 0)) = _
    rw [hoistAssignWith_zero C _ (hoistWithCallbacks_num C k' 0) (hoistWithCallbacks_name C k' "x")]
    rfl
  · dsimp only [elabRecWithProducers, elabRecWithCallbacks, elabStmt1ClosedWith]
    intro st m
    rfl


/-- The frozen initializer-only `for` lowers to its real block, with no state change. -/
theorem lower_for_init_eval :
    lowerLoops none [.forLoop {} [.eval []] none [] []] =
      pure [.block [.eval [], .loop {} (.bool true) []]] := by
  funext sc st m
  simp [lowerLoops, LowerKernel.fixed.1, LowerKernel.fixed.2.1, LowerKernel.fixed.2.2,
    LowerKernel.listStep, LowerKernel.stmtStep, LowerKernel.loopStep, LowerKernel.loopFinish]

omit [FreshNames] in
private theorem map_for_init_eval {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : RawExpr → m RawExpr) :
    RawStmt.mapExprsM f (.forLoop {} [.eval []] none [] []) =
      pure (.forLoop {} [.eval []] none [] []) := by
  simp [RawStmt.mapExprsM, RawLoopSpec.mapM]

private theorem bytes_for_init_eval (Γ : ECtx) :
    bytesStmt C Γ (.forLoop {} [.eval []] none [] []) =
      pure (.forLoop {} [.eval []] none [] []) := by
  simp [bytesStmt, map_for_init_eval]

private theorem stmtP_for_init_eval (rc : ElabRec C) (sc : ElabScope) :
    Agree sc (elabStmtPWith C rc (.forLoop {} [.eval []] none [] []))
      (rc.elabStmtsP [.block [.eval [], .loop {} (.bool true) []]]) := by
  intro st m
  simp [elabStmtPWith, map_for_init_eval, bytes_for_init_eval,
    lower_for_init_eval]
  rfl

/-- The real lowering edge is retained: the source `for` calls its lowered block. -/
theorem knotF_for_init_eval (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) :
    Agree (α := SProg C) sc (knotF C k (.stmt (.forLoop {} [.eval []] none [] [])))
      (elabStmtsPWith C (fun s => k (.stmt s)) [.block [.eval [], .loop {} (.bool true) []]]) := by
  unfold knotF elabStmtPClosedWith
  exact stmtP_for_init_eval C _ sc

private theorem hoistWith_assign_zero (rc : ElabRec C)
    (h0 : rc.hoist (.num 0) = pure ([], .num 0)) :
    hoistWith C rc (.assign (.name "x") (.num 0)) =
      (do let Q ← rc.elabStmtsP [.assign (.name "x") (.num 0)]; pure (Q, .num 0)) := by
  have hf : (liftM (RawExpr.assign (.name "x") (.num 0)).foldConst : ElabM RawExpr) =
      pure (.assign (.name "x") (.num 0)) := rfl
  have hc : captureExpr C (.num 0) = pure ([], .num 0) := rfl
  have ha : forceArg C (.num 0) = pure ([], .num 0) := rfl
  unfold hoistWith
  extract_lets
  rw [hf]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  rw [h0]
  simp only [pure_bind, hc, ha, ite_self, List.nil_append]
  funext sc st m
  rfl

/-- The expression-to-statement direction is real: evaluating `x = 0` writes
`x = 0;` through the supplied statement entry, and returns the numeric value. -/
theorem knotF_hoist_assign_zero (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    (knotF C k (.hoist (.assign (.name "x") (.num 0))) : ElabM (SProg C × RawExpr)) =
      (do let Q ← k (.stmt (.assign (.name "x") (.num 0))); pure (Q, .num 0)) := by
  unfold knotF
  dsimp only
  rw [hoistWith_assign_zero C _ (hoistWithCallbacks_num C k 0)]
  change (do let Q ← elabStmtsPWith C (fun s => k (.stmt s)) [.assign (.name "x") (.num 0)]
             pure (Q, RawExpr.num 0)) = _
  simp [elabStmtsPWith]

end Solidity.ElabAgree
