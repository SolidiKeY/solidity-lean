import Solidity.Syntax.Elab.MeasureV3.Preprocessing

/-!
# Byte preprocessing heights for arbitrary fresh names

Staging module for the byte-preprocessing and statement-height bounds that
`Solidity.Correctness.Elab.KnotEdges` proves for every `FreshNames` instance.
The statements are exactly those of `KnotEdges`; the composing consolidation
moves them into `MeasureV3.Preprocessing`. Function preprocessing reuses
`ElabV3.fnPure_weighted_height_fresh` and `ElabV3.fnPure_statement_call_height_fresh`.
-/

namespace Solidity.ElabV3.PreprocessingGeneral

open Semantics
open ElabCallHeight (implicitByteCast_height)

private theorem byteBind_ok {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (run : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error err => cases run
  | ok a => exact ⟨a, rfl, run⟩

section FunctionPreprocessing

variable [FreshNames]

/-- Both branches of the actual function pass bound the whole statement at the
context read by that pass, including the direct callee's cost. -/
theorem fnStmt_entry_stmtHeight_fresh (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (run : (match s with
      | .call (.name f) args => if f == callValueName then do
          let e ← fnPure C Γ (.call f args)
          pure (RawStmt.call (.name f) (match e with | .call _ as => as | _ => args))
        else s.mapExprsM (fnPure C Γ)
      | _ => s.mapExprsM (fnPure C Γ)) = .ok out) :
    ElabV2.stmtHeight out ≤ 12 * ElabV2.stmtHeight s + 9 := by
  have mapped (a b : RawStmt) (h : a.mapExprsM (fnPure C Γ) = .ok b) :
      ElabV2.stmtHeight b ≤ 12 * ElabV2.stmtHeight a + 9 :=
    RawStmt.mapExprsM_stmtHeight (fnPure C Γ) a b h 12 0 (by decide)
      (fun a b h => by simpa only [Nat.add_zero] using fnPure_weighted_height_fresh C Γ a b h)
  split at run
  next f args =>
    split at run
    · obtain ⟨e, he, finish⟩ := byteBind_ok run
      cases finish
      have measured := fnPure_weighted_height_fresh C Γ _ e he
      have reserve := ElabV3.call_cost_le f
      cases e <;> simp only [ElabV2.stmtHeight, ElabCallHeight.height] at measured ⊢ <;> omega
    · exact mapped _ _ run
  next => exact mapped _ _ run

end FunctionPreprocessing

section BytePreprocessing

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

section FunctionStage

variable [FreshNames]

/-- Byte statement preprocessing bounds its own expressions for any
fresh-name spelling; nested statements are not counted by `exprs`. -/
theorem bytesStmt_weighted_height_fresh (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (h : bytesStmt C Γ s = .ok out) :
    ElabCallHeight.heights out.exprs ≤ 16 * ElabCallHeight.heights s.exprs + 10 :=
  bytesStmt_own_height C Γ s out h (bytesPure_weighted_height_fresh C Γ)

/-- The three expression passes compose for any fresh-name spelling. -/
theorem fnPure_bytes_narrow_height_fresh (C : Contract) (unc : Bool) (Γ : ECtx)
    (e fnOut byteOut out : RawExpr) (hf : fnPure C Γ e = .ok fnOut)
    (hb : bytesPure C Γ fnOut = .ok byteOut) (hn : narrowPure C unc Γ byteOut = .ok out) :
    ElabCallHeight.height out ≤ 2112 * ElabCallHeight.height e := by
  have := fnPure_weighted_height_fresh C Γ e fnOut hf
  have := bytesPure_weighted_height_fresh C Γ fnOut byteOut hb
  have : ElabCallHeight.height out ≤ 11 * ElabCallHeight.height byteOut :=
    ElabNarrowBounds.narrowPure_height_le_fresh C unc Γ byteOut out hn
  omega

/-- The byte/narrow suffix transports own-expression maximum height for any
fresh-name spelling. Contexts may differ. -/
theorem bytesStmt_narrow_weighted_height_fresh (C : Contract) (Γb Γn : ECtx) (unc : Bool)
    (s b out : RawStmt) (hb : bytesStmt C Γb s = .ok b)
    (hn : b.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabCallHeight.heights out.exprs ≤ 176 * ElabCallHeight.heights s.exprs + 110 := by
  have := bytesStmt_weighted_height_fresh C Γb s b hb
  have := ElabV3.mapExprsM_weighted_height 11 (by decide) (narrowPure C unc Γn)
    (ElabNarrowBounds.narrowPure_height_le_fresh C unc Γn) b out hn
  omega

/-- Mapping the function pass and then the byte/narrow suffix, for any
fresh-name spelling. Only this explicit three-pass sequence is covered. -/
theorem fnStmt_bytes_narrow_weighted_height_fresh (C : Contract) (Γf Γb Γn : ECtx)
    (unc : Bool) (s f b out : RawStmt) (hf : s.mapExprsM (fnPure C Γf) = .ok f)
    (hb : bytesStmt C Γb f = .ok b)
    (hn : b.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabCallHeight.heights out.exprs ≤ 2112 * ElabCallHeight.heights s.exprs + 110 := by
  have := ElabV3.mapExprsM_weighted_height 12 (by decide) (fnPure C Γf)
    (fnPure_weighted_height_fresh C Γf) s f hf
  have := bytesStmt_narrow_weighted_height_fresh C Γb Γn unc f b out hb hn
  omega

/-- The exact function-preprocessing split used by statement entry bounds its
own expressions for any fresh-name spelling. -/
theorem fnStmt_entry_height_fresh (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (h : (match s with
      | .call (.name f) args =>
        if f == callValueName then do
          let e ← fnPure C Γ (.call f args)
          pure (RawStmt.call (.name f) (match e with | .call _ as => as | _ => args))
        else s.mapExprsM (fnPure C Γ)
      | _ => s.mapExprsM (fnPure C Γ)) = .ok out) :
    ElabCallHeight.heights out.exprs ≤ 12 * ElabCallHeight.heights s.exprs + 108 := by
  split at h
  · split at h
    · obtain ⟨e, he, h⟩ := byteBind_ok h
      cases h
      have hh := fnPure_statement_call_height_fresh C Γ _ _ e he
      cases e <;> exact hh
    · have := ElabV3.mapExprsM_weighted_height 12 (by decide) (fnPure C Γ)
        (fnPure_weighted_height_fresh C Γ) _ out h
      omega
  · have := ElabV3.mapExprsM_weighted_height 12 (by decide) (fnPure C Γ)
      (fnPure_weighted_height_fresh C Γ) _ out h
    omega

/-- The whole function stage before hoisting: statement-entry function
preprocessing, then byte and narrow preprocessing, bounds the whole statement
height for any fresh-name spelling. Child blocks are unchanged by these passes. -/
theorem fnStmt_bytes_narrow_stmtHeight_fresh (C : Contract) (Γf Γb Γn : ECtx) (unc : Bool)
    (s f mid out : RawStmt)
    (entry : (match s with
      | .call (.name g) args => if g == callValueName then do
          let e ← fnPure C Γf (.call g args)
          pure (RawStmt.call (.name g) (match e with | .call _ as => as | _ => args))
        else s.mapExprsM (fnPure C Γf)
      | _ => s.mapExprsM (fnPure C Γf)) = .ok f)
    (bytes : bytesStmt C Γb f = .ok mid)
    (narrow : mid.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabV2.stmtHeight out ≤ 2112 * ElabV2.stmtHeight s + 1703 := by
  have := fnStmt_entry_stmtHeight_fresh C Γf s f entry
  have := bytesStmt_narrow_stmtHeight_fresh C Γb Γn unc f mid out bytes narrow
  omega

end FunctionStage

/-! The `KnotEdges` statements, verbatim, follow from the staged theorems. -/

section KnotEdgesStatements

variable [FreshNames]

example (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (run : (match s with
      | .call (.name f) args => if f == callValueName then do
          let e ← fnPure C Γ (.call f args)
          pure (RawStmt.call (.name f) (match e with | .call _ as => as | _ => args))
        else s.mapExprsM (fnPure C Γ)
      | _ => s.mapExprsM (fnPure C Γ)) = .ok out) :
    ElabV2.stmtHeight out ≤ 12 * ElabV2.stmtHeight s + 9 :=
  fnStmt_entry_stmtHeight_fresh C Γ s out run

example (C : Contract) (Γ : ECtx) (e out : RawExpr)
    (h : bytesPure C Γ e = .ok out) : ElabCallHeight.height out ≤ 16 * ElabCallHeight.height e :=
  bytesPure_weighted_height_fresh C Γ e out h

example (C : Contract) (Γb Γn : ECtx) (unc : Bool) (s mid out : RawStmt)
    (bytes : bytesStmt C Γb s = .ok mid)
    (narrow : mid.mapExprsM (narrowPure C unc Γn) = .ok out)
    (byteHeight : ∀ a b, bytesPure C Γb a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a) :
    ElabV2.stmtHeight out ≤ 176 * ElabV2.stmtHeight s + 119 :=
  bytesStmt_narrow_stmtHeight_of_byteHeight C Γb Γn unc s mid out bytes narrow byteHeight

example (C : Contract) (Γb Γn : ECtx) (unc : Bool) (s mid out : RawStmt)
    (bytes : bytesStmt C Γb s = .ok mid)
    (narrow : mid.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabV2.stmtHeight out ≤ 176 * ElabV2.stmtHeight s + 119 :=
  bytesStmt_narrow_stmtHeight_fresh C Γb Γn unc s mid out bytes narrow

end KnotEdgesStatements

example (C : Contract) (Γb Γn : ECtx) (unc : Bool) (s mid out : RawStmt)
    (bytes : bytesStmt C Γb s = .ok mid)
    (narrow : mid.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabV2.stmtHeight out ≤ 176 * ElabV2.stmtHeight s + 119 :=
  bytesStmt_narrow_stmtHeight C Γb Γn unc s mid out bytes narrow

end Solidity.ElabV3.PreprocessingGeneral
