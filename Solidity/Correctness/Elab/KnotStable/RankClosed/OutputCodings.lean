import Solidity.Correctness.Elab.KnotStable.RankPotential.Outputs
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat

/-!
# Hoisting never raises the count of encoder and decoder calls

`codings sc e` is the most calls of encoders and decoders (`coders`) on one path of `e`, by
structural recursion. A name that `sc` declares as a function counts nothing, because
production calls that function instead of the built-in; its arguments still count.

* `hoisted_calm`: every hoisted value of the measured knot has no effect (`hasIncDec`), at
  every rank and contract. The hoister replaces a call by a name or by a hoisted value, and
  what it returns as written it has tested for effects.
* `outputs_count_zero`: so the value makes silent calls only (casts, byte literals), and every
  count that ignores those is zero.
* `outputsWithin_codings`: the count is not raised, in the form `RankOpen.outputs` asks for.
  The relation `CodingsWithin` holds for every scope, since `OutputsWithin` has none.
* `outputsWithin_codings_weight`: the same beside `Within C`.

No built-in or rewrite needs a corrected count here. `ecrecover_request_raises` is about
requests, not outputs. No potential is defined, and `Solidity.Goals.elabKernelTotal` stays
open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.OutputCodings
open Semantics ElabControlProof ElabAgree ElabAgree.HoistBuiltinDecreases RankPotential
open Correctness.Lowering.Total

/-! ## The count -/

mutual
/-- The most calls on one path of an expression, a call of `f` counting `u f`. A named
construction counts as the positional call it is rewritten to. -/
def count (u : String → Nat) : RawExpr → Nat
  | .num _ | .name _ | .bool _ | .env _ => 0
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => count u a
  | .index a b | .binop _ a b | .assign a b | .opAssign _ a b => max (count u a) (count u b)
  | .ternary a b c | .modular _ a b c => max (count u a) (max (count u b) (count u c))
  | .call f args | .named f _ args => u f + counts u args
  | .tuple args => counts u args
/-- The largest count of a list. -/
def counts (u : String → Nat) : List RawExpr → Nat
  | [] => 0
  | a :: args => max (count u a) (counts u args)
end

/-- The built-ins that encode or decode. -/
def coders : List String :=
  ["abi.encode", "abi.encodePacked", "abi.encodeWithSelector", "abi.encodeWithSignature",
    "abi.encodeCall", "string.concat", "bytes.concat", "abi.decode", abiDecodeName, "#sliceDecode"]

/-- A call of an encoder or decoder counts one, unless `sc` declares a function of that name. -/
def codingCost (sc : ElabScope) (f : String) : Nat :=
  if coders.contains f && sc.funs.all (·.1 != f) then 1 else 0

/-- The codings on one path of an expression, for names read in `sc`. -/
def codings (sc : ElabScope) : RawExpr → Nat := count (codingCost sc)

/-! ## Expressions without effects -/

/-- The calls that `RawExpr.hasIncDec` takes for no effect. -/
def Silent (f : String) : Prop :=
  (castTy? f).isSome = true ∨ f = bytesLitName ∨ (bytesTy? f).isSome = true

/-- The effects of an operator are those of its operands. -/
theorem node_effects : (∀ a f, (RawExpr.field a f).hasIncDec = a.hasIncDec) ∧
    (∀ op a, (RawExpr.unop op a).hasIncDec = a.hasIncDec) ∧
    (∀ a b, (RawExpr.index a b).hasIncDec = (a.hasIncDec || b.hasIncDec)) ∧
    (∀ op a b, (RawExpr.binop op a b).hasIncDec = (a.hasIncDec || b.hasIncDec)) ∧
    (∀ a b c, (RawExpr.ternary a b c).hasIncDec = (a.hasIncDec || b.hasIncDec || c.hasIncDec)) ∧
    ∀ op a b c, (RawExpr.modular op a b c).hasIncDec =
      (a.hasIncDec || b.hasIncDec || c.hasIncDec) := by
  simp [RawExpr.hasIncDec, RawExpr.any]

theorem name_effect (x : String) : (RawExpr.name x).hasIncDec = false := by
  simp [RawExpr.hasIncDec, RawExpr.any]
theorem num_effect (n : Nat) : (RawExpr.num n).hasIncDec = false := by
  simp [RawExpr.hasIncDec, RawExpr.any]

mutual
/-- An expression without effects makes silent calls only. -/
theorem count_silent {u : String → Nat} (hu : ∀ f, Silent f → u f = 0) (e : RawExpr)
    (h : e.hasIncDec = false) : count u e = 0 := by
  cases e with
  | num | name | bool | env => rfl
  | field a | unop _ a | newArr _ a =>
    exact count_silent hu a (by simpa [RawExpr.hasIncDec, RawExpr.any] using h)
  | index a b | binop _ a b =>
    simp only [node_effects, Bool.or_eq_false_iff] at h
    simp only [count, count_silent hu _ h.1, count_silent hu _ h.2, Nat.max_self]
  | ternary a b c | modular _ a b c =>
    simp only [node_effects, Bool.or_eq_false_iff] at h
    simp only [count, count_silent hu _ h.1.1, count_silent hu _ h.1.2, count_silent hu _ h.2,
      Nat.max_self]
  | incDec | named | assign | opAssign => simp [RawExpr.hasIncDec, RawExpr.any] at h
  | tuple args =>
    exact counts_silent hu args fun a ha => by
      simp [RawExpr.hasIncDec, RawExpr.any] at h
      exact h a ha
  | call f args =>
    simp only [RawExpr.hasIncDec, RawExpr.any, Bool.or_eq_false_iff] at h
    have none := hu f (by
      have := h.1
      unfold Silent
      cases hc : castTy? f <;> cases hb : bytesTy? f <;> simp_all)
    have rest := counts_silent hu args fun a ha => by
      have := h.2
      simp at this
      exact this a ha
    simp only [count, none, rest]
theorem counts_silent {u : String → Nat} (hu : ∀ f, Silent f → u f = 0) (args : List RawExpr)
    (h : ∀ a ∈ args, a.hasIncDec = false) : counts u args = 0 := by
  cases args with
  | nil => rfl
  | cons a args =>
    simp only [counts, count_silent hu a (h a (by simp)),
      counts_silent hu args fun b hb => h b (by simp [hb]), Nat.max_self]
end

/-- Encoders and decoders are not silent. -/
theorem coder_not_silent {f : String} (h : f ∈ coders) : ¬ Silent f := by
  have table : ∀ f ∈ coders, f.get 0 ≠ "uint".get 0 ∧ f.get 0 ≠ "int".get 0 ∧
      (f = "bytes.concat" ∨ f.get 0 ≠ "bytes".get 0) ∧
      f ≠ bytesLitName ∧ (match (none : Option (PrimTy × Nat)) with
        | some t => some t
        | none => match f with
          | "uint" | "uint256" => some (.uint, 256)
          | "int" | "int256" => some (.int, 256)
          | _ => none) = none := by decide
  obtain ⟨hu, hi, hb, lit, plain⟩ := table f h
  have first {p : String} (hp : 0 < p.endPos.byteIdx) (hne : f.get 0 ≠ p.get 0) :=
    HoistConditional.prefix_first_ne_export f p hp hne
  have narrow : narrowTy? f = none := by
    unfold narrowTy?; rw [first (by decide) hu, first (by decide) hi]; rfl
  have cast : castTy? f = none := by
    unfold castTy?
    rw [narrow]
    exact plain
  have bytes : bytesTy? f = none := by
    unfold bytesTy?
    rcases hb with rfl | hb
    · rw [show ("bytes.concat".drop 5).toNat? = none by
        rw [show "bytes.concat".drop 5 = ⟨".concat".data⟩ from
          FunctionTypeParserLaws.Str.drop_mk "bytes.concat".data 5,
          FunctionTypeRoundTrip.toNat?_mk]
        decide]
      split <;> rfl
    · rw [first (by decide) hb]; rfl
  simp only [Silent, cast, bytes, lit, Option.isSome_none, Bool.false_eq_true, or_self,
    not_false_eq_true]

theorem codingCost_silent (sc : ElabScope) (f : String) (h : Silent f) : codingCost sc f = 0 := by
  have : coders.contains f = false :=
    Bool.eq_false_iff.mpr fun hc => coder_not_silent (List.contains_iff_mem.mp hc) h
  simp only [codingCost, this, Bool.false_and, Bool.false_eq_true, if_false]

/-! ## Hoisted values -/

/-- Every successful result of `x` is an expression without effects. -/
abbrev Calm {C : Contract} (x : ElabM (SProg C × RawExpr)) : Prop :=
  Obs x (fun out => out.2.hasIncDec = false)

variable {C : Contract}

theorem calm_name (P : SProg C) (x : String) : Calm (pure (P, .name x)) :=
  obs_pure (name_effect x)

/-- An expression returned as written. -/
theorem calm_pure {e : RawExpr} (h : e.hasIncDec = false) (P : SProg C) : Calm (pure (P, e)) :=
  obs_pure h

theorem calm_named {x : ElabM (SProg C × RawExpr)}
    (h : Obs x (fun out => ∃ y, out.2 = .name y)) : Calm x := fun sc st memo out st' memo' run =>
  let ⟨y, hy⟩ := h sc st memo out st' memo' run
  (congrArg _ hy).trans (name_effect y)

/-- A capture keeps the expression or names it. -/
private theorem captured {a b : RawExpr} (h : a.hasIncDec = false) :
    b = a ∨ (∃ x, b = .name x) → b.hasIncDec = false
  | .inl same => same ▸ h
  | .inr ⟨x, same⟩ => same ▸ name_effect x

/-- Walk an arm: finish with a listed fact, bind one, or forget the stage; a returned
expression is calm by its parts and by the tests that led to it. -/
local syntax "walk " term,+ : tactic
local macro_rules
  | `(tactic| walk $hs,*) => `(tactic| repeat' first
    | with_reducible exact obs_throw
    | with_reducible exact calm_name _ _
    | (first $[| with_reducible exact $(hs.getElems)]*)
    | (first $[| (with_reducible apply obs_bind $(hs.getElems); rintro ⟨_, _⟩ _)]*)
    | (with_reducible apply obs_pure; assumption)
    | (with_reducible apply obs_pure; simp_all [node_effects, name_effect, num_effect]; done)
    | (with_reducible apply obs_any; intro _)
    | split
    | extract_lets)

variable [FreshNames]

section Captures
variable {e : RawExpr} (h : e.hasIncDec = false)
include h

theorem captureExpr_calm : Calm (captureExpr C e) := fun sc st memo out st' memo' run =>
  captured h (ElabCallArgsGood.captureExpr_shape C e sc st memo out st' memo' run)

theorem captureBefore_calm (later : List RawExpr) : Calm (captureBefore C e later) :=
  fun sc st memo out st' memo' run =>
    captured h (ElabCallArgsGood.captureBefore_shape C e later sc st memo out st' memo' run)

theorem forceArg_calm (expected : Option PrimTy) : Calm (forceArg C e expected) :=
  fun sc st memo out st' memo' run =>
    captured h (ElabAgree.HoistCallTailDecreases.forceArg_output (R := fun a b => b = a) rfl
      expected sc st memo out st' memo' run).symm

theorem narrowCapture_calm : Calm (narrowCapture C e) := by
  unfold narrowCapture; walk calm_name _ _

theorem addressCapture_calm : Calm (addressCapture C e) := by
  simp only [addressCapture, pure_bind]; walk calm_name _ _

end Captures

/-- The operands of a binary operator, in either schedule. -/
theorem hoistBinopWith_calm {H : RawExpr → ElabM (SProg C × RawExpr)} (op : BinOp)
    {a b : RawExpr} (ha : Calm (H a)) (hb : Calm (H b)) : Calm (hoistBinopWith C H op a b) := by
  have pair {a b : RawExpr} (ha : Calm (H a)) (hb : Calm (H b)) :
      Obs (hoistPairWith C H a b)
        (fun out => out.2.1.hasIncDec = false ∧ out.2.2.hasIncDec = false) := by
    unfold hoistPairWith
    dsimp only
    walk ha, captureExpr_calm (by assumption), captureBefore_calm (by assumption) _, hb,
      calm_pure (by simp_all; done) []
  unfold hoistBinopWith
  cases C.evalOrder.binaryLeftToRight <;> simp only [if_true, Bool.false_eq_true, if_false]
  · exact obs_bind (pair hb ha) fun ⟨_, _, _⟩ h => obs_pure (by simp_all [node_effects])
  · exact obs_bind (pair ha hb) fun ⟨_, _, _⟩ h => obs_pure (by simp_all [node_effects])

section Arms
variable {rc : ElabRec C}

/-- Run the hoister to the arm of the folded expression. -/
local macro "enter_arm " hf:ident : tactic => `(tactic| (
  unfold hoistWith
  rw [show (liftM (RawExpr.foldConst _) : ElabM RawExpr) = pure _ by rw [$hf:ident]; rfl]
  simp -zeta only [pure_bind]
  try dsimp +zetaDelta only))

/-- A member, an index and an assignment, over their hoisted parts. -/
private theorem read_calm {e s a b : RawExpr} (hf : e.foldConst = .ok s)
    (shape : (∃ f, s = .field a f) ∨ s = .index a b ∨ ∃ l, s = .assign l a)
    (ha : Calm (rc.hoist a)) (hb : Calm (rc.hoist b)) : Calm (hoistWith C rc e) := by
  rcases shape with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;> enter_arm hf <;>
    walk ha, hb, captureExpr_calm (by assumption), forceArg_calm (by assumption) _

/-- An increment and an allocation return a name, a named construction what its call does. -/
private theorem fresh_calm {e s a : RawExpr} {f : String} {ns : List String} {args : List RawExpr}
    (hf : e.foldConst = .ok s)
    (shape : (∃ op, s = .incDec op a) ∨ (∃ T, s = .newArr T a) ∨ s = .named f ns args)
    (call : ∀ f args, Calm (rc.hoist (.call f args))) : Calm (hoistWith C rc e) := by
  rcases shape with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> enter_arm hf <;> walk call _ _

private theorem unop_calm {e a : RawExpr} {op : UnOp} (hf : e.foldConst = .ok (.unop op a))
    (ha : Calm (rc.hoist a)) : Calm (hoistWith C rc e) := by
  enter_arm hf
  walk ha, narrowCapture_calm (by simp_all [node_effects])

/-- `addmod` and `mulmod` are rebuilt over their hoisted operands in either schedule. -/
private theorem modular_calm {e a b k : RawExpr} {op : ModOp}
    (hf : e.foldConst = .ok (.modular op a b k)) (hargs : rc.hoistArgs = hoistArgsWith C rc.hoist)
    (hh : ∀ x ∈ [a, b, k], Calm (rc.hoist x)) : Calm (hoistWith C rc e) := by
  have list (args : List RawExpr) (sub : ∀ x ∈ args, x ∈ [a, b, k]) :
      Obs (rc.hoistArgs args) (fun out => ∀ x ∈ out.2, x.hasIncDec = false) :=
    hargs ▸ ElabCallArgsGood.ordinary_good C (·.hasIncDec = false) name_effect _ args
      fun x hx => hh x (sub x hx)
  enter_arm hf
  walk hh k (by simp), list [a, b, k] (fun _ h => h), list [b, a] (by simp),
    captureExpr_calm (by assumption)

private theorem binop_calm {e a b : RawExpr} {op : BinOp} (hf : e.foldConst = .ok (.binop op a b))
    (hb : rc.hoistBinop = hoistBinopWith C rc.hoist) (ha : Calm (rc.hoist a))
    (hb' : Calm (rc.hoist b)) : Calm (hoistWith C rc e) := by
  have both := hoistBinopWith_calm op ha hb'
  rw [← hb] at both
  enter_arm hf
  walk ha, both, narrowCapture_calm (by assumption)

/-- A compound assignment returns its target, which production refuses with an effect. -/
private theorem opAssign_calm {e l r : RawExpr} {op : BinOp}
    (hf : e.foldConst = .ok (.opAssign op l r)) : Calm (hoistWith C rc e) := by
  enter_arm hf
  by_cases effect : l.hasIncDec = true
  · rw [if_pos effect]; exact obs_bind (P := fun _ => False) obs_throw fun _ h => h.elim
  · rw [if_neg effect]; exact obs_any fun _ => calm_pure (Bool.eq_false_iff.mpr effect) _

/-- A conditional is kept only if its branches have no effect. -/
private theorem ternary_calm {e c a b : RawExpr} (hf : e.foldConst = .ok (.ternary c a b))
    (hc : Calm (rc.hoist c)) : Calm (hoistWith C rc e) := by
  enter_arm hf
  with_reducible apply obs_bind hc
  rintro ⟨P, c'⟩ hc'
  have keep (Q : SProg C) (h : ¬ (a.hasIncDec = true ∨ b.hasIncDec = true)) :
      Calm (pure (Q, .ternary c' a b)) := obs_pure (by simp_all [node_effects])
  repeat' first
    | with_reducible exact calm_name _ _
    | with_reducible exact obs_bind (P := fun _ => False) obs_throw fun _ h => h.elim
    | (with_reducible refine keep _ fun h => ?_
       refine absurd ?_ (by with_reducible exact ‹¬ (_ || _) = true›)
       rcases h with h | h <;> simp only [h, Bool.or_true, Bool.true_or])
    | with_reducible exact obs_throw
    | (with_reducible apply obs_any; intro _)
    | split

local macro "smaller" : term => `(by simp only [RawExpr.nodes]; omega)

/-- **The structural arms**: hoisting an expression that is no ordinary call returns one
without effects, if hoisting smaller expressions and ordinary calls does. -/
theorem structural_calm (hb : rc.hoistBinop = hoistBinopWith C rc.hoist)
    (hargs : rc.hoistArgs = hoistArgsWith C rc.hoist) (e : RawExpr)
    (noncall : ∀ f args, e ≠ .call f args)
    (hh : ∀ a, a.nodes < e.nodes ∨ (∃ f args, a = .call f args) → Calm (rc.hoist a)) :
    Calm (hoistWith C rc e) := by
  cases hf : e.foldConst with
  | error err =>
    unfold hoistWith
    rw [show (liftM e.foldConst : ElabM RawExpr) = throw err by rw [hf]; rfl]
    exact obs_throw
  | ok s =>
  have small := ElabHoist.foldConst_nodes_le e s hf
  have call (f args) := hh (.call f args) (.inr ⟨f, args, rfl⟩)
  replace hh : ∀ a, a.nodes < s.nodes → Calm (rc.hoist a) :=
    fun a ha => hh a (.inl (Nat.lt_of_lt_of_le ha small))
  cases s with
  | num => enter_arm hf; exact obs_pure (num_effect _)
  | name => enter_arm hf; exact obs_pure (name_effect _)
  | bool | env => enter_arm hf; exact obs_pure (by simp [RawExpr.hasIncDec, RawExpr.any])
  | tuple => enter_arm hf; exact obs_throw
  | call f args =>
    rcases ElabHoist.foldConst_same_or_lit e _ hf with same | lit
    · exact (noncall _ _ same.symm).elim
    · cases lit
  | field a => exact read_calm hf (.inl ⟨_, rfl⟩) (hh a smaller) (hh a smaller)
  | unop _ a => exact unop_calm hf (hh a smaller)
  | index a b => exact read_calm hf (.inr (.inl rfl)) (hh a smaller) (hh b smaller)
  | binop op a b => exact binop_calm hf hb (hh a smaller) (hh b smaller)
  | ternary c a b => exact ternary_calm hf (hh c smaller)
  | modular op a b k =>
    exact modular_calm hf hargs fun x hx => hh x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp only [RawExpr.nodes] <;> omega)
  | assign l r => exact read_calm hf (.inr (.inr ⟨_, rfl⟩)) (hh r smaller) (hh r smaller)
  | opAssign => exact opAssign_calm hf
  | incDec => exact fresh_calm (f := "") (ns := []) (args := []) hf (.inl ⟨_, rfl⟩) call
  | newArr => exact fresh_calm (f := "") (ns := []) (args := []) hf (.inr (.inl ⟨_, rfl⟩)) call
  | named => exact fresh_calm (a := .num 0) hf (.inr (.inr rfl)) call

/-- Join points of the call arm, innermost first: every entry to one is calm, by the listed
facts and by the join points before it. -/
local syntax "walk_tails " ident* " with " term,+ : tactic
local macro_rules
  | `(tactic| walk_tails with $_,*) => `(tactic| skip)
  | `(tactic| walk_tails $tail $rest* with $hs,*) => `(tactic| (
    have h : ∀ u, Calm ($tail u) := by
      intro u
      simp -zeta only [$tail:ident]
      walk $hs,*
    clear_value $tail:ident
    walk_tails $rest* with h _, $hs,*))

theorem decode_calm (hh : ∀ a, Calm (rc.hoist a)) (f : String) (args : List RawExpr) :
    Calm (abiDecodeWith C rc.hoist rc.abiMemBytes rc.elabStmtsP rc.abiDecodeBytes f args) := by
  by_cases front : f = "abi.decode"
  · subst front
    match args with
    | [] | [_] | _ :: _ :: _ :: _ => exact obs_throw
    | [b, T] =>
      rw [decode_front_eq]
      walk hh _
  · exact calm_named fun sc st memo out st' memo' run =>
      decode_internal_result_name C _ _ _ _ f args front sc st st' memo memo' out run

/-- **Ordinary calls**: hoisting a call returns an expression without effects, if hoisting
does and the record's encoder and memory dispatch return names. -/
theorem call_calm (hh : ∀ a, Calm (rc.hoist a))
    (henc : ∀ std strs xs marks sel,
      Obs (rc.abiEncode std strs xs marks sel) (fun out => ∃ x, out.2 = .name x))
    (hmem : ∀ h ty xs, Obs (rc.fnMemoryDispatch h ty xs) (fun out => ∃ x, out.2 = .name x))
    (f : String) (args : List RawExpr) : Calm (hoistWith C rc (.call f args)) := by
  unfold hoistWith
  rw [show (liftM (RawExpr.call f args).foldConst : ElabM RawExpr) = pure (.call f args) from rfl]
  simp -zeta only [pure_bind]
  extract_lets
  split
  case h_17 =>
    rename_i heq
    obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
    extract_lets fields declared byName byValue structFinish structBuild structOrValue castTail
      enumTail markedArgs builtinTail
    have memory (h ty xs) := calm_named (hmem h ty xs)
    have encode (std strs xs marks sel) := calm_named (henc std strs xs marks sel)
    have cast (f e) : Calm (castCapture C f e) := by unfold castCapture; walk calm_name _ _
    have enum (n e) : Calm (enumCapture C n e) := by unfold enumCapture; walk calm_name _ _
    walk_tails declared byName byValue structFinish structBuild structOrValue castTail enumTail
      with memory _ _ _, hh _, cast _ _, enum _ _
    have henum : ∀ u, Calm (enumTail u) := by assumption
    have hbuiltin : ∀ u, Calm (builtinTail u) := by
      intro u
      simp -zeta only [builtinTail]
      apply obs_any
      intro scope
      extract_lets builtin addressTail decodeTail encodeTail selectorTail hashTail fallback
      have hhash : Calm (hoistHashWith C rc.hoist rc.abiMemBytes rc.elabStmtsP f args) :=
        calm_named fun sc st memo out st' memo' run =>
          hash_result_name C _ _ _ f args sc st st' memo memo' out run
      have hdecode := decode_calm hh f args
      have herc : Calm (hoistERC7201With C rc.hoist args) := by
        unfold hoistERC7201With; walk hh _
      walk_tails addressTail decodeTail encodeTail selectorTail hashTail fallback with
        henum _, hh _, addressCapture_calm (by assumption), hdecode, encode _ _ _ _ _, hhash, herc
      have hfallback : ∀ u, Calm (fallback u) := by assumption
      walk hfallback _, hh _
    clear_value builtinTail
    walk hbuiltin _
  all_goals try (exfalso; contradiction)
  case h_21 => simp_all
  all_goals walk hh _, captureExpr_calm (by assumption)

end Arms

/-! ## The knot -/

section Knot
variable {k : DecodeKnot C}

-- Keep the large producers folded while record projections are compared.
attribute [local irreducible] fnMemoryDispatchWith abiEncodeWith

/-- The structural hoister around `k` is calm where `k` is. -/
private theorem rec_calm (hk : ∀ e, Calm (k (.hoist e))) (e : RawExpr) :
    Calm ((callBodyRec C k).hoist e) := by
  rw [HoistConditional.structural_entry]
  split
  · exact hk _
  · rename_i noncall
    refine structural_calm (rc := callBodyRec C k) rfl rfl e (fun f args h => noncall f args h)
      fun a ha => ?_
    by_cases call : ∃ f args, a = .call f args
    · obtain ⟨f, args, rfl⟩ := call
      rw [HoistConditional.structural_entry]
      exact hk _
    · have := ha.resolve_right call
      exact rec_calm hk a
termination_by e.nodes

/-- The arm that `knotF` runs at an expression. -/
private theorem arm_calm (hk : ∀ e, Calm (k (.hoist e))) (e : RawExpr) :
    Calm (knotF C k (.hoist e)) := by
  change Calm (hoistWith C (callBodyRec C k) e)
  by_cases call : ∃ f args, e = .call f args
  · obtain ⟨f, args, rfl⟩ := call
    exact call_calm (rec_calm hk)
      (fun std strs xs marks sel sc st memo out st' memo' run =>
        encode_result_name C _ std strs xs marks sel sc st st' memo memo' out run)
      (fun h ty xs => memory_dispatch_result_name C _ h ty xs) f args
  · exact structural_calm rfl rfl e (fun f args h => call ⟨f, args, h⟩) fun a _ => rec_calm hk a
end Knot

variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- **No hoisted value has an effect**: at every rank and contract, a successful hoisting run
of the measured knot returns an expression whose calls are all silent. -/
theorem hoisted_calm (μ : ElabV2.Call → ElabScope → α) (C : Contract) :
    OutputsWithin (fun _ e' => e'.hasIncDec = false) (knotWith μ C) := by
  let Q : (i : ElabV2.Call) → ElabScope → ECtx × Nat → ElabV2.Call.Res C i → ECtx × Nat → Prop :=
    fun i _ _ out _ => match i, out with
      | .hoist _, out => out.2.hasIncDec = false
      | .stmt _, _ | .callRet .., _ => True
  have kept (K : DecodeKnot C) (hK : ElabV2.Sat Q K) : ElabV2.Sat Q (knotF C K) := by
    intro i sc st out st' memo memo' run
    cases i with
    | hoist e =>
      exact arm_calm (fun e sc st memo out st' memo' run =>
        hK (.hoist e) sc st out st' memo memo' run) e sc st memo out st' memo' run
    | stmt | callRet => trivial
  rintro e sc v ⟨st, memo, st', memo', run⟩
  exact rec_calm (fun e sc st memo out st' memo' run =>
    ElabV2.fix_induction (μ := μ) Q kept (.hoist e) sc st out st' memo memo' run)
    e sc st memo v st' memo' run

/-! ## The output relations -/

/-- `e'` counts no more codings than `e`, in every scope. -/
def CodingsWithin (e e' : RawExpr) : Prop := ∀ sc, codings sc e' ≤ codings sc e

/-- A hoisted value counts nothing at any cost that is zero on silent calls, so also where
`ecrecover` and `erc7201` cost something. -/
theorem outputs_count_zero (μ : ElabV2.Call → ElabScope → α) (C : Contract) {u : String → Nat}
    (hu : ∀ f, Silent f → u f = 0) :
    OutputsWithin (fun _ e' => count u e' = 0) (knotWith μ C) :=
  fun e sc v run => count_silent hu _ (hoisted_calm μ C e sc v run)

/-- **Hoisting never raises the count of codings**, at every measured knot. -/
theorem outputsWithin_codings (μ : ElabV2.Call → ElabScope → α) (C : Contract) :
    OutputsWithin CodingsWithin (knotWith μ C) := fun e sc v run sc' =>
  Nat.le_trans (Nat.le_of_eq (outputs_count_zero μ C (codingCost_silent sc') e sc v run))
    (Nat.zero_le _)

/-- **Both relations at once**: neither the count of codings nor the weight is raised. -/
theorem outputsWithin_codings_weight (μ : ElabV2.Call → ElabScope → α) (C : Contract) :
    OutputsWithin (fun e e' => CodingsWithin e e' ∧ Within C e e') (knotWith μ C) :=
  fun e sc v run => ⟨outputsWithin_codings μ C e sc v run, outputsWithin_knotWith μ C e sc v run⟩

omit [FreshNames] in
/-- Requests are another matter: `ecrecover` hoists an `abi.encode` of its arguments, which
counts one more than it does. A potential over `codings` must charge `ecrecover` too. -/
theorem ecrecover_request_raises : Request (.call "ecrecover" []) (.call "abi.encode" []) ∧
    codings { funs := [] } (.call "ecrecover" []) <
      codings { funs := [] } (.call "abi.encode" []) :=
  ⟨.ecrecover [], by decide⟩

-- Nested codings add up, and arguments of one call do not.
example : codings { funs := [] }
    (.call "abi.encode" [.call "abi.decode" [], .call "bytes.concat" []]) = 2 := by decide

/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutputCodings.outputsWithin_codings_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms outputsWithin_codings_weight

end Solidity.ElabKnotLaws.RankClosed.OutputCodings
