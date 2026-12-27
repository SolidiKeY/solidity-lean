import Solidity.Correctness.Elab.KnotStable.RankPotential.Outputs.Structural
import Solidity.Correctness.Elab.KnotStable.RankPotential.Outputs.Requests

/-! Hoisting an ordinary call never raises its `weight`, where the hoister that
the arm calls does not: `call_weighs`, over an arbitrary record whose encoder
and memory dispatch return names.

An arm of `hoistWith` at a call returns a captured name, a hoisted argument, the
hoisted value of an expression built from the call (`Requests.lean`), or, for
`erc7201` of a byte literal, a number.
Nothing here proves `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabControlProof

variable {C : Contract} [FreshNames]

/-- Walk an arm of a call: finish with a listed bound, bind one, or forget the
stage; a returned expression is within the bound of the stage it came from. -/
local syntax "weigh_call " term,+ : tactic
local macro_rules
  | `(tactic| weigh_call $hs,*) => `(tactic| repeat' first
    | with_reducible exact obs_throw
    | with_reducible exact name_weighs _ _ _
    | (first $[| with_reducible exact $(hs.getElems)]*)
    | (first $[| (with_reducible apply obs_bind $(hs.getElems); rintro ⟨_, _⟩ _)]*)
    | (with_reducible apply obs_pure; dsimp only at *; omega)
    | (with_reducible apply obs_any; intro _)
    | split
    | extract_lets)

/-- One join point of the call arm: every entry to it is within the bound. -/
local syntax "weigh_tail " ident ident " at " term " with " term,+ : tactic
local macro_rules
  | `(tactic| weigh_tail $h $tail at $e with $hs,*) => `(tactic| (
    have $h : ∀ u, Weighs C (weight C $e) ($tail u) := by
      intro u
      simp -zeta only [$tail:ident]
      weigh_call $hs,*
    clear_value $tail:ident))

theorem addressCapture_weighs (e : RawExpr) : Weighs C (weight C e) (addressCapture C e) := by
  have keep : Weighs C (weight C e) (pure ([], e)) := obs_pure (Nat.le_refl _)
  simp only [addressCapture, pure_bind]
  weigh_call keep

theorem enumCapture_weighs (n : Nat) (e : RawExpr) :
    Weighs C (weight C e) (enumCapture C n e) := by
  unfold enumCapture
  weigh_call captureExpr_weighs _

theorem castCapture_weighs (f : String) (e : RawExpr) :
    Weighs C (weight C e) (castCapture C f e) := by
  unfold castCapture
  weigh_call captureExpr_weighs _

section Arms
variable {rc : ElabRec C}

omit [FreshNames] in
/-- `erc7201` folds a byte literal to a number, else hoists its two hashes. -/
theorem erc7201_weighs (hh : ∀ a, Weighs C (weight C a) (rc.hoist a)) (args : List RawExpr) :
    Weighs C (weight C (.call "erc7201" args)) (hoistERC7201With C rc.hoist args) := by
  unfold hoistERC7201With
  split
  · dsimp only
    split
    · exact obs_pure (weight_pos (.call "erc7201" _))
    · exact (hh _).mono (erc7201_weight _)
  · exact obs_throw

theorem decode_weighs (hh : ∀ a, Weighs C (weight C a) (rc.hoist a)) (f : String)
    (args : List RawExpr) : Weighs C (weight C (.call f args))
      (abiDecodeWith C rc.hoist rc.abiMemBytes rc.elabStmtsP rc.abiDecodeBytes f args) := by
  by_cases front : f = "abi.decode"
  · subst front
    match args with
    | [] | [_] | _ :: _ :: _ :: _ => exact obs_throw
    | [b, T] =>
      rw [decode_front_eq]
      split
      · exact obs_throw
      · exact (hh _).mono (decode_weight b T _)
  · exact named_weighs _ fun sc st memo out st' memo' run =>
      decode_internal_result_name C _ _ _ _ f args front sc st st' memo memo' out run

/-- **Ordinary calls**: hoisting a call weighs at most the call, if hoisting any
expression does and the record's encoder and memory dispatch return names. -/
theorem call_weighs (hh : ∀ a, Weighs C (weight C a) (rc.hoist a))
    (henc : ∀ std strs xs marks sel,
      Obs (rc.abiEncode std strs xs marks sel) (fun out => ∃ x, out.2 = .name x))
    (hmem : ∀ h ty xs, Obs (rc.fnMemoryDispatch h ty xs) (fun out => ∃ x, out.2 = .name x))
    (f : String) (args : List RawExpr) :
    Weighs C (weight C (.call f args)) (hoistWith C rc (.call f args)) := by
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
    have memory (h ty xs) := named_weighs (C := C) (.call f args) (hmem h ty xs)
    have encode (std strs xs marks sel) :=
      named_weighs (C := C) (.call f args) (henc std strs xs marks sel)
    have argument (a) (h : a ∈ args) := (hh a).mono (argument_weight f h)
    have callee (g rest) (hf : (f == callValueName) = true) (ha : args = .name g :: rest) :
        Weighs C (weight C (.call f args)) (rc.hoist (.call g rest)) := by
      rw [eq_of_beq hf, ha]
      exact (hh _).mono (redirect_weight g rest)
    weigh_tail hdeclared declared at (.call f args) with memory _ _ _
    weigh_tail hbyName byName at (.call f args) with hdeclared _, memory _ _ _
    weigh_tail hbyValue byValue at (.call f args) with
      hbyName _, memory _ _ _, callee _ _ (by assumption) rfl
    weigh_tail hfinish structFinish at (.call f args) with hbyName _
    weigh_tail hbuild structBuild at (.call f args) with hfinish _
    weigh_tail hstruct structOrValue at (.call f args) with hbuild _, hbyValue _
    weigh_tail hcast castTail at (.call f args) with
      hstruct _, argument _ (by simp), castCapture_weighs _ _
    weigh_tail henum enumTail at (.call f args) with
      hcast _, argument _ (by simp), enumCapture_weighs _ _
    have hbuiltin : ∀ u, Weighs C (weight C (.call f args)) (builtinTail u) := by
      intro u
      simp -zeta only [builtinTail]
      apply obs_any
      intro scope
      extract_lets builtin addressTail decodeTail encodeTail selectorTail hashTail fallback
      have hhash : Weighs C (weight C (.call f args))
          (hoistHashWith C rc.hoist rc.abiMemBytes rc.elabStmtsP f args) :=
        named_weighs _ fun sc st memo out st' memo' run =>
          hash_result_name C _ _ _ f args sc st st' memo memo' out run
      have hdecode := decode_weighs hh f args
      weigh_tail haddress addressTail at (.call f args) with
        henum _, argument _ (by simp), addressCapture_weighs _
      weigh_tail hdecodeTail decodeTail at (.call f args) with haddress _, hdecode
      weigh_tail hencode encodeTail at (.call f args) with hdecodeTail _, encode _ _ _ _ _
      weigh_tail hselector selectorTail at (.call f args) with hencode _, encode _ _ _ _ _
      weigh_tail hhashTail hashTail at (.call f args) with hselector _, hhash
      have hfallback : ∀ u, Weighs C (weight C (.call f args)) (fallback u) := by
        intro u
        simp -zeta only [fallback]
        split
        · rename_i named
          have here : f = "erc7201" := eq_of_beq (Bool.and_eq_true_iff.mp named).2
          subst here
          exact obs_bind (erc7201_weighs hh args) fun out hout => obs_pure hout
        · exact hhashTail _
      clear_value fallback
      split
      · split
        · extract_lets prefixBody
          split
          · rename_i width
            have width := of_decide_eq_true (Bool.and_eq_true_iff.mp width).2
            simp -zeta only [prefixBody]
            weigh_call hfallback _, (hh _).mono (prefix_cast_weight f _ width _)
          · exact fun _ _ _ _ _ _ run => nomatch run
        · exact fun _ _ _ _ _ _ run => nomatch run
      · exact hfallback _
    clear_value builtinTail
    weigh_call hbuiltin _
  all_goals try (exfalso; contradiction)
  case h_10 =>
    rename_i b i n heq
    obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
    refine obs_bind (hh b) fun ⟨_, b'⟩ hb => obs_bind (captureExpr_weighs b') fun ⟨_, b''⟩ hb' =>
      obs_bind (hh i) fun ⟨_, i'⟩ hi => obs_bind (captureExpr_weighs i') fun ⟨_, i''⟩ hi' => ?_
    have request := (hh _).mono (bytes_index_weight n (Nat.le_trans hb' hb) (Nat.le_trans hi' hi))
    weigh_call request
  case h_11 =>
    rename_i off len k past heq
    obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
    refine obs_bind (hh k) fun ⟨_, k'⟩ hk => ?_
    have direct := (hh _).mono (slice_index_weight off len past hk)
    have held (x : String) := (hh _).mono
      (slice_index_weight (C := C) off len past (k' := .name x) (weight_pos k))
    weigh_call direct, held _
  case h_12 =>
    rename_i view k heq
    obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
    refine obs_any fun _ => obs_bind (obs_lift fun out run =>
      slice_at_weight (C := C) (k := k) run) fun ⟨v, pre⟩ small => ?_
    have request := (hh _).mono small
    weigh_call request
  case h_13 =>
    rename_i view heq
    obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
    refine obs_any fun _ => obs_bind (obs_lift fun out run =>
      slice_length_weight (C := C) run) fun ⟨v, pre⟩ small => ?_
    have request := (hh _).mono small
    weigh_call request
  case h_14 =>
    rename_i view rest _ _ _ _ heq
    obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
    refine obs_any fun _ => obs_bind (obs_lift fun out run =>
      slice_decode_weight (C := C) rest run) fun ⟨v, pre⟩ small => ?_
    have request := (hh _).mono small
    weigh_call request
  case h_15 => weigh_call captureExpr_weighs _
  case h_16 => weigh_call captureExpr_weighs _
  case h_21 => exact obs_pure (Nat.le_refl _)

end Arms
end Solidity.ElabKnotLaws.RankPotential
