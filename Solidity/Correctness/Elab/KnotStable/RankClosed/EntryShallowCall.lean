import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLastComponent
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputsPayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceOpenBoundsV2

/-!
# Last-component depth of hoisted call results

The call layer preserves the last-component depth when its inner hoister does.
The result bound follows production dispatch, including both encoder routes,
whose returned names have zero depth.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryShallowCall
open Semantics EntryLastComponent ElabControlProof ElabAgree

private theorem zero_le (p : Nat × Nat) : Le (0, 0) p := by
  obtain ⟨a, b⟩ := p
  unfold Le
  dsimp only
  omega

private abbrev Keeps {C : Contract} (p : Nat × Nat) (x : ElabM (SProg C × RawExpr)) : Prop :=
  ElabControlProof.Obs x (fun out => Le (depth out.2) p)

private theorem Keeps.mono {C : Contract} {p q : Nat × Nat} {x : ElabM (SProg C × RawExpr)}
    (h : Keeps p x) (le : Le p q) : Keeps q x :=
  fun sc st memo out st' memo' run => (h sc st memo out st' memo' run).trans le

private theorem named {C : Contract} {p : Nat × Nat} {x : ElabM (SProg C × RawExpr)}
    (h : ElabControlProof.Obs x (fun out => ∃ y, out.2 = .name y)) : Keeps p x := by
  intro sc st memo out st' memo' run
  obtain ⟨y, hy⟩ := h sc st memo out st' memo' run
  rw [hy, depth]
  exact zero_le p

private theorem keeps_name {C : Contract} (p : Nat × Nat) (P : SProg C) (x : String) :
    Keeps p (pure (P, .name x)) := by
  apply obs_pure
  exact zero_le p

private theorem retains {C : Contract} {e : RawExpr} {x : ElabM (SProg C × RawExpr)}
    (h : ElabControlProof.Obs x (fun out => out.2 = e ∨ ∃ y, out.2 = .name y)) : Keeps (depth e) x := by
  intro sc st memo out st' memo' run
  rcases h sc st memo out st' memo' run with he | ⟨y, hy⟩
  · rw [he]
    exact .refl _
  · rw [hy, depth]
    exact zero_le _

open Correctness.Lowering.Total.FunctionTypeParserLaws in
private theorem counted_false (f : String)
    (bytes : f.data.take 5 ≠ "bytes".data) (pref : f.data.take 12 ≠ "#bytesPrefix".data)
    (value : f.data ≠ callValueName.data) : counted f = false := by
  obtain ⟨l⟩ := f
  have other : ((⟨l⟩ : String) == callValueName) = false :=
    beq_eq_false_iff_ne.mpr fun h => value (congrArg String.data h)
  have shortBytes : l.take "bytes".length ≠ "bytes".data := bytes
  have shortPref : l.take "#bytesPrefix".length ≠ "#bytesPrefix".data := pref
  rw [counted, bytesTy?, startsWith_lit, startsWith_lit, decide_eq_false shortBytes,
    decide_eq_false shortPref, other]
  rfl

private theorem fixed_tolls (p : Nat × Nat) :
    toll "address" p = p ∧ toll "uint256" p = p ∧ toll "keccak256" p = p ∧
    toll "abi.encode" p = (0, 0) ∧ toll "abi.decode" p = p ∧ toll abiDecodeName p = p ∧
    toll "#bytesIndex" p = p ∧ toll "#sliceIndex" p = p ∧ toll "#sliceAt" p = p ∧
    toll "#sliceLength" p = p ∧ toll "#sliceDecode" p = p ∧ toll sliceViewName p = p ∧
    toll "#sliceDesc" p = p ∧ toll callValueName p = EntryLastComponent.up p := by
  have neutral (f : String) (hc : counted f = false) (he : encoder f = false) : toll f p = p := by
    rw [toll, hc, he]
    rfl
  have reset : toll "abi.encode" p = (0, 0) := by
    rw [toll, counted_false _ (by decide) (by decide) (by decide),
      show encoder "abi.encode" = true from by decide]
    rfl
  refine ⟨?_, ?_, ?_, reset, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, if_pos (by simp [counted])⟩ <;>
    exact neutral _ (counted_false _ (by decide) (by decide) (by decide)) (by decide)

private theorem bound_zero (t base tag : String) (x : RawExpr) (ss : Array RawStmt) :
    depth (ElabSliceOpen.bindBound t base tag x ss).1 = (0, 0) := by
  rw [ElabSliceOpen.bindBound_eq]
  split <;> (try split) <;> first | rfl | contradiction

private def ViewZero : Option SliceView → Prop
  | none => True
  | some v => depth v.off = (0, 0) ∧ depth v.fin = (0, 0)

open SliceOpenBoundsV2 (Runs) in
private theorem open_zero (recur : String → RawExpr → RawExpr → RawExpr → SliceM (Option SliceView))
    (node : RawExpr → SliceM RawExpr) (t : String) (b i j : RawExpr) :
    Runs (fun _ => True) (ElabSliceOpen.openWith recur node t b i j) ViewZero := by
  have next {α β} {x : SliceM α} {f : α → SliceM β} {Q : β → Prop}
      (h : ∀ a, Runs (fun _ => True) (f a) Q) : Runs (fun _ => True) (x >>= f) Q :=
    Runs.bind (P := fun _ => True) (fun _ _ _ => ⟨trivial, trivial⟩) (fun a _ => h a)
  unfold ElabSliceOpen.openWith
  extract_lets t toEnd body
  have work (outer : SliceView) : Runs (fun _ => True) (body outer) ViewZero := by
    dsimp -zeta -zetaHave only [body]
    apply next; intro i
    apply next; intro j
    apply next; intro ignored
    exact Runs.pure ⟨bound_zero .., bound_zero ..⟩
  clear_value body
  have stop : Runs (fun _ => True) (pure none) ViewZero := Runs.pure trivial
  repeat' first
    | with_reducible exact work _
    | with_reducible exact stop
    | (with_reducible apply next; intro value)
    | split

private theorem raw_open_zero (t : String) (b i j : RawExpr) (v : SliceView) (pre : List RawStmt)
    (run : inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre)) :
    depth v.off = (0, 0) ∧ depth v.fin = (0, 0) := by
  rw [ElabSliceOpen.inlineSliceOpen_raw_eq] at run
  simp only [StateT.run', StateT.run, Functor.map, StateT.map] at run
  have hz := (open_zero sliceOpen sliceNode t b i j (false, false) ([], [], 0, #[]) trivial).2
  generalize ho : ElabSliceOpen.openWith sliceOpen sliceNode t b i j (false, false)
    ([], [], 0, #[]) = out at run hz
  obtain ⟨⟨_ | w, flags⟩, vs, os, k, ss⟩ := out <;> cases run
  exact hz

attribute [local irreducible] depth depths

/-- Reduce concrete expression forms to the encoded depths of their children. -/
local macro "children" : tactic => `(tactic|
  simp only [depth, depths, fixed_tolls, step_eq, id, zero_sup, sup_zero, enc_sup, enc_zero,
    String.reduceEq, or_self, if_false, reduceCtorEq, not_false_eq_true] at *)

private theorem slice_add_le {p : Nat × Nat} (o k : RawExpr)
    (ho : Le (depth o) p) (hk : Le (depth k) p) : Le (depth (sliceAdd o k)) p := by
  refine le_iff.2 fun B => ?_
  have ho := le_iff.1 ho B
  have hk := le_iff.1 hk B
  unfold sliceAdd
  split <;> children <;> omega

private theorem slice_len_le {p : Nat × Nat} (v : SliceView)
    (hf : Le (depth v.fin) p) (ho : Le (depth v.off) p) : Le (depth v.len) p := by
  refine le_iff.2 fun B => ?_
  have hf := le_iff.1 hf B
  have ho := le_iff.1 ho B
  unfold SliceView.len sliceSub
  split <;> children <;> omega

private theorem slice_open_le {t : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt}
    (run : inlineSliceOpen t view = .ok (v, pre)) :
    Le (depth v.off) (depth view) ∧ Le (depth v.len) (depth view) := by
  rcases ElabCallHeight.inlineSliceOpen_cases t view v pre run with ⟨rfl, _⟩ | ⟨b, i, j, rfl⟩
  · have off : Le (depth v.off) (depth (.call "#sliceDesc" [.name v.base, v.off, v.fin])) := by
      refine le_iff.2 fun B => ?_
      children
      omega
    refine ⟨off, slice_len_le v (le_iff.2 fun B => ?_) off⟩
    children
    omega
  · obtain ⟨off, fin⟩ := raw_open_zero t b i j v pre run
    have lowOff : Le (depth v.off) (depth (.call "#sliceRaw" [b, i, j])) := by
      rw [off]
      exact zero_le _
    exact ⟨lowOff, slice_len_le v (by rw [fin]; exact zero_le _) lowOff⟩

private theorem slice_open_observed (t : String) (view : RawExpr) :
    ElabControlProof.Obs (ElabM.lift (inlineSliceOpen t view)) (fun out =>
      Le (depth out.1.off) (depth view) ∧ Le (depth out.1.len) (depth view)) :=
  obs_lift fun _ run => slice_open_le run

/-- Follow binds whose values affect the returned expression, and forget other intermediate values. -/
local syntax "keep " term,+ : tactic
local macro_rules
  | `(tactic| keep $hs,*) => `(tactic| repeat' first
    | with_reducible exact obs_throw
    | with_reducible exact keeps_name _ _ _
    | (first $[| with_reducible exact $(hs.getElems)]*)
    | (first $[| (with_reducible apply obs_bind $(hs.getElems); rintro ⟨_, _⟩ _)]*)
    | (with_reducible apply obs_pure; assumption)
    | (with_reducible apply obs_any; intro _)
    | split
    | extract_lets)

/-- Verify each shared continuation once, using the bounds of earlier continuations. -/
local macro "keep_tails " tails:ident+ " at " p:term " with " hs:term,+ : tactic => do
  let mut facts := hs.getElems
  let mut steps : Array (Lean.TSyntax `tactic) := #[]
  for tail in tails do
    steps := steps.push (← `(tactic| have : ∀ u, Keeps $p ($tail u) := fun u => by
      simp -zeta only [$tail:ident]
      keep $[$facts],*))
    steps := steps.push (← `(tactic| clear_value $tail:ident))
    facts := #[(← `(term| ‹∀ u, Keeps $p ($tail u)› _))] ++ facts
  `(tactic| ($[$steps:tactic];*))

variable {C : Contract} [FreshNames]
variable {rc : ElabRec C}

/-- The production call arm preserves depth given depth preservation for the inner
hoister and the result shapes of its encoder and memory-dispatch callbacks. -/
theorem call_keeps
    (innerDepth : ∀ a, Keeps (depth a) (rc.hoist a))
    (henc : ∀ std strs xs marks sel,
      ElabControlProof.Obs (rc.abiEncode std strs xs marks sel) (fun out => ∃ x, out.2 = .name x))
    (hmem : ∀ h ty xs, ElabControlProof.Obs (rc.fnMemoryDispatch h ty xs) (fun out => ∃ x, out.2 = .name x))
    (f : String) (args : List RawExpr) :
    Keeps (depth (.call f args)) (hoistWith C rc (.call f args)) := by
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
    generalize hp : depth (.call f args) = p
    have mem (h ty xs) : Keeps p (rc.fnMemoryDispatch h ty xs) := named (hmem h ty xs)
    -- Both guarded encoder routes return a name, including when the input depth is zero.
    have encode (std strs xs marks sel) : Keeps p (rc.abiEncode std strs xs marks sel) :=
      named (henc std strs xs marks sel)
    have callee (g rest) (hf : (f == callValueName) = true) (ha : args = .name g :: rest) :
        Keeps p (rc.hoist (.call g rest)) := by
      have hf := beq_iff_eq.mp hf
      subst f args p
      refine (innerDepth _).mono ?_
      simp only [depth, fixed_tolls, depths, zero_sup]
      exact toll_up g (.refl _)
    have cast (e) : Keeps p (castCapture C f e) :=
      named (UncheckedNegationEntryV2.castCapture_name C f e)
    have enum (m e) : Keeps p (enumCapture C m e) :=
      named (UncheckedNegationEntryV2.enumCapture_name C m e)
    keep_tails declared byName byValue structFinish structBuild structOrValue castTail enumTail
      at p with mem _ _ _, callee _ _ (by assumption) rfl, cast _, enum _ _
    have hbuiltin : ∀ u, Keeps p (builtinTail u) := by
      intro u
      simp -zeta only [builtinTail]
      refine obs_any fun scope => ?_
      extract_lets builtin addressTail decodeTail encodeTail selectorTail hashTail fallback
      have address (a) (hf : (builtin && f == "address") = true) (ha : args = [a]) :
          Keeps p (rc.hoist a) := by
        have hf := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hf).2
        subst f args p
        simpa only [depth, fixed_tolls, depths, sup_zero] using innerDepth a
      have capture (e) (he : Le (depth e) p) : Keeps p (addressCapture C e) :=
        (retains (UncheckedNegationEntryV2.addressCapture_shape C e)).mono he
      have hash := named (p := p) fun sc st memo out st' memo' run =>
        hash_result_name C rc.hoist rc.abiMemBytes rc.elabStmtsP f args sc st st' memo memo' out run
      have decode : Keeps p
          (abiDecodeWith C rc.hoist rc.abiMemBytes rc.elabStmtsP rc.abiDecodeBytes f args) := by
        by_cases front : f = "abi.decode"
        · subst f p
          match args with
          | [] | [_] | _ :: _ :: _ :: _ => exact obs_throw
          | [b, T] =>
            rw [decode_front_eq]
            split
            · exact obs_throw
            · exact (innerDepth _).mono (le_iff.2 fun B => by children; omega)
        · exact named fun sc st memo out st' memo' run =>
            decode_internal_result_name C _ _ _ _ f args front sc st st' memo memo' out run
      have erc : Keeps p (hoistERC7201With C rc.hoist args) := by
        match args with
        | [] | _ :: _ :: _ => exact obs_throw
        | [a] =>
          cases h : a.bytesLit? with
          | none =>
            rw [ElabAgree.hoistERC7201With_synth C rc.hoist a h]
            apply (innerDepth _).mono
            simp only [ElabAgree.erc7201Synth, depth, depths, fixed_tolls, step_eq, id, sup_zero]
            exact zero_le _
          | some bs =>
            rw [ElabAgree.hoistERC7201With_literal C rc.hoist a bs h]
            exact obs_pure (by rw [depth]; exact zero_le p)
      keep_tails addressTail decodeTail encodeTail selectorTail hashTail fallback at p with
        ‹∀ u, Keeps p (enumTail u)› _, address _ (by assumption) rfl, capture _ (by assumption), decode,
        encode _ _ _ _ _, hash, erc
      have word (T x : String) (guard : (builtin && f.startsWith "#bytesPrefix") = true) :
          Keeps p (rc.hoist (.call T [.name x])) := by
        have countedPrefix : counted f = true := by
          simp only [counted, (Bool.and_eq_true_iff.mp guard).2, Bool.or_true, Bool.true_or]
        subst p
        refine (innerDepth _).mono ?_
        simp only [depth, depths, sup_zero]
        rw [show toll f (depths args) = EntryLastComponent.up (depths args) from if_pos countedPrefix]
        exact toll_up T (zero_le _)
      keep ‹∀ u, Keeps p (fallback u)› _, word _ _ (by assumption)
    clear_value builtinTail
    keep hbuiltin _
  all_goals try (exfalso; contradiction)
  case h_10 =>
    rename_i b i n heq
    obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
    have held (a a' : RawExpr) (ha : Le (depth a') (depth a)) :
        Keeps (depth a) (captureExpr C a') :=
      (retains (ElabCallArgsGood.captureExpr_shape C a')).mono ha
    refine obs_bind (innerDepth b) ?_
    rintro ⟨_, b'⟩ hb
    refine obs_bind (held b b' hb) ?_
    rintro ⟨_, b''⟩ hb'
    refine obs_bind (innerDepth i) ?_
    rintro ⟨_, i'⟩ hi
    refine obs_bind (held i i' hi) ?_
    rintro ⟨_, i''⟩ hi'
    have request := (innerDepth (.binop .mod (.binop .shr b''
      (.binop .mulW (.num 8) (.binop .subW (.num (n - 1)) i''))) (.num 256))).mono
        (q := depth (.call "#bytesIndex" [b, i, .num n])) (le_iff.2 fun B => by
          have hb := le_iff.1 hb' B
          have hi := le_iff.1 hi' B
          children
          omega)
    keep request
  case h_11 =>
    rename_i off len k past heq
    obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
    refine obs_bind (innerDepth k) fun ⟨_, k'⟩ hk => ?_
    have at_index (x : RawExpr) (hx : Le (depth x) (depth k)) :
        Keeps (depth (.call "#sliceIndex" [off, len, k, past])) (rc.hoist (sliceAdd off x)) :=
      (innerDepth _).mono (slice_add_le _ _
        (le_iff.2 fun B => by children; omega)
        (hx.trans (le_iff.2 fun B => by children; omega)))
    keep at_index _ hk, at_index (.name _) (by rw [depth]; exact zero_le _)
  case h_12 =>
    rename_i view k heq
    obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
    refine obs_any fun _ => obs_bind (slice_open_observed _ _)
      fun ⟨v, pre⟩ small => ?_
    have request := (innerDepth (.index (.name v.base) (.call "#sliceIndex"
      [v.off, v.len, k, .field (.name v.base) "length"]))).mono
        (q := depth (.call "#sliceAt" [view, k])) (le_iff.2 fun B => by
          have off := le_iff.1 small.1 B
          have len := le_iff.1 small.2 B
          children
          omega)
    keep request
  case h_13 =>
    rename_i view heq
    obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
    refine obs_any fun _ => obs_bind (slice_open_observed _ _)
      fun ⟨v, pre⟩ small => ?_
    have request := (innerDepth v.len).mono
      (q := depth (.call "#sliceLength" [view])) (by simpa only [depth, depths, fixed_tolls, sup_zero] using small.2)
    keep request
  case h_14 =>
    rename_i view rest _ _ _ _ heq
    obtain ⟨rfl, rfl⟩ := RawExpr.call.inj heq
    refine obs_any fun _ => obs_bind (slice_open_observed _ _)
      fun ⟨v, pre⟩ small => ?_
    have request := (innerDepth (.call "abi.decode"
      (.call sliceViewName [.name v.base, v.off, v.len] :: rest))).mono
        (q := depth (.call "#sliceDecode" (view :: rest))) (le_iff.2 fun B => by
          have off := le_iff.1 small.1 B
          have len := le_iff.1 small.2 B
          children
          omega)
    keep request
  case h_15 => keep keeps_name _ _ _
  case h_16 => keep keeps_name _ _ _
  case h_21 => exact obs_pure (.refl _)

attribute [local irreducible] fnMemoryDispatchWith abiEncodeWith

/-- The call case of the layer supplied to `OutputsPayment.outputsWithin_of_layer`.
The structural hoister supplies `innerDepth` on the same callback record. -/
theorem call_layer (K : DecodeKnot C)
    (innerDepth : ∀ a, ElabControlProof.Obs ((callBodyRec C K).hoist a) (fun out => Le (depth out.2) (depth a)))
    (f : String) (args : List RawExpr) :
    ElabControlProof.Obs (knotF C K (.hoist (.call f args))) (fun out => Le (depth out.2) (depth (.call f args))) := by
  change Keeps _ (hoistWith C (callBodyRec C K) (.call f args))
  exact call_keeps innerDepth
    (fun std strs xs marks sel sc st memo out st' memo' run =>
      encode_result_name C _ std strs xs marks sel sc st st' memo memo' out run)
    (fun h ty xs => memory_dispatch_result_name C _ h ty xs) f args

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryShallowCall.call_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms call_layer

end Solidity.ElabKnotLaws.RankClosed.EntryShallowCall
