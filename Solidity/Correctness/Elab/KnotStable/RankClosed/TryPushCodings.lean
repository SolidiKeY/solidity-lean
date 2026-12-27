import Solidity.Correctness.Elab.KnotEdges
import Solidity.Correctness.Elab.KnotStable.TryDecreases
import Solidity.Correctness.Elab.KnotStable.ReceiverPushDecreases
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputCodings

/-! # A value for `try`/`catch` and the receiver push: no request exceeds its statement

`g` values raw expressions, `R` relates an expression to what hoisting may return for it. Assumed:
`Conditions g`, and that an output is valued no more than its input. Then the pure passes raise
nothing (`prepared_le`), no request of the relation `Requests` is above its expression
(`requests_le`; the arms of built-in calls are outside it, and can ask for more:
`OutputCodings.requests_raise`), and for `asked g`, with `≤` for `<`, the inequalities of every
field of `TryBounds` (`try_bounds`) and of `ReceiverPushBounds` (`push_bounds`) hold. Decode checks
and bare binders hold no call and are valued zero (`check_zero`, `binder_zero`); a `.callRet` is
valued at its arguments.

A count of calls that adds a call to the maximum over its arguments meets the conditions, if it
counts no name that the passes write, such as `uint8` or `bytes` (`count_conditions`); the landed
`OutputCodings.codings` is one, in every scope (`codings_conditions`). A count of `abi.decode`
summed over all subexpressions does not, and `TryBounds` fails for it at some `try` (`sum_fails`):
the passes can repeat an argument. No weakest correction of the sum is claimed.
Not here: a strict decrease, `Goals.elabKernelTotal`, and the premise on `R`, which for `codings` is
`OutputCodings.outputsWithin_codings`. -/
namespace Solidity.ElabKnotLaws.RankClosed.TryPushCodings
open Semantics ElabV2 ElabV3 ElabAgree
open ElabAgree.StmtDecreases (Prepared)
open ElabAgree.TryDecreases (SimpleRaw DecodeCheck TryBounds)
open ElabAgree.HoistCallTailDecreases (Requests powerBlock)
open LoopCodings (most peak peaks most_le peaks_le peak_le calls callsList)
open OutputCodings (callWeights count coders codingCost codings coder_not_silent)
open ElabAgree.ReceiverPushDecreases (Received hoistedFirst getterCall pushOn)
/-- The names of the calls that the pure passes and the generated statements write:
conversions, byte marks and reads, `keccak256` of a key, and literals of bytes. -/
inductive Written : String → Prop
  | type (p : PrimTy) (n : Nat) : Written (tyName p n)
  | primitive {T} : (bytesTy? T).isSome ∨ (castTy? T).isSome ∨ T = "bool" ∨ T = "address" → Written T
  | fixed {f} : f ∈ ["bytes24", "uint8", "uint", "int", "bytes", "keccak256", bytesIndexName,
      bytesLitName] → Written f
  | bytePrefix (n : Nat) : Written ("#bytesPrefix" ++ toString n)
  | mark (n : Nat) : Written (abiBytesMark n)

/-- An atom, an operator or a tuple: neither a call nor a construction with named members. -/
def plain (e : RawExpr) : Bool := !(e matches .call .. | .named ..)

/-- **What `try_bounds` and `push_bounds` need of `g`.** -/
structure Conditions (g : RawExpr → Nat) : Prop where
  part : ∀ e, most g e.parts ≤ g e
  plain : ∀ e, plain e = true → g e ≤ most g e.parts
  written : ∀ f as, Written f → g (.call f as) ≤ most g as
  call : ∀ f as bs, most g bs ≤ most g as → g (.call f bs) ≤ g (.call f as)
  named : ∀ f ns as bs, most g bs ≤ most g as →
    g (.call f bs) ≤ g (.named f ns as) ∧ g (.named f ns bs) ≤ g (.named f ns as)
variable {g : RawExpr → Nat} {m : Nat}
theorem le_most {e : RawExpr} {es : List RawExpr} (h : e ∈ es) : g e ≤ most g es :=
  most_le.mp (Nat.le_refl _) e h
namespace Conditions
variable (h : Conditions g)
include h
theorem mem {e a : RawExpr} (ha : a ∈ e.parts) : g a ≤ g e := Nat.le_trans (le_most ha) (h.part e)
theorem node_le {e : RawExpr} (hp : TryPushCodings.plain e = true) (all : ∀ a ∈ e.parts, g a ≤ m) :
    g e ≤ m := Nat.le_trans (h.plain e hp) (most_le.mpr all)
theorem written_le {f : String} {as : List RawExpr} (hf : Written f) (all : ∀ a ∈ as, g a ≤ m) :
    g (.call f as) ≤ m := Nat.le_trans (h.written f as hf) (most_le.mpr all)
theorem tuple {as bs : List RawExpr} (le : most g bs ≤ most g as) : g (.tuple bs) ≤ g (.tuple as) :=
  Nat.le_trans (h.plain (.tuple bs) rfl) (Nat.le_trans le (h.part (.tuple as)))
end Conditions
/-- Bound a rewritten expression by what it was made of. -/
local macro "made " h:term : tactic => `(tactic|
  repeat' first
    | with_reducible assumption
    | exact Nat.zero_le _
    | with_reducible first
        | exact Conditions.call $h _ _ _ ‹_› | exact (Conditions.named $h _ _ _ _ ‹_›).2
        | exact Conditions.tuple $h ‹_›
    | (refine Conditions.mem $h ?_; simp only [RawExpr.parts, List.mem_cons, true_or, or_true]; done)
    | with_reducible first
        | refine Conditions.written_le $h (.type _ _) ?_ | refine Conditions.written_le $h (.mark _) ?_
        | refine Conditions.written_le $h (.bytePrefix _) ?_
    | (with_reducible refine Conditions.written_le $h (.fixed ?_) ?_; focus decide)
    | with_reducible refine Conditions.node_le $h rfl ?_
    | simp only [RawExpr.parts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
    | refine And.intro ?_ ?_
    | split)
open ElabNarrowBounds (Obs obs_pure obs_bind obs_any)
section Yields
variable {α β : Type} {Q : β → Prop} {x : Except String α}
private theorem yields_throw {s : String} : Obs (throw s) Q := nofun
private theorem yields_throw_bind {s} {f : α → Except String β} : Obs (throw s >>= f) Q := nofun
private theorem yields_step {v : α} {f : α → Except String β} (next : Obs (f v) Q) :
    Obs (pure v >>= f) Q := next
private theorem yields_have {j : PUnit → Except String β} {y : Except String β}
    (hj : ∀ u, Obs (j u) Q) (rest : (∀ u, Obs (j u) Q) → Obs y Q) : Obs y Q := rest hj
private theorem yields_ite {c : Prop} [Decidable c] {x y : Except String β} (yes : Obs x Q)
    (no : Obs y Q) : Obs (if c then x else y) Q := by split <;> assumption
private theorem yields_mapM {F : α → Except String RawExpr} {as : List α}
    (h : ∀ a ∈ as, Obs (F a) (g · ≤ m)) : Obs (as.mapM F) (most g · ≤ m) := by
  induction as with
  | nil => exact obs_pure (Nat.zero_le _)
  | cons a as ih =>
    rw [List.mapM_cons]
    exact obs_bind (h a (by simp)) fun _ ha => obs_bind (ih fun a ha => h a (by simp [ha]))
      fun _ hs => obs_pure (Nat.max_le.mpr ⟨ha, hs⟩)
end Yields
/-- Bound a join point `j` once for all its uses. -/
local macro "join " j:ident hj:ident : tactic => `(tactic| focus (
  extract_lets +onlyGivenNames $j:ident
  refine yields_have (j := $j) (fun _ => ?_) fun $hj => ?_
  dsimp -zeta only [$j:ident]
  rotate_left; clear_value $j:ident; rotate_left))
/-- Follow a pass to the values it returns; `more` handles its recursive calls. -/
local macro "walk " h:term " with " more:tacticSeq : tactic => `(tactic|
  repeat' first
    | with_reducible first
        | exact yields_throw | exact yields_throw_bind | exact obs_pure (Nat.le_refl _)
    | (with_reducible refine obs_pure ?_; made $h; done)
    | with_reducible refine yields_step ?_
    | ($more)
    | with_reducible refine yields_ite ?_ ?_
    | split)
/-- What a pass `F` returns below `e`: nothing above its argument. -/
private def Within (g : RawExpr → Nat) (F : RawExpr → Except String RawExpr) (e : RawExpr) : Prop :=
  ∀ a, a.nodes < e.nodes → Obs (F a) (g · ≤ g a)
section Passes
variable (h : Conditions g) {F : RawExpr → Except String RawExpr} {e a : RawExpr}
private theorem all_within (step : ∀ e, Within g F e → Obs (F e) (g · ≤ g e)) (e : RawExpr) :
    Obs (F e) (g · ≤ g e) := step e fun a _ => all_within step a
termination_by e.nodes
private theorem Within.to (ih : Within g F e) (n : a.nodes < e.nodes) (le : g a ≤ m) :
    Obs (F a) (g · ≤ m) := fun v hv => Nat.le_trans (ih a n v hv) le
private theorem Within.many (ih : Within g F e) {as : List RawExpr}
    (n : RawExpr.nodesList as < e.nodes) : Obs (as.mapM F) (most g · ≤ most g as) :=
  yields_mapM fun _ ha => ih.to (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (by
    have := RawExpr.nodes_lt_of_mem ha; omega)) n) (le_most ha)
include h
private theorem Within.low (ih : Within g F e) (ha : a ∈ e.parts) : Obs (F a) (g · ≤ g e) :=
  ih.to (RawExpr.measure_nodes.part e a ha) (h.mem ha)
/-- Run a pass on the parts of the node at hand. -/
local macro "descend " h:term ", " ih:term : tactic => `(tactic| first
  | with_reducible refine obs_bind (Within.low $h $ih (by
      simp only [RawExpr.parts, List.mem_cons, true_or, or_true])) fun _ _ => ?_
  | with_reducible refine obs_bind (Within.many $ih (by
      simp only [RawExpr.nodes]; omega)) fun _ _ => ?_)
private theorem mapMFuel_le (hF : ∀ e, Obs (F e) (g · ≤ g e)) (n : Nat) (e : RawExpr) :
    Obs (e.mapMFuel F n) (g · ≤ g e) := by
  induction n generalizing e with
  | zero => exact nofun
  | succ n ih =>
    rw [RawExpr.mapMFuel_succ]
    refine obs_bind (hF e) fun mid hm => ?_
    have ih : Within g (RawExpr.mapMFuel F n) mid := fun a _ => ih a
    suffices Obs _ (g · ≤ g mid) from fun v hv => Nat.le_trans (this v hv) hm
    cases mid <;> dsimp only <;> walk h with descend h, ih
/-- Selection by name may repeat an argument: a maximum does not see it. -/
private theorem selected_le (ps ns : List String) (as : List RawExpr) :
    most g (ps.map fun p => (lookupBy p (ns.zip as)).getD (.num 0)) ≤ most g as := by
  refine most_le.mpr fun a ha => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
  cases hl : lookupBy p (ns.zip as) with
  | none => exact h.node_le rfl nofun
  | some e => exact le_most (List.of_mem_zip (lookupBy_eq_some_mem hl)).2
theorem orderNamed_le (funs : List (Name × FunDecl)) (e : RawExpr) :
    Obs (e.orderNamed funs) (g · ≤ g e) := by
  refine mapMFuel_le h (fun e => ?_) _ e
  dsimp only
  walk h with with_reducible first
    | exact obs_pure (h.named _ _ _ _ (selected_le h _ _ _)).1
    | refine obs_any fun _ => ?_
variable [FreshNames] {C : Contract} {Γ : ECtx}
private theorem ext_le {e r : RawExpr} {f : String} (hm : extMember? C Γ e = some (r, f)) :
    g r ≤ g e := by
  unfold extMember? extRecv? at hm
  repeat' split at hm
  all_goals simp only [Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq,
    reduceCtorEq] at hm
  all_goals obtain ⟨rfl, _⟩ := hm; made h
private theorem fnCall_le (f : String) (a : RawExpr) (as : List RawExpr)
    (ih : Within g (fnPure C Γ) (.call f (a :: as))) :
    Obs (fnPure C Γ (.call f (a :: as))) (g · ≤ g (.call f (a :: as))) := by
  have small {b : RawExpr} (hb : b ∈ a :: as) : b.nodes < (RawExpr.call f (a :: as)).nodes :=
    RawExpr.measure_nodes.part _ b hb
  have many := ih.many (as := as) (by simp only [RawExpr.nodes, RawExpr.nodesList]; omega)
  have external {r k} (hm : extMember? C Γ a = some (r, k)) :
      Obs (fnPure C Γ r) (fun v => g (.field v k) ≤ g a) := fun v hv =>
    h.node_le rfl fun b hb => List.mem_singleton.mp hb ▸ ih.to (Nat.lt_of_le_of_lt
      (Nat.le_of_lt (extMember?_nodes hm)) (small List.mem_cons_self)) (ext_le h hm) v hv
  have inner := ih a (small List.mem_cons_self)
  by_cases enc : (f == "abi.encodeCall") = true
  · rw [fnPure_encodeCall C Γ f a as enc]
    extract_lets last
    have tail (a' : RawExpr) (ha : g a' ≤ g a) : Obs (last a') (g · ≤ g (.call f (a :: as))) := by
      dsimp -zeta only [last]
      split; case h_2 => exact yields_throw
      rename_i t
      extract_lets +onlyGivenNames actual
      have arg {b} (hb : b ∈ actual) : b.nodes + 1 < (RawExpr.call f [a, t]).nodes ∧ g b ≤ g t := by
        have := encodeCallActual_nodes hb
        have := RawExpr.nodes_pos a
        refine ⟨by simp only [RawExpr.nodes, RawExpr.nodesList]; omega, ?_⟩
        dsimp only [actual] at hb
        split at hb <;> first | exact h.mem hb | (cases List.mem_singleton.mp hb; exact Nat.le_refl _)
      clear_value actual
      split; case h_2 => exact yields_throw
      join emit emitted; rotate_left; walk h with with_reducible exact emitted ⟨⟩
      refine obs_bind (yields_mapM (g := g) (m := g t) fun x hx => ?_)
        fun bs hs => obs_pure (h.call _ _ _ ?_)
      · have ⟨n, low⟩ := arg (List.of_mem_zip hx).2
        refine obs_bind (P := fun c => c.nodes < (RawExpr.call f [a, t]).nodes ∧ g c ≤ g t)
          (fun c hc => ?_) fun c hc => obs_bind (ih.to hc.1 hc.2) fun d hd => by walk h with fail
        rcases ElabV3.FreshBounds.encodeCallArg_primitive hc with rfl | ⟨rfl, cast⟩
        · exact ⟨by omega, low⟩
        · exact ⟨by simp only [RawExpr.nodes, RawExpr.nodesList] at *; omega,
            h.written_le (.primitive cast) (by simpa using low)⟩
      · have : g (.tuple bs) ≤ g t := h.node_le rfl (most_le.mp hs)
        simp only [most]; omega
    split <;> first | exact obs_bind inner tail | exact obs_bind (external ‹_›) fun _ => tail _
  by_cases built : (encodeBuiltin f && (lookupBy f C.funs).isNone) = true
  · rw [fnPure_encodeBuiltin C Γ f a as enc built]
    refine obs_bind (yields_mapM (g := g) (m := most g (a :: as)) fun b hb =>
      obs_bind (ih.to (small hb) (le_most hb)) fun b' low => ?_) fun _ hs => obs_pure (h.call _ _ _ hs)
    clear many external inner ih small; dsimp only
    walk h with fail
  have last (a') (ha : g a' ≤ g a) : Obs (do pure (RawExpr.call f (a' :: (← as.mapM (fnPure C Γ)))))
      (g · ≤ g (.call f (a :: as))) :=
    obs_bind many fun _ hs => obs_pure (h.call _ _ _ (by simp only [most]; omega))
  by_cases value : (f == callValueName) = true
  · rw [fnPure_callValue C Γ f a as enc built value]; dsimp only
    split <;> first | exact obs_bind inner last | exact obs_bind (external ‹_›) fun _ => last _
  · rw [fnPure_call_cons C Γ f a as enc built value]; exact obs_bind inner last
theorem fnPure_le (e : RawExpr) : Obs (fnPure C Γ e) (g · ≤ g e) := by
  refine all_within (fun e ih => ?_) e
  cases e with
  | call f as =>
    cases as with
    | nil => rw [fnPure_call_nil]; exact obs_pure (Nat.le_refl _)
    | cons a as => exact fnCall_le h f a as ih
  | field a f =>
    have up := h.mem (e := .field a f) (a := a) List.mem_cons_self
    have near {r k} (hm : extMember? C Γ a = some (r, k)) := ih.to (Nat.lt_trans
      (extMember?_nodes hm) (RawExpr.measure_nodes.part _ a List.mem_cons_self)) (Nat.le_trans (ext_le h hm) up)
    have far {r k} (hm : extMember? C Γ (.field a f) = some (r, k)) :=
      ih.to (extMember?_nodes hm) (ext_le h hm)
    have inner := ih.low h (a := a) List.mem_cons_self
    generalize g (.field a f) = m at inner near far
    clear ih up; rw [fnPure_field_old]; dsimp only
    walk h with with_reducible first
      | exact near ‹_›
      | refine obs_bind inner fun _ _ => ?_
      | refine obs_bind (near ‹_›) fun _ _ => ?_
      | refine obs_bind (far ‹_›) fun _ _ => ?_
  | _ =>
    simp only [fnPure_other C Γ, fnPure_named, fnPure_tuple, fnPure_index, fnPure_binop, fnPure_unop,
      fnPure_ternary, fnPure_incDec, fnPure_newArr, fnPure_modular, fnPure_assign, fnPure_opAssign]
    walk h with descend h, ih
private theorem toBytes_le {n : Option Nat} {o e : RawExpr} (he : g e ≤ m) :
    Obs (toBytesAt? C Γ n o e) (g · ≤ m) := by
  unfold toBytesAt? toBytesAt widenBytes
  dsimp only
  walk h with with_reducible refine obs_any fun _ => ?_
omit h [FreshNames] in
/-- Marking the byte arguments of an encoding raises nothing. -/
private theorem marked_le {mark : RawExpr → RawExpr → RawExpr} (hm : ∀ o a, g (mark o a) ≤ g a)
    (os as : List RawExpr) : most g ((os.zip as).map fun (o, a) => mark o a) ≤ most g as := by
  refine most_le.mpr fun b hb => ?_
  obtain ⟨⟨o, a⟩, hz, rfl⟩ := List.mem_map.mp hb
  exact Nat.le_trans (hm o a) (le_most (List.of_mem_zip hz).2)
private theorem bytesCall_le (f : String) (as : List RawExpr)
    (ih : Within g (bytesPure C Γ) (.call f as)) :
    Obs (bytesPure C Γ (.call f as)) (g · ≤ g (.call f as)) := by
  by_cases array : f = "#array"
  · subst array; rw [bytesPure_call_array]; exact obs_pure (Nat.le_refl _)
  have many := ih.many (as := as) (by simp only [RawExpr.nodes]; omega)
  have top : most g as ≤ g (.call f as) := h.part (.call f as)
  rw [bytesPure_call C Γ f as array]
  extract_lets +onlyGivenNames mark
  have hm (o a : RawExpr) : g (mark o a) ≤ g a := by
    have := Nat.le_refl (g a)
    dsimp only [mark]; made h
  clear_value mark
  have back {b} (n : b.nodes < (RawExpr.call f as).nodes) (le : g b ≤ most g as) :
      Obs (bytesPure C Γ b >>= fun v => pure (RawExpr.call f [.call "bytes" [v]]))
        (g · ≤ g (.call f as)) :=
    obs_bind (ih.to n le) fun v hv => obs_pure (h.call _ _ _ (by
      simp only [most, Nat.max_zero]; made h))
  join body hbody
  · refine obs_bind many fun bs hs => ?_
    have one {a} (e : bs = [a]) : g a ≤ g (.call f as) :=
      Nat.le_trans (le_most (by simp [e])) (Nat.le_trans hs top)
    have marked := Nat.le_trans (marked_le (mark := fun o a => match o, a with
      | .tuple os, .tuple vs => .tuple ((os.zip vs).map fun (o, a) => mark o a)
      | _, _ => mark o a) (fun o a => by
        dsimp only
        split <;> first | exact h.tuple (marked_le hm _ _) | exact hm _ _) as bs) hs
    join user huser
    · walk h with with_reducible refine obs_bind (yields_mapM fun x hx =>
        toBytes_le h (Nat.le_trans (le_most (List.of_mem_zip hx).2) hs)) fun _ _ => ?_
    join abi habi; · walk h with first | with_reducible exact huser ⟨⟩ | exact obs_pure (h.call _ _ _ marked)
    join dyn hdyn; · walk h with with_reducible first | exact habi ⟨⟩ | exact obs_pure (one rfl)
    split; case h_2 => exact yields_step (hdyn ⟨⟩)
    split; case h_2 => exact yields_throw
    have ha := one (Prod.mk.inj ‹(as, bs) = _›).2
    clear hs marked huser habi hdyn many top ih one back
    dsimp only [widenBytes]
    walk h with with_reducible refine obs_any fun _ => ?_
  join erc herc; · walk h with with_reducible exact hbody ⟨⟩
  extract_lets +onlyGivenNames isBytes; clear_value isBytes
  join bytes hbytes; · walk h with with_reducible exact herc ⟨⟩
  join strings hstrings; · walk h with with_reducible exact hbytes ⟨⟩
  dsimp only
  walk h with first
    | with_reducible exact hstrings ⟨⟩
    | (with_reducible refine back ?_ ?_
       · simp only [RawExpr.nodes, RawExpr.nodesList]; omega
       · simp only [most, Nat.max_zero]; first | exact Nat.le_refl _ | made h)
theorem bytesPure_le (e : RawExpr) : Obs (bytesPure C Γ e) (g · ≤ g e) := by
  refine all_within (fun e ih => ?_) e
  cases e with
  | call f as => exact bytesCall_le h f as ih
  | field a f =>
    by_cases len : f = "length"
    · subst len; rw [bytesPure_field_length]; dsimp only; walk h with descend h, ih
    · rw [bytesPure_field C Γ a f len]; walk h with descend h, ih
  | _ =>
    simp only [bytesPure_other C Γ, bytesPure_named, bytesPure_tuple, bytesPure_index,
      bytesPure_binop, bytesPure_unop, bytesPure_ternary, bytesPure_incDec, bytesPure_newArr,
      bytesPure_modular, bytesPure_assign, bytesPure_opAssign, bytesAt]
    walk h with first
      | descend h, ih
      | with_reducible refine obs_bind (toBytes_le h ‹_›) fun _ _ => ?_
private theorem narrowNode_le {unc : Bool} (e : RawExpr) :
    Obs (narrowWrapNode C unc Γ e) (g · ≤ g e) := by
  unfold narrowWrapNode
  dsimp only
  walk h with first
    | cases ‹RawExpr.binop _ _ _ = .binop .shl _ _›
    | with_reducible refine obs_any fun _ => ?_
theorem narrowPure_le {unc : Bool} (e : RawExpr) : Obs (narrowPure C unc Γ e) (g · ≤ g e) := by
  refine all_within (fun e ih => ?_) e
  cases e with
  | num | name | bool | env | tuple | assign | opAssign =>
    rw [narrowPure] <;> first | exact obs_pure (Nat.le_refl _) | (intros; contradiction)
  | _ =>
    simp only [narrowPure_call, narrowPure_named, narrowPure_index, narrowPure_binop, narrowPure_unop,
      narrowPure_ternary, narrowPure_incDec, narrowPure_newArr, narrowPure_modular, narrowPure_field]
    walk h with first
      | descend h, ih
      | (intro v hv; refine Nat.le_trans (narrowNode_le h _ v hv) ?_; made h; done)
      | with_reducible refine obs_any fun _ => ?_
/-- **The passes before hoisting raise nothing.** -/
theorem prepared_le {sc : ElabScope} {s s' : RawStmt} (prep : Prepared C sc Γ s s') :
    most g s'.exprs ≤ most g s.exprs := by
  obtain ⟨s₁, s₂, s₃, order, fn, bytes, narrow⟩ := prep
  have pass {F : RawExpr → Except String RawExpr} {s t : RawStmt} (run : s.mapExprsM F = .ok t)
      (hF : ∀ e, Obs (F e) (g · ≤ g e)) : most g t.exprs ≤ most g s.exprs :=
    most_le.mpr fun y hy => by
      simpa using RawStmt.mapExprsM_own_bound F s t run y hy g 1 0 _ (Nat.le_refl 1)
        (fun _ hx => le_most hx) (fun x z hz => by simpa using hF x z hz)
  refine Nat.le_trans (pass narrow (narrowPure_le h)) (Nat.le_trans ?_
    (Nat.le_trans (pass fn (fnPure_le h)) (pass order (orderNamed_le h _))))
  obtain ⟨mid, run, bytes⟩ := StmtDecreases.bind_ok bytes
  refine Nat.le_trans ?_ (pass run (bytesPure_le h))
  split at bytes; case h_5 => cases bytes; exact Nat.le_refl _
  all_goals
    obtain ⟨c, hc, ⟨⟩⟩ := StmtDecreases.bind_ok bytes
    have := toBytes_le h (Nat.le_refl _) _ hc
    simp only [RawStmt.exprs, Option.toList_some, most]
    omega
end Passes
/-- The value at a request: `peak` at a statement; a `.callRet` is valued at its arguments alone. -/
def asked (g : RawExpr → Nat) : Call → Nat
  | .hoist e => g e
  | .callRet _ args .. => most g args
  | .stmt s => peak g s
theorem peak_child {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) :
    peak g t ≤ peak g s := peaks_le.mp ((peak_le.mp (Nat.le_refl _)).2 b hb) t ht
/-- Bound what a written statement holds. -/
local macro "small" : tactic => `(tactic|
  (try simp only [asked, peak, peaks, powerBlock, RawStmt.exprs, RawLoopSpec.exprs,
      List.flatMap_nil, Option.toList, most, Nat.max_le, Nat.zero_le, true_and, and_true,
      List.append_nil, List.nil_append]
   made (by assumption)))
section Requests
variable (h : Conditions g) {C : Contract} {R : RawExpr → RawExpr → Prop}
  (out : ∀ e e', R e e' → g e' ≤ g e)
include h out
private theorem output_le {a b : RawExpr} (o : HoistCallTailDecreases.Output R a b) : g b ≤ g a := by
  rcases o with ⟨x, rfl⟩ | o
  · made h
  · exact out _ _ o
theorem requests_le {e : RawExpr} {i : Call} (q : Requests C R e i) : asked g i ≤ g e := by
  induction q with
  | call => exact Nat.le_refl _
  | named f ns args => exact (h.named _ _ _ _ (selected_le h _ _ _)).1
  | @operand e a _ ha _ ih =>
    refine Nat.le_trans ih (h.mem ?_)
    cases e <;> first
      | exact ha
      | (cases ha <;> first | exact List.mem_cons_of_mem _ List.mem_cons_self | contradiction)
  | @generated e s q =>
    have top := h.part e
    have panic : g (.bytesLit ((encodePanic 0x11).map UInt8.toNat)) ≤ g e :=
      h.written_le (.fixed (by decide)) (by simp only [List.forall_mem_map]; intros; made h)
    cases q <;> simp only [RawExpr.parts, most, Nat.max_le] at top
    case power ha hb hs =>
      have := Nat.le_trans (output_le h out ha) top.1
      have := Nat.le_trans (output_le h out hb) top.2.1
      exact peaks_le.mp (by small) _ hs
    case shortCircuit ha hs =>
      have := Nat.le_trans (out _ _ ha) top.1; have := top.2.1; exact peaks_le.mp (by small) _ hs
    case ternary hc hs =>
      have := Nat.le_trans (out _ _ hc) top.1; have := top.2.1; have := top.2.2.1
      exact peaks_le.mp (by small) _ hs
    case assign o =>
      have := Nat.le_trans (output_le h out o) top.2.1; have := top.1; small
    case opAssign => have := top.1; have := top.2.1; small
end Requests
/-- No decode check holds a call: comparisons of a name with literals. -/
theorem check_zero (h : Conditions g) {rets t} (ht : DecodeCheck rets t) :
    asked g (.stmt t) = 0 := Nat.le_zero.mp (by
  cases ht <;> simp only [asked, peak, RawStmt.exprs, inTyCond, most] <;> small)
/-- A bare declaration holds no expression. -/
theorem binder_zero (T : RawTy) (x : String) : asked g (.stmt (.declMemory T x none)) = 0 := rfl
/-- **Every field of `TryBounds`**, at the bound "at most the value of the entry". -/
theorem try_bounds (h : Conditions g) [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop}
    (out : ∀ e e', R e e' → g e' ≤ g e) (e f args rets ok err code pnc other sc) :
    TryBounds C R (fun i _ => asked g i) e f args rets ok err code pnc other sc
      (peak g (.tryCall e f args rets ok err code pnc other) + 1) where
  operand s' Γ prep a ha i q := Nat.lt_succ_of_le <| Nat.le_trans (requests_le h out q)
    (Nat.le_trans (le_most ha) (Nat.le_trans (prepared_le h prep) (most_le.mpr
      (peak_le.mp (Nat.le_refl _)).1)))
  attempt _ _ raw _ _ simple := Nat.lt_succ_of_le <| most_le.mpr fun a ha => by
    have := simple a ha
    unfold SimpleRaw at this
    split at this <;> first | exact this.elim | made h
  check t ht := check_zero h ht ▸ Nat.succ_pos _
  own t ht := Nat.lt_succ_of_le <| ht.elim (peak_child (by simp [RawStmt.blocks]))
    fun ht => peak_child (by simp [RawStmt.blocks]) ht.2
  clause t ht := Nat.lt_succ_of_le <| by
    rcases ht with ht | ht | ht <;> exact peak_child (by simp [RawStmt.blocks]) ht
  binder T x _ _ := (binder_zero T x).symm ▸ Nat.succ_pos _
private theorem count_eqs (w : ExprWeights) (es : List RawExpr) :
    exprPotentials w es = most (exprPotential w) es := by
  induction es <;> simp_all [exprPotentials, most]

/-- **Counted calls along the deepest branch** meet the conditions, if no written name counts. -/
theorem count_conditions {c : String → Nat} (free : ∀ f, Written f → c f = 0) :
    Conditions (count c) where
  part e := by
    cases e <;> simp only [RawExpr.parts, count, exprPotential, count_eqs, callWeights, most] <;> omega
  plain e he := by
    cases e <;> first
      | (cases he; done)
      | (simp only [RawExpr.parts, count, exprPotential, count_eqs, callWeights, most]; omega)
  written f as hf := by simp [count, exprPotential, count_eqs, callWeights, free f hf]
  call f as bs le := by simpa [count, exprPotential, count_eqs, callWeights] using le
  named f ns as bs le := by simpa [count, exprPotential, count_eqs, callWeights] using le

/-- No call that the passes write is an encoder or decoder. -/
theorem written_free {f : String} (hf : Written f) : f ∉ coders := fun hc => by
  have heads : ∀ c ∈ coders, c.data.take 5 ∉ ["#abiB".data, "#byte".data] ∧
      c.data.take 3 ∉ ["boo".data, "uin".data, "int".data] ∧
      c ∉ ["bytes24", "uint8", "uint", "int", "bytes", "keccak256", bytesIndexName, bytesLitName] ∧
      c ∉ ["bool", "address"] := by decide
  obtain ⟨mark, type, fixed, whole⟩ := heads f hc
  cases hf with
  | type p n =>
    cases p <;> (unfold tyName at type; split at type <;> simp [toString, PrimTy.toStr] at type)
  | fixed h => exact fixed h
  | bytePrefix n => simp at mark
  | mark n => simp [abiBytesMark, toString] at mark
  | primitive h =>
    rcases h with h | h | h | h
    · exact coder_not_silent hc (.inr (.inr h))
    · exact coder_not_silent hc (.inl h)
    all_goals subst h; exact whole (by decide)

/-- **The landed count `codings sc` meets the conditions**, in every scope. -/
theorem codings_conditions (sc : ElabScope) : Conditions (codings sc) :=
  count_conditions fun _ hf => by simp [codingCost, written_free hf]

/-- **The inequalities of `ReceiverPushBounds`**, with `≤` for `<`: `first`, then `getter` and
`pushed` at each `Received`, then `late`. The structure itself asks for `<`. -/
theorem push_bounds (h : Conditions g) [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop}
    (out : ∀ e e', R e e' → g e' ≤ g e) {sc : ElabScope} {Γ : ECtx} {f : String}
    {args : List RawExpr} {a : RawExpr} :
    (∀ r b, Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) →
      (∀ e ∈ hoistedFirst b r, ∀ i, Requests C R e i →
        asked g i ≤ peak g (pushOn (.call f args) a)) ∧
      ∀ k as b', Received R b r k as b' →
        asked g (getterCall k as) ≤ peak g (pushOn (.call f args) a) ∧
        ∀ i, Requests C R b' i → asked g i ≤ peak g (pushOn (.call f args) a)) ∧
    ∀ T y x, asked g (.stmt (.declMemory T y (some (.name x)))) ≤ peak g (pushOn (.call f args) a) := by
  refine ⟨fun r b prep => ?_, fun T y x => Nat.le_trans (m := 0) (by small) (Nat.zero_le _)⟩
  have all : _ ≤ peak g (pushOn (.call f args) a) :=
    Nat.le_trans (prepared_le h prep) (most_le.mpr (peak_le.mp (Nat.le_refl _)).1)
  generalize peak g _ = m at all ⊢
  simp only [RawStmt.exprs, most, Nat.max_le] at all
  obtain ⟨hr, hb, _⟩ := all
  have hr := Nat.le_trans (h.mem (a := r) List.mem_cons_self) hr
  refine ⟨fun e he i q => Nat.le_trans (requests_le h out q) ?_, fun k as b' got => ?_⟩
  · unfold hoistedFirst at he
    split at he
    · exact Nat.le_trans (h.mem (e := .call _ _) he) hr
    · rcases List.mem_cons.mp he with rfl | he
      · exact hr
      · cases List.mem_singleton.mp he; exact hb
  · cases got with
    | getter _ prep =>
      refine ⟨most_le.mpr fun x hx => ?_, fun i q => Nat.le_trans (requests_le h out q) hb⟩
      rcases prep x hx with hx | ⟨y, hy, o⟩
      · exact Nat.le_trans (h.mem (e := .call _ _) hx) hr
      · exact Nat.le_trans (output_le h out o) (Nat.le_trans (h.mem (e := .call _ _) hy) hr)
    | value _ hc hb' => exact ⟨Nat.le_trans (h.part (.call k as)) (Nat.le_trans (out _ _ hc) hr),
        fun i q => Nat.le_trans (requests_le h out q) (Nat.le_trans (out _ _ hb') hb)⟩

/-- **A count of `abi.decode` summed over all subexpressions fails** at some `try`, even with `≤`
for `<`: the passes may repeat an argument. Here two parameters share a name. That `fnPure` also
writes the operand of `.selector` twice is an example in `Examples/ElabTotal/MeasureV3.lean`. -/
theorem sum_fails [FreshNames] : ∃ C sc e f args, ∀ p, p "abi.decode" = true → ∀ R, ¬ TryBounds C R
    (fun i _ => asked (calls p) i) e f args [] [] [] none [] [] sc
    (peak (calls p) (.tryCall e f args [] [] [] none [] []) + 1) := by
  let C : Contract := { vars := [] }; let d : RawExpr := .call "abi.decode" []
  let sc : ElabScope := { funs := [("f", { params := [("p", .uint), ("p", .uint)], body := [] })] }
  let t : RawStmt := .tryCall (.num 0) "f" [.call "f" [d, d]] [] [] [] none [] []
  have bytes {f : String} (h : f = "abi.decode" ∨ f = "f") {as : List RawExpr}
      (same : as.mapM (bytesPure C []) = .ok as) : bytesPure C [] (.call f as) = .ok (.call f as) := by
    have first {p : String} (hp : 0 < p.endPos.byteIdx) (ne : f.get 0 ≠ p.get 0) :=
      HoistConditional.prefix_first_ne_export f p hp ne
    have none : bytesTy? f = none := by
      unfold bytesTy?; rw [first (by decide) (by rcases h with rfl | rfl <;> decide)]; rfl
    rw [bytesPure_call _ _ _ _ (by rcases h with rfl | rfl <;> decide),
      first (p := "#bytesPrefix") (by decide) (by rcases h with rfl | rfl <;> decide), none, same]
    rcases h with rfl | rfl <;> rfl
  have run {F : RawExpr → Except String RawExpr} (zero : F (.num 0) = .ok (.num 0)) (one : F d = .ok d)
      (call : [d, d].mapM F = .ok [d, d] → F (.call "f" [d, d]) = .ok (.call "f" [d, d])) :
      t.mapExprsM F = .ok t := by
    have := call (by simp only [List.mapM_cons, List.mapM_nil, one]; rfl)
    simp only [t, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, zero, this]; rfl
  have fn : fnPure C [] d = .ok d := fnPure_call_nil ..
  have prep : Prepared C sc [] (.tryCall (.num 0) "f" [.named "f" ["p", "p"] [d, .num 0]] [] [] []
      .none [] []) t := by
    refine ⟨t, t, t, rfl, run ((fnPure_other C []).1 0) fn fun _ => ?_, ?_,
      run (by rw [narrowPure]; rfl; all_goals nofun) (by rw [narrowPure_call]; rfl) fun same => ?_⟩
    · rw [fnPure_call_cons C [] _ _ _ (by decide) (by decide) (by decide)]
      simp only [List.mapM_cons, List.mapM_nil, fn]; rfl
    · unfold bytesStmt; rw [run ((bytesPure_other C []).1 0) (bytes (.inl rfl) rfl) (bytes (.inr rfl))]; rfl
    · rw [narrowPure_call]; simp only [sc, same]; rfl
  refine ⟨C, sc, .num 0, "f", [.named "f" ["p", "p"] [d, .num 0]], fun p hp R b => ?_⟩
  have := (b.operand _ _ prep (.call "f" [d, d]) (by simp [t, RawStmt.exprs]) _ (.call _ _))
  simp [asked, d, calls, callsList, peak, peaks, most, hp] at this

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushCodings.push_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms push_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushCodings.codings_conditions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms codings_conditions
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushCodings.try_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms try_bounds
end Solidity.ElabKnotLaws.RankClosed.TryPushCodings
