import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

namespace Solidity.ElabAgree.HoistFunctionValue
open Semantics
/-- Two elaborations run alike from one complete state: same error or same
output, context, fresh counter and memo. -/
def RunEq {β : Type} (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (x y : ElabM β) : Prop :=
  x sc st memo = y sc st memo

section
variable {β γ : Type} {sc : ElabScope} {st : ECtx × Nat} {memo : CallMemo}
theorem RunEq.fold_bind {e : RawExpr} {f g : RawExpr → ElabM β} (he : e.foldConst = .ok e)
    (h : RunEq sc st memo (f e) (g e)) :
    RunEq sc st memo (liftM e.foldConst >>= f) (liftM e.foldConst >>= g) := by
  unfold RunEq; rw [he]; exact h
theorem RunEq.pure_bind {a : β} {f g : β → ElabM γ}
    (h : RunEq sc st memo (f a) (g a)) : RunEq sc st memo (pure a >>= f) (pure a >>= g) := h
theorem RunEq.throw_bind {e : String} {f g : β → ElabM γ} :
    RunEq sc st memo (throw e >>= f) (throw e >>= g) := rfl
theorem RunEq.read_bind {f g : ElabScope → ElabM β}
    (h : RunEq sc st memo (f sc) (g sc)) : RunEq sc st memo (read >>= f) (read >>= g) := h
theorem RunEq.ctx_bind {f g : ECtx → ElabM β}
    (h : RunEq sc st memo (f st.1) (g st.1)) : RunEq sc st memo (ctx >>= f) (ctx >>= g) := h
theorem RunEq.nctx_bind [FreshNames] {f g : NCtx → ElabM β}
    (h : RunEq sc st memo (f st.1.toNCtx) (g st.1.toNCtx)) :
    RunEq sc st memo (nctx >>= f) (nctx >>= g) := h
theorem RunEq.fresh_bind {base : String} {f g : Var → ElabM β}
    (h : RunEq sc (st.1, st.2 + 1) memo (f (.fresh base st.2)) (g (.fresh base st.2))) :
    RunEq sc st memo (freshCapture base >>= f) (freshCapture base >>= g) := h
theorem RunEq.cond_false {c : Bool} {t e t' e' : ElabM β} (hc : c = false)
    (h : RunEq sc st memo e e') :
    RunEq sc st memo (if c = true then t else e) (if c = true then t' else e') := by
  subst hc; exact h
theorem RunEq.cond_true {c : Bool} {t e t' e' : ElabM β} (hc : c = true)
    (h : RunEq sc st memo t t') :
    RunEq sc st memo (if c = true then t else e) (if c = true then t' else e') := by
  subst hc; exact h
theorem RunEq.cond {c : Bool} {t e t' e' : ElabM β} (ht : c = true → RunEq sc st memo t t')
    (he : c = false → RunEq sc st memo e e') :
    RunEq sc st memo (if c = true then t else e) (if c = true then t' else e') := by
  cases c
  · exact he rfl
  · exact ht rfl
theorem RunEq.bind {x y : ElabM β} {f g : β → ElabM γ} (hx : RunEq sc st memo x y)
    (hf : ∀ a st' memo', x sc st memo = .ok ((a, st'), memo') → RunEq sc st' memo' (f a) (g a)) :
    RunEq sc st memo (x >>= f) (y >>= g) := by
  change (do let ((a, s), n) ← x sc st memo; f a sc s n) =
    (do let ((a, s), n) ← y sc st memo; g a sc s n)
  rw [← hx]
  cases he : x sc st memo with
  | error err => rfl
  | ok v => exact hf v.1.1 v.1.2 v.2 he
end

variable (C : Contract) [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]


/-- The internal call shapes `hoistWith` matches before its general call arm. -/
inductive Special (f : String) : List RawExpr → Prop
  | bytesIndex (b i : RawExpr) (n : Nat) : f = "#bytesIndex" → Special f [b, i, .num n]
  | sliceIndex (a b c d : RawExpr) : f = "#sliceIndex" → Special f [a, b, c, d]
  | sliceAt (a b : RawExpr) : f = "#sliceAt" → Special f [a, b]
  | sliceLength (a : RawExpr) : f = "#sliceLength" → Special f [a]
  | sliceDecode (a : RawExpr) (rest : List RawExpr) : f = "#sliceDecode" → Special f (a :: rest)
  | sliceCopy (a : RawExpr) : f = "#sliceCopy" → Special f [a]
  | array (args : List RawExpr) : f = "#array" → Special f args

/-- `f(args…)` reaches the function-value tests of `hoistWith`: no earlier
branch of the call arm (internal shapes, byte literal, builtins, enum
conversion, cast, struct literal) takes it at the scope `sc`. -/
structure Entry (sc : ElabScope) (f : String) (args : List RawExpr) : Prop where
  generic : ¬ Special f args
  bytes : (RawExpr.call f args).bytesLit? = none
  builtins : ∀ X ∈ [f.startsWith "#bytesPrefix", f == "erc7201", isHashName f,
    f == "abi.encodeWithSelector" || f == "abi.encodeWithSignature" || f == "abi.encodeCall",
    f == "abi.encode" || f == "abi.encodePacked" || f == "string.concat" || f == "bytes.concat",
    f == "abi.decode" || f == abiDecodeName, f == "address"],
    (sc.funs.all (·.1 != f) && X) = false
  enums : lookupBy f C.enums = none
  cast : castTy? f = none
  struct : (sc.funs.all (·.1 != f) && !(C.structFields f).isEmpty) = false


local macro "fv_prefix" entry:ident fact:ident : tactic => `(tactic| (
  unfold hoistWith
  extract_lets
  refine RunEq.fold_bind rfl ?_
  revert $entry:ident
  split
  all_goals try (rename_i heq; first
    | (injection heq; done)
    | (injection heq with hf ha; first
      | exact fun entry => (entry.generic (by
          subst hf ha
          first
          | exact .bytesIndex _ _ _ rfl | exact .sliceIndex _ _ _ _ rfl | exact .sliceAt _ _ rfl
          | exact .sliceLength _ rfl | exact .sliceDecode _ _ rfl | exact .sliceCopy _ rfl
          | exact .array _ rfl)).elim
      | (subst hf ha)))
  all_goals try exact fun _ => rfl
  intro $entry:ident
  have hs := Entry.struct $entry
  have hb := Entry.builtins $entry
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb
  have hc : (castTy? _).isSome = false := congrArg Option.isSome (Entry.cast $entry)
  iterate 14
    try extract_lets -underBinder
    try with_reducible_and_instances apply RunEq.pure_bind
    try (with_reducible_and_instances apply RunEq.read_bind; extract_lets -underBinder)
    first
    | with_reducible refine RunEq.cond_false (by
        first
        | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
        | exact hs | exact hc | exact $fact) ?_
    | simp -zeta only [Entry.bytes $entry, Entry.enums $entry]
    | skip
    try dsimp +zetaDelta -zeta only))

/-- The shared memory/scalar split of both function-value arms, after the
callee's type `ty` is known. -/
local macro "fv_split" hmem:ident hcall:ident : tactic => `(tactic| (
  rcases hp : fnParts? _ with _ | ⟨ps, _ | ⟨r, _ | ⟨r', rs⟩⟩, ext⟩
  all_goals dsimp -zeta only
  iterate 2 with_reducible_and_instances exact RunEq.throw_bind
  rotate_left
  · with_reducible_and_instances exact RunEq.throw_bind
  extract_lets -underBinder
  cases hm : fnMemRet C r
  · refine RunEq.cond_false rfl ?_
    dsimp +zetaDelta -zeta only
    try with_reducible_and_instances apply RunEq.pure_bind
    rcases hc : fnCompTy? C r with _ | ⟨p, n⟩
    all_goals dsimp -zeta only
    · with_reducible_and_instances exact RunEq.throw_bind
    with_reducible_and_instances apply RunEq.nctx_bind
    with_reducible_and_instances apply RunEq.fresh_bind
    have hx := $hcall _ _ _ _ _ hp hm hc
    refine RunEq.bind hx ?_
    exact fun _ _ _ _ => rfl
  · refine RunEq.cond_true rfl ?_
    have hx := $hmem _ _ _ hp hm
    refine RunEq.bind hx ?_
    exact fun _ _ _ _ => rfl))

/-- State-sensitive congruence of the named function-value arm: two callback
records agree on the call when they agree at the one reached callback. -/
theorem named_runEq (rc rd : ElabRec C) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f : String) (args : List RawExpr) (ty : String) (entry : Entry C sc f args)
    (hcv : (f == callValueName) = false) (hfuns : sc.funs.all (·.1 != f) = true)
    (hty : fnTyOf? C st.1 f = some ty)
    (hmem : ∀ ps r ext, fnParts? ty = some (ps, [r], ext) → fnMemRet C r = true →
      RunEq sc st memo (rc.fnMemoryDispatch (.name f) ty args)
        (rd.fnMemoryDispatch (.name f) ty args))
    (hcall : ∀ ps r ext p n, fnParts? ty = some (ps, [r], ext) → fnMemRet C r = false →
      fnCompTy? C r = some (p, n) →
      RunEq sc (st.1, st.2 + 1) memo (rc.elabCall f args (some (.fresh "se" st.2, p)) n true)
        (rd.elabCall f args (some (.fresh "se" st.2, p)) n true)) :
    RunEq sc st memo (hoistWith C rc (.call f args)) (hoistWith C rd (.call f args)) := by
  fv_prefix entry hcv
  refine RunEq.cond_true hfuns ?_
  with_reducible_and_instances apply RunEq.ctx_bind
  simp -zeta only [hty]
  fv_split hmem hcall
/-- The state at which the callee of `#callValue(h, rest…)` is typed: the
entry state, or, after a `.push` receiver whose base is not a storage array of
references, the state its hoisted base returned; and no redirect was taken. -/
def Reached (hoist : RawExpr → ElabM (SProg C × RawExpr)) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (h : RawExpr) (rest : List RawExpr) (st1 : ECtx × Nat)
    (memo1 : CallMemo) : Prop :=
  ((st1 = st ∧ memo1 = memo ∧ ∀ b, h = .field b "push" → rest ≠ []) ∨
    ∃ b out, h = .field b "push" ∧ rest = [] ∧ hoist b sc st memo = .ok ((out, st1), memo1) ∧
      ∀ R p, synth C st1.1.toNCtx out.2 ≠ .ok (.path (.ref (.array (.ref R))) p)) ∧
  ∀ g, h = .name g → sc.funs.any (·.1 == g) = false

/-- State-sensitive congruence of the `#callValue` arm: two callback records
agree on the call when they agree at each reached callback, at its state. -/
theorem callValue_runEq (rc rd : ElabRec C) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f : String) (args : List RawExpr) (entry : Entry C sc f args)
    (hcv : (f == callValueName) = true)
    (hbase : ∀ b, args = [.field b "push"] → RunEq sc st memo (rc.hoist b) (rd.hoist b))
    (hpush : ∀ b out st1 memo1 R p, args = [.field b "push"] →
      rc.hoist b sc st memo = .ok ((out, st1), memo1) →
      synth C st1.1.toNCtx out.2 = .ok (.path (.ref (.array (.ref R))) p) →
      RunEq sc (st1.1, st1.2 + 1) memo1
        (rc.elabStmtsP [.declStoragePush (rawTyW (placeShape C st1.1 (.index out.2 (.num 0)))
          (.ref R) "") (toString (Var.fresh "sp" st1.2)) out.2])
        (rd.elabStmtsP [.declStoragePush (rawTyW (placeShape C st1.1 (.index out.2 (.num 0)))
          (.ref R) "") (toString (Var.fresh "sp" st1.2)) out.2]))
    (hredirect : ∀ g rest, args = .name g :: rest → sc.funs.any (·.1 == g) = true →
      RunEq sc st memo (rc.hoist (.call g rest)) (rd.hoist (.call g rest)))
    (hmem : ∀ h rest st1 memo1 ty ps r ext, args = h :: rest →
      Reached C rc.hoist sc st memo h rest st1 memo1 → fnTyOfExpr C st1.1 h = some ty →
      fnParts? ty = some (ps, [r], ext) → fnMemRet C r = true →
      RunEq sc st1 memo1 (rc.fnMemoryDispatch h ty rest) (rd.fnMemoryDispatch h ty rest))
    (hcall : ∀ h rest st1 memo1 ty ps r ext p n, args = h :: rest →
      Reached C rc.hoist sc st memo h rest st1 memo1 → fnTyOfExpr C st1.1 h = some ty →
      fnParts? ty = some (ps, [r], ext) → fnMemRet C r = false → fnCompTy? C r = some (p, n) →
      RunEq sc (st1.1, st1.2 + 1) memo1
        (rc.elabCall f (h :: rest) (some (.fresh "se" st1.2, p)) n true)
        (rd.elabCall f (h :: rest) (some (.fresh "se" st1.2, p)) n true)) :
    RunEq sc st memo (hoistWith C rc (.call f args)) (hoistWith C rd (.call f args)) := by
  fv_prefix entry hcv
  refine RunEq.cond_true hcv ?_
  rcases args with _ | ⟨h, rest⟩
  all_goals dsimp -zeta only
  · with_reducible_and_instances exact RunEq.throw_bind
  extract_lets -underBinder J J'
  have tail : ∀ st1 memo1,
      ((st1 = st ∧ memo1 = memo ∧ ∀ b, h = .field b "push" → rest ≠ []) ∨
        ∃ b out, h = .field b "push" ∧ rest = [] ∧
          rc.hoist b sc st memo = .ok ((out, st1), memo1) ∧
          ∀ R p, synth C st1.1.toNCtx out.2 ≠ .ok (.path (.ref (.array (.ref R))) p)) →
      RunEq sc st1 memo1 (pure PUnit.unit >>= J) (pure PUnit.unit >>= J') := by
    intro st1 memo1 hreach
    refine RunEq.pure_bind ?_
    unfold J J'
    extract_lets -underBinder K K'
    have typed : (∀ g, h = .name g → sc.funs.any (·.1 == g) = false) →
        RunEq sc st1 memo1 (pure PUnit.unit >>= K) (pure PUnit.unit >>= K') := by
      intro hnr
      refine RunEq.pure_bind ?_
      unfold K K'
      with_reducible_and_instances apply RunEq.ctx_bind
      dsimp -zeta only
      rcases hty : fnTyOfExpr C st1.1 h with _ | ty
      all_goals dsimp -zeta only
      · with_reducible_and_instances exact RunEq.throw_bind
      have hmem' := fun ps r ext hp hm =>
        hmem h rest st1 memo1 ty ps r ext rfl ⟨hreach, hnr⟩ hty hp hm
      have hcall' := fun ps r ext p n hp hm hc =>
        hcall h rest st1 memo1 ty ps r ext p n rfl ⟨hreach, hnr⟩ hty hp hm hc
      fv_split hmem' hcall'
    split
    · with_reducible_and_instances apply RunEq.read_bind
      refine RunEq.cond (fun hany => ?_) (fun hany => ?_)
      · rcases hreach with ⟨rfl, rfl, _⟩ | ⟨b, out, hh, _⟩
        · have hx := hredirect _ rest rfl hany
          refine RunEq.bind hx ?_
          exact fun _ _ _ _ => rfl
        · cases hh
      · exact typed fun g' hg => by cases hg; exact hany
    · rename_i hname
      exact typed fun g hg => (hname g hg).elim
  split
  · rcases rest with _ | ⟨a, rest⟩
    · refine RunEq.cond_true rfl ?_
      have hx := hbase _ rfl
      refine RunEq.bind hx ?_
      intro out st1 memo1 hrun
      dsimp -zeta only
      with_reducible_and_instances apply RunEq.ctx_bind
      dsimp -zeta only
      split
      · have hx := hpush _ out st1 memo1 _ _ rfl hrun (by assumption)
        with_reducible_and_instances apply RunEq.fresh_bind
        refine RunEq.bind hx ?_
        exact fun _ _ _ _ => rfl
      · exact tail st1 memo1 (Or.inr ⟨_, out, rfl, rfl, hrun, by assumption⟩)
    · refine RunEq.cond_false rfl ?_
      exact tail st memo (Or.inl ⟨rfl, rfl, fun _ _ hr => by cases hr⟩)
  · rename_i hfield
    exact tail st memo (Or.inl ⟨rfl, rfl, fun b hb _ => (hfield b hb).elim⟩)
omit [FreshNames] in
/-- `#callValue` reaches the function-value arm once no enum or struct of
`C` carries its reserved name; every other earlier branch is closed. -/
theorem Entry.callValue (sc : ElabScope) (args : List RawExpr)
    (enums : lookupBy callValueName C.enums = none)
    (struct : (sc.funs.all (·.1 != callValueName) &&
      !(C.structFields callValueName).isEmpty) = false) :
    Entry C sc callValueName args where
  generic := fun h => by cases h <;> rename_i hf <;> exact absurd hf (by decide)
  bytes := rfl
  builtins := by
    intro X hX
    have : X = false := by revert X; decide
    rw [this, Bool.and_false]
  enums := enums
  cast := by
    have hu : callValueName.startsWith "uint" = false :=
      Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk _ "uint".data
    have hi : callValueName.startsWith "int" = false :=
      Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk _ "int".data
    unfold castTy? narrowTy?
    rw [hu, hi]
    rfl
  struct := struct

section Cut
variable (μ : ElabV2.Call → ElabScope → α) (a : α) (k : DecodeKnot C)
  (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)

omit [FreshNames] in
/-- One reached entry below the cutoff runs alike under the cut, from every state. -/
theorem cut_entry (i : ElabV2.Call) (lt : WellFoundedRelation.rel (μ i sc) a) :
    RunEq sc st memo (k i) (ElabV2.cut μ a k i) := by
  simp only [RunEq, ElabV2.cut, if_pos lt, ReaderT.run]

/-- The scalar call callback of either arm, at its reached input. -/
theorem cut_elabCall (f : String) (args : List RawExpr) (res : Option (Var × PrimTy)) (n : Nat)
    (lt : WellFoundedRelation.rel (μ (.callRet f args res n false false true false) sc) a) :
    RunEq sc st memo ((callBodyRec C k).elabCall f args res n true)
      ((callBodyRec C (ElabV2.cut μ a k)).elabCall f args res n true) :=
  RunEq.bind (cut_entry C μ a k sc st memo _ lt) fun _ _ _ _ => rfl

/-- Conditional cut agreement of `hoist (#callValue(h, rest…))`, at one
complete state. Each callback decreases only where it is reached: the `.push`
base's own trace, the generated storage declaration after that base's actual
output, the redirected declared call, and the scalar call at the state the
callee is typed in (`Reached`). Memory dispatch agreement is a premise, asked
only at that state and the callee's actual function type. -/
theorem callValue_cut_run (args : List RawExpr) (entry : Entry C sc callValueName args)
    (base_lt : ∀ b, args = [.field b "push"] → ∀ site,
      DecodeReached k (fun K => (callBodyRec C K).hoist b) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) a)
    (push_lt : ∀ b out st1 memo1 R p, args = [.field b "push"] →
      (callBodyRec C k).hoist b sc st memo = .ok ((out, st1), memo1) →
      synth C st1.1.toNCtx out.2 = .ok (.path (.ref (.array (.ref R))) p) →
      WellFoundedRelation.rel (μ (.stmt (.declStoragePush
        (rawTyW (placeShape C st1.1 (.index out.2 (.num 0))) (.ref R) "")
        (toString (Var.fresh "sp" st1.2)) out.2)) sc) a)
    (redirect_lt : ∀ g rest, args = .name g :: rest → sc.funs.any (·.1 == g) = true →
      WellFoundedRelation.rel (μ (.hoist (.call g rest)) sc) a)
    (memory_agree : ∀ h rest st1 memo1 ty ps r ext, args = h :: rest →
      Reached C (callBodyRec C k).hoist sc st memo h rest st1 memo1 →
      fnTyOfExpr C st1.1 h = some ty → fnParts? ty = some (ps, [r], ext) → fnMemRet C r = true →
      (callBodyRec C k).fnMemoryDispatch h ty rest sc st1 memo1 =
        (callBodyRec C (ElabV2.cut μ a k)).fnMemoryDispatch h ty rest sc st1 memo1)
    (call_lt : ∀ h rest st1 memo1 ty ps r ext p n, args = h :: rest →
      Reached C (callBodyRec C k).hoist sc st memo h rest st1 memo1 →
      fnTyOfExpr C st1.1 h = some ty → fnParts? ty = some (ps, [r], ext) →
      fnMemRet C r = false → fnCompTy? C r = some (p, n) →
      WellFoundedRelation.rel (μ (.callRet callValueName (h :: rest)
        (some (.fresh "se" st1.2, p)) n false false true false) sc) a) :
    knotF C k (.hoist (.call callValueName args)) sc st memo =
      knotF C (ElabV2.cut μ a k) (.hoist (.call callValueName args)) sc st memo := by
  refine callValue_runEq C (callBodyRec C k) (callBodyRec C (ElabV2.cut μ a k)) sc st memo
    callValueName args entry rfl ?_ ?_ ?_ ?_ ?_
  · exact fun b hb => decodeActualHoist_cut_run C μ a k b sc st memo (base_lt b hb)
  · intro b out st1 memo1 R p hb hrun hsyn
    exact elabStmtsPWith_agree C (fun s => k (.stmt s))
      (fun s => ElabV2.cut μ a k (.stmt s)) sc _ (fun s hs st' memo' => by
      cases List.mem_singleton.mp hs
      exact cut_entry C μ a k sc st' memo' _ (push_lt b out st1 memo1 R p hb hrun hsyn)) _ _
  · intro g rest hg hany
    change hoistWithCallbacks C _ _ _ _ sc st memo = hoistWithCallbacks C _ _ _ _ sc st memo
    simp only [hoistWithCallbacks, ElabHoist.namedStructural_call]
    exact cut_entry C μ a k sc st memo _ (redirect_lt g rest hg hany)
  · exact memory_agree
  · exact fun h rest st1 memo1 ty ps r ext p n hargs hreach hty hp hm hc =>
      cut_elabCall C μ a k sc _ memo1 _ _ _ n
        (call_lt h rest st1 memo1 ty ps r ext p n hargs hreach hty hp hm hc)

/-- Conditional cut agreement of the named function-value arm `f(args…)`:
no declared function is named `f` and `f` has the function type `ty` in the
entry context. Only the scalar call, with its fresh result at the entry
counter, must decrease; memory dispatch agreement is a premise. -/
theorem named_cut_run (f : String) (args : List RawExpr) (ty : String)
    (entry : Entry C sc f args) (not_callValue : (f == callValueName) = false)
    (undeclared : sc.funs.all (·.1 != f) = true) (typed : fnTyOf? C st.1 f = some ty)
    (memory_agree : ∀ ps r ext, fnParts? ty = some (ps, [r], ext) → fnMemRet C r = true →
      (callBodyRec C k).fnMemoryDispatch (.name f) ty args sc st memo =
        (callBodyRec C (ElabV2.cut μ a k)).fnMemoryDispatch (.name f) ty args sc st memo)
    (call_lt : ∀ ps r ext p n, fnParts? ty = some (ps, [r], ext) → fnMemRet C r = false →
      fnCompTy? C r = some (p, n) →
      WellFoundedRelation.rel (μ (.callRet f args
        (some (.fresh "se" st.2, p)) n false false true false) sc) a) :
    knotF C k (.hoist (.call f args)) sc st memo =
      knotF C (ElabV2.cut μ a k) (.hoist (.call f args)) sc st memo :=
  named_runEq C (callBodyRec C k) (callBodyRec C (ElabV2.cut μ a k)) sc st memo f args ty entry
    not_callValue undeclared typed memory_agree
    fun ps r ext p n hp hm hc => cut_elabCall C μ a k sc _ memo _ _ _ n (call_lt ps r ext p n hp hm hc)
end Cut

end Solidity.ElabAgree.HoistFunctionValue
