import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPreparationPeak
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings
import Solidity.Syntax.Elab.MeasureV3.Preprocessing

/-!
# The preprocessing passes do not raise the loop payment

`LoopPayment.hoistLoops` charges only `.pow`, and calls and named constructions of `#sliceCopy`.
No preprocessing pass raises the largest charge along a path: what they insert is free.

* `constructors`, `orderTerms`, `functionTerms`, `byteCasts` and `byteTerms` are the premises of
  `LoopPreparationPeak.passesKeep` at `hoistLoops`; `passes_keep` is its conclusion for every
  statement, and `loop_field` is `LoopPayment.loop_field` without its premise `keep`.
* `narrowNode_keep` and `narrowPure_keep` treat the narrowing pass, which `LoopPrepared` does not run.
* `prepared_peak` covers all four passes of `Prepared`; `own_stays` is `LoopPayment.own_stays`
  without its premise `passes`.

`LoopPayment.OutputsKeep` stays a premise of `own_stays`, and the behaviour of the component `c`
stays a premise of `loop_field`. Coding calls are not counted here, and
`Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.PassPayment
open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases HoistCallTailDecreases
open LoopCodings LoopPayment LoopPreparationPeak StatementLexLift
open Correctness.Lowering.Total.FunctionTypeParserLaws.Str (startsWith_mk)

/-! ## Names that are free -/

private theorem call_free {f : String} (h : f ≠ "#sliceCopy") (args : List RawExpr) :
    hoistLoops (.call f args) = exprPotentials hoistWeights args := by
  simp only [hoistLoops, exprPotential, hoistWeights, if_neg h, Nat.zero_add]

private theorem call_one {f : String} (h : f ≠ "#sliceCopy") (a : RawExpr) :
    hoistLoops (.call f [a]) = hoistLoops a := by
  rw [call_free h]; simp only [exprPotentials, Nat.max_zero]

/-- No primitive conversion is named `#sliceCopy`. -/
private theorem primitive_ne {T : String}
    (h : (bytesTy? T).isSome ∨ (castTy? T).isSome ∨ T = "bool" ∨ T = "address") :
    T ≠ "#sliceCopy" := by
  rintro rfl
  have hb : "#sliceCopy".startsWith "bytes" = false := (startsWith_mk _ _).trans rfl
  have hu : "#sliceCopy".startsWith "uint" = false := (startsWith_mk _ _).trans rfl
  have hi : "#sliceCopy".startsWith "int" = false := (startsWith_mk _ _).trans rfl
  have narrow : narrowTy? "#sliceCopy" = none := by
    unfold narrowTy?; simp only [hu, hi, Bool.false_eq_true, if_false]; rfl
  have cast : castTy? "#sliceCopy" = none := by unfold castTy?; rw [narrow]; rfl
  have bytes : bytesTy? "#sliceCopy" = none := by unfold bytesTy?; rw [hb]; rfl
  simp [cast, bytes] at h

private theorem tyName_ne (p : PrimTy) (n : Nat) : tyName p n ≠ "#sliceCopy" := by
  intro h
  have := congrArg (fun s : String => s.data.head?) h
  unfold tyName at this
  split at this <;> cases p <;> simp [PrimTy.toStr, toString] at this

private theorem prefix_ne (n : Nat) : "#bytesPrefix" ++ toString n ≠ "#sliceCopy" := fun h => by
  have := congrArg (fun s : String => s.data[1]?) h
  simp at this

private theorem mark_ne (n : Nat) : abiBytesMark n ≠ "#sliceCopy" := fun h => by
  have := congrArg (fun s : String => s.data[1]?) h
  simp [abiBytesMark, toString] at this

/-- Reduce charges to those of the variables. -/
local macro "weigh" : tactic => `(tactic| (
  simp only [hoistLoops, exprPotential, exprPotentials, hoistWeights] at *
  try omega))

/-! ## The premises of `passesKeep` -/

private theorem args_le {as bs : List RawExpr} (h : ArgsLE hoistLoops bs as) :
    exprPotentials hoistWeights bs ≤ exprPotentials hoistWeights as := by
  induction h <;> weigh

theorem constructors : Constructors hoistLoops := by
  constructor
  case call | named | tuple => intros; have := args_le ‹_›; weigh
  all_goals intros; weigh

theorem orderTerms : OrderTerms hoistLoops where
  modular f op a b k _ := by weigh
  select f ns args ps := by have := named_selection_potential hoistWeights ps ns args; weigh

variable [FreshNames] {C : Contract} {Γ : ECtx}

private theorem receiver_le {h r : RawExpr} {f : String} (hm : extMember? C Γ h = some (r, f)) :
    hoistLoops (.field r f) ≤ hoistLoops h := by
  unfold extMember? at hm
  split at hm
  · split at hm
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hm
      obtain ⟨r', hr, rfl, rfl⟩ := hm
      unfold extRecv? at hr
      repeat' split at hr
      all_goals cases hr <;> weigh
    · cases hm
  · cases hm

theorem functionTerms : FunctionTerms C Γ hoistLoops where
  receiver _ _ _ h := receiver_le h
  projectAddress _ _ := by weigh
  project m e _ := by dsimp only; split <;> weigh
  member _ _ _ := by weigh
  bytes24 e := Nat.le_of_eq (call_one (by decide) e)
  cast T a b h := by
    rcases FreshBounds.encodeCallArg_primitive h with rfl | ⟨rfl, hp⟩
    · exact Nat.le_refl _
    · exact Nat.le_of_eq (call_one (primitive_ne hp) a)
  singleton _ := by weigh

omit [FreshNames] in
theorem byteCasts : ByteCasts hoistLoops where
  literal _ _ := Nat.zero_le _
  widen m n e _ := by
    have := call_one (tyName_ne .uint (8 * n)) e
    unfold widenBytes; weigh

theorem byteTerms : ByteTerms C Γ hoistLoops where
  wrap a := Nat.le_of_eq (call_one (by decide) a)
  erase f a _ := by weigh
  fixed f n o a out hf run := by
    rw [call_one (primitive_ne (.inl (by rw [hf]; rfl)))]
    have cast := call_one (tyName_ne .uint (8 * n))
    cases lit : o.bytesLit? with
    | some bs =>
      simp only [lit] at run
      obtain ⟨_, _, run⟩ := bind_ok run
      cases run; exact Nat.zero_le _
    | none =>
      simp only [lit, pure_bind] at run
      split at run <;> cases run
      · rw [call_one (prefix_ne n), call_one (by decide)]; exact Nat.le_refl _
      · repeat' split
        · exact Nat.le_refl _
        · exact byteCasts.widen _ _ _ (by assumption)
        · rw [cast]; weigh
        · exact Nat.le_of_eq (cast a)
  mark n a := Nat.le_of_eq (call_one (mark_ne n) a)
  byteIndex n b i y run := by
    unfold bytesAt at run
    repeat' split at run
    all_goals cases run
    · rw [call_one (by decide)]; weigh
    · rw [call_one (by decide), call_free (by decide)]; weigh
  hash a := Nat.le_of_eq (call_one (by decide) a)
  complement _ _ := by weigh

/-! ## The passes before loop lowering -/

/-- **The premise `keep` of `LoopPayment`**, at every statement. -/
theorem passes_keep (sc : ElabScope) (s : RawStmt) : PassesKeep C hoistLoops sc Γ s :=
  passesKeep constructors orderTerms functionTerms byteCasts byteTerms sc s

/-- **`LoopPayment.loop_field` without its premise on the passes.** -/
theorem loop_field {α : Type} [WellFoundedRelation α] {c : Call → ElabScope → α}
    (q : Call → ElabScope → Nat) (s s' : RawStmt) (Γ : ECtx) (sc : ElabScope) (ss : List RawStmt)
    (first : LoopPrepared C sc Γ s s' → Lowers sc s' ss →
      ∀ t ∈ ss, Stays c (.stmt t) sc (c (.stmt s) sc)) :
    let d := pair (pair c payment) q
    sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss →
      ∀ t ∈ ss, WellFoundedRelation.rel (d (.stmt t) sc) (d (.stmt s) sc) :=
  LoopPayment.loop_field q s s' Γ sc ss (passes_keep sc s) first

/-! ## Narrowing -/

omit [FreshNames] in
private theorem word_le (a : RawExpr) : hoistLoops (match a.litVal? with
    | some v => .num (v % ((2 ^ 256 : Nat) : Int)).toNat
    | none => .call "uint" [a]) ≤ hoistLoops a := by
  split
  · exact Nat.zero_le _
  · exact Nat.le_of_eq (call_one (by decide) a)

omit [FreshNames] in
private theorem mod_le (e : RawExpr) (n : Nat) : hoistLoops (.binop .mod e (.num n)) ≤ hoistLoops e := by
  simp only [hoistLoops, exprPotential, hoistWeights]; omega

private theorem unsigned (unc : Bool) (e out : RawExpr) (p : PrimTy) (n : Nat)
    (signed : (p == .int) = false) (typed : intTyOf C Γ e = some (p, n))
    (run : narrowWrapNode C unc Γ e = .ok out) : hoistLoops out ≤ hoistLoops e := by
  cases e
  case binop op a b =>
    by_cases wide : 256 ≤ n
    · simp [narrowWrapNode, typed, signed, wide, pure, Except.pure, bind, Except.bind] at run
      exact Nat.le_of_eq (run ▸ rfl)
    · cases op <;> simp [narrowWrapNode, typed, signed, wide, pure, Except.pure] at run
      all_goals
        repeat' (obtain ⟨_, _, run⟩ := bind_ok run)
        cases run
        first | exact mod_le _ _ | exact Nat.le_refl _
  case unop op a =>
    cases op <;> by_cases wide : 256 ≤ n <;>
      simp [narrowWrapNode, typed, signed, wide, pure, Except.pure, bind, Except.bind] at run
    all_goals
      rw [← run]
      simp only [hoistLoops, exprPotential, hoistWeights]; omega
  all_goals
    simp [narrowWrapNode, typed, signed, pure, Except.pure, bind, Except.bind] at run
    exact Nat.le_of_eq (run ▸ rfl)

private theorem quotient (a b out : RawExpr) (n : Nat)
    (typed : intTyOf C Γ (.binop .div a b) = some (.int, n))
    (run : narrowWrapNode C true Γ (.binop .div a b) = .ok out) :
    hoistLoops out ≤ hoistLoops (.binop .div a b) := by
  cases literal : b.litVal? with
  | none =>
    cases effects : (a.hasIncDec || b.hasIncDec) <;> by_cases narrow : n < 256 <;>
      simp [narrowWrapNode, typed, literal, effects, narrow, pure, Except.pure, bind, Except.bind] at run
    all_goals
      rw [← run]
      simp only [hoistLoops, exprPotential, exprPotentials, hoistWeights, if_neg (tyName_ne _ _),
        String.reduceEq, if_false]
      omega
  | some v =>
    rcases v with k | _ | k <;>
      simp [narrowWrapNode, typed, literal, pure, Except.pure] at run
    all_goals
      rw [← run]
      simp only [hoistLoops, exprPotential, exprPotentials, hoistWeights, if_neg (tyName_ne _ _),
        String.reduceEq, if_false]
      omega

omit [FreshNames] in
private theorem cast_pair (n : Nat) {op op' : BinOp} {a b a' b' : RawExpr} (free : op' ≠ .pow)
    (ha : hoistLoops a' ≤ hoistLoops a) (hb : hoistLoops b' ≤ hoistLoops b) :
    hoistLoops (.call (tyName .int n) [.binop op' a' b']) ≤ hoistLoops (.binop op a b) := by
  rw [call_one (tyName_ne .int n)]
  have : hoistWeights.binary op' = 0 := by cases op' <;> first | rfl | exact absurd rfl free
  simp only [hoistLoops, exprPotential] at *; omega

private theorem words (unc : Bool) (op : BinOp) (a b out : RawExpr) (n : Nat)
    (arm : op = .addW ∨ op = .subW ∨ op = .mulW)
    (typed : intTyOf C Γ (.binop op a b) = some (.int, n))
    (run : narrowWrapNode C unc Γ (.binop op a b) = .ok out) :
    hoistLoops out ≤ hoistLoops (.binop op a b) := by
  rcases arm with rfl | rfl | rfl <;> cases unc <;>
    simp [narrowWrapNode, typed, pure, Except.pure] at run
  all_goals
    repeat' (obtain ⟨_, _, run⟩ := bind_ok run)
    repeat' split at run
    all_goals
      cases run
      refine cast_pair n (by decide) ?_ ?_
      all_goals first | exact word_le _ | exact Nat.zero_le _ | exact Nat.le_of_eq (call_one (by decide) _)

private theorem signed_binop (unc : Bool) (op : BinOp) (a b out : RawExpr) (n : Nat)
    (typed : intTyOf C Γ (.binop op a b) = some (.int, n))
    (run : narrowWrapNode C unc Γ (.binop op a b) = .ok out) :
    hoistLoops out ≤ hoistLoops (.binop op a b) := by
  by_cases word : op = .addW ∨ op = .subW ∨ op = .mulW
  · exact words unc op a b out n word typed run
  by_cases division : unc = true ∧ op = .div
  · obtain ⟨rfl, rfl⟩ := division; exact quotient a b out n typed run
  cases unc <;> cases op <;> try (first | exact absurd ⟨rfl, rfl⟩ division | simp at word; done)
  all_goals
    by_cases wide : 256 ≤ n <;>
      simp [narrowWrapNode, typed, wide, Nat.not_lt_of_ge, Nat.lt_of_not_ge, pure, Except.pure] at run
  all_goals
    repeat' first
      | (obtain ⟨_, h, run⟩ := bind_ok run; first | (cases h; done) | skip)
      | split at run
    all_goals cases run
    all_goals first
      | exact Nat.le_refl _
      | exact cast_pair n (by decide) (word_le _) (Nat.le_refl _)
      | exact cast_pair n (by decide) (Nat.zero_le _) (Nat.le_refl _)
      | exact cast_pair n (by decide) (Nat.le_of_eq (call_one (by decide) _)) (Nat.le_refl _)

/-- Narrowing one node inserts only free operators and conversions. -/
theorem narrowNode_keep (unc : Bool) (e out : RawExpr) (run : narrowWrapNode C unc Γ e = .ok out) :
    hoistLoops out ≤ hoistLoops e := by
  cases typed : intTyOf C Γ e with
  | none => simp [narrowWrapNode, typed, pure, Except.pure] at run; exact Nat.le_of_eq (run ▸ rfl)
  | some t =>
    obtain ⟨p, n⟩ := t
    cases p
    case int =>
      cases e
      case binop op a b => exact signed_binop unc op a b out n typed run
      case unop op a =>
        cases op <;> cases unc <;> by_cases wide : 256 ≤ n <;>
          simp [narrowWrapNode, typed, wide, pure, Except.pure, bind, Except.bind] at run
        all_goals try split at run
        all_goals
          cases run
          simp only [hoistLoops, exprPotential, exprPotentials, hoistWeights, if_neg (tyName_ne _ _),
            String.reduceEq, if_false]
          omega
      all_goals
        cases unc <;> simp [narrowWrapNode, typed, pure, Except.pure, bind, Except.bind] at run <;>
          exact Nat.le_of_eq (run ▸ rfl)
    all_goals exact unsigned unc e out _ n (by decide) typed run

omit [FreshNames] in
/-- `mapM_potentials`, for a pass that is known to keep the charge of smaller expressions only. -/
private theorem mapM_le {F : RawExpr → Except String RawExpr} {n : Nat}
    (keep : ∀ a, a.nodes < n → ∀ b, F a = .ok b → hoistLoops b ≤ hoistLoops a)
    {args out : List RawExpr} (small : ∀ a ∈ args, a.nodes < n) (run : args.mapM F = .ok out) :
    exprPotentials hoistWeights out ≤ exprPotentials hoistWeights args :=
  mapM_potentials hoistWeights (fun a => if a.nodes < n then F a else .error "")
    (fun a b h => by dsimp only at h; split at h <;> first | exact keep a ‹_› b h | cases h) args out
    ((List.mapM_congr_mem args fun a ha => if_pos (small a ha)).trans run)

/-- The whole narrowing pass; it leaves tuples and assignments as written. -/
theorem narrowPure_keep (unc : Bool) (e out : RawExpr) (run : narrowPure C unc Γ e = .ok out) :
    hoistLoops out ≤ hoistLoops e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr) (hb : narrowPure C unc Γ a = .ok b) :=
    narrowPure_keep unc a b hb
  obtain ⟨num, name, bool, env, tuple, assign, opAssign⟩ := narrowPure_other C unc Γ
  cases e <;> simp only [RawExpr.nodes] at ih
  all_goals simp only [num, name, bool, env, tuple, assign, opAssign, narrowPure_binop,
    narrowPure_unop, narrowPure_field, narrowPure_index, narrowPure_ternary, narrowPure_incDec,
    narrowPure_newArr, narrowPure_call, narrowPure_modular, narrowPure_named] at run
  case' index a k =>
    replace run : (do pure (RawExpr.index (← narrowPure C unc Γ a) (← narrowPure C unc Γ k))) =
        Except.ok out := by
      repeat' split at run
      · exact (bind_ok run).choose_spec.2
      all_goals simpa only [pure_bind] using run
  all_goals
    repeat' first
      | (obtain ⟨b, hb, run⟩ := bind_ok run; have := ih _ (by omega) b hb)
      | (obtain ⟨bs, hs, run⟩ := bind_ok run
         have := mapM_le ih (fun a ha => by have := RawExpr.nodes_lt_of_mem ha; omega) hs)
    first
      | (have := narrowNode_keep unc _ _ run; weigh)
      | (cases run; weigh)
termination_by e.nodes
decreasing_by assumption

/-! ## All four passes -/

private theorem narrow_peak {unc : Bool} {s out : RawStmt}
    (run : s.mapExprsM (narrowPure C unc Γ) = .ok out) : peak hoistLoops out ≤ peak hoistLoops s := by
  have low := peak_le.mp (Nat.le_refl (peak hoistLoops s))
  refine peak_le.mpr ⟨fun e he => ?_, RawStmt.mapExprsM_blocks _ _ out run ▸ low.2⟩
  simpa only [Nat.one_mul, Nat.add_zero] using
    RawStmt.mapExprsM_own_bound _ s out run e he hoistLoops 1 0 _ (by decide) low.1
      (fun a b h => by simpa only [Nat.one_mul, Nat.add_zero] using narrowPure_keep unc a b h)

/-- **The premise `passes` of `LoopPayment.own_stays`**: preparing a statement, narrowing
included, does not raise its largest charge. -/
theorem prepared_peak {sc : ElabScope} {s s' : RawStmt} (prep : Prepared C sc Γ s s') :
    peak hoistLoops s' ≤ peak hoistLoops s := by
  obtain ⟨s₁, s₂, s₃, h₁, h₂, h₃, h₄⟩ := prep
  exact Nat.le_trans (narrow_peak h₄) (passes_keep sc s s₃ ⟨s₁, s₂, h₁, h₂, h₃⟩)

/-- **`LoopPayment.own_stays` at a prepared statement**, without its premise on the passes. -/
theorem own_stays {R : RawExpr → RawExpr → Prop} (keep : OutputsKeep R) {sc sc' : ElabScope}
    {s s' : RawStmt} (prep : Prepared C sc Γ s s') {e : RawExpr} (he : e ∈ s'.exprs) {i : Call}
    (h : Requests C R e i) : Stays payment i sc' (payment (.stmt s) sc) :=
  LoopPayment.own_stays keep (prepared_peak prep) he h

/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassPayment.loop_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_field
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassPayment.prepared_peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prepared_peak
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassPayment.own_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms own_stays

end Solidity.ElabKnotLaws.RankClosed.PassPayment
