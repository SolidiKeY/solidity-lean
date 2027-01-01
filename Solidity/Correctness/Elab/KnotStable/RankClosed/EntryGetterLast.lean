import Solidity.Correctness.Elab.KnotStable.RankClosed.CallTrailing
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryPushLast
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementPush

/-!
# The last component at getter receivers of push and pop

`EntryPushLast.getter_stuck` shows a tie of the entry components, with no drop of `refined C`, at the getter call of
`f(x[y] == b).push();` and its like. The landed `CallTrailing.last C t` drops there, so no new component is defined.

* **The drop.** `site_drops`: at every site of `EntryPushLast.Site`, tied or not, for every contract and `FreshNames`, except
  the hoist of an argument after a prepared receiver that is no call. It assumes that `t` follows `refined C`
  (`Follows`) and that outputs raise neither the weight nor the tally (`Outputs`).
* **The premise `Rest`** is the drop at the hoist of an argument where the prepared receiver is no call, as in `x.push(f());`
  and `x.pop(f());`. That is the subject of another step and is not proved here. The file has only the argument hoisted after
  a getter call (`argument_drops`).
* **`Last`.** `site_last` and `asked_last` are what `EntryPushLast` and `EntryStatementPush` ask of a last component.
  `EntryPushLast.last_of` is not used: its premise `owed` fails at the request of `getter_stuck`.
* **The fields.** `entry_fields` has `pushEmpty` at the entry rank, and `receiverPush` and `pop` under `Rest`. Besides `Follows`,
  and `Outputs` at every scope, it assumes `OutputsKeep R` and `WithinV2 C R μ`. The definition for the final rank is
  `CallTrailing.last C (ReasonTrailing.trailing C)` (`trailing_fields`).
* **The transfer.** Given that `t` drops, `transfer_iff` is the exact condition for the component to drop.
  `CallTrailing.transfer` needs only that the level does not rise. It does not at a hoist (`CallTrailing.requests_level`), nor
  from a `.callRet` of `#callValue` to what its capture or dispatch writes (`dispatch_level`). At the `.callRet`
  of another name the bound can fail by one: a candidate `g(as);` is a statement, and so one level above the hoist of its call.
  Not compared: the entry of a function body, the lowering of a loop, what `unchecked { … }` writes, `try`, and the late copies
  and modular arithmetic of other statements.
* **The ties.** `entry_ties`: at `f(x[y] == b).push();` both entry components tie at the getter call of the prepared argument,
  for every `f`, and at the hoist of `uint8(#bytesIndex(x, y, 32))` exactly where a call of `f` is free.
* **The runs.** `hoistCallArgsWith` returns the arguments of a function value as they are (`value_unhoisted`). In the runs
  evaluated below, the getter is asked for at the prepared argument where `f` is a local function value, and at captured names,
  after that hoist, where `f` is declared or unknown. So at `byteCtx`, the context of `getter_stuck`, these runs do not make its
  request; with the function value in context they do, and there only the ties of `entry_ties` are proved. No theorem speaks of
  every run.

The premises on the outputs are not proved here, nor that one `R` meets them all, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryGetterLast
open Semantics ElabV2 ElabV3 ElabAgree RankPotential CallTrailing
open ElabAgree.StmtDecreases (Prepared)
open ElabAgree.HoistCallTailDecreases (Requests)
open ElabAgree.ReceiverPushDecreases (getterCall)
open StatementNamedCallGeneralOrder (NamedPrepared fnArgs)
open ElabCallHeight (height heights cost)
open AnyHoistV2 (WithinV2)
open FreshCallValue (refined)
variable {C : Contract} {sc : ElabScope} {M : Nat} {e r x : RawExpr} {f : String} {as bs : List RawExpr}
open TryPushCodings (Written)
private theorem free (h : Written f) (n : Nat) : count f n = 0 := if_pos h
private theorem lists : tallies C M as = LoopCodings.most (tally C M) as := by induction as <;> simp_all [tallies, LoopCodings.most]
private theorem calls_ok {F : RawExpr → Except String RawExpr} {s : RawStmt} (h : (RawStmt.call e as).mapExprsM F = .ok s) :
    ∃ r bs, s = .call r bs ∧ F e = .ok r ∧ as.mapM F = .ok bs := by
  obtain ⟨r, hr, h⟩ := StmtDecreases.bind_ok h; obtain ⟨bs, hb, h⟩ := StmtDecreases.bind_ok h; cases h; exact ⟨r, bs, rfl, hr, hb⟩
private theorem one {F : RawExpr → Except String RawExpr} (h : F e = .ok r) : [e].mapM F = .ok [r] := by
  rw [List.mapM_cons, h]; rfl
variable [FreshNames] {Γ : ECtx}
/-- The name of a call that stands for the list of its arguments: it counts nothing. -/
private abbrev holder : String := bytesIndexName
private theorem list_tally (prep : NamedPrepared C sc Γ holder as bs) : tallies C (params sc) bs ≤ tallies C (params sc) as := by
  have := (named_image prep).2; simpa only [tally, free (.fixed (by decide : holder ∈ TryPushCodings.fixedNames)), Nat.zero_add] using this
/-- The node that a byte conversion writes is narrowed without a new call. -/
private theorem shl_keep (unc : Bool) (a : RawExpr) (n : Nat) :
    ElabNarrowBounds.Obs (narrowWrapNode C unc Γ (.binop .shl a (.num n))) (tally C M · ≤ tally C M a) := by
  have uint (k) : count "uint" k = 0 := free (.fixed (by decide)) k
  have whole : tally C M (.binop .shl a (.num n)) ≤ tally C M a := by simp only [tally]; omega
  unfold narrowWrapNode; dsimp only
  repeat' first
    | with_reducible exact ElabNarrowBounds.obs_pure whole
    | (with_reducible refine ElabNarrowBounds.obs_pure ?_; (repeat' split) <;> simp only [tally, tallies, uint, free (.type _ _)] <;> omega)
    | (intro _ run; cases run; done)
    | rw [pure_bind] | with_reducible refine iteInduction (motive := (ElabNarrowBounds.Obs · _)) (fun _ => ?_) fun _ => ?_
    | with_reducible refine ElabNarrowBounds.obs_any fun _ => ?_ | split
private theorem cast_shape {n : Option Nat} {o a c : RawExpr} (cast : toBytesAt? C Γ n o a = .ok c) :
    (∃ v, c = .num v) ∨ c = a ∨ ∃ T k, Written T ∧ c = .binop .shl (.call T [a]) (.num k) := by
  cases n <;> simp only [toBytesAt?, toBytesAt] at cast
  all_goals repeat' split at cast
  all_goals first
    | (obtain ⟨v, _, cast⟩ := StmtDecreases.bind_ok cast; cases cast; exact .inl ⟨v, rfl⟩) | (cases cast; exact .inr (.inl rfl))
    | (cases cast; exact .inr (.inr ⟨_, _, .type _ _, rfl⟩)) | cases cast
/-- **The conversion of a pushed argument** to `bytesN` counts nothing after narrowing either. -/
private theorem cast_keep {unc : Bool} {n : Option Nat} {o a c d : RawExpr} (cast : toBytesAt? C Γ n o a = .ok c)
    (h : narrowPure C unc Γ c = .ok d) : tally C M d = 0 ∨ ∃ a', narrowPure C unc Γ a = .ok a' ∧ tally C M d ≤ tally C M a' := by
  rcases cast_shape cast with ⟨v, rfl⟩ | rfl | ⟨T, k, w, rfl⟩
  · rw [(narrowPure_other C unc Γ).1] at h; cases h; exact .inl rfl
  · exact .inr ⟨d, h, Nat.le_refl _⟩
  rw [narrowPure_binop, narrowPure_call, (narrowPure_other C unc Γ).1, List.mapM_cons, List.mapM_nil] at h
  cases ha : narrowPure C unc Γ a with
  | error => rw [ha] at h; cases h
  | ok a' =>
    have ha' : narrowPure C unc Γ a = pure a' := ha
    simp only [ha', pure_bind] at h; have := shl_keep (M := M) unc (.call T [a']) k d h
    simp only [tally, tallies, List.length_cons, List.length_nil, free w] at this; exact .inr ⟨a', rfl, by omega⟩
/-- **What the four passes leave of a computed call statement** `e(as);`, `b.push(a);` included. -/
private theorem prepared_image (name : ∀ y, e ≠ .name y) (prep : Prepared C sc Γ (.call e as) (.call r bs)) :
    ∀ x ∈ r :: bs, Image C (params sc) 2112 (called e as) x := by
  obtain ⟨s₁, s₂, s₃, h₁, h₂, h₃, h₄⟩ := prep
  have low := mapExprsM_weighted_height 1 (by decide) _ (fun a b h => by simpa using orderNamed_height _ a b h) _ s₁ h₁
  have high := fnStmt_bytes_narrow_weighted_height_fresh C Γ Γ Γ _ s₁ s₂ s₃ _ h₂ h₃ h₄
  obtain ⟨e₁, a₁, rfl, k₁, l₁⟩ := calls_ok h₁; obtain ⟨e₂, a₂, rfl, k₂, l₂⟩ := calls_ok h₂
  obtain ⟨mid, h₅, h₃⟩ := StmtDecreases.bind_ok h₃; obtain ⟨e₃, a₃, rfl, k₃, l₃⟩ := calls_ok h₅
  have fn {xs ys : List RawExpr} (h : xs.mapM (fnPure C Γ) = .ok ys) : fnArgs C Γ holder xs = .ok ys := h
  have kept : StatementNamedCallGeneralOrder.discardedBuiltin C holder = false := by
    have far : holder.startsWith "#slice" = false :=
      (Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit bytesIndexName.data "#slice").trans (by decide)
    rw [StatementNamedCallGeneralOrder.discardedBuiltin, far, show (byteBuiltin holder || holder == "erc7201") = false by decide]; rfl
  have chain {ys} (h : a₃.mapM (narrowPure C sc.unchecked Γ) = .ok ys) : tallies C (params sc) ys ≤ tallies C (params sc) as :=
    list_tally ⟨a₁, a₂, a₃, kept, l₁, fn l₂, l₃, h⟩
  have own {y} (h : narrowPure C sc.unchecked Γ e₃ = .ok y) : tally C (params sc) y ≤ tally C (params sc) e := by
    have := list_tally ⟨[e₁], [e₂], [e₃], kept, one k₁, fn (one k₂), one k₃, one h⟩
    simpa only [tallies, Nat.max_zero] using this
  have all : tally C (params sc) r ≤ tally C (params sc) e ∧ tallies C (params sc) bs ≤ tallies C (params sc) as := by
    split at h₃
    case h_5 => cases h₃; obtain ⟨_, _, eq, hr, hb⟩ := calls_ok h₄; cases eq; exact ⟨own hr, chain hb⟩
    all_goals rename_i same same'; try (cases same; done)
    cases same; cases same'; obtain ⟨c, cast, h₃⟩ := StmtDecreases.bind_ok h₃; cases h₃
    obtain ⟨_, _, eq, hr, hb⟩ := calls_ok h₄; cases eq; refine ⟨own hr, ?_⟩
    rw [List.mapM_cons] at hb; obtain ⟨d, hd, hb⟩ := StmtDecreases.bind_ok hb; cases hb
    simp only [List.reverse_nil, tallies, Nat.max_zero]
    rcases cast_keep (M := params sc) cast hd with z | ⟨a', ha, le⟩
    · omega
    · have := chain (one ha); simp only [tallies, Nat.max_zero] at this; omega
  have eq : called e as = .call callValueName (e :: as) := by cases e <;> first | rfl | exact absurd rfl (name _)
  intro x hx
  have t : tally C (params sc) x ≤ tallies C (params sc) (r :: bs) := by rw [lists]; exact LoopCodings.most_le.mp (Nat.le_refl _) x hx
  have h : height x ≤ heights (r :: bs) := ElabCallHeight.mem_height_le hx
  change heights (r :: bs) ≤ 2112 * heights (e₁ :: a₁) + 110 at high; change heights (e₁ :: a₁) ≤ 1 * heights (e :: as) at low
  rw [eq]; constructor
  · rw [height, show cost callValueName = 9 from rfl]; omega
  · simp only [tally, tallies] at *; omega
/-! ## The drops -/
variable {R : RawExpr → RawExpr → Prop} {t : Call → ElabScope → Nat} {m : String} {b : RawExpr} {args : List RawExpr} {i j : Call}
  {sc' : ElabScope} {s : RawStmt}
open EntryPushLast (own Plain Site)
open EntryStatementPush (lateCopy)
/-- **The drop at the hoist of an argument after a getter call**: the prepared receiver is a call. -/
theorem argument_drops {Γ : ECtx} {g : String} {as : List RawExpr} (base : Follows C t) (out : Outputs C R sc)
    (prep : Prepared C sc Γ (own m b args) (own m (.call g as) bs)) (he : x ∈ bs) (q : Requests C R x i) : Below C t (.field b m) args sc i :=
  requested base out (prepared_image (fun _ h => by cases h) prep x (.tail _ he)) q
omit [FreshNames] in
private theorem late_drops {T : RawTy} {y z : String} (base : Follows C t) : Below C t (.field b m) args sc (lateCopy T y z) := by
  have zero : CallTrailing.level C (params sc) (lateCopy T y z) = 0 := by
    simp [CallTrailing.level, RawStmt.flatMapDeep_eq, top, RawStmt.blocks, RawStmt.exprs, tally, tallies]
  refine falls base (x := called (.field b m) args) ⟨by omega, Nat.le_refl _⟩ (zero ▸ Nat.zero_le _) ?_
  have := unit_le_reserve (C := C) callValueName (.field b m :: args).length
  show 2 ≤ weight C (.call callValueName (.field b m :: args)); simp only [weight, unit] at *; omega
/-- **`CallTrailing.last C t` drops at every site of `b.push(…);` and `b.pop(…);`**, tied or not, except that the hoist of an argument
after a receiver that is no call is only named, being the subject of another step. -/
theorem site_drops {Γ : ECtx} {c : Nat} (base : Follows C t) (out : Outputs C R sc) (h : Site C R Γ m b args sc i c) :
    Below C t (.field b m) args sc i ∨
      ∃ r args' x, Prepared C sc Γ (own m b args) (own m r args') ∧ Plain r ∧ x ∈ args' ∧ Requests C R x i := by
  have recv {r bs} (prep : Prepared C sc Γ (own m b args) (own m r bs)) : Image C (params sc) 2112 (called (.field b m) args) r :=
    have img := prepared_image (fun _ h => by cases h) prep _ (.head _)
    ⟨Nat.le_trans (by simp only [height]; omega) img.1, img.2⟩
  cases h with
  | late T y z => exact .inl (late_drops base)
  | @getterArgument g as _ e _ p he q =>
    refine .inl (requested base out ⟨Nat.le_trans ?_ (recv p).1, Nat.le_trans ?_ (recv p).2⟩ q)
    · have := ElabCallHeight.mem_height_le he; simp only [height]; omega
    · have : tally C (params sc) e ≤ tallies C (params sc) as := by rw [lists]; exact LoopCodings.most_le.mp (Nat.le_refl _) e he
      simp only [tally]; omega
  | receiver p _ q => exact .inl (requested base out (recv p) q)
  | @argument r _ _ _ p _ he q =>
    by_cases call : ∃ g as, r = .call g as
    · obtain ⟨g, as, rfl⟩ := call; exact .inl (argument_drops base out p he q)
    · exact .inr ⟨_, _, _, p, fun g as eq => call ⟨g, as, eq⟩, he, q⟩
  | getter p _ len to => exact .inl (result base out (recv p) to (Nat.le_of_eq len) ..)
  | @hoistedGetter r _ g as p _ _ to =>
    exact .inl (falls base (recv p) (Nat.mul_le_mul_left 2 (out.tally _ _ to))
      (Nat.le_trans (Nat.le_of_lt (ReceiverPush.callCost_lt_weight g as)) (out.within _ _ to)))
  | hoistedArgument p _ _ _ to q =>
    refine .inl (falls base (prepared_image (fun _ h => by cases h) p _ (.tail _ (.head _)))
      (Nat.le_trans (requests_level out.tally q) (Nat.mul_le_mul_left 2 (out.tally _ _ to))) ?_)
    exact Nat.le_trans (ReceiverPush.request_cost (TailLexLift.requests_mono out.within q)).1 (Nat.le_trans (hoistCost_le _) (out.within _ _ to))
/-- The argument sites, a premise here: the drop at the hoist of `a` in `x.push(a);` or `x.pop(a);`, where `x` is no call once prepared. -/
def Rest (C : Contract) (t : Call → ElabScope → Nat) (R : RawExpr → RawExpr → Prop) (m : String) (b : RawExpr) (args : List RawExpr)
    (sc : ElabScope) : Prop := ∀ Γ r args' x i, Prepared C sc Γ (own m b args) (own m r args') → Plain r → x ∈ args' →
  Requests C R x i → Below C t (.field b m) args sc i
/-- **`EntryPushLast.Last` at this component**, stuck requests included. `last_of` cannot give it there. -/
theorem site_last {Γ : ECtx} {K : String → Prop} (base : Follows C t) (out : Outputs C R sc) (rest : Rest C t R m b args sc) :
    EntryPushLast.Last K C R Γ m b args sc (CallTrailing.last C t) :=
  fun _ _ h _ => (site_drops base out h).elim id fun ⟨_, _, _, p, plain, he, q⟩ => rest _ _ _ _ _ p plain he q
/-- **What `EntryStatementPush` asks of the last component.** -/
theorem asked_last {V W : Call → ElabScope → Nat} (base : Follows C t) (out : Outputs C R sc) (rest : Rest C t R m b args sc) :
    EntryStatementPush.Last C R V W (CallTrailing.last C t) m b args sc := fun i h _ _ => by
  have site {Γ c} (s : Site C R Γ m b args sc i c) := (site_drops base out s).elim id fun ⟨_, _, _, p, plain, he, q⟩ => rest _ _ _ _ _ p plain he q
  have calls {bs} (c : EntryStatementPush.Calls m args bs) : EntryPushLast.Calls m args := c.imp (·.1) fun h => ⟨h.1, h.2.1⟩
  cases h with
  | copy | late => exact late_drops base
  | getterArgument p he q => exact site (.getterArgument p he q)
  | ordinary p plain he q => exact (List.mem_cons.mp he).elim (fun eq => by subst eq; exact site (.receiver p plain q)) fun he => rest _ _ _ _ _ p plain he q
  | getter p c len to => exact site (.getter p (calls c) len to)
  | hoistedGetter p c plain to => exact site (.hoistedGetter p (calls c) plain to)
  | argument p _ q => exact argument_drops base out p (.head _) q
  | hoistedArgument p c plain to low q => exact site (.hoistedArgument p (calls c) plain to low q)
/-- Without arguments nothing is left to `Rest`. -/
theorem no_arguments : Rest C t R m b [] sc := by
  rintro Γ r args' e i ⟨s₁, s₂, s₃, h₁, h₂, h₃, h₄⟩ _ he
  have nil {F : RawExpr → Except String RawExpr} {b s} (h : (RawStmt.call b []).mapExprsM F = .ok s) : ∃ b', s = .call b' [] := by
    obtain ⟨b', _, rfl, _, h⟩ := calls_ok h; cases h; exact ⟨b', rfl⟩
  obtain ⟨_, rfl⟩ := nil h₁; obtain ⟨_, rfl⟩ := nil h₂; simp only [bytesStmt, RawStmt.mapExprsM, List.mapM_nil, pure_bind, bind_assoc] at h₃
  obtain ⟨_, _, h₃⟩ := StmtDecreases.bind_ok h₃; cases h₃; obtain ⟨_, h⟩ := nil h₄; cases h; cases he
/-! ## The fields -/
section Entry
open EntryStatementPush DispatchReserve StatementEmptyPushPopGeneralOrder ReceiverPushDecreasesV2
open StatementCasesV2 (Always)
variable [DecidableRel (WellFoundedRelation.rel (α := (Nat × Nat) × Nat))]
/-- The entry rank with `CallTrailing.last C t` as its last component. -/
local notation "μ" => rank (value EntryStatementPush.leading) (value RaisedEntry.payment) (CallTrailing.last C t)
/-- **The fields `pushEmpty`, `receiverPush` and `pop` at the entry rank.** The last two assume `Rest` at their
statements. -/
theorem entry_fields (base : Follows C t) (keep : OutputsKeep R) (out : ∀ sc, Outputs C R sc) (within : WithinV2 C R μ) :
    (∀ b, Always C μ (.call (.field b "push") [])) ∧
    ((∀ f as a sc, Rest C t R "push" (.call f as) [a] sc) → ∀ f as a, Always C μ (.call (.field (.call f as) "push") [a])) ∧
    ((∀ b args sc, Rest C t R "pop" b args sc) → ∀ b args, Always C μ (.call (.field b "pop") args)) :=
  have P := entry_components keep (.refl _) (.refl _)
  ⟨pushEmpty within fun _ => emptyBounds P (.inl rfl) fun _ => asked_last base (out _) no_arguments,
    fun rest => receiverPushV2 (receiverBounds P fun _ _ _ _ => asked_last base (out _) (rest _ _ _ _)) within,
    fun rest => pop within fun _ _ => emptyBounds P (.inr rfl) fun _ => asked_last base (out _) (rest _ _ _)⟩
/-- **The instance for the final rank**, on `ReasonTrailing.trailing C`. -/
theorem trailing_fields (keep : OutputsKeep R) (out : ∀ sc, Outputs C R sc) :
    let q := CallTrailing.last C (ReasonTrailing.trailing C)
    let ν := rank (value EntryStatementPush.leading) (value RaisedEntry.payment) q
    WithinV2 C R ν → (∀ b, Always C ν (.call (.field b "push") [])) ∧
      ((∀ f as a sc, Rest C (ReasonTrailing.trailing C) R "push" (.call f as) [a] sc) →
        ∀ f as a, Always C ν (.call (.field (.call f as) "push") [a])) ∧
      ((∀ b args sc, Rest C (ReasonTrailing.trailing C) R "pop" b args sc) → ∀ b args, Always C ν (.call (.field b "pop") args)) :=
  fun within => entry_fields (trailing_meets (sc := { funs := [] }) (Γ := [])).1 keep out within
end Entry
/-! ## The transfer -/
omit [FreshNames] in
/-- **The exact condition**, given that the base drops: the charge rises by less than the base falls. -/
theorem transfer_iff (low : t i sc < t j sc') : CallTrailing.last C t i sc < CallTrailing.last C t j sc' ↔
    charge C t (CallTrailing.level C (params sc) i) (refined C i sc) <
      (t j sc' - t i sc) + charge C t (CallTrailing.level C (params sc') j) (refined C j sc') := by
  unfold CallTrailing.last; omega
omit [FreshNames] in
private theorem level_le {n : Nat} : CallTrailing.level C M (.stmt s) ≤ n ↔ ∀ x ∈ s.flatMapDeep fun u => [top C M u], x ≤ n := by
  have fold (l : List Nat) : l.foldr max 0 ≤ n ↔ ∀ x ∈ l, x ≤ n := by induction l <;> simp_all [Nat.max_le]
  exact fold _
omit [FreshNames] in
private theorem literal (bs : List Nat) : tally C M (.bytesLit bs) = 0 := by
  have : ∀ bs : List Nat, tallies C M (bs.map .num) = 0 := fun bs => by induction bs <;> simp_all [tallies, tally]
  simp only [RawExpr.bytesLit, tally, this, free (.fixed (by decide) : Written bytesLitName)]
/-- The level of a statement that is written out. -/
local macro "leveled" : tactic => `(tactic| (simp [CallTrailing.level, RawStmt.flatMapDeep_eq, top, called, RawStmt.blocks, RawStmt.exprs,
  tally, tallies, count_self, CallArm.panicRevert, CallDispatchConditional.candidateCall, *] <;> omega))
omit [FreshNames] in
private theorem test_level {n : Nat} {u : RawStmt} (he : 2 * tally C M e ≤ n) (hs : CallTrailing.level C M (.stmt s) ≤ n)
    (hu : CallTrailing.level C M (.stmt u) ≤ n) : CallTrailing.level C M (.stmt (.ite e [s] [u])) ≤ n := level_le.2 fun x hx => by
  simp only [RawStmt.flatMapDeep_eq _ (.ite ..), RawStmt.blocks, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
    List.mem_singleton] at hx
  rcases hx with rfl | hx | hx
  · simpa [top, RawStmt.exprs, tallies] using he
  · exact level_le.1 hs x hx
  · exact level_le.1 hu x hx
/-- **What a capture or a dispatch of `#callValue(h, …)` writes is no higher than its `.callRet`**: every shape of `LeadingBounds`. -/
theorem dispatch_level {res : Option (Var × PrimTy)} (h : RawExpr) (w : Nat) (u c rn sf : Bool) :
    OutsideOrdinary.LeadingBounds C (fun i sc => CallTrailing.level C (params sc) i) sc f args res
      (CallTrailing.level C (params sc) (.callRet callValueName (h :: args) res w u c rn sf)) := by
  have top' : 2 * (args.length + 2 + tallies C (params sc) args) ≤
      CallTrailing.level C (params sc) (.callRet callValueName (h :: args) res w u c rn sf) := by
    simp only [CallTrailing.level, tally, tallies, count_self, List.length_cons]; omega
  generalize CallTrailing.level C (params sc) (.callRet callValueName (h :: args) res w u c rn sf) = n at *
  have low {e} (he : CallArm.Operand args e) : tally C (params sc) e ≤ tallies C (params sc) args := by
    rcases he with he | ⟨z, rfl⟩
    · rw [lists]; exact LoopCodings.most_le.mp (Nat.le_refl _) e he
    · exact Nat.zero_le _
  have many {as} (h : ∀ a ∈ as, CallArm.Operand args a) : tallies C (params sc) as ≤ tallies C (params sc) args := by
    rw [lists]; exact LoopCodings.most_le.mpr fun a ha => low (h a ha)
  have bytes := literal (C := C) (M := params sc)
  exact {
    capture := by rintro _ ⟨e, _, _, he, rfl | rfl | rfl⟩ <;> have := low he <;> leveled
    destination := fun _ _ => by leveled
    memoryChain := fun tag dst as cands ht hn len small => by
      clear small
      have := many fun a ha => .inr (hn a ha)
      induction cands with
      | nil => unfold CallArm.memoryChain CallArm.memoryFail; simp only [List.foldr_nil]; split <;> leveled
      | cons c cs ih =>
        have := low ht; have := count_le c.1 as.length
        exact test_level (by simp only [tally]; omega) (by leveled) ih
    candidate := fun _ g as _ hn len => by
      have := many fun a ha => .inr (hn a ha); have := count_le g as.length; rw [len] at this
      rcases res with _ | ⟨_, _⟩ <;> leveled
    address := fun _ _ _ => by leveled
    selector := fun _ _ _ _ => by leveled
    receiver := fun _ _ _ _ => by have := fun k => free (.primitive (.inr (.inr (.inr rfl))) : Written "address") k; leveled
    selectorChain := by
      intro _ r sl as k s ha len small chain; have := many ha; clear small
      induction chain with
      | other e => cases e <;> leveled
      | test g sel _ e ih => exact test_level (by simp only [tally]; omega) (by cases e <;> leveled) ih }
/-! ## The ties and the runs -/
omit [FreshNames] in
/-- **The ties at the entry schemes**, at `f(x[y] == b).m(0, …);` for every `f`: always at the getter call of the prepared argument, and
at the hoist of `uint8(#bytesIndex(x, y, 32))` in it exactly where a call of `f` is free. -/
theorem entry_ties (hm : m = "push" ∨ m = "pop") (f : String) (n : Nat) {S : ElabScope → DispatchReserve.Scheme}
    (hS : S = EntryStatementPush.leading ∨ S = RaisedEntry.payment) :
    let s := own m (.call f [byteTest (.name "y")]) (List.replicate n (.num 0))
    DispatchReserve.value S (getterCall f [EntryPushLast.raisedTest]) sc = DispatchReserve.value S (.stmt s) sc ∧
    (DispatchReserve.value S (.hoist (byteAt (.name "y"))) sc = DispatchReserve.value S (.stmt s) sc ↔ (S sc).w.call f = 0) := by
  have ⟨a, un, bin, head, free⟩ : (S sc).w.atom = 0 ∧ (S sc).w.unary = 0 ∧ (S sc).w.binary .eqB = 0 ∧
      (S sc).head f = (S sc).w.call f ∧ ∀ g ∈ ["uint8", bytesIndexName], (S sc).w.call g = 0 := by
    rcases hS with rfl | rfl <;> refine ⟨rfl, rfl, rfl, RaisedEntry.enter f, fun g hg => ?_⟩
    all_goals
      have w : TryPushCodings.Written g := .fixed (by revert g; decide)
      refine (DispatchReserve.scheme_call _).1.trans ((if_neg (RaisedEntry.raised_written w)).trans ?_)
    · exact EntryStatementPush.lead_free w
    · clear w; revert g; exact (by decide : ∀ g ∈ ["uint8", bytesIndexName], SlicePayment.sliced LoopPayment.hoistWeights.call g = 0)
  have u8 := free _ (.head _); have ix := free _ (.tail _ (.head _))
  have zero : LoopCodings.most (exprPotential (S sc).w) (List.replicate n (.num 0)) = 0 :=
    Nat.le_zero.mp (LoopCodings.most_le.mpr fun _ ha => by rw [List.eq_of_mem_replicate ha]; exact Nat.le_of_eq a)
  have all : DispatchReserve.value S (.stmt (own m (.call f [byteTest (.name "y")]) (List.replicate n (.num 0)))) sc = (S sc).w.call f := by
    show max (max _ (LoopCodings.most _ _)) (LoopCodings.most _ (RawStmt.flatMapDeep _ _)) + _ * 0 = _
    rw [zero, RawStmt.flatMapDeep_eq, show DispatchReserve.roots (own m _ _) = [] by rcases hm with rfl | rfl <;> rfl]
    simp [RawStmt.blocks, LoopCodings.most, exprPotential, exprPotentials, byteTest, a, un, bin]
  dsimp only; rw [all]; simp only [DispatchReserve.value, byteAt, exprPotential, exprPotentials, a, bin, u8, ix, head]; simp [eq_comm]
/-- **The arguments of a function value are not hoisted**: `hoistCallArgsWith` returns them, for any `hoist`. -/
theorem value_unhoisted {hoist : RawExpr → ElabM (SProg C × RawExpr)} {stmt : RawStmt → ElabM (SProg C)} {f : String} {k : Nat} {memo : CallMemo}
    (ne : f ≠ "constructor") (free : sc.funs.all (·.1 != f) = true) (typed : (fnTyOf? C Γ f).isSome = true) :
    hoistCallArgsWith C hoist stmt f args sc (Γ, k) memo = .ok ((([], args), (Γ, k)), memo) := by
  have go : (f != "constructor" && sc.funs.all (·.1 != f) && (fnTyOf? C Γ f).isSome) = true := by simp [ne, free, typed]
  show (if (f != "constructor" && sc.funs.all (·.1 != f) && (fnTyOf? C Γ f).isSome) = true then _ else _ : ElabM _) sc (Γ, k) memo = _
  rw [if_pos go]; rfl
section Runs
local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
/-- A contract that declares `f(bool) returns (uint[] storage)`, or nothing. -/
private def world (d : Bool) : Contract := { vars := [], funs := if d then [("f",
  { params := [("c", .prim .bool)], rets := [("r", .ref (.array (.prim .uint)))], retStorage := true, body := [] })] else [] }
private def run (d : Bool) : Nat → ElabV2.Knot Call (Call.Res (world d))
  | 0 => fun _ => throw "fuel" | n + 1 => fun i => knotF (world d) (run d n) i
/-- The first call that `s` asks for, or the first hoist if `stop`. -/
private def asks (d stop : Bool) (Γ : ECtx) (s : RawStmt) : String := match knotF (world d) (fun
    | .callRet f as .. => throw s!"{f}({as.map (·.toStr)})"
    | .hoist e => if stop then throw s!"hoist {e.toStr}" else run d 30 (.hoist e)
    | i => run d 30 i) (.stmt s) { funs := (world d).funs, top := false } (Γ, 0) {} with
  | .ok _ => "" | .error e => e
/-- `f(x[y] == b).push();`, `f(x[y] == b).push(0);` and `f(x[y] == b).pop();`. -/
private def sites : List RawStmt := [("push", []), ("push", [.num 0]), ("pop", [])].map fun (m, as) => own m (.call "f" [byteTest (.name "y")]) as
-- A function value is asked for at the prepared argument, with no hoist before it.
#guard (sites).all fun s => [true, false].all fun stop =>
  asks false stop (byteCtx ++ [("f", .val .uint 256 [("#function(bool)returns(uint[]storage)", 0)])]) s ==
    s!"f([{EntryPushLast.raisedTest.toStr}])"
-- At `byteCtx`, `f` declared or not, the byte read is hoisted first, and then `f` is asked for at captured names.
#guard (sites).all fun s => [true, false].all fun d => asks d true byteCtx s == s!"hoist {(byteAt (.name "y")).toStr}" &&
  asks d false byteCtx s == "f([se3 == se0])"
end Runs
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryGetterLast.site_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms site_last
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryGetterLast.trailing_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms trailing_fields
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryGetterLast.transfer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfer_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryGetterLast.dispatch_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatch_level
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryGetterLast.entry_ties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_ties
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryGetterLast.value_unhoisted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms value_unhoisted
end Solidity.ElabKnotLaws.RankClosed.EntryGetterLast
