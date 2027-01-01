import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryDeclaredCallValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.NestedCallValueOutside
import Solidity.Correctness.Elab.KnotStable.RankClosed.SelfCallHeads

/-!
# Added statement charges at generated call-value sites

The self-call reader charges the function and arguments of a generated `try`.
Custom-error and unchecked push-power readers find no roots in these generated
statements, including the branches of the `try` and memory dispatch. The
declared comparison uses `EntryDeclaredCallValue.Sites`. The undeclared
comparison uses `NestedCallValueOutside.ReachedClauses`, including a fresh
name that spells `#callValue`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.CallValueGeneratedValue
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional CallArm
open DispatchReserve (Scheme Pays value)
open SelfCallHeads (selfRoots rootsV2 valueV2)
open EntryStatementValue (entryValue errorRoots entryValue_eq)
open EntryDeclaredCallValue (Sites)
open FreshCallValue (Undeclared memoryCall)
open NestedCallValueOutside (Dispatches ReachedClauses Kept parent keep_of_noRise)

variable [FreshNames] {C : Contract} {S A B : ElabScope → Scheme} {sc : ElabScope}
  {e : RawExpr} {as : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat} {rn sf : Bool}

/-- The statement component with the original call, self-call and custom-error readers. -/
abbrev statementValue (S : ElabScope → Scheme) := entryValue rootsV2 S

private theorem self_sites : Sites C S (valueV2 S) sc e as res := by
  apply EntryDeclaredCallValue.extra_sites (extra := selfRoots)
  · intro s silent
    cases s <;> first | rfl | cases silent
  · intro receiver g args rets ok err code pnc other x hx
    exact List.mem_singleton.mp hx
  · intros
    rfl
  · intro s
    simp only [valueV2, SelfCallHeads.weightV2_eq, SelfCallHeads.added, value,
      Nat.add_max_add_right, Nat.le_refl]

/-- A push-power reader is silent outside source push compound assignments with exponentiation. -/
def PushPowerOnly (power : RawStmt → List RawExpr) : Prop :=
  ∀ s, (s matches .pushOpAssign .pow ..) = false → power s = []

omit [FreshNames] in
private theorem power_flat {power : RawStmt → List RawExpr} (powerOnly : PushPowerOnly power)
    {s : RawStmt} (shape : (s matches .pushOpAssign .pow ..) = false)
    (blocks : s.blocks = []) : s.flatMapDeep power = [] := by
  rw [RawStmt.flatMapDeep_eq, powerOnly s shape, blocks]
  rfl

omit [FreshNames] in
private theorem power_memory {power : RawStmt → List RawExpr} (powerOnly : PushPowerOnly power)
    (tag : RawExpr) (dst : String) (args : List RawExpr) {fail : RawStmt}
    (hf : fail = .revert ∨ fail = panicRevert) (cands : List (String × Nat)) :
    (CallArm.memoryChain tag dst args fail cands).flatMapDeep power = [] := by
  unfold CallArm.memoryChain
  induction cands with
  | nil => rcases hf with rfl | rfl <;> exact power_flat powerOnly rfl rfl
  | cons c cs ih =>
    obtain ⟨g, t⟩ := c
    have assign := power_flat powerOnly (s := .assign (.name dst) (.call g args)) rfl rfl
    rw [List.foldr_cons, RawStmt.flatMapDeep_eq]
    simp only [RawStmt.blocks, List.flatMap_cons, List.flatMap_nil, assign, ih, List.append_nil]
    exact powerOnly _ rfl

omit [FreshNames] in
private theorem power_external {power : RawStmt → List RawExpr} (powerOnly : PushPowerOnly power)
    {r : RawExpr} {g : String} {args : List RawExpr} {s : RawStmt}
    (generated : GeneratedExtCall r g args s) : s.flatMapDeep power = [] := by
  have stop := power_flat powerOnly (s := .revert) rfl rfl
  cases generated with
  | plain rets =>
    rw [RawStmt.flatMapDeep_eq]
    simp only [RawStmt.blocks, List.flatMap_cons, List.flatMap_nil, stop, List.append_nil]
    exact powerOnly _ rfl
  | result rets x v =>
    have copy := power_flat powerOnly (s := .assign (.name x) (.name v)) rfl rfl
    rw [RawStmt.flatMapDeep_eq]
    simp only [RawStmt.blocks, List.flatMap_cons, List.flatMap_nil, stop, copy, List.append_nil]
    exact powerOnly _ rfl

/-- The extra payment agrees with the statement value when the push-power reader
finds no roots. The reader can depend on the comparison scope through its choice
at that scope. FinalOutside supplies the concrete payment and this equality. -/
def PaymentTransfer (S : ElabScope → Scheme) (V : Call → ElabScope → Nat)
    (sc : ElabScope) (power : RawStmt → List RawExpr) : Prop :=
  (∀ f args res w rn sf, V (.callRet f args res w false false rn sf) sc =
    statementValue S (.callRet f args res w false false rn sf) sc) ∧
  ∀ s, s.flatMapDeep power = [] → V (.stmt s) sc = statementValue S (.stmt s) sc

private theorem payment_sites_at {V : Call → ElabScope → Nat} {power : RawStmt → List RawExpr}
    (powerOnly : PushPowerOnly power) (transfer : PaymentTransfer S V sc power) :
    Sites C S V sc e as res := by
  obtain ⟨errorCapture, errorDecl, errorCandidate, errorChain, errorExternal, _⟩ :=
    EntryStatementValue.dispatch_none
  have base := self_sites (C := C) (S := S) (sc := sc) (e := e) (as := as) (res := res)
  have noExtra {s : RawStmt} (hp : s.flatMapDeep power = []) (he : s.flatMapDeep errorRoots = []) :
      V (.stmt s) sc = valueV2 S (.stmt s) sc :=
    (transfer.2 s hp).trans (entryValue_eq fun _ eq => by cases eq; exact he)
  refine ⟨fun w rn sf => ?_, fun g w rn _ => ?_, fun ty y => ?_, fun k => ?_,
    fun r r' g s he hr hs => ?_, fun h s hs => ?_, fun h T y => ?_,
    fun h tag dst args cands fail ht hn hl hc scope hf => ?_⟩
  · exact Nat.le_of_eq (transfer.1 _ _ _ _ _ _).symm
  · exact Nat.le_of_eq (transfer.1 _ _ _ _ _ _)
  · rw [noExtra (power_flat powerOnly rfl rfl) (errorDecl (.named ty) y (some e)).1]
    exact base.callee ty y
  · rw [noExtra (by rcases res with _ | ⟨x, p⟩ <;> exact power_flat powerOnly rfl rfl)
      (errorCandidate res as (seName k))]
    exact base.captured k
  · rw [noExtra (power_external powerOnly hs) (errorExternal _ _ _ _ hs)]
    exact base.member r r' g s he hr hs
  · rw [noExtra ?_ (errorCapture _ _ hs)]
    · exact base.capture h s hs
    · obtain ⟨_, _, _, _, rfl | rfl | rfl⟩ := hs <;> exact power_flat powerOnly rfl rfl
  · rw [noExtra (power_flat powerOnly rfl rfl) (errorDecl T y none).2]
    exact base.destination h T y
  · rw [noExtra (power_memory powerOnly tag dst args hf cands) (errorChain tag dst args fail [] cands hf).1]
    exact base.memoryChain h tag dst args cands fail ht hn hl hc scope hf

private theorem statement_sites_at : Sites C S (statementValue S) sc e as res :=
  payment_sites_at (power := fun _ => []) (fun _ _ => rfl) ⟨fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩

/-- The declared route's comparisons at the statement value. -/
theorem statement_sites (_declared : sc.funs.all (·.1 != callValueName) = false) :
    Sites C S (statementValue S) sc e as res :=
  statement_sites_at

/-- The declared route's comparisons after adding unchecked push-power payment. -/
theorem payment_sites {V : Call → ElabScope → Nat} {power : RawStmt → List RawExpr}
    (_declared : sc.funs.all (·.1 != callValueName) = false)
    (powerOnly : PushPowerOnly power) (transfer : PaymentTransfer S V sc power) :
    Sites C S V sc e as res :=
  payment_sites_at powerOnly transfer

private theorem reached_of_sites {V : Call → ElabScope → Nat}
    (pays : Pays (S sc) sc callValueName) (sites : Sites C S V sc e as res) :
    ReachedClauses C sc e as res w rn
      (V · sc ≤ V (parent e as res w rn sf) sc) := by
  have low := EntryDeclaredCallValue.sites_stay (w := w) (rn := rn) (sf := sf) pays sites
  have noResult {d} (run : Dispatches C sc e as res d) : res = none := by
    obtain ⟨_, _, _, _, _, guard, _, _⟩ := run
    cases res with
    | none => rfl
    | some _ => simp [memoryCall] at guard
  exact {
    capture := fun _ run s _ hs => low.capture (noResult run) s hs
    destination := fun d run => low.destination (noResult run) d.dstTy d.dst
    memoryChain := fun d run ht hn hl hc => low.memoryChain (noResult run) d.tag d.dst
      d.actuals d.cands _ ht hn hl hc.1 hc.2 (by unfold memoryFail; split <;> simp)
    named := fun g _ he => low.named g he
    callee := fun _ _ ty _ _ n => low.callee ty (seName n)
    member := fun _ s _ _ r r' g he hr hs => low.member r r' g s he hr hs
    captured := fun _ _ n _ => low.captured n
    clash := fun ⟨n, name⟩ _ _ => name ▸ low.captured n }

/-- The statement value does not rise at any reached site of an undeclared call-value parent. -/
theorem statement_reached (_undeclared : Undeclared sc) (pays : Pays (S sc) sc callValueName) :
    ReachedClauses C sc e as res w rn
      (statementValue S · sc ≤ statementValue S (parent e as res w rn sf) sc) :=
  reached_of_sites pays statement_sites_at

/-- The same comparisons after adding unchecked push-power payment. -/
theorem payment_reached {V : Call → ElabScope → Nat} {power : RawStmt → List RawExpr}
    (_undeclared : Undeclared sc) (pays : Pays (S sc) sc callValueName)
    (powerOnly : PushPowerOnly power) (transfer : PaymentTransfer S V sc power) :
    ReachedClauses C sc e as res w rn (V · sc ≤ V (parent e as res w rn sf) sc) :=
  reached_of_sites pays (payment_sites_at powerOnly transfer)

/-- Both components stay at each reached site, as required by the undeclared route. -/
theorem kept {V : Call → ElabScope → Nat} {power : RawStmt → List RawExpr}
    (undeclared : Undeclared sc) (leading : Pays (A sc) sc callValueName)
    (payment : Pays (B sc) sc callValueName)
    (powerOnly : PushPowerOnly power) (transfer : PaymentTransfer B V sc power) :
    Kept C (statementValue A) V sc e as res w rn sf :=
  keep_of_noRise (statement_reached undeclared leading) (payment_reached undeclared payment powerOnly transfer)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallValueGeneratedValue.statement_sites' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement_sites
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallValueGeneratedValue.payment_sites' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms payment_sites
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallValueGeneratedValue.statement_reached' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement_reached
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallValueGeneratedValue.payment_reached' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms payment_reached
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallValueGeneratedValue.kept' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kept

end Solidity.ElabKnotLaws.RankClosed.CallValueGeneratedValue
