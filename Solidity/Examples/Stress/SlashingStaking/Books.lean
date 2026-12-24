import Solidity.Examples.Stress.SlashingStaking.Source
import Solidity.Examples.SumInvariants.PaymentSplitter
import Solidity.Examples.SumInvariants.RefundEscrow
/-!
# SlashingStaking: staked plus unbonding is the token balance less what was slashed

`History.backed` states it for every storage and token ledger that a deployment and any
sequence of committed calls of `SlashingStakingTry.sol` reach. The `_books` theorems are about
one call each, on committed runs (`Prog.run`), by continuation rules.

**Assumed** by `History`, and tied to the calls by hand, not by a theorem: each call's token
moves are the transfer that `_books` reports as `Accepted` (by some recorded address, of some
recipient for `sweepSlashed`), with `self` the running contract. The token keeps its books and
sender and receiver differ (`TokenMove.Accounting`; a `treasury` that is this contract breaks
the property); `stake` pays no fee; the contract holds no token at deployment and nothing else
changes its balance (`others`), so donations are excluded.
**Not covered**: a token that calls back during a transfer (`Prog.run` has no callbacks), and that
the accounts' own stakes and entries sum to the totals. The two view functions are not steps.
-/
namespace Solidity.Examples.Stress.SlashingStaking
open MappingSum CallPatterns Examples.SumInvariants PaymentSplitter
attribute [local semireducible] Path.append Path.index
/-- The contract of this file. -/ abbrev V := SlashingStakingTry
/-- `totalStaked`. -/ abbrev staked : SRef V (.prim .uint) := .ofRoot "totalStaked" rfl
/-- `totalUnbonding`. -/ abbrev unbonding : SRef V (.prim .uint) := .ofRoot "totalUnbonding" rfl
/-- `totalSlashed`. -/ abbrev slashed : SRef V (.prim .uint) := .ofRoot "totalSlashed" rfl
/-- What the contract owes: staked, unbonding and slashed but not yet swept. -/
def liab (s : Storage V) : Int := readWord s staked + readWord s unbonding + readWord s slashed
/-- The names of the three totals. -/
abbrev Total (n : Name) : Prop := n = "totalStaked" ∨ n = "totalUnbonding" ∨ n = "totalSlashed"
/-- A reference to an array, a mapping or a struct is not under a total. -/
theorem ref_off {R : RefTy} (b : SRef V (.ref R)) : ¬ Total b.root := by
  obtain ⟨n, h, p⟩ := b; intro hn
  rcases hn with hn | hn | hn <;>
  · change n = _ at hn; subst hn
    have e := h.symm.trans (show V.rootType _ = some (.prim .uint) from rfl); cases e; cases p
/-- A write below another root leaves `liab`. -/
theorem liab_off {T : Ty} {r : SRef V T} {x : SVal T} {s t : Storage V} (hr : ¬ Total r.root)
    (h : s.save r x = some t) : liab t = liab s := by
  unfold liab
  rw [read_off (q := staked) (fun e => hr (.inl e)) h, read_off (q := unbonding)
    (fun e => hr (.inr (.inl e))) h, read_off (q := slashed) (fun e => hr (.inr (.inr e))) h]
/-- Arithmetic of `total = 0` after `x = total`. -/
theorem zeroed {a b o x t : Int} (h : t = a - o + 0) (ha : a = b) (e : x = o) : t = b - x := by omega
/-- Arithmetic of `slash`: what leaves two totals enters the third. -/
theorem split {a x y z : Int} (h : z = x + y) : a - x - y + z = a := by omega
/-- A write to a total moves `liab` by what it moves that total. -/
theorem liab_save {n : Name} {hp : V.rootType n = some (.prim .uint)} {v : Word} {s t : Storage V}
    (hn : Total n) (h : s.save (.ofRoot n hp) (.prim v) = some t) :
    liab t = liab s - readWord s (.ofRoot n hp) + v.val := by
  have off {q : SRef V (.prim .uint)} (e : n ≠ q.root) := read_off (r := .ofRoot n hp) (q := q) e h
  unfold liab; rcases hn with rfl | rfl | rfl
  · rw [off (q := unbonding) (by decide), off (q := slashed) (by decide),
      show readWord t staked = v.val from read_save h]
    have e : readWord s (.ofRoot _ hp) = readWord s staked := rfl; omega
  · rw [off (q := staked) (by decide), off (q := slashed) (by decide),
      show readWord t unbonding = v.val from read_save h]
    have e : readWord s (.ofRoot _ hp) = readWord s unbonding := rfl; omega
  · rw [off (q := staked) (by decide), off (q := unbonding) (by decide),
      show readWord t slashed = v.val from read_save h]
    have e : readWord s (.ofRoot _ hp) = readWord s slashed := rfl; omega
/-! ## Continuation rules that carry `liab` -/
section
variable {Γ Δ : Ctx} {σ : State V Γ} {R : State V Γ → Prop} {b : Int}
/-- What follows a write that leaves `liab` at `b`. -/
abbrev Next (σ : State V Γ) (b : Int) (R : State V Γ → Prop) := ∀ t, liab t = b → R (σ.withStorage t)
/-- A guard whose branch reverts. -/
theorem pass {Γ₁ : Ctx} {c : Val V Γ .bool} {x : Ext Γ Γ₁} {P : TStep V Γ Γ₁} (hP : ∀ o, P σ ≠ .ok o)
    (h : R σ) : After σ (TRun.ite c x P .refl TRun.nil) R :=
  branch (fun o hr => (hP o hr).elim) (done h)
/-- A branch that only reverts. -/ theorem stops : ∀ o, TRun.seq (Γ₂ := Δ) (fun _ => .error .revert) TRun.nil σ ≠ .ok o :=
  fun _ hr => by cases hr
/-- A branch that computes an error's argument and reverts. -/
theorem stopsWith {p : PrimTy} {e : Option (Val V Γ p)} : ∀ o, TRun.seq (Γ₂ := Δ) (TRun.declLocal p e)
    (TRun.seq (fun _ => .error .revert) TRun.nil) σ ≠ .ok o := by
  intro o hr; exact seq (R := fun _ => False) (decl fun _ o hr => stops o hr) o hr
/-- A place written as an element or a field is not under a total. -/
theorem loc_off {p : PrimTy} {l : Loc V Γ (.prim p)} {r : SRef V (.prim p)}
    (hl : l.resolveT σ = .ok r) (ho : ∀ n h, l = .root n h → ¬ Total n) : ¬ Total r.root := by
  cases l with
  | root n h => cases hl; exact ho n h rfl
  | field b f h => obtain ⟨q, _, h⟩ := tbind_ok_inv hl; cases h; exact ref_off q
  | index it b i =>
    obtain ⟨q, _, h⟩ := tbind_ok_inv hl; obtain ⟨_, _, h⟩ := tbind_ok_inv h; obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h; exact ref_off q
/-- An assignment to anything but a total. -/ theorem assignOff {p : PrimTy} {l : Loc V Γ (.prim p)} {e : Val V Γ p}
    (ho : ∀ n h, l = .root n h → ¬ Total n) (hb : liab σ.storage = b) (h : Next σ b R) :
    After σ (TRun.assign l (.val e)) R :=
  assignVal fun _ _ t hl _ ht => h t ((liab_off (loc_off hl ho) ht).trans hb)
/-- `q.f ⊕= e` and `q[i] ⊕= e` leave `liab`, through a storage pointer too. -/
theorem opOff {p : PrimTy} {l : OpLoc V Γ p} {op : BinOp} {e : Val V Γ p}
    (hl : match l with | .field .. | .index .. => True | _ => False) (hb : liab σ.storage = b)
    (h : Next σ b R) : After σ (TRun.opAssign op l e) R := by
  have store {l : Loc V Γ (.prim p)} {r v} (hr : l.resolveT σ = .ok r)
      (ho : ∀ n h, l = .root n h → ¬ Total n) : ∀ o, opStoreT σ op r v = .ok o → R o.st := by
    intro o hs; obtain ⟨_, _, hs⟩ := tbind_ok_inv hs; obtain ⟨_, _, hs⟩ := tbind_ok_inv hs
    obtain ⟨t, ht, hs⟩ := tbind_ok_inv hs; cases hs
    exact h t ((liab_off (loc_off hr ho) (TRes.ofOpt_ok ht)).trans hb)
  intro o hr; obtain ⟨_, _, hr⟩ := tbind_ok_inv hr
  cases l <;> first
    | exact hl.elim
    | (obtain ⟨r, hq, hr⟩ := tbind_ok_inv hr; exact store hq (by intro _ _ e; cases e) o hr)
/-- `total ⊕= e`: `liab` moves by what the total moves. -/
theorem opTotal {n : Name} {hp : V.rootType n = some (.prim .uint)} {op : BinOp} {e : Val V Γ .uint}
    (hn : Total n) (hb : liab σ.storage = b) (h : ∀ (x v : Word) (old : Int), e.evalT σ = .ok x →
      compoundT op .uint old x.val = some v → Next σ (b - old + v.val) R) :
    After σ (TRun.opAssign op (.root n hp) e) R := by
  intro o hr; obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr
  exact Operations.store (fun v t hc ht => h x v _ hx hc t (by rw [liab_save hn ht, hb])) o hr
/-- `total += e`, checked. -/
theorem addTotal {n : Name} {hp : V.rootType n = some (.prim .uint)} {e : Val V Γ .uint} (hn : Total n)
    (hb : liab σ.storage = b) (h : ∀ x : Word, e.evalT σ = .ok x → Next σ (b + x.val) R) :
    After σ (TRun.opAssign .add (.root n hp) e) R := opTotal hn hb fun x v old hx hc t ht => h x hx t (by
  have := Accounting.checked (x := old + x.val) hc; omega)
/-- `total -= e`, checked. -/
theorem subTotal {n : Name} {hp : V.rootType n = some (.prim .uint)} {e : Val V Γ .uint} (hn : Total n)
    (hb : liab σ.storage = b) (h : ∀ x : Word, e.evalT σ = .ok x → Next σ (b - x.val) R) :
    After σ (TRun.opAssign .sub (.root n hp) e) R := opTotal hn hb fun x v old hx hc t ht => h x hx t (by
  have := Accounting.checked (x := old - x.val) hc; omega)
/-- `delete` of an element leaves `liab`. -/
theorem delOff {T : RefTy} {l : Loc V Γ (.ref T)} (hb : liab σ.storage = b) (h : Next σ b R) :
    After σ (TRun.delete l) R := by
  intro o hr; obtain ⟨r, _, hr⟩ := tbind_ok_inv hr; obtain ⟨t, ht, hr⟩ := tbind_ok_inv hr; cases hr
  obtain ⟨x, _, hs⟩ := Storage.delete_save (TRes.ofOpt_ok ht)
  exact h t ((liab_off (ref_off r) hs).trans hb)
/-- A push leaves `liab`. -/
theorem pushOff {E : Ty} {q : SPath V Γ (.array E)} {e : Option (Src V Γ E)} (hb : liab σ.storage = b)
    (h : Next σ b R) : After σ (TRun.push q e) R := by
  intro o hr; have hr' := hr; obtain ⟨r, hq, _⟩ := tbind_ok_inv hr
  exact pushed hq (fun x t hs => h t ((liab_off (ref_off r) hs).trans hb)) o hr'
/-- A storage pointer declared from a path. -/
theorem pointer {S : RefTy} {q : SPath V Γ (.ref S)} {Q : State V (.alias S :: Γ) → Prop}
    (h : ∀ r : SRef V (.ref S), Q (σ.push (t := .alias S) (some r))) :
    After σ (TRun.declStorage S (some (.path q))) Q := by
  intro o hr; obtain ⟨⟨s, r⟩, hx, hr⟩ := tbind_ok_inv hr; obtain ⟨r', _, hx⟩ := tbind_ok_inv hx
  cases hx; cases hr; exact h _
/-- A loop keeps an invariant of the state that each turn keeps (`looped`, of the storage only). -/
theorem looping {Γ₁ : Ctx} {I : State V Γ → Prop} {c : Val V Γ .bool} {x : Ext Γ Γ₁} {body : TStep V Γ Γ₁}
    (hi : I σ) (h : ∀ t, I t → After t body fun u => I (u.drop x)) : After σ (TRun.loop c x body) I := by
  intro o hr; unfold TRun.loop at hr
  refine TLoop.run_induct (P := fun o : Out V σ.H Γ => I o.st) (Q := fun r => ∀ o, r = .ok o → I o.st)
    hi (fun τ h₁ => ?_) (fun _ h => by cases h) _ hr
  simp only [TLoop.step]
  rcases c.evalT τ.st with _ | _ | _
  · intro _ h; cases h
  · intro _ h; cases h; exact h₁
  dsimp only; cases hr : body τ.st with
  | error => intro _ h; cases h
  | ok τ' => exact h τ.st h₁ τ' hr
/-- `x += e` on a local changes only that local. -/
theorem opLocal {p : PrimTy} {op : BinOp} {i : Idx Γ (.val p)} {e : Val V Γ p}
    (h : ∀ v, R (σ.setLocal i v)) : After σ (TRun.opAssign op (.local i) e) R := by
  intro o hr; obtain ⟨_, _, hr⟩ := tbind_ok_inv hr; obtain ⟨v, _, hr⟩ := tbind_ok_inv hr
  cases hr; exact h v
/-- A memory struct declared leaves the storage. -/ theorem memDecl {S : RefTy} {hm} {Q : State V (.mem S :: Γ) → Prop}
    (h : ∀ t, t.storage = σ.storage → Q t) : After σ (TRun.declMem S none hm) Q := by
  intro o hr; cases hr; exact h _ rfl
/-- A write to memory changes the heap only. -/
theorem memWrite {T : Ty} {l : MLoc V Γ T} {e : MSrc V Γ T} (h : ∀ m, R (σ.withHeap m)) :
    After σ (TRun.assignMem l e) R := by
  intro o hr; obtain ⟨_, _, hr⟩ := tbind_ok_inv hr; obtain ⟨_, _, hr⟩ := tbind_ok_inv hr
  obtain ⟨_, _, hr⟩ := tbind_ok_inv hr; cases hr; exact h _
/-- Some address answered `fn(args)` in this transaction with success and `true`. -/
def Accepted (tx : TTx) (fn : String) (args : List Word) : Prop :=
  ∃ (token w : Word) (ws : List Word), PrimTy.ofWord? .bool w = some true ∧
    Semantics.lookupBy ⟨token, fn, args.map (Semantics.CallValue.ofTyped (p := .uint))⟩ tx.ext =
      some (.ok (w :: ws))
/-- The token call in its `try` form: past it, the token had answered `true`. -/
theorem tokenOk (c : SafeCall V Γ) {x : Var} (h : (∃ (w : Word) (ws : List Word),
      PrimTy.ofWord? .bool w = some true ∧
        Semantics.lookupBy (c.ext.keyT σ) σ.tx.ext = some (.ok (w :: ws))) → R σ) :
    After σ (TRun.tryCall c.ext (Binders.nil.snoc .bool x) .refl (TRun.seq (TRun.require
      (.simple (.local .here))) TRun.nil) .refl (TRun.seq (fun _ => .error .revert) TRun.nil) .none .refl
      (TRun.seq (fun _ => .error .revert) TRun.nil) .refl (TRun.seq (fun _ => .error .revert) TRun.nil)
      .nil .refl TRun.nil false) R := by
  intro o hr; have e : c.stmt.runR σ = .ok o := hr
  rw [SafeCall.run] at e; unfold SafeCall.resultBy at e; split at e
  next ha =>
    cases e; apply h; unfold SafeCall.outcome at ha; split at ha
    · cases ha
    generalize Semantics.lookupBy (c.ext.keyT σ) σ.tx.ext = r at ha ⊢
    rcases r with _ | ((_ | ⟨w, ws⟩) | _ | _ | _) <;> first | (cases ha; done) | skip
    refine ⟨w, ws, ?_, rfl⟩; revert ha; unfold strictAccepts; dsimp only
    rcases (PrimTy.ofWord? .bool w : Option Bool) with _ | _ | _ <;> intro ha <;> first | rfl | cases ha
  next => cases e
end
/-- One statement that keeps `liab`, with `hb : liab _ = b` threaded through. -/
local macro "keep " hb:ident : tactic => `(tactic| (apply seq; first
  | refine pass stops ?_ | refine pass stopsWith ?_
  | (apply decl; intro _) | (apply pointer; intro _) | (apply localWrite; intro _)
  | (apply opLocal; intro _) | (apply counted; intro _)
  | ((first | refine assignOff (fun _ _ e => by first | (cases e; done) | (cases e; decide)) $hb ?_
            | refine opOff trivial $hb ?_ | refine delOff $hb ?_ | refine pushOff $hb ?_)
     clear $hb; intro _ $hb:ident)))
/-- A call of the contract, entered. -/ local macro "enter " a:ident h:ident hb:ident : tactic => `(tactic|
  (apply seq; apply called; intro $a $h; have $hb := Eq.refl (liab ($(Lean.mkIdent `σ)).storage)))
/-- A statement after which only `liab` matters. -/ local macro "forget " hb:ident : tactic => `(tactic|
  (apply seq; refine weaken (Q := fun t => liab t.storage = liab ($(Lean.mkIdent `σ)).storage) ?_ fun t $hb => ?_))
/-- The program that calls one function. -/ local macro "fn{" f:ident "}" : term => `(sumCall[SlashingStakingTry]{ $f })
/-! ## The functions -/
/-- The functions that move no token. -/ inductive Quiet : {Γ Δ : Ctx} → Prog V Γ Δ → Prop
  | constructor : Quiet fn{constructor} | unstake : Quiet fn{unstake} | slash : Quiet fn{slash}
  | setSlasher : Quiet fn{setSlasher} | setPaused : Quiet fn{setPaused}
/-- `slash` leaves `liab`: the stake and queue cuts are what `totalSlashed` gains. -/
theorem slash_books (σ : State V _) : After σ fn{slash}.runC fun t => liab t.storage = liab σ.storage := by
  simp only [Prog.runC, Stmt.runC]; apply seq; apply decl; intro _; apply seq; apply decl; intro _
  forget ht
  · apply called; intro a _; have hb := Eq.refl (liab σ.storage)
    keep hb; keep hb; keep hb; keep hb; forget hb
    · apply branch
      · keep hb; keep hb; exact done hb
      · exact done hb
    keep hb; keep hb; keep hb; keep hb; keep hb; keep hb; keep hb; forget hb
    · refine looping (I := fun t => liab t.storage = liab σ.storage) hb ?_; intro t hb
      keep hb; keep hb; keep hb; keep hb; keep hb; exact done hb
    apply seq; refine subTotal (by decide) hb ?_; clear hb; intro x hx _ hb
    apply seq; refine subTotal (by decide) hb ?_; clear hb; intro y hy _ hb
    apply seq; refine addTotal (by decide) hb ?_; clear hb; intro z hz _ hb
    keep hb; apply done; intro _
    obtain ⟨n, hn, hz⟩ := binop_ok (.inl rfl) hz; cases hx; cases hy; cases hn
    exact hb.trans (split (Accounting.checked hz))
  · apply seq; apply localWrite; intro _; apply seq; apply localWrite; intro _; exact done ht
/-- `unstake` moves stake to the queue and leaves `liab`. -/ theorem unstake_books (σ : State V _) :
    After σ fn{unstake}.runC fun t => liab t.storage = liab σ.storage := by
  simp only [Prog.runC, Stmt.runC]; enter a ha hb
  keep hb; keep hb; keep hb; keep hb; keep hb; keep hb
  apply seq; refine subTotal (by decide) hb ?_; clear hb; intro x hx _ hb; cases hx
  apply seq; refine addTotal (by decide) hb ?_; clear hb; intro x hx _ hb; cases hx
  replace hb := hb.trans (Int.sub_add_cancel _ _); keep hb; keep hb
  apply seq; apply memDecl; intro t ht; replace hb := (congrArg liab ht).trans hb
  apply seq; apply memWrite; intro _; apply seq; apply memWrite; intro _
  keep hb; keep hb; apply done; intro _; exact done hb
/-- A function that moves no token leaves `liab`. -/
theorem Quiet.books {Γ Δ : Ctx} {P : Prog V Γ Δ} (hP : Quiet P) (σ : State V Γ) :
    After σ P.runC fun t => liab t.storage = liab σ.storage := by
  cases hP with
  | unstake => exact unstake_books σ | slash => exact slash_books σ
  | setPaused | setSlasher =>
    simp only [Prog.runC, Stmt.runC]; enter a ha hb; repeat keep hb
    exact done fun _ => done hb
  | constructor =>
    simp only [Prog.runC, Stmt.runC]; enter a ha hb; keep hb; forget hb
    · apply branch
      · keep hb; exact done hb
      · exact done hb
    repeat keep hb
    exact done fun _ => done hb
/-- `stake(n)` raises `liab` by `n`, and a transfer of `n` to this contract was accepted. -/
theorem stake_books (σ : State V _) : After σ fn{stake}.runC fun t =>
    let n : Word := TEnv.get (.there .here) σ.env
    liab t.storage = liab σ.storage + n.val ∧
      Accepted σ.tx "transferFrom" [σ.tx.msgSender, σ.tx.selfAddress, n] := by
  simp only [Prog.runC, Stmt.runC]; enter a ha hb; cases ha
  keep hb; keep hb; keep hb; keep hb; keep hb
  apply seq; refine addTotal (by decide) hb ?_; clear hb; intro x hx _ hb; cases hx; keep hb
  apply seq; refine tokenOk ⟨.local .here, .transferFrom (.env .msgSender rfl) (.env .selfAddress rfl)
    (.local (.there .here))⟩ ?_; intro ha
  keep hb; apply done; intro _; exact done ⟨hb, _, ha⟩
/-- `withdraw` lowers `liab` by its result, and that payment to the caller was accepted. -/
theorem withdraw_books (σ : State V _) : After σ fn{withdraw}.runC fun t =>
    let r : Word := TEnv.get .here t.env
    liab t.storage = liab σ.storage - r.val ∧ Accepted σ.tx "transfer" [σ.tx.msgSender, r] := by
  simp only [Prog.runC, Stmt.runC]; apply seq; apply decl; intro _; enter a ha hb
  keep hb; keep hb; keep hb; keep hb; keep hb
  apply seq; refine weaken (Q := fun t => liab t.storage = liab σ.storage ∧ t.tx = σ.tx) ?_ ?_
  · refine looping (I := fun t => liab t.storage = liab σ.storage ∧ t.tx = σ.tx) ⟨hb, rfl⟩ ?_
    intro t hb; obtain ⟨hb, htx⟩ := hb; keep hb; keep hb; keep hb; exact done ⟨hb, htx⟩
  intro t hb; obtain ⟨hb, htx⟩ := hb; keep hb; keep hb
  apply seq; refine subTotal (by decide) hb ?_; clear hb; intro x hx _ hb; keep hb; cases hx
  apply seq; refine tokenOk ⟨.local .here, .transfer (.env .msgSender rfl)
    (.local (.there (.there (.there (.there .here)))))⟩ ?_; intro ha
  keep hb; apply done; intro _; apply seq; apply assignLocal; intro v hv; cases hv
  exact done ⟨hb, htx ▸ ⟨_, ha⟩⟩
/-- `sweepSlashed` lowers `liab` by its result, and that payment to someone was accepted. -/
theorem sweepSlashed_books (σ : State V _) : After σ fn{sweepSlashed}.runC fun t =>
    let r : Word := TEnv.get .here t.env
    liab t.storage = liab σ.storage - r.val ∧ ∃ dst, Accepted σ.tx "transfer" [dst, r] := by
  simp only [Prog.runC, Stmt.runC]; apply seq; apply decl; intro _; enter a ha hb
  keep hb; keep hb; keep hb; apply seq; apply assignLocal; intro x hx
  have he := read_ok (r := slashed) rfl hx; keep hb
  apply seq; apply assignVal; intro r v _ hl hv ht; cases hl; cases hv
  replace hb := zeroed (liab_save (by decide) ht) hb he; keep hb; keep hb
  apply seq; refine tokenOk ⟨.local (.there .here), .transfer (.local .here)
    (.local (.there (.there .here)))⟩ ?_; intro ha
  keep hb; apply done; intro _; apply seq; apply assignLocal; intro v hv; cases hv
  exact done ⟨hb, _, _, ha⟩
/-! ## The contract-wide property -/
/-- The property, `bal` being this contract's balance at the token. -/ def Backed (bal : Nat) (s : Storage V) : Prop :=
  readWord s staked + readWord s unbonding = bal - readWord s slashed
/-- `m` moves `amt` from `src` to `dst` and the token keeps its books. -/
structure Moves (m : TokenMove) (src dst amt : Word) : Prop where
  src : m.src = src.val.toNat
  dst : m.dst = dst.val.toNat
  amount : m.amount = amt.val.toNat
  books : m.Accounting
/-- Storages and token balances that a deployment at `self` reaches. -/
inductive History (self : Word) : Storage V → TokenLedger → Prop
  | deploy {σ o} {led : TokenLedger} (init : σ.storage = Storage.init V)
      (run : Prog.run σ fn{constructor} = .ok o) (none : led self.val.toNat = 0) :
      History self o.st.storage led
  | stake {σ o} {m : TokenMove} (h : History self σ.storage m.pre)
      (run : Prog.run σ fn{stake} = .ok o)
      (hm : Moves m σ.tx.msgSender self (TEnv.get (.there .here) σ.env)) (fee : m.FeeFree) :
      History self o.st.storage m.post
  | withdraw {σ o} {m : TokenMove} (h : History self σ.storage m.pre)
      (run : Prog.run σ fn{withdraw} = .ok o)
      (hm : Moves m self σ.tx.msgSender (TEnv.get .here o.st.env)) : History self o.st.storage m.post
  | sweepSlashed {σ o dst} {m : TokenMove} (h : History self σ.storage m.pre)
      (run : Prog.run σ fn{sweepSlashed} = .ok o)
      (hm : Moves m self dst (TEnv.get .here o.st.env)) : History self o.st.storage m.post
  | quiet {Γ Δ led} {P : Prog V Γ Δ} {σ : State V Γ} {o} (hP : Quiet P)
      (h : History self σ.storage led) (run : Prog.run σ P = .ok o) : History self o.st.storage led
  | others {s led led'} (h : History self s led)
      (same : led' self.val.toNat = led self.val.toNat) : History self s led'
/-- `Backed` in terms of `liab`. -/ theorem Backed.iff {bal : Nat} {s : Storage V} : Backed bal s ↔ liab s = bal := by
  unfold Backed liab; omega
/-- A transfer in, with no fee, of what `liab` gained. -/
theorem Backed.receive {m : TokenMove} {src self n : Word} {s t : Storage V} (hm : Moves m src self n)
    (fee : m.FeeFree) (hb : Backed (m.pre self.val.toNat) s) (h : liab t = liab s + n.val) :
    Backed (m.post self.val.toNat) t := by
  rw [Backed.iff] at *; have e := hm.dst ▸ hm.books.2.2.1
  have := (word_bounds n).1; rw [e, fee, hm.amount, h, hb]; omega
/-- A transfer out of what `liab` lost. -/
theorem Backed.pay {m : TokenMove} {dst self n : Word} {s t : Storage V} (hm : Moves m self dst n)
    (hb : Backed (m.pre self.val.toNat) s) (h : liab t = liab s - n.val) :
    Backed (m.post self.val.toNat) t := by
  rw [Backed.iff] at *; have e := hm.src ▸ hm.books.2.1; have := (word_bounds n).1
  have : 0 ≤ liab t := Int.add_nonneg (Int.add_nonneg (bounds t _).1 (bounds t _).1) (bounds t _).1
  rw [e, hm.amount, h]; omega
/-- An `After` fact read off a committed run. -/
theorem ran {Γ Δ : Ctx} {P : Prog V Γ Δ} {σ : State V Γ} {Q : State V Δ → Prop} (h : After σ P.runC Q)
    {o} (run : Prog.run σ P = .ok o) : Q o.st := by
  unfold Prog.run at run; rw [Prog.runR_eq] at run; exact h o run
/-- **The contract-wide property**: at every storage and token ledger a history reaches, staked
plus unbonding is the token balance less the slashed amount still held. -/
theorem History.backed {self : Word} {s : Storage V} {led : TokenLedger} (h : History self s led) :
    Backed (led self.val.toNat) s := by
  induction h with
  | deploy init run none =>
    rw [Backed.iff, ran (Quiet.constructor.books _) run, init, none]; decide +kernel
  | stake _ run hm fee ih => exact ih.receive hm fee (ran (stake_books _) run).1
  | withdraw _ run hm ih => exact ih.pay hm (ran (withdraw_books _) run).1
  | sweepSlashed _ run hm ih => exact ih.pay hm (ran (sweepSlashed_books _) run).1
  | quiet hP _ run ih => rw [Backed.iff] at *; rw [ran (hP.books _) run, ih]
  | others _ same ih => rw [same]; exact ih
/-- info: 'Solidity.Examples.Stress.SlashingStaking.History.backed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms History.backed
end Solidity.Examples.Stress.SlashingStaking
