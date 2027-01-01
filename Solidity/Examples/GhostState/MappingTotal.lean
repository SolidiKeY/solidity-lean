import Solidity.Calculus.Sum.Syntax
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.GhostState.Rules
import Solidity.Examples.SumInvariants.Accounting

/-!
# A ghost total of a mapping

```solidity
contract Credits {
    mapping(uint => uint) credit;
    // ghost int total;
    function add(uint k, uint v) public  { /* ghost total := total + v; */ credit[k] += v; }
    function take(uint k, uint v) public { /* ghost total := total - v; */ credit[k] -= v; }
    function move(uint a, uint b, uint v) public { credit[a] -= v; credit[b] += v; }
}
```

The contract stores no total.  The ghost `total` is an unbounded integer that
`add` and `take` update; erasing it gives the contract's own functions
(`erase_add`, `erase_take`, `erase_move`).  Every call that returns keeps
`total == sum(credit)`, the exact sum over all keys (`add_keeps`, `take_keeps`,
`move_keeps`, for `a == b` too: `move_self_keeps`), so no entry exceeds `total`
(`entry_le_total`).

Erasure carries this to the contract without ghost code: after any finite
sequence of returning calls from deployment, `sum(credit)` is what was added
minus what was taken (`reached_sum`).  `take` reverts when `v` exceeds the
entry (`take_reverts`).

Erasure alone does not make ghost code right: `moveCounted` erases to `move`
as well, but updates `total`, and a run of it breaks the invariant
(`moveCounted_breaks`).
-/

namespace Solidity.Examples.GhostState.MappingTotal

open Solidity.GhostState
open Solidity.MappingSum
open Solidity.Examples.SumInvariants.Operations (mapOp)
open Solidity.Examples.SumInvariants.Accounting (checked)

attribute [local irreducible] bsum

/-- Credits by key, with no total stored. -/
def Credits : Contract := contract!{
  mapping(uint => uint) credit;
  function add(uint k, uint v) public { credit[k] += v; }
  function take(uint k, uint v) public { credit[k] -= v; }
  function move(uint a, uint b, uint v) public { credit[a] -= v; credit[b] += v; }
}

/-- The parameters `k, v`, the last one innermost. -/
abbrev KV : Ctx := [.val .uint, .val .uint]
/-- The parameters `a, b, v`, the last one innermost. -/
abbrev ABV : Ctx := [.val .uint, .val .uint, .val .uint]

/-- The contract's own call `add(k, v)`. -/
def plainAdd : Prog Credits KV KV := sumCall[Credits]{ add }
/-- The contract's own call `take(k, v)`. -/
def plainTake : Prog Credits KV KV := sumCall[Credits]{ take }
/-- The contract's own call `move(a, b, v)`. -/
def plainMove : Prog Credits ABV ABV := sumCall[Credits]{ move }

/-! ## The annotated programs -/

/-- `ghost int total;` -/
abbrev Fields : GCtx := [.int]

/-- `total` -/
abbrev total {Δ : GCtx} : GVar Fields Δ .int := .field .here

section
variable {Γ : Ctx} {Δ : GCtx}

/-- `total ± v`, `v` the innermost parameter. -/
abbrev totalBy (o : GOp) : GExp (Read Credits (.val .uint :: Γ)) Fields Δ .int :=
  .op o (.var total) (.toInt (.read (.val (.pvV .here))))

/-- `credit[i] ⊕= v;`, `v` the innermost parameter. -/
abbrev entryBy (op : BinOp) (ha : op.hasCompoundAssign = true)
    (i : Idx (.val .uint :: Γ) (.val .uint)) :
    Stmt Credits (.val .uint :: Γ) (.val .uint :: Γ) :=
  .opAssign op ha rfl (.index .map (.loc (.root "credit" rfl)) (.local i)) (.simple (.local .here))

end

/-- The arguments `(k, v)` of a call from the parameters. -/
abbrev argsKV : Args Credits KV KV :=
  .snoc (.snoc .nil .uint (.fresh "se" 1) (.simple (.local (.there .here))))
    .uint (.fresh "se" 2) (.simple (.local .here))

/-- The arguments `(a, b, v)` of a call from the parameters. -/
abbrev argsABV : Args Credits ABV ABV :=
  .snoc (.snoc (.snoc .nil .uint (.fresh "se" 1) (.simple (.local (.there (.there .here)))))
    .uint (.fresh "se" 2) (.simple (.local (.there .here))))
    .uint (.fresh "se" 3) (.simple (.local .here))

/-- `f(k, v)`, annotated: `ghost total := total ± v; credit[k] ⊕= v;` -/
abbrev entryCall (f : Name) (o : GOp) (op : BinOp) (ha : op.hasCompoundAssign = true) :
    GProg Credits Fields KV [] KV [] :=
  gp{ (.call f argsKV (.rets .nil) gp{ ghost total := (totalBy o) ;
    gp{ (.code (entryBy op ha (.there .here))) ; gp{ } } }) ; gp{ } }

/-- `add(k, v)`, annotated: `ghost total := total + v; credit[k] += v;` -/
abbrev add : GProg Credits Fields KV [] KV [] := entryCall "add" .add .add rfl

/-- `take(k, v)`, annotated: `ghost total := total - v; credit[k] -= v;` -/
abbrev take : GProg Credits Fields KV [] KV [] := entryCall "take" .sub .sub rfl

/-- `credit[a] -= v; credit[b] += v;` -/
abbrev moveBody : GProg Credits Fields ABV [] ABV [] :=
  gp{ (.code (entryBy .sub rfl (.there (.there .here)))) ;
    gp{ (.code (entryBy .add rfl (.there .here))) ; gp{ } } }

/-- `move(a, b, v)`, with no ghost code. -/
abbrev move : GProg Credits Fields ABV [] ABV [] :=
  gp{ (.call "move" argsABV (.rets .nil) moveBody) ; gp{ } }

/-- **The erasure of `add` is the contract's own function.** -/
theorem erase_add : add.erase = plainAdd := rfl
/-- **The erasure of `take` is the contract's own function.** -/
theorem erase_take : take.erase = plainTake := rfl
/-- **The erasure of `move` is the contract's own function.** -/
theorem erase_move : move.erase = plainMove := rfl

/-! ## Where an annotated run ends -/

section
variable {C : Contract} {F : GCtx} {Γ Γ₁ Γ' : Ctx} {Δ Δ₁ Δ' : GCtx}

/-- A run of `P` that returns ends in `R`: `After`, with the ghost state. -/
def Ends (P : GProg C F Γ Δ Γ' Δ') (σ : State C Γ) (g : GSt F Δ)
    (R : State C Γ' → GSt F Δ' → Prop) : Prop :=
  ∀ p, P.run σ g = .ok p → R p.1.st p.2

namespace Ends
variable {σ : State C Γ} {g : GSt F Δ} {R : State C Γ' → GSt F Δ' → Prop}

theorem nil {R : State C Γ → GSt F Δ → Prop} (h : R σ g) : Ends .nil σ g R := by
  intro p hp; cases hp; exact h

theorem ghost {s : GhostStmt (Read C Γ) F Δ Δ₁} {P : GProg C F Γ Δ₁ Γ' Δ'}
    (h : Ends P σ (s.run (Read.eval σ) g) R) : Ends (.ghost s P) σ g R :=
  fun p hp => h p ((run_ghost ..).symm.trans hp)

/-- A statement, then the rest, from the state the statement ends in. -/
theorem stmt {s : GStmt C F Γ Δ Γ₁} {P : GProg C F Γ₁ Δ Γ' Δ'}
    (h : ∀ o, s.run σ g = .ok o → Ends P o.1.st o.2 R) : Ends (.stmt s P) σ g R := by
  intro p hp
  obtain ⟨o, ho, hp⟩ := tbind_ok_inv hp
  obtain ⟨q, hq, he⟩ := tbind_ok_inv hp
  cases he; exact h o ho q hq

/-- A statement with no ghost code, by the rules of `After`. -/
theorem code {s : Stmt C Γ Γ₁} {P : GProg C F Γ₁ Δ Γ' Δ'}
    (h : After σ s.runC fun t => Ends P t g R) : Ends (.stmt (.code s) P) σ g R := by
  refine stmt fun o ho => ?_
  obtain ⟨q, hq, rfl⟩ := tmap_ok_inv ho
  rw [Stmt.runR_eq] at hq; exact h q hq

/-- A call that is the whole program: its body, from the arguments `a`. -/
theorem call {ps rs Γf : Ctx} {Δf : GCtx} {f : Name} {args : Args C Γ ps}
    {ret : CallRet Γ rs Γ'} {body : GProg C F (rs ++ ps) [] Γf Δf}
    {R : Storage C → GEnv F → Prop} {a : TEnv C σ.H ps} (ha : args.evalT σ = .ok a)
    (h : Ends body (ret.enterT (σ.withEnv a)).st ⟨g.fields, ()⟩
      fun t k => R t.storage k.fields) :
    Ends (.stmt (.call f args ret body) .nil) σ g fun t k => R t.storage k.fields := by
  refine stmt fun o ho => nil ?_
  obtain ⟨b, hb, ho⟩ := tbind_ok_inv ho
  cases ha.symm.trans hb
  obtain ⟨q, hq, he⟩ := tbind_ok_inv ho
  cases he; exact h q hq

end Ends

/-- **Erasure, on runs that return**: a returning run of the plain program is
one of the annotated program, from any ghost state. -/
theorem Ends.erased {P : GProg C F Γ Δ Γ' Δ'} {σ : State C Γ} {g : GSt F Δ}
    {R : State C Γ' → GSt F Δ' → Prop} (h : Ends P σ g R) {o : Out C σ.H Γ'}
    (hr : Prog.run σ P.erase = .ok o) : ∃ g', R o.st g' := by
  obtain ⟨p, hp, rfl⟩ := tmap_ok_inv ((P.run_erase σ g).trans hr)
  exact ⟨p.2, h p hp⟩

end

/-! ## The invariant -/

/-- The mapping `credit`. -/
abbrev credit : MapSlot Credits := ⟨"credit", rfl⟩

/-- `total == sum(credit)`, the sum over every key in the integers. -/
def Inv (s : Storage Credits) (g : GEnv Fields) : Prop := g.1 = credit.sum s

/-- It holds at deployment, with `total == 0`. -/
theorem inv_initial : Inv (Storage.init Credits) (GEnv.dflt Fields) := credit.initial.symm

/-- **No entry exceeds the ghost total.** -/
theorem entry_le_total {s : Storage Credits} {g : GEnv Fields} (h : Inv s g) (k : Word) :
    readWord s (credit.cell k) ≤ g.1 := by
  rw [show g.1 = credit.sum s from h]; exact credit.le_sum s k

section
variable {Γ : Ctx} {σ : State Credits (.val .uint :: Γ)} {i : Idx (.val .uint :: Γ) (.val .uint)}
  {R : State Credits (.val .uint :: Γ) → Prop}

/-- `credit[i] ⊕= v;` changes the sum by the `d` it changes the entry by. -/
private theorem entryBy_sum {op : BinOp} {ha : op.hasCompoundAssign = true} {d : Int}
    (hd : ∀ (x : Int) (w : Word), compoundT op .uint x σ.env.1.val = some w → w.val = x + d)
    (h : ∀ t, credit.sum t = credit.sum σ.storage + d → R (σ.withStorage t)) :
    After σ (entryBy op ha i).runC R :=
  mapOp (hm := rfl) fun w t hw hs => h t <| by
    have hw : w.val = readWord σ.storage (credit.cell (TEnv.get i σ.env)) + d := hd _ w hw
    have := credit.sum_save _ _ _ _ hs
    simp only [Simple.evalT] at this
    omega

end

/-- `total` and `sum(credit)` both change by `d`. -/
def Moves (s : Storage Credits) (g : GEnv Fields) (d : Int) (t : Storage Credits)
    (h : GEnv Fields) : Prop :=
  credit.sum t = credit.sum s + d ∧ h.1 = g.1 + d

/-- What changes both by the same amount keeps the invariant. -/
theorem Moves.inv {s t : Storage Credits} {g h : GEnv Fields} {d : Int} (m : Moves s g d t h)
    (hi : Inv s g) : Inv t h := by
  unfold Inv at *; rw [m.1, m.2, hi]

/-- `add(k, v)` adds `v` to both. -/
theorem add_moves (σ : State Credits KV) (g : GSt Fields []) :
    Ends add σ g fun t h => Moves σ.storage g.fields σ.env.1.val t.storage h.fields :=
  .call (a := (σ.env.1, σ.env.2.1, ())) rfl <| .ghost <| .code <|
    entryBy_sum (fun _ _ => checked) fun _ ht => .nil ⟨ht, rfl⟩

/-- `take(k, v)` takes `v` from both. -/
theorem take_moves (σ : State Credits KV) (g : GSt Fields []) :
    Ends take σ g fun t h => Moves σ.storage g.fields (-σ.env.1.val) t.storage h.fields :=
  .call (a := (σ.env.1, σ.env.2.1, ())) rfl <| .ghost <| .code <|
    entryBy_sum (fun _ _ => checked) fun _ ht => .nil ⟨ht, rfl⟩

/-- `credit[a] -= v; credit[b] += v;` leaves the sum, `a == b` or not. -/
private theorem moveBody_sum (σ : State Credits ABV) (g : GSt Fields []) :
    Ends moveBody σ g fun t h => credit.sum t.storage = credit.sum σ.storage ∧ h = g :=
  .code <| entryBy_sum (d := -σ.env.1.val) (fun _ _ => checked) fun _ ht => .code <|
    entryBy_sum (d := σ.env.1.val) (fun _ _ => checked) fun _ hu => .nil
      ⟨hu.trans ((congrArg (· + σ.env.1.val) ht).trans (Int.neg_add_cancel_right _ _)), rfl⟩

/-- `move(a, b, v)` changes neither. -/
theorem move_moves (σ : State Credits ABV) (g : GSt Fields []) :
    Ends move σ g fun t h => Moves σ.storage g.fields 0 t.storage h.fields :=
  .call (a := (σ.env.1, σ.env.2.1, σ.env.2.2.1, ())) rfl fun p hp => by
    obtain ⟨hs, hg⟩ := moveBody_sum _ _ p hp
    exact ⟨hs.trans (Int.add_zero _).symm, by rw [hg]; exact (Int.add_zero _).symm⟩

/-- A returning run of `P` keeps `total == sum(credit)`, from every runtime
and every ghost state. -/
def KeepsTotal {Γ : Ctx} (P : GProg Credits Fields Γ [] Γ []) : Prop :=
  ∀ σ g, Inv σ.storage g.fields → Ends P σ g fun t h => Inv t.storage h.fields

/-- **`add` keeps the invariant.** -/
theorem add_keeps : KeepsTotal add := fun σ g hi p hp => (add_moves σ g p hp).inv hi
/-- **`take` keeps the invariant.** -/
theorem take_keeps : KeepsTotal take := fun σ g hi p hp => (take_moves σ g p hp).inv hi
/-- **`move` keeps the invariant**, whatever `a` and `b` are. -/
theorem move_keeps : KeepsTotal move := fun σ g hi p hp => (move_moves σ g p hp).inv hi

/-- `move(a, a, v)` keeps the invariant: `move_keeps` at `a == b`. -/
theorem move_self_keeps (σ : State Credits ABV) (g : GSt Fields [])
    (_ : σ.env.2.2.1 = σ.env.2.1) (hi : Inv σ.storage g.fields) :
    Ends move σ g fun t h => Inv t.storage h.fields := move_keeps σ g hi

attribute [local semireducible] Path.append Path.index in
/-- **`take(k, v)` reverts when `v` exceeds `credit[k]`.** -/
theorem take_reverts (σ : State Credits KV)
    (h : readWord σ.storage (credit.cell σ.env.2.1) < σ.env.1.val) :
    Prog.run σ plainTake = .error .revert := by
  have hs : opStoreT (Γ := KV) (σ.withEnv (σ.env.1, σ.env.2.1, ())) .sub
      (credit.cell σ.env.2.1) σ.env.1 = .error .revert := by
    unfold opStoreT
    show (TRes.ofOpt (σ.storage.find (credit.cell σ.env.2.1)) >>= _) = _
    unfold readWord at h
    cases hf : σ.storage.find (credit.cell σ.env.2.1) with
    | none => rfl
    | some x =>
      cases x with
      | prim x =>
        rw [hf] at h
        have hc : compoundT .sub .uint (PrimTy.key x) (PrimTy.key σ.env.1) = none := by
          cases hc : compoundT .sub .uint (PrimTy.key x) (PrimTy.key σ.env.1) with
          | none => rfl
          | some w =>
            have hw : w.val = x.val - σ.env.1.val := checked hc
            have := PrimTy.uint_nonneg w
            have h : x.val < σ.env.1.val := h
            omega
        show (TRes.ofOpt (compoundT .sub .uint (PrimTy.key x) (PrimTy.key σ.env.1)) >>= _) = _
        rw [hc]; rfl
  rw [← erase_take, ← take.run_erase σ ⟨(0, ()), ()⟩]
  have hc : (entryBy (Γ := [.val .uint]) .sub rfl (.there .here)).runR
      (σ.withEnv (Δ := KV) (σ.env.1, σ.env.2.1, ())) = .error .revert := hs
  show (((((((entryBy (Γ := [.val .uint]) .sub rfl (.there .here)).runR
    (σ.withEnv (Δ := KV) (σ.env.1, σ.env.2.1, ()))).map _ >>= _) >>= _) >>= _) >>= _ :
      TRes _)).map _ = _
  rw [hc]; rfl

/-! ## The contract without ghost code -/

/-- A call of the contract, with its arguments. -/
inductive Call where
  | add (k v : Word)
  | take (k v : Word)
  | move (a b v : Word)

/-- The sum of the amounts added. -/
def added : List Call → Int
  | [] => 0
  | .add _ v :: cs => added cs + v.val
  | _ :: cs => added cs

/-- The sum of the amounts taken. -/
def taken : List Call → Int
  | [] => 0
  | .take _ v :: cs => taken cs + v.val
  | _ :: cs => taken cs

/-- The storages the contract reaches with the calls made, the latest first:
deployed, then calls that return, each from any sender with any arguments. -/
inductive Reached : Storage Credits → List Call → Prop where
  | deployed : Reached (Storage.init Credits) []
  | add {σ : State Credits KV} {cs : List Call} (h : Reached σ.storage cs)
      {o : Out Credits σ.H KV} (hr : Prog.run σ plainAdd = .ok o) :
      Reached o.st.storage (.add σ.env.2.1 σ.env.1 :: cs)
  | take {σ : State Credits KV} {cs : List Call} (h : Reached σ.storage cs)
      {o : Out Credits σ.H KV} (hr : Prog.run σ plainTake = .ok o) :
      Reached o.st.storage (.take σ.env.2.1 σ.env.1 :: cs)
  | move {σ : State Credits ABV} {cs : List Call} (h : Reached σ.storage cs)
      {o : Out Credits σ.H ABV} (hr : Prog.run σ plainMove = .ok o) :
      Reached o.st.storage (.move σ.env.2.2.1 σ.env.2.1 σ.env.1 :: cs)

/-- One call of the plain program, its annotated version run from the ghost
total `n`: that it keeps the invariant (`hk`) is what carries over. -/
private theorem carry {Γ : Ctx} {P : GProg Credits Fields Γ [] Γ []} (hk : KeepsTotal P)
    {σ : State Credits Γ} {n d : Int} (hi : Inv σ.storage (n, ()))
    (hm : Ends P σ ⟨(n, ()), ()⟩ fun t h => Moves σ.storage (n, ()) d t.storage h.fields)
    {o : Out Credits σ.H Γ} (hr : Prog.run σ P.erase = .ok o) :
    Inv o.st.storage (n + d, ()) := by
  obtain ⟨g', h, hd⟩ := Ends.erased (R := fun t h => Inv t.storage h.fields ∧ h.fields.1 = n + d)
    (fun p hp => ⟨hk σ ⟨(n, ()), ()⟩ hi p hp, (hm p hp).2⟩) hr
  exact hd.symm.trans h

/-- The ghost total of the calls made is `added - taken`, and the invariant
holds of it. -/
theorem reached_inv {s : Storage Credits} {cs : List Call} (h : Reached s cs) :
    Inv s (added cs - taken cs, ()) := by
  induction h with
  | deployed => exact inv_initial
  | add _ hr ih =>
    refine cast (congrArg (fun n : Int => Inv _ (n, ())) ?_)
      (carry add_keeps ih (add_moves _ _) hr)
    simp only [added, taken]; omega
  | take _ hr ih =>
    refine cast (congrArg (fun n : Int => Inv _ (n, ())) ?_)
      (carry take_keeps ih (take_moves _ _) hr)
    simp only [added, taken]; omega
  | move _ hr ih =>
    refine cast (congrArg (fun n : Int => Inv _ (n, ())) ?_)
      (carry move_keeps ih (move_moves _ _) hr)
    simp only [added, taken]; omega

/-- **After any sequence of returning calls the entries sum to the amounts
added minus the amounts taken**: a statement about the contract's own runs,
proved with its ghost total. -/
theorem reached_sum {s : Storage Credits} {cs : List Call} (h : Reached s cs) :
    credit.sum s = added cs - taken cs := (reached_inv h).symm

/-- No entry exceeds what was added minus what was taken. -/
theorem reached_entry {s : Storage Credits} {cs : List Call} (h : Reached s cs) (k : Word) :
    readWord s (credit.cell k) ≤ added cs - taken cs := entry_le_total (reached_inv h) k

/-! ## Control: ghost code in `move` -/

/-- `move(a, b, v)` with `ghost total := total + v;` in front. -/
abbrev moveCounted : GProg Credits Fields ABV [] ABV [] :=
  gp{ (.call "move" argsABV (.rets .nil) gp{ ghost total := (totalBy .add) ; moveBody }) ; gp{ } }

/-- It erases to the contract's own function too. -/
theorem erase_moveCounted : moveCounted.erase = plainMove := rfl

/-- The sum stays, `total` grows by `v`. -/
theorem moveCounted_ends (σ : State Credits ABV) (g : GSt Fields []) :
    Ends moveCounted σ g fun t h =>
      credit.sum t.storage = credit.sum σ.storage ∧ h.fields.1 = g.fields.1 + σ.env.1.val :=
  .call (R := fun t (h : GEnv Fields) => credit.sum t = credit.sum σ.storage ∧
      h.1 = g.fields.1 + σ.env.1.val)
    (a := (σ.env.1, σ.env.2.1, σ.env.2.2.1, ())) rfl <| .ghost fun p hp => by
    obtain ⟨hs, hg⟩ := moveBody_sum _ _ p hp
    exact ⟨hs, by rw [hg]; rfl⟩

/-- A call `f(k, v)` from the storage `s`. -/
private def atKV (s : Storage Credits) (k v : Word) : State Credits KV :=
  (((State.init Credits).withStorage s).push (t := .val .uint) k).push (t := .val .uint) v

/-- A call `move(a, b, v)` from the storage `s`. -/
private def atABV (s : Storage Credits) (a b v : Word) : State Credits ABV :=
  (atKV s a b).push (t := .val .uint) v

/-- `add(1, 5)` from deployment. -/
private def five : State Credits KV := atKV (Storage.init Credits) ⟨1, rfl⟩ ⟨5, rfl⟩

/-- **`moveCounted` breaks the invariant**: after `add(1, 5)`, where it holds
with `total == 5`, `moveCounted(1, 2, 3)` returns and it fails. -/
theorem moveCounted_breaks : ∃ (σ : State Credits ABV) (g : GSt Fields [])
    (p : Out Credits σ.H ABV × GSt Fields []),
      Reached σ.storage [.add ⟨1, rfl⟩ ⟨5, rfl⟩] ∧ g.fields.1 = (5 : Int) ∧
      σ.env.2.2.1 = (⟨1, rfl⟩ : Word) ∧ σ.env.2.1 = (⟨2, rfl⟩ : Word) ∧
      σ.env.1 = (⟨3, rfl⟩ : Word) ∧ Inv σ.storage g.fields ∧ moveCounted.run σ g = .ok p ∧
      ¬ Inv p.1.st.storage p.2.fields := by
  have hrun : ((Prog.run five plainAdd).toOption.bind fun o =>
      (moveCounted.run (atABV o.st.storage ⟨1, rfl⟩ ⟨2, rfl⟩ ⟨3, rfl⟩)
        ⟨(5, ()), ()⟩).toOption.map fun _ => ()) = some () := by decide +kernel
  cases ho : Prog.run five plainAdd with
  | error e => rw [ho] at hrun; exact nomatch hrun
  | ok o =>
    rw [ho] at hrun
    have hc := Reached.add (σ := five) .deployed ho
    have hi : Inv o.st.storage (5, ()) := reached_inv hc
    cases hp : moveCounted.run (atABV o.st.storage ⟨1, rfl⟩ ⟨2, rfl⟩ ⟨3, rfl⟩) ⟨(5, ()), ()⟩ with
    | error e =>
      change ((moveCounted.run _ _).toOption.map fun _ => ()) = some () at hrun
      rw [hp] at hrun; exact nomatch hrun
    | ok p =>
      refine ⟨_, ⟨(5, ()), ()⟩, p, hc, rfl, rfl, rfl, rfl, hi, hp, fun hb => ?_⟩
      obtain ⟨hs, ht⟩ := moveCounted_ends _ _ p hp
      have hs : credit.sum p.1.st.storage = credit.sum o.st.storage := hs
      have e : (5 : Int) + 3 = 5 := ht.symm.trans (hb.trans (hs.trans hi.symm))
      exact absurd e (by decide)

/-! ## Runs -/

/-- `credit[1]` and `total` after `add(1, 5)` and then `P`, from `total == 0`;
`none` where a call reverts. -/
private def after {Γ : Ctx} (P : GProg Credits Fields Γ [] Γ [])
    (start : Storage Credits → State Credits Γ) : Option (Int × Int) := do
  let o ← (add.run five ⟨GEnv.dflt Fields, ()⟩).toOption
  let p ← (P.run (start o.1.st.storage) o.2).toOption
  pure (readWord p.1.st.storage (credit.cell ⟨1, rfl⟩), p.2.fields.1)

#guard after add (atKV · ⟨2, rfl⟩ ⟨4, rfl⟩) = some (5, 9)
#guard after take (atKV · ⟨1, rfl⟩ ⟨5, rfl⟩) = some (0, 0)
-- `v` exceeds the entry.
#guard after take (atKV · ⟨1, rfl⟩ ⟨6, rfl⟩) = none
#guard after move (atABV · ⟨1, rfl⟩ ⟨2, rfl⟩ ⟨3, rfl⟩) = some (2, 5)
-- `a == b`.
#guard after move (atABV · ⟨1, rfl⟩ ⟨1, rfl⟩ ⟨3, rfl⟩) = some (5, 5)
#guard after moveCounted (atABV · ⟨1, rfl⟩ ⟨2, rfl⟩ ⟨3, rfl⟩) = some (2, 8)

/-! ## Axioms -/

/-- info: 'Solidity.Examples.GhostState.MappingTotal.erase_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms erase_add
/-- info: 'Solidity.Examples.GhostState.MappingTotal.erase_take' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms erase_take
/-- info: 'Solidity.Examples.GhostState.MappingTotal.erase_move' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms erase_move
/-- info: 'Solidity.Examples.GhostState.MappingTotal.add_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms add_keeps
/-- info: 'Solidity.Examples.GhostState.MappingTotal.take_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms take_keeps
/-- info: 'Solidity.Examples.GhostState.MappingTotal.move_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms move_keeps
/-- info: 'Solidity.Examples.GhostState.MappingTotal.move_self_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms move_self_keeps
/-- info: 'Solidity.Examples.GhostState.MappingTotal.entry_le_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_le_total
/-- info: 'Solidity.Examples.GhostState.MappingTotal.take_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms take_reverts
/-- info: 'Solidity.Examples.GhostState.MappingTotal.reached_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reached_sum
/-- info: 'Solidity.Examples.GhostState.MappingTotal.reached_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reached_entry
/-- info: 'Solidity.Examples.GhostState.MappingTotal.erase_moveCounted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms erase_moveCounted
/-- info: 'Solidity.Examples.GhostState.MappingTotal.moveCounted_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms moveCounted_breaks

end Solidity.Examples.GhostState.MappingTotal
