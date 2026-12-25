import Lean.Elab.Tactic
import Solidity.Semantics.Surface.Lower
import Solidity.Taclets.Loops.LoopRun

/-!
# Compiler hunt: the typed loop lowering against the surface run

**Claim attacked.** `Solidity.LowerLoopsCorrect`: the block `XProg.lowerLoops` returns runs as
`XProg.runTop`.

**Result: no refutation.** For each program below, over one contract `uint x; uint y;` and from
every state over the locals `uint n; bool b;`, the lowered block and the surface run both do what a
loop-free block written next to it does (`RunsAs`), or both diverge (`Diverges`). So the equation of
`LowerLoopsCorrect` holds at these programs (`hunted_agree`). It is evidence, not a proof.

| Attack | Theorems |
|---|---|
| 1. a condition prefix declares, writes, halts | `forPrefix_break`, `forPrefix_continue`, `forPrefix_return`, `doPrefix_runs`, `forPrefixHalt_runs`, `doPrefixHalt_runs` |
| 2. `continue`, then an update that halts or writes the condition's local | `forUpdateHalt_runs`, `forUpdateWrites_runs` |
| 3. `break`, `return` in the turn that declares a local | `forDecl_break`, `forDecl_return`, `doDecl_break`, `doDecl_return` |
| 4. a jump in an inner loop | `forFor_break`, `forFor_return`, `doDo_break`, `doDo_continue`, `doDo_return`, `innerThenOuter_runs` |
| 5. a jump in an `if` in a block, then later locals | `nested_break`, `nested_continue`, `nested_return` |
| 6. `return` outside every loop | `returnTop_runs` |
| 7. halts in body, prefix, condition, update; divergence | `forHalts_body_update`, `forHalts_cond`, `doHalts_runs`, the prefix halts of 1, `forever_diverges`, `doForever_diverges` |
| 8. a heap grown before a jump | `grows_break`, `grows_continue`, `grows_return` |

**Against the Solidity documentation** (v0.8.30). "Control Structures" gives `break`, `continue`
and `return` "the usual semantics known from C or JavaScript", and the 0.5.0 breaking changes say
that `continue` in a `do ... while` "now jumps to the condition". The loop-free blocks are written
by that reading: `continue` runs a `for`'s update (`forUpdateHalt_runs`) and a `do ... while`'s
condition (`doPrefix_runs`, `doDo_continue`), `break` runs neither (`forUpdateHalt_runs`,
`doPrefixHalt_runs`) and leaves the innermost loop only (`forFor_break`, `doDo_break`), `return`
leaves every loop (`forFor_return`, `doDo_return`). No difference was found, by reading: no
solc run is made. A `break` outside every loop, which solc rejects, ends `runTop`; the lowering
refuses it.
-/

namespace Solidity.RedTeam.SurfaceLoops

open Taclets.LoopRun (run_of_fixed run_cons_error)

/-! ## Loops run by turns -/

/-- A loop run by `n` turns; one that is not done then falls back on `TLoop.run`. -/
noncomputable def turns {α : Type} (n : Nat) (body : α → TRes α) (c : α → TRes Bool)
    (σ : α) : TRes α :=
  match TLoop.iterN body c n σ with
  | .inr r => r
  | .inl _ => TLoop.run body c σ

/-- Turns first or not, the loop runs alike. -/
theorem turns_eq {α : Type} (n : Nat) (body : α → TRes α) (c : α → TRes Bool) (σ : α) :
    turns n body c σ = TLoop.run body c σ := by
  unfold turns; split
  · exact (TLoop.run_of_iterN ‹_›).symm
  · rfl

variable {C : Contract}

mutual
/-- `Stmt.runR`, each loop outside a call or `try` run by `n` turns. -/
noncomputable def stmtN (n : Nat) :
    {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') → {f : TStep C Γ Γ' // f = s.runR}
  | _, _, .ite c thn els =>
    ⟨TRun.ite c thn.ext (progN n thn).1 els.ext (progN n els).1, by
      rw [(progN n thn).2, (progN n els).2]; rfl⟩
  | _, _, .block body => ⟨TRun.block body.ext (progN n body).1, by rw [(progN n body).2]; rfl⟩
  | _, _, .loop _ c body =>
    ⟨fun σ => turns n
      (fun o : Out C σ.H _ => ((progN n body).1 o.st).map fun o' =>
        ⟨o'.st.drop body.ext, o.ext.trans o'.ext⟩)
      (fun o => c.evalT o.st) ⟨σ, List.prefix_refl _⟩, by
      rw [(progN n body).2]; exact funext fun _ => turns_eq n _ _ _⟩
  | _, _, s => ⟨s.runR, rfl⟩

/-- `Prog.runR`, each loop outside a call or `try` run by `n` turns. -/
noncomputable def progN (n : Nat) :
    {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → {f : TStep C Γ Γ' // f = P.runR}
  | _, _, .nil => ⟨TRun.nil, rfl⟩
  | _, _, .cons s P =>
    ⟨TRun.seq (stmtN n s).1 (progN n P).1, by rw [(stmtN n s).2, (progN n P).2]; rfl⟩
end

mutual
/-- `XStmt.run`, each loop run by `n` turns; the loops are `XRun.loop` and `XRun.doWhile` with
`turns n` for `TLoop.run`. -/
noncomputable def xstmtN (n : Nat) :
    {Γ Γ' : Ctx} → (s : XStmt C Γ Γ') → {f : XStep C Γ Γ' // f = s.run}
  | _, _, .stmt s => ⟨XRun.stmt (stmtN n s).1, by rw [(stmtN n s).2]; rfl⟩
  | _, _, .ite c thn els =>
    ⟨XRun.ite c thn.ext (xprogN n thn).1 els.ext (xprogN n els).1, by
      rw [(xprogN n thn).2, (xprogN n els).2]; rfl⟩
  | _, _, .block body => ⟨XRun.block body.ext (xprogN n body).1, by rw [(xprogN n body).2]; rfl⟩
  | Γ, _, .loop _ pre c body u =>
    ⟨fun σ => XRun.leave <| turns n
      (fun x : Out C σ.H Γ × Stop => do
        let (o, b) ← XRun.cond pre.ext pre.runR c x.1
        if b then
          let (o', k) ← XRun.turn body.ext (xprogN n body).1 o
          match k with
          | .go => do pure (← XRun.upd u.ext u.runR o', .go)
          | k => pure (o', k)
        else pure (o, .done))
      (fun x => .ok (x.2 == .go)) (⟨σ, List.prefix_refl _⟩, .go), by
      rw [(xprogN n body).2]; exact funext fun _ => congrArg XRun.leave (turns_eq n _ _ _)⟩
  | Γ, _, .doWhile _ body pre c =>
    ⟨fun σ => XRun.leave <| turns n
      (fun x : Out C σ.H Γ × Stop => do
        let (o', k) ← XRun.turn body.ext (xprogN n body).1 x.1
        match k with
        | .go => do
          let (o'', b) ← XRun.cond pre.ext pre.runR c o'
          pure (o'', if b then .go else .done)
        | k => pure (o', k))
      (fun x => .ok (x.2 == .go)) (⟨σ, List.prefix_refl _⟩, .go), by
      rw [(xprogN n body).2]; exact funext fun _ => congrArg XRun.leave (turns_eq n _ _ _)⟩
  | _, _, .brk => ⟨XRun.jump .brk, rfl⟩
  | _, _, .cont => ⟨XRun.jump .cont, rfl⟩
  | _, _, .ret => ⟨XRun.jump .ret, rfl⟩

/-- `XProg.run`, each loop run by `n` turns. -/
noncomputable def xprogN (n : Nat) :
    {Γ Γ' : Ctx} → (P : XProg C Γ Γ') → {f : XStep C Γ Γ' // f = P.run}
  | _, _, .nil => ⟨fun σ => .ok (.normal ⟨σ, List.prefix_refl _⟩), rfl⟩
  | _, _, .cons s P =>
    ⟨XRun.seq s.ext (xstmtN n s).1 (xprogN n P).1, by rw [(xstmtN n s).2, (xprogN n P).2]; rfl⟩
end

/-- `X` lowers, and from every state its lowered block and its surface run both end as `r`. -/
def EndsAs {Γ Δ : Ctx} (X : XProg C Γ Δ) (r : TStep C Γ Γ) : Prop :=
  ∃ s, X.lowerLoops = .ok s ∧ ∀ σ, s.run σ = r σ ∧ X.runTop σ = r σ

/-- Both do what the loop-free block `T` does. -/
abbrev RunsAs {Γ Δ Δ' : Ctx} (X : XProg C Γ Δ) (T : Prog C Γ Δ') : Prop :=
  EndsAs X (Stmt.block T).runR

/-- Both diverge. -/
abbrev Diverges {Γ Δ : Ctx} (X : XProg C Γ Δ) : Prop := EndsAs X fun _ => .error .diverge

/-- The lowered block of a body that lowers. -/
def lowered {Γ Δ : Ctx} (X : XProg C Γ Δ) : Stmt C Γ Γ :=
  match X.lowerLoops with
  | .ok s => s
  | .error _ => .revert

/-- `RunsAs` from the runs by `n` turns, which compute. -/
theorem RunsAs.of_turns {Γ Δ Δ' : Ctx} {X : XProg C Γ Δ} {T : Prog C Γ Δ'} (n : Nat)
    (hs : X.lowerLoops = .ok (lowered X))
    (h : ∀ σ, (stmtN n (lowered X)).1 σ = (Stmt.block T).runR σ)
    (hX : ∀ σ, (((xprogN n X).1 σ).map fun
      | .normal o => Out.drop X.ext o
      | .jump _ o => o) = (Stmt.block T).runR σ) : RunsAs X T :=
  ⟨_, hs, fun σ => ⟨by rw [← h, (stmtN n _).2], by rw [← hX, (xprogN n X).2]; rfl⟩⟩

/-- What `LowerLoopsCorrect` asks, at the one program `X`. -/
def Agrees {Γ Δ : Ctx} (X : XProg C Γ Δ) : Prop :=
  ∀ (s : Stmt C Γ Γ) (σ : State C Γ), X.lowerLoops = .ok s → s.run σ = X.runTop σ

theorem EndsAs.agrees {Γ Δ : Ctx} {X : XProg C Γ Δ} {r : TStep C Γ Γ} : EndsAs X r → Agrees X
  | ⟨_, h, hr⟩, _, σ, hs => by cases h.symm.trans hs; exact (hr σ).1.trans (hr σ).2.symm

open Lean Elab Tactic Meta in
/-- Closes an equation by `Eq.refl`, which only the kernel checks: the elaborator's own `rfl` is
too slow on the runs below. Under `debug.skipKernelTC` it therefore checks nothing. -/
local elab "kernel_refl" : tactic => do
  let g ← getMainGoal
  let some (α, _, r) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α r)

/-- Proves `RunsAs X T` by computing both runs by `k` turns, for either value of `b`. -/
local macro "by_turns " k:num : tactic =>
  `(tactic| (refine RunsAs.of_turns $k (by kernel_refl) ?_ ?_ <;>
    (rintro ⟨_, _, _, ⟨_, b, _⟩, _⟩; cases b <;> kernel_refl)))

/-! ## The programs -/

/-- `uint x; uint y;` -/
def K : Contract := {vars := [("x", .prim .uint), ("y", .prim .uint)]}

/-- The locals `uint n; bool b;` of every program. -/
abbrev G : Ctx := [.val .uint, .val .bool]

/-- The type of a `uint[] memory` local. -/
abbrev M : LTy := .mem (.array (.prim .uint))

section Notation

variable {Γ : Ctx}

def num (n : Nat) (h : PrimTy.inRange .uint n = true := by rfl) : Val K Γ .uint := .simple (.lit n h)
def loc {p : PrimTy} (i : Idx Γ (.val p)) : Val K Γ p := .simple (.local i)
def yes : Val K Γ .bool := .simple (.bool true)
def lt (a b : Val K Γ .uint) : Val K Γ .bool := .binop .lt rfl rfl a b
def setX (v : Val K Γ .uint) : Stmt K Γ Γ := .assign (.root "x" rfl) (.val v)
def setY (v : Val K Γ .uint) : Stmt K Γ Γ := .assign (.root "y" rfl) (.val v)
def put (i : Idx Γ (.val .uint)) (v : Val K Γ .uint) : Stmt K Γ Γ := .assignLocal i v
def inc (i : Idx Γ (.val .uint)) : Stmt K Γ Γ := put i (.binop .add rfl rfl (loc i) (num 1))
def uint (v : Val K Γ .uint) : Stmt K Γ (.val .uint :: Γ) := .declLocal .uint (.user "l") (some v)
/-- `assert(false);` -/
def fail : Stmt K Γ Γ := .assert (.simple (.bool false))
/-- `uint[] memory a = new uint[](2);` -/
def alloc : Stmt K Γ (M :: Γ) :=
  .declMem _ (.user "a") (some (.newArr (.lit 2 rfl) rfl)) rfl rfl
end Notation

local infixr:60 " ;; " => Prog.cons
local infixr:60 " ;ₓ " => XProg.cons
/-- An intrinsic statement before a surface sequence. -/
local infixr:60 " ;ₛ " => fun s P => XProg.cons (XStmt.stmt s) P

/-- The locals `n` and `b`. -/
abbrev n : Idx G (.val .uint) := .here
abbrev b : Idx G (.val .bool) := .there .here

/-! ### 1. A condition prefix that declares, writes or halts -/

/-- `n = 0; for (; uint l = n; x = l; l < 2; n++) { uint k = n; if (b) <j>; y = k; } y = 9;`:
lowered, the jump's flags lie below the prefix's local, which the surface body does not see. -/
def forPrefix (j : ∀ {Γ : Ctx}, XStmt K Γ Γ) : XProg K G G :=
  put n (num 0) ;ₛ .loop .auto (uint (loc n) ;; setX (loc .here) ;; .nil) (lt (loc .here) (num 2))
    (uint (loc n) ;ₛ .ite (loc (.there b)) (j ;ₓ .nil) .nil ;ₓ setY (loc .here) ;ₛ .nil)
    (inc n ;; .nil) ;ₓ setY (num 9) ;ₛ .nil

/-- What `forPrefix` does without a jump, after `n = 0; x = 0;`. -/
def allTurns : Prog K G G :=
  setY (num 0) ;; setX (num 1) ;; setY (num 1) ;; put n (num 2) ;; setX (num 2) ;; setY (num 9) ;;
    .nil

theorem forPrefix_break : RunsAs (forPrefix .brk)
    (put n (num 0) ;; setX (num 0) ;; .ite (loc b) (setY (num 9) ;; .nil) allTurns ;; .nil) := by
  by_turns 4

theorem forPrefix_continue : RunsAs (forPrefix .cont)
    (put n (num 0) ;; setX (num 0) ;; .ite (loc b)
      (setX (num 1) ;; put n (num 2) ;; setX (num 2) ;; setY (num 9) ;; .nil) allTurns ;; .nil) := by
  by_turns 4

theorem forPrefix_return : RunsAs (forPrefix .ret)
    (put n (num 0) ;; setX (num 0) ;; .ite (loc b) .nil allTurns ;; .nil) := by by_turns 4

/-- `n = 0; do { y = n; n++; if (b) continue; x = 9; } while (uint l = n; x = l; l < 2);`:
`continue` goes on at the prefix. -/
def doPrefix : XProg K G G :=
  put n (num 0) ;ₛ .doWhile .auto
    (setY (loc n) ;ₛ inc n ;ₛ .ite (loc b) (.cont ;ₓ .nil) .nil ;ₓ setX (num 9) ;ₛ .nil)
    (uint (loc n) ;; setX (loc .here) ;; .nil) (lt (loc .here) (num 2)) ;ₓ .nil

theorem doPrefix_runs : RunsAs doPrefix
    (put n (num 0) ;; setY (num 0) ;; put n (num 1) ;; .ite (loc b) .nil (setX (num 9) ;; .nil) ;;
      setX (num 1) ;; setY (num 1) ;; put n (num 2) ;; .ite (loc b) .nil (setX (num 9) ;; .nil) ;;
      setX (num 2) ;; .nil) := by by_turns 3

/-- `n = 0; for (; uint l = n; if (l < 1) {} else revert(); true; n++) x = 1;` -/
def forPrefixHalt : XProg K G G :=
  put n (num 0) ;ₛ .loop .auto
    (uint (loc n) ;; .ite (lt (loc .here) (num 1)) .nil (.revert ;; .nil) ;; .nil) yes
    (setX (num 1) ;ₛ .nil) (inc n ;; .nil) ;ₓ .nil

theorem forPrefixHalt_runs : RunsAs forPrefixHalt (.revert ;; .nil) := by by_turns 3

/-- `do { x = 1; if (b) break; } while (assert(false); true); y = 3;`: only `break` skips the prefix. -/
def doPrefixHalt : XProg K G G :=
  .doWhile .auto (setX (num 1) ;ₛ .ite (loc b) (.brk ;ₓ .nil) .nil ;ₓ .nil) (fail ;; .nil) yes
    ;ₓ setY (num 3) ;ₛ .nil

theorem doPrefixHalt_runs : RunsAs doPrefixHalt
    (setX (num 1) ;; .ite (loc b) .nil (fail ;; .nil) ;; setY (num 3) ;; .nil) := by by_turns 2

/-! ### 2. `continue` and the update of a `for` -/

/-- `for (; true; assert(false)) { x = 1; if (b) continue; break; }`: `continue` runs the update,
`break` does not. -/
def forUpdateHalt : XProg K G G :=
  .loop .auto .nil yes (setX (num 1) ;ₛ .ite (loc b) (.cont ;ₓ .nil) .nil ;ₓ .brk ;ₓ .nil)
    (fail ;; .nil) ;ₓ .nil

theorem forUpdateHalt_runs : RunsAs forUpdateHalt
    (setX (num 1) ;; .ite (loc b) (fail ;; .nil) .nil ;; .nil) := by by_turns 2

/-- `for (n = 0; n < 2; { uint l = n; l++; n = l; }) { x = n; continue; x = 9; }` -/
def forUpdateWrites : XProg K G G :=
  put n (num 0) ;ₛ .loop .auto .nil (lt (loc n) (num 2))
    (setX (loc n) ;ₛ .cont ;ₓ setX (num 9) ;ₛ .nil)
    (uint (loc n) ;; inc .here ;; put (.there n) (loc .here) ;; .nil) ;ₓ .nil

theorem forUpdateWrites_runs : RunsAs forUpdateWrites
    (put n (num 0) ;; setX (num 0) ;; put n (num 1) ;; setX (num 1) ;; put n (num 2) ;; .nil) := by by_turns 4

/-! ### 3. A jump in the turn that declares a local -/

/-- `for (; true; n = 8) { uint l = 5; n = l; uint k = 6; <j>; n = k; } y = 1;` -/
def forDecl (j : XStmt K (.val .uint :: .val .uint :: G) (.val .uint :: .val .uint :: G)) :
    XProg K G G :=
  .loop .auto .nil yes (uint (num 5) ;ₛ put (.there n) (loc .here) ;ₛ uint (num 6) ;ₛ j ;ₓ
    put (.there (.there n)) (loc .here) ;ₛ .nil) (put n (num 8) ;; .nil) ;ₓ setY (num 1) ;ₛ .nil

theorem forDecl_break :
    RunsAs (forDecl .brk) (put n (num 5) ;; setY (num 1) ;; .nil) := by by_turns 2

theorem forDecl_return : RunsAs (forDecl .ret) (put n (num 5) ;; .nil) := by by_turns 2

/-- `do { uint l = 5; n = l; uint k = 6; <j>; n = k; } while (n = 8; true); y = 1;` -/
def doDecl (j : XStmt K (.val .uint :: .val .uint :: G) (.val .uint :: .val .uint :: G)) :
    XProg K G G :=
  .doWhile .auto (uint (num 5) ;ₛ put (.there n) (loc .here) ;ₛ uint (num 6) ;ₛ j ;ₓ
    put (.there (.there n)) (loc .here) ;ₛ .nil) (put n (num 8) ;; .nil) yes ;ₓ
    setY (num 1) ;ₛ .nil

theorem doDecl_break : RunsAs (doDecl .brk) (put n (num 5) ;; setY (num 1) ;; .nil) := by by_turns 2

theorem doDecl_return : RunsAs (doDecl .ret) (put n (num 5) ;; .nil) := by by_turns 2

/-! ### 4. A loop in a loop -/

/-- `for (n = 0; n < 2; n++) { while (true) { <j>; x = 9; } x = n; } y = 1;` -/
def forFor (j : XStmt K G G) : XProg K G G :=
  put n (num 0) ;ₛ .loop .auto .nil (lt (loc n) (num 2))
    (.loop .auto .nil yes (j ;ₓ setX (num 9) ;ₛ .nil) .nil ;ₓ setX (loc n) ;ₛ .nil)
    (inc n ;; .nil) ;ₓ setY (num 1) ;ₛ .nil

theorem forFor_break : RunsAs (forFor .brk)
    (put n (num 0) ;; setX (num 0) ;; put n (num 1) ;; setX (num 1) ;; put n (num 2) ;;
      setY (num 1) ;; .nil) := by by_turns 4

theorem forFor_return : RunsAs (forFor .ret) (put n (num 0) ;; .nil) := by by_turns 2

/-- `n = 0; do { n++; do { <j>; x = 9; } while (y = n; false); x = n; } while (n < 2); y = 7;` -/
def doDo (j : XStmt K G G) : XProg K G G :=
  put n (num 0) ;ₛ .doWhile .auto (inc n ;ₛ
      .doWhile .auto (j ;ₓ setX (num 9) ;ₛ .nil) (setY (loc n) ;; .nil) (.simple (.bool false)) ;ₓ
      setX (loc n) ;ₛ .nil) .nil (lt (loc n) (num 2)) ;ₓ setY (num 7) ;ₛ .nil

theorem doDo_break : RunsAs (doDo .brk)
    (put n (num 0) ;; put n (num 1) ;; setX (num 1) ;; put n (num 2) ;; setX (num 2) ;;
      setY (num 7) ;; .nil) := by by_turns 3

theorem doDo_continue : RunsAs (doDo .cont)
    (put n (num 0) ;; put n (num 1) ;; setY (num 1) ;; setX (num 1) ;; put n (num 2) ;;
      setY (num 2) ;; setX (num 2) ;; setY (num 7) ;; .nil) := by by_turns 3

theorem doDo_return : RunsAs (doDo .ret) (put n (num 0) ;; put n (num 1) ;; .nil) := by by_turns 2

/-- After an inner loop, the outer loop's own `break` and `continue`:
`for (n = 0; n < 3; n++) { while (true) break; if (b) continue; break; }`. -/
def innerThenOuter : XProg K G G :=
  put n (num 0) ;ₛ .loop .auto .nil (lt (loc n) (num 3))
    (.loop .auto .nil yes (.brk ;ₓ .nil) .nil ;ₓ .ite (loc b) (.cont ;ₓ .nil) .nil ;ₓ .brk ;ₓ .nil)
    (inc n ;; .nil) ;ₓ .nil

theorem innerThenOuter_runs : RunsAs innerThenOuter
    (put n (num 0) ;; .ite (loc b) (put n (num 3) ;; .nil) .nil ;; .nil) := by by_turns 5

/-! ### 5. A jump in an `if` in a block, then later locals -/

/-- `for (n = 0; n < 1; n++) { uint l = 4; { uint k = 5; if (b) { x = k; <j>; } y = k; }
uint m = l; x = m; uint o = m; y = o; } y = 7;` -/
def nested (j : ∀ {Γ : Ctx}, XStmt K Γ Γ) : XProg K G G :=
  put n (num 0) ;ₛ .loop .auto .nil (lt (loc n) (num 1))
    (uint (num 4) ;ₛ
      .block (uint (num 5) ;ₛ .ite (loc (.there (.there b))) (setX (loc .here) ;ₛ j ;ₓ .nil) .nil ;ₓ
        setY (loc .here) ;ₛ .nil) ;ₓ
      uint (loc .here) ;ₛ setX (loc .here) ;ₛ uint (loc .here) ;ₛ setY (loc .here) ;ₛ .nil)
    (inc n ;; .nil) ;ₓ setY (num 7) ;ₛ .nil

/-- What `nested` does without a jump, after `n = 0`. -/
def noJump : Prog K G G :=
  setY (num 5) ;; setX (num 4) ;; setY (num 4) ;; put n (num 1) ;; setY (num 7) ;; .nil

theorem nested_break : RunsAs (nested .brk)
    (put n (num 0) ;; .ite (loc b) (setX (num 5) ;; setY (num 7) ;; .nil) noJump ;; .nil) := by by_turns 3

theorem nested_continue : RunsAs (nested .cont)
    (put n (num 0) ;; .ite (loc b) (setX (num 5) ;; put n (num 1) ;; setY (num 7) ;; .nil) noJump ;;
      .nil) := by by_turns 3

theorem nested_return : RunsAs (nested .ret)
    (put n (num 0) ;; .ite (loc b) (setX (num 5) ;; .nil) noJump ;; .nil) := by by_turns 3

/-! ### 6. `return` outside every loop -/

/-- `x = 1; uint l = 2; if (b) return; uint k = l; x = k; { return; } assert(false);` -/
def returnTop : XProg K G (.val .uint :: .val .uint :: G) :=
  setX (num 1) ;ₛ uint (num 2) ;ₛ .ite (loc (.there b)) (.ret ;ₓ .nil) .nil ;ₓ uint (loc .here) ;ₛ
    setX (loc .here) ;ₛ .block (.ret ;ₓ .nil) ;ₓ fail ;ₛ .nil

theorem returnTop_runs : RunsAs returnTop
    (setX (num 1) ;; .ite (loc b) .nil (setX (num 2) ;; .nil) ;; .nil) := by by_turns 0

/-! ### 7. Halts and divergence -/

/-- `1 / 0 < 1`: this model halts there with `revert`. -/
def halts {Γ : Ctx} : Val K Γ .bool := lt (.binop .div rfl rfl (num 1) (num 0)) (num 1)

/-- `for (; <c>; assert(false)) { if (b) revert(); }` -/
def forHalts (c : Val K G .bool) : XProg K G G :=
  .loop .auto .nil c (.ite (loc b) (.revert ;ₛ .nil) .nil ;ₓ .nil) (fail ;; .nil) ;ₓ .nil

theorem forHalts_body_update : RunsAs (forHalts yes)
    (.ite (loc b) (.revert ;; .nil) .nil ;; fail ;; .nil) := by by_turns 1

theorem forHalts_cond : RunsAs (forHalts halts) (.revert ;; .nil) := by by_turns 1

/-- `do { if (b) assert(false); continue; } while (1 / 0 < 1);` -/
def doHalts : XProg K G G :=
  .doWhile .auto (.ite (loc b) (fail ;ₛ .nil) .nil ;ₓ .cont ;ₓ .nil) .nil halts ;ₓ .nil

theorem doHalts_runs : RunsAs doHalts (.ite (loc b) (fail ;; .nil) .nil ;; .revert ;; .nil) := by by_turns 1

/-- A block that halts in its body halts so. -/
theorem block_halt {Γ Γ₁ : Ctx} {P : Prog K Γ Γ₁} {σ : State K Γ} {e : THalt}
    (h : P.run σ = .error e) : (Stmt.block P).run σ = .error e := by
  show (P.run σ).map _ = _
  rw [h]; rfl

/-- A sequence whose first statement ends halts as its rest. -/
theorem cons_halt {Γ Γ₁ Γ₂ : Ctx} {s : Stmt K Γ Γ₁} {P : Prog K Γ₁ Γ₂} {σ : State K Γ} {e : THalt}
    {o : Out K σ.H Γ₁} (hs : s.run σ = .ok o) (h : P.run o.st = .error e) :
    (Prog.cons s P).run σ = .error e := by
  rw [Prog.run_cons_ok hs, h]; rfl

/-- `for (; true; ) { uint l = 1; continue; x = l; } x = 1;` -/
def forever : XProg K G G :=
  .loop .auto .nil yes (uint (num 1) ;ₛ .cont ;ₓ setX (loc .here) ;ₛ .nil) .nil ;ₓ
    setX (num 1) ;ₛ .nil

/-- `do { uint l = 1; } while (true); x = 1;` -/
def doForever : XProg K G G :=
  .doWhile .auto (uint (num 1) ;ₛ .nil) .nil yes ;ₓ setX (num 1) ;ₛ .nil

/-- Proves `Diverges X` for a body `X` that starts with a loop, run by `run`, whose turn leads back
to the state it starts from. -/
local macro "diverges " X:ident run:ident : tactic => `(tactic| (
  refine ⟨lowered $X, by kernel_refl, fun σ => ⟨block_halt (cons_halt rfl (run_cons_error
    (block_halt (cons_halt rfl (cons_halt rfl (cons_halt rfl (run_cons_error
      (run_of_fixed (by kernel_refl))))))))), ?_⟩⟩
  simp only [XProg.runTop, $X:ident, XProg.run, XStmt.run, XRun.seq, $run:ident]
  rw [run_of_fixed (by kernel_refl)]; rfl))

theorem forever_diverges : Diverges forever := by diverges forever XRun.loop

theorem doForever_diverges : Diverges doForever := by diverges doForever XRun.doWhile

/-! ### 8. A heap grown before a jump -/

/-- `for (n = 0; n < 2; n++) { uint[] memory a = new uint[](2); if (b) <j>;
uint[] memory c = new uint[](2); } uint[] memory a = new uint[](2);` -/
def grows (j : ∀ {Γ : Ctx}, XStmt K Γ Γ) : XProg K G (M :: G) :=
  put n (num 0) ;ₛ .loop .auto .nil (lt (loc n) (num 2))
    (alloc ;ₛ .ite (loc (.there b)) (j ;ₓ .nil) .nil ;ₓ alloc ;ₛ .nil) (inc n ;; .nil) ;ₓ
    alloc ;ₛ .nil

/-- What `grows` does without a jump, after `n = 0`. -/
def allGrow : Prog K G (M :: M :: M :: M :: M :: G) :=
  alloc ;; alloc ;; alloc ;; alloc ;; put (.there (.there (.there (.there n)))) (num 2) ;;
    alloc ;; .nil

theorem grows_break : RunsAs (grows .brk)
    (put n (num 0) ;; .ite (loc b) (alloc ;; alloc ;; .nil) allGrow ;; .nil) := by by_turns 4

theorem grows_continue : RunsAs (grows .cont)
    (put n (num 0) ;; .ite (loc b)
      (alloc ;; alloc ;; put (.there (.there n)) (num 2) ;; alloc ;; .nil) allGrow ;; .nil) := by by_turns 4

theorem grows_return : RunsAs (grows .ret)
    (put n (num 0) ;; .ite (loc b) (alloc ;; .nil) allGrow ;; .nil) := by by_turns 4

/-! ## The goal's equation at every program -/

/-- The programs above, each with the locals it leaves. -/
def hunted : List ((Δ : Ctx) × XProg K G Δ) :=
  [⟨_, forPrefix .brk⟩, ⟨_, forPrefix .cont⟩, ⟨_, forPrefix .ret⟩,
    ⟨_, doPrefix⟩, ⟨_, forPrefixHalt⟩, ⟨_, doPrefixHalt⟩, ⟨_, forUpdateHalt⟩,
    ⟨_, forUpdateWrites⟩, ⟨_, forDecl .brk⟩, ⟨_, forDecl .ret⟩, ⟨_, doDecl .brk⟩,
    ⟨_, doDecl .ret⟩, ⟨_, forFor .brk⟩, ⟨_, forFor .ret⟩, ⟨_, doDo .brk⟩, ⟨_, doDo .cont⟩,
    ⟨_, doDo .ret⟩, ⟨_, innerThenOuter⟩, ⟨_, nested .brk⟩, ⟨_, nested .cont⟩, ⟨_, nested .ret⟩,
    ⟨_, returnTop⟩, ⟨_, forHalts yes⟩, ⟨_, forHalts halts⟩, ⟨_, doHalts⟩, ⟨_, forever⟩,
    ⟨_, doForever⟩, ⟨_, grows .brk⟩, ⟨_, grows .cont⟩, ⟨_, grows .ret⟩]

/-- `LowerLoopsCorrect` holds at each of them, from every state. -/
theorem hunted_agree : ∀ X ∈ hunted, Agrees X.2 := by
  simp only [hunted, List.forall_mem_cons]
  exact ⟨forPrefix_break.agrees, forPrefix_continue.agrees, forPrefix_return.agrees,
    doPrefix_runs.agrees, forPrefixHalt_runs.agrees,
    doPrefixHalt_runs.agrees, forUpdateHalt_runs.agrees, forUpdateWrites_runs.agrees,
    forDecl_break.agrees, forDecl_return.agrees, doDecl_break.agrees, doDecl_return.agrees,
    forFor_break.agrees, forFor_return.agrees, doDo_break.agrees, doDo_continue.agrees,
    doDo_return.agrees, innerThenOuter_runs.agrees, nested_break.agrees, nested_continue.agrees,
    nested_return.agrees, returnTop_runs.agrees, forHalts_body_update.agrees,
    forHalts_cond.agrees, doHalts_runs.agrees, forever_diverges.agrees, doForever_diverges.agrees,
    grows_break.agrees, grows_continue.agrees, grows_return.agrees, fun _ h => nomatch h⟩

/-- info: 'Solidity.RedTeam.SurfaceLoops.hunted_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hunted_agree

end Solidity.RedTeam.SurfaceLoops
