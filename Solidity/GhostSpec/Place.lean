import Solidity.GhostSpec.Expr

/-!
# Ghost lines placed in an elaborated program

The elaborator lowers a body before it types it (loops, `return`s, modifiers,
captures, renamed locals), so a position of the body as written is not one of
the program.  To find it, the body is elaborated a second time with a marker
at each ghost line: `if (N + k == N + k) { require(r₁ == r₁); … } else { }`,
which holds the runtime reads of line `k` and so has them renamed and typed
with the code around them.  Of that second program only its outline (`Skel`)
is used: `Prog.place` walks the elaborator's own program of the body beside it
and puts the ghost statements in.  So what it returns erases to that program
by construction, whatever the outline is; an outline that does not fit is an
error.
-/

namespace Solidity.GhostSpec

open Solidity.GhostState

/-- The marker of line `k` compares this number plus `k` to itself. -/
def markBase : Nat := 2 ^ 255

/-- The marker of line `k`, whose runtime reads are `reads`. -/
def marker (k : Nat) (reads : List RawExpr) : RawStmt :=
  .ite (.binop .eqB (.num (markBase + k)) (.num (markBase + k)))
    (reads.map fun e => .require (.binop .eqB e e)) []

/-- `s` with its `j`th block rewritten by `f`, the blocks numbered as
`GhostPos` says. -/
def modifyBlock (f : List RawStmt → Except String (List RawStmt)) :
    Nat → RawStmt → Except String RawStmt
  | 0, .forLoop a i c u b => return .forLoop a i c u (← f b)
  | _, .forLoop .. => throw "the head of a `for` loop cannot carry ghost code"
  | j, s =>
    if j < s.blocks.length then
      (s.mapBlocksM fun b => do
        let n ← get
        set (n + 1)
        if n = j then StateT.lift (f b) else pure b : StateT Nat (Except String) RawStmt).run' 0
    else if s.blocks.isEmpty then throw "a statement with no block in it cannot carry ghost code"
    else throw s!"the statement has no block {j}"

/-- The statement a `catch` clause that names its data opens with. -/
def bindsCatch : RawStmt → Bool
  | .declMemory _ _ (some (.name x)) => x.startsWith "catch$"
  | _ => false

/-- `m` put into the body `ss` at a position. -/
def insertAt (m : RawStmt) (before : Nat) :
    List (Nat × Nat) → List RawStmt → Except String (List RawStmt)
  | [], ss =>
    if before = 0 && ss.head?.any bindsCatch then
      throw "this `catch` clause first binds its data: a line in it stands at 1 or later"
    else if before ≤ ss.length then pure (ss.take before ++ m :: ss.drop before)
    else throw s!"the position is past the end of a block of {ss.length} statements"
  | (i, j) :: p, ss =>
    match ss[i]? with
    | none => throw s!"the position is in statement {i + 1} of a block of {ss.length}"
    | some s => return ss.set i (← modifyBlock (insertAt m before p) j s)

/-! ## The outline of a program -/

/-- The outline of a program with markers in it. -/
inductive Skel (C : Contract) where
  | nil
  /-- The marker of a ghost line, and its runtime reads; `none` if the
  elaborator did not leave them as they were written. -/
  | ghost (k : Nat) (Γ : Ctx) (reads : Option (List ((p : PrimTy) × Val C Γ p))) (rest : Skel C)
  /-- A statement: what it prints, and its bodies. -/
  | code (tag : String) (bodies rest : Skel C)
  /-- One body of a statement. -/
  | body (b rest : Skel C)
  /-- A statement whose ghost code, line `k` of it, cannot be placed. -/
  | refused (k : Option Nat) (msg : String) (rest : Skel C)

variable {C : Contract}

/-- How many statements an outline has. -/
def Skel.size : Skel C → Nat
  | .nil => 0
  | .ghost _ _ _ rest | .refused _ _ rest => rest.size
  | .code _ bs rest => bs.size + rest.size + 1
  | .body b rest => b.size + rest.size

/-- The outline has something to place. -/
def Skel.carries : Skel C → Bool
  | .nil => false
  | .ghost .. | .refused .. => true
  | .code _ bs rest => bs.carries || rest.carries
  | .body b rest => b.carries || rest.carries

/-- The lines whose markers are in the outline. -/
def Skel.lines : Skel C → List Nat
  | .nil => []
  | .ghost k _ _ rest => k :: rest.lines
  | .refused _ _ rest => rest.lines
  | .code _ bs rest => bs.lines ++ rest.lines
  | .body b rest => b.lines ++ rest.lines

/-- The outlines are the same, but for the ghost lines of the first. -/
def Skel.same : Skel C → Skel C → Bool
  | .nil, .nil => true
  | .ghost _ _ _ r, s => r.same s
  | .code t b r, .code t' b' r' => t == t' && b.same b' && r.same r'
  | .body b r, .body b' r' => b.same b' && r.same r'
  | _, _ => false

/-- The functions that have ghost lines, with them, and the functions that
reach one of those by calls (or are one), with a line they reach; and the
numbers the markers have: line `k`'s is `base + k`, for `k < count`. -/
structure Owed where
  lines : List (Name × List Nat) := []
  reach : List (Name × Nat) := []
  base : Nat := 0
  count : Nat := 0

def Owed.linesOf (o : Owed) (f : Name) : List Nat := (Semantics.lookupBy f o.lines).getD []

/-- The outline `bs` of `f`'s body, if each ghost line of `f` is in it. -/
def Owed.check (o : Owed) (f : Name) (tag : String) (bs rest : Skel C) : Skel C :=
  match (o.linesOf f).find? (!bs.lines.contains ·) with
  | none => .code tag bs rest
  | some k => .refused (some k) s!"a ghost line of {f} was dropped with the code around it: \
      it is unreachable, or {f} is not inlined here" rest

/-- The number of a marker's condition, or of a runtime one like it. -/
def markOf? {Γ : Ctx} : Val C Γ .bool → Option Nat
  | .binop .eqB _ _ (.simple (.lit m _)) (.simple (.lit n _)) =>
    if m = n ∧ (markBase : Int) ≤ m then some (m - markBase).toNat else none
  | _ => none

/-- The line a marker's condition is of: a runtime `if (N == N)` whose number
no marker has is of none. -/
def Owed.lineOf? (o : Owed) {Γ : Ctx} (c : Val C Γ .bool) : Option Nat :=
  (markOf? c).bind fun n => if o.base ≤ n ∧ n < o.base + o.count then some (n - o.base) else none

/-- The reads a marker's branch holds. -/
def readsOf? {Γ Γ' : Ctx} : Prog C Γ Γ' → Option (List ((p : PrimTy) × Val C Γ p))
  | .nil => some []
  | .cons (.require (.binop .eqB _ _ a _)) P => (readsOf? P).map (⟨_, a⟩ :: ·)
  | _ => none

section
variable [FreshNames]

/-- What a statement is compared by: its text without its bodies'. -/
def stmtTag {Γ Γ' : Ctx} : Stmt C Γ Γ' → String
  | .ite c _ _ => s!"if ({c.toStr []})"
  | .loop a c _ => s!"{a.toStr []}while ({c.toStr []})"
  | .block _ => "block"
  | .tryCall c .. => s!"try {c.fn}"
  | .catchData c .. => s!"catch {c.fn}"
  | .callReceiverPush f .. => s!"{f}(…).push(…)"
  | s => s.toStr []

mutual

/-- The outline of a statement, before the outline `rest`. -/
def outlineStmt (o : Owed) {Γ Γ' : Ctx} (s : Stmt C Γ Γ') (rest : Skel C) : Skel C :=
  match s with
  | .ite c t e =>
    match o.lineOf? c with
    | some k => .ghost k Γ (readsOf? t) rest
    | none =>
      .code (stmtTag (.ite c t e)) (.body (outline o t) (.body (outline o e) .nil)) rest
  | .loop a c b => .code (stmtTag (.loop a c b)) (.body (outline o b) .nil) rest
  | .block b => .code "block" (.body (outline o b) .nil) rest
  | .call f args ret b => o.check f (stmtTag (.call f args ret b)) (.body (outline o b) .nil) rest
  | .callRec f d args ret b =>
    match Semantics.lookupBy f o.reach with
    | some k => .refused (some k) s!"{f} is recursive: ghost code in it, or in what it calls, \
        is not placed" rest
    | none => .code (stmtTag (.callRec f d args ret b)) .nil rest
  | .callReceiver f args r b op =>
    o.check f (stmtTag (.callReceiver f args r b op)) (.body (outline o b) .nil) rest
  | .callReceiverPush f _ _ b c _ =>
    o.check f s!"{f}(…).push(…)" (.body (outline o b) (.body (outline o c) .nil)) rest
  | .tryCall c _ ok err _ pnc other _ sb self =>
    let bs := .body (outline o sb) (.body (outline o ok) (.body (outline o err)
      (.body (outline o pnc) (.body (outline o other) .nil))))
    match c.addr, Semantics.lookupBy c.fn o.reach with
    | .env .selfAddress _, some k =>
      if self then o.check c.fn s!"try {c.fn}" bs rest
      else .refused (some k) s!"`try this.{c.fn}` is not inlined here: its ghost code has no place" rest
    | _, _ => if self then o.check c.fn s!"try {c.fn}" bs rest else .code s!"try {c.fn}" bs rest
  | .catchData c _ _ _ _ _ _ b => .code s!"catch {c.fn}" (.body (outline o b) .nil) rest
  | s => .code (stmtTag s) .nil rest

/-- The outline of a program. -/
def outline (o : Owed) {Γ Γ' : Ctx} : Prog C Γ Γ' → Skel C
  | .nil => .nil
  | .cons s P => outlineStmt o s (outline o P)

end

/-! ## Placing -/

/-- The marked program has another shape.  A line that ends a loop's body after
an `if` with a `break` or `continue` runs only if the jump was not taken, and
the elaborator tests that only before runtime code. -/
def noPlace : String :=
  "the elaborated program has no place for the line: no runtime statement follows it in its \
    block, after a `break` or `continue`"

/-- An error, and the ghost line it is about; `none` for one of the shape. -/
abbrev PlaceM := Except (Option Nat × String)

/-- The program `P` with ghost code in it. -/
abbrev Placed (F Δ : GCtx) {Γ Γ' : Ctx} (P : Prog C Γ Γ') :=
  (Δ' : GCtx) × {g : GProg C F Γ Δ Γ' Δ' // g.erase = P}

/-- The ghost lines, resolved, and the names of the ghost fields. -/
structure Lines where
  fields : List String
  cmds : List ResCmd

/-- The ghost statement of line `k` in the context `Γ`. -/
def Lines.stmt (L : Lines) {F Δ : GCtx} (ns : List String) (k : Nat) {Γ₀ : Ctx}
    (reads : Option (List ((p : PrimTy) × Val C Γ₀ p))) (Γ : Ctx) :
    PlaceM ((Δ' : GCtx) × List String × GhostStmt (Read C Γ) F Δ Δ') := do
  let some reads := reads
    | throw (some k, "a runtime read that is not one value: the elaborator evaluates it in steps")
  let some cmd := L.cmds[k]? | throw (some k, "internal: no such line")
  if h : Γ₀ = Γ then
    (cmd.elab ⟨L.fields, ns, h ▸ reads⟩).mapError (some k, ·)
  else throw (some k, "internal: the line is marked in another context")

/-- The ghost statements that open an outline, before what `k` places. -/
def Skel.ghosts (L : Lines) {F : GCtx} {Γ Γ' : Ctx} {P : Prog C Γ Γ'}
    (k : (Δ : GCtx) → List String → Skel C → PlaceM (Placed F Δ P)) :
    Skel C → (Δ : GCtx) → List String → PlaceM (Placed F Δ P)
  | .ghost n _ reads rest, _, ns => do
    let ⟨Δ₁, ns₁, s⟩ ← L.stmt ns n reads Γ
    let ⟨Δ', g, h⟩ ← rest.ghosts L k Δ₁ ns₁
    pure ⟨Δ', .ghost s g, by rw [GProg.erase]; exact h⟩
  | sk, Δ, ns => k Δ ns sk

mutual

/-- A statement with the ghost lines of its bodies placed. -/
def Stmt.place (L : Lines) {F : GCtx} {Γ Γ' : Ctx} (Δ : GCtx) (ns : List String) :
    (s : Stmt C Γ Γ') → Skel C → PlaceM {g : GStmt C F Γ Δ Γ' // g.erase = s}
  | .ite c t e, .body a (.body b .nil) => do
    let ⟨_, t', ht⟩ ← Prog.place L Δ ns t a
    let ⟨_, e', he⟩ ← Prog.place L Δ ns e b
    pure ⟨.ite c t' e', by rw [GStmt.erase, ht, he]⟩
  | .loop a c b, .body x .nil => do
    let ⟨_, b', h⟩ ← Prog.place L Δ ns b x
    pure ⟨.loop a c b', by rw [GStmt.erase, h]⟩
  | .block b, .body x .nil => do
    let ⟨_, b', h⟩ ← Prog.place L Δ ns b x
    pure ⟨.block b', by rw [GStmt.erase, h]⟩
  | .call f args ret b, .body x .nil => do
    let ⟨_, b', h⟩ ← Prog.place L [] [] b x
    pure ⟨.call f args ret b', by rw [GStmt.erase, h]⟩
  | .callReceiver f args r b op, .body x .nil => do
    let ⟨_, b', h⟩ ← Prog.place L [] [] b x
    pure ⟨.callReceiver f args r b' op, by rw [GStmt.erase, h]⟩
  | .callReceiverPush f args r b c v, .body x (.body y .nil) => do
    let ⟨_, b', h⟩ ← Prog.place L [] [] b x
    let ⟨_, c', h'⟩ ← Prog.place L Δ ns c y
    pure ⟨.callReceiverPush f args r b' c' v, by rw [GStmt.erase, h, h']⟩
  | .tryCall c rets ok err code pnc other sargs sb self,
      .body x (.body y (.body z (.body u (.body v .nil)))) => do
    let ⟨_, sb', h₀⟩ ← Prog.place L [] [] sb x
    let ⟨_, ok', h₁⟩ ← Prog.place L Δ ns ok y
    let ⟨_, err', h₂⟩ ← Prog.place L Δ ns err z
    let ⟨_, pnc', h₃⟩ ← Prog.place L Δ ns pnc u
    let ⟨_, other', h₄⟩ ← Prog.place L Δ ns other v
    pure ⟨.tryCall c rets ok' err' code pnc' other' sargs sb' self,
      by rw [GStmt.erase, h₀, h₁, h₂, h₃, h₄]⟩
  | .catchData c rets sargs sb self kind x b, .body y .nil => do
    let ⟨_, b', h⟩ ← Prog.place L Δ ns b y
    pure ⟨.catchData c rets sargs sb self kind x b', by rw [GStmt.erase, h]⟩
  | s, _ => throw (none, s!"`{stmtTag s}` cannot carry ghost code")

/-- **The ghost lines placed** in the program `P`, along the outline of `P`
with their markers in it.  A statement with none in it stays `GStmt.code`. -/
def Prog.place (L : Lines) {F : GCtx} {Γ Γ' : Ctx} (Δ : GCtx) (ns : List String) :
    (P : Prog C Γ Γ') → Skel C → PlaceM (Placed F Δ P)
  | .nil, sk => sk.ghosts L (fun
      | Δ, _, .nil => pure ⟨Δ, .nil, by rw [GProg.erase]⟩
      | _, _, .refused k m _ => throw (k, m)
      | _, _, _ => throw (none, noPlace)) Δ ns
  | .cons s P, sk => sk.ghosts L (fun
      | Δ, ns, .code tag bs rest => do
        if tag != stmtTag s then throw (none, noPlace)
        let ⟨s', h⟩ ← if bs.carries then Stmt.place L Δ ns s bs
          else pure ⟨.code s, by rw [GStmt.erase]⟩
        let ⟨Δ', P', h'⟩ ← Prog.place L Δ ns P rest
        pure ⟨Δ', .stmt s' P', by rw [GProg.erase, h, h']⟩
      | _, _, .refused k m _ => throw (k, m)
      | _, _, _ => throw (none, noPlace)) Δ ns

end

end

end Solidity.GhostSpec
