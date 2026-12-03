import Solidity.Correctness.Elab.CallBodyCut

/-! Operational cut obligations for packed and string encoding. No concrete
rank or stability of the complete elaborator is asserted. -/
namespace Solidity.ElabAgree.Packed
open Solidity Semantics

/-- A fixed producer plan separates unchanged effects from recursive statements. -/
inductive Plan (C : Contract) : Type → Type 1 where
  | pure {β : Type} (a : β) : Plan C β
  | effect {β γ : Type} (x : ElabM γ) (next : γ → Plan C β) : Plan C β
  | stmt {β : Type} (s : RawStmt) (next : SProg C → Plan C β) : Plan C β

/-- Sequence producer computations without executing a recursive callback. -/
def Plan.bind {C : Contract} {β γ : Type} (p : Plan C β) (f : β → Plan C γ) : Plan C γ :=
  match p with
  | .pure a => f a
  | .effect x next => .effect x (fun a => (next a).bind f)
  | .stmt s next => .stmt s (fun a => (next a).bind f)

instance {C : Contract} : Monad (Plan C) where
  pure := .pure
  bind := Plan.bind

instance {C : Contract} : MonadLift ElabM (Plan C) where
  monadLift x := .effect x .pure

/-- Interpret the fixed plan with the actual statement entry. -/
def run {C : Contract} (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    {β : Type} : Plan C β → ElabM β
  | .pure a => pure a
  | .effect x next => x >>= fun a => run k (next a)
  | .stmt s next => k (.stmt s) >>= fun a => run k (next a)

@[simp] theorem run_pure {C : Contract} (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    {β : Type} (a : β) : run k (pure a : Plan C β) = pure a := rfl

@[simp] theorem run_lift {C : Contract} (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    {β : Type} (x : ElabM β) : run k (liftM x : Plan C β) = x := by
  simp [monadLift, run, bind_pure]

@[simp] theorem run_bind {C : Contract} (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    {β γ : Type} (p : Plan C β) (f : β → Plan C γ) :
    run k (p >>= f) = (run k p >>= fun a => run k (f a)) := by
  change run k (Plan.bind p f) = _
  induction p with
  | pure a => simp only [Plan.bind, run, pure_bind]
  | effect x next ih => simp only [Plan.bind, run, bind_assoc]; congr 1; funext a; exact ih a
  | stmt s next ih => simp only [Plan.bind, run, bind_assoc]; congr 1; funext a; exact ih a

/-- Only reached requests impose decreases. An effect or request that fails
has no continuation obligation; successful outputs retain both state layers. -/
def Below {C : Contract} {α : Type} [WellFoundedRelation α]
    (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) {β : Type}
    (p : Plan C β) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  match p with
  | .pure _ => True
  | .effect x next => ∀ a st' memo', x sc st memo = .ok ((a, st'), memo') →
      Below μ level k (next a) sc st' memo'
  | .stmt s next => WellFoundedRelation.rel (μ (.stmt s) sc) level ∧
      ∀ a st' memo', k (.stmt s) sc st memo = .ok ((a, st'), memo') →
        Below μ level k (next a) sc st' memo'

/-- Strict decreases at actual requests suffice for equality of the complete run. -/
theorem cut_run {C : Contract} {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) {β : Type}
    (p : Plan C β) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (h : Below μ level k p sc st memo) :
    run (ElabV2.cut μ level k) p sc st memo = run k p sc st memo := by
  induction p generalizing sc st memo with
  | pure a => rfl
  | effect x next ih =>
    change (do let ((a, st'), memo') ← x sc st memo
               run (ElabV2.cut μ level k) (next a) sc st' memo') =
           (do let ((a, st'), memo') ← x sc st memo
               run k (next a) sc st' memo')
    cases hr : x sc st memo with
    | error err => rfl
    | ok v =>
      rcases v with ⟨⟨a, st'⟩, memo'⟩
      exact ih a sc st' memo' (h a st' memo' hr)
  | stmt s next ih =>
    change WellFoundedRelation.rel (μ (.stmt s) sc) level ∧ _ at h
    change (do let ((a, st'), memo') ← ElabV2.cut μ level k (.stmt s) sc st memo
               run (ElabV2.cut μ level k) (next a) sc st' memo') =
           (do let ((a, st'), memo') ← k (.stmt s) sc st memo
               run k (next a) sc st' memo')
    simp only [ElabV2.cut, if_pos h.1, ReaderT.run]
    cases hr : k (.stmt s) sc st memo with
    | error err => rfl
    | ok v =>
      rcases v with ⟨⟨a, st'⟩, memo'⟩
      exact ih a sc st' memo' (h.2 a st' memo' hr)

/-- The actual ordered statement traversal used by encoding. -/
def stmts (C : Contract) : List RawStmt → Plan C (SProg C)
  | [] => pure []
  | s :: ss => do
    let P ← Plan.stmt s Plan.pure
    let Q ← stmts C ss
    pure (P ++ Q)

@[simp] theorem run_stmts (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (ss : List RawStmt) :
    run k (stmts C ss) = elabStmtsPWith C (fun s => k (.stmt s)) ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [stmts, run, elabStmtsPWith, ih]


@[simp] theorem run_forIn {C : Contract}
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) {β γ : Type}
    (xs : List β) (init : γ) (f : β → γ → Plan C (ForInStep γ)) :
    run k (forIn xs init f) = forIn xs init (fun a b => run k (f a b)) := by
  induction xs generalizing init with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forIn_cons, run_bind]
    congr 1
    funext step
    cases step <;> simp [ih]

variable (C : Contract) [FreshNames]

/-- Byte materialization retains the production memory-name fast path. -/
def memBytes (a : RawExpr) : Plan C (SProg C × String) := do
  if let .name x := a then
    if let .ok (.mpath ..) := synth C (← nctx) a then return ([], x)
  let x := toString (← freshCapture "mv")
  pure (← stmts C [.declMemory (.named "bytes") x (some a)], x)

/-- The byte plan is the unchanged production materialization helper. -/
@[simp] theorem run_memBytes
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (a : RawExpr) :
    run k (memBytes C a) = abiMemBytesWith C (fun s => k (.stmt s)) a := by
  unfold memBytes abiMemBytesWith
  split <;> simp only [run_bind, run_lift, run_pure, run_stmts, pure_bind]
  congr 1
  funext Γ
  split <;> simp_all only [run_bind, run_lift, run_pure, run_stmts, pure_bind]

/-- The fixed packed/string producer, with only recursive statement requests
represented explicitly. All kind inference and generated-body effects are unchanged. -/
def encode (strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr := none) : Plan C (SProg C × RawExpr) := do
  let abiMemBytes := memBytes C
  let elabStmtsP := stmts C
  let abiKind := fun a => (liftM (Solidity.abiKind C a) : Plan C AbiKind)
  let mut P : SProg C := []
  let base : Nat := if sel.isSome then 4 else 0
  let selW : Option String ← match sel with
    | none => pure none
    | some e => match e.litVal? with
      | some v => pure (some ("#" ++ toString v.toNat))
      | none => do
        let w := toString (← freshCapture "se")
        P := P ++ (← elabStmtsP [.decl (.named "uint") w (some e)])
        pure (some w)
  let mut parts : List (AbiKind × String × String × Option (List Nat) × RawExpr) := []
  for (a, mark) in args.zip marks do
    let k ← match mark with
      | some k => pure k
      | none => abiKind a
    if strs && k != .dyn then liftM (throw "string.concat takes `string`s" : ElabM Unit)
    match k, a.bytesLit? with
    | .dyn, some bs => parts := parts ++ [(k, "", "", some bs, a)]
    | .dyn, none =>
      let (Q, x) ← abiMemBytes a
      let L := toString (← freshCapture "se")
      let R ← elabStmtsP [.decl (.named "uint") L (some (.field (.name x) "length"))]
      P := P ++ Q ++ R
      parts := parts ++ [(k, x, L, none, a)]
    | .arr _, _ =>
      let L := toString (← freshCapture "se")
      P := P ++ (← elabStmtsP [.decl (.named "uint") L (some (.field a "length"))])
      parts := parts ++ [(k, "", L, none, a)]
    | .fixed .., _ => parts := parts ++ [(k, "", "", none, a)]
    | .tuple _, _ =>
      liftM (throw s!"{a.toStr}: abi.encodePacked of a struct (solc refuses it)" : ElabM Unit)
      parts := parts ++ [(k, "", "", none, a)]
    | _, _ =>
      let Γn ← nctx
      let lit : Option Nat := match a with
        | .field b g => enumLit? C Γn b g
        | _ => none
      match lit.orElse fun _ => k.litWord? a with
      | some v => parts := parts ++ [(k, "#" ++ toString v, "", none, a)]
      | none =>
        let w := toString (← freshCapture "se")
        P := P ++ (← elabStmtsP [.decl (.named "uint") w (some (k.word a))])
        parts := parts ++ [(k, w, "", none, a)]
  let r := toString (← freshCapture "mv")
  let tot := toString (← freshCapture "se")
  let _head := (parts.map fun (k, _) => k.headWords).sum
  let len (L : String) (lit : Option (List Nat)) : RawExpr :=
    match lit with
    | some bs => .num bs.length
    | none => .name L
  let _pad : RawExpr → RawExpr
    | .num m => .num ((m + 31) / 32 * 32)
    | e => abiPad e
  let words (L : String) : RawExpr := .binop .mul (.num 32) (.name L)
  let total : RawExpr := parts.foldl (fun acc (k, _, L, lit, _) =>
      match k with
      | .dyn =>
        .binop .add acc (len L lit)
      | .arr _ => .binop .add acc (words L)
      | .tuple _ => acc
      | _ => acc.addN k.packedWidth)
    (.num (base))
  let mut S : List RawStmt := [.decl (.named "uint") tot (some total),
    .declMemory (.named "bytes") r (some (.newArr (.named "bytes") (.name tot)))]
  let o := toString (← freshCapture "se")
  S := S ++ [.decl (.named "uint") o (some (.num (0)))]
  if let some w := selW then S := S ++ abiWrite r (.num 0) w 4
  let atO (k : Nat) : RawExpr := (RawExpr.name o).addN (base + k)
  let bytesAt (p : RawExpr) (x L : String) (lit : Option (List Nat)) : ElabM (List RawStmt) := do
    match lit with
    | some bs =>
      pure (bs.zipIdx.filterMap fun (b, j) =>
        if b == 0 then none else some (.assign (.index (.name r) (p.addN j)) (.num b)))
    | none => pure (abiCopy r x (toString (← freshCapture "se")) L p)
  let wordAt (p : RawExpr) (k : AbiKind) (e : RawExpr) : ElabM (List RawStmt) := do
    let w := toString (← freshCapture "se")
    pure (.decl (.named "uint") w (some (k.word e)) :: abiEncodeStaticE r p k (.name w))
  let elemsAt (p : RawExpr) (k : AbiKind) (x : RawExpr) (L : String) : ElabM (List RawStmt) := do
    let j := toString (← freshCapture "se")
    let body ← wordAt (.binop .add p (words j)) k (.index x (.name j))
    pure [.decl (.named "uint") j (some (.num 0)),
      .whileLoop {} (.binop .lt (.name j) (.name L))
        (body ++ [.assign (.name j) (.binop .add (.name j) (.num 1))])]
  let mut hpos := 0
  for (k, x, L, lit, a) in parts do
    match k with
    | .dyn =>
      S := S ++ (← bytesAt (atO 0) x L lit) ++
        [.assign (.name o) (.binop .add (.name o) (len L lit))]
    | .arr ek =>
      S := S ++ (← elemsAt (atO 0) ek a L) ++
        [.assign (.name o) (.binop .add (.name o) (words L))]
    | .fixed ek n =>
      for j in [0:n] do S := S ++ (← wordAt (atO (32 * j)) ek (.index a (.num j)))
      S := S ++ [.assign (.name o) ((RawExpr.name o).addN (32 * n))]
    | _ =>
      S := S ++ abiWrite r (atO 0) x k.packedWidth ++
        [.assign (.name o) ((RawExpr.name o).addN k.packedWidth)]
    hpos := hpos + 32 * k.headWords
  pure (P ++ (← elabStmtsP S), .name r)


omit [FreshNames] in
private theorem bind_eq {β γ : Type} {x y : ElabM β} {f g : β → ElabM γ}
    (hx : x = y) (hf : ∀ a, f a = g a) : (x >>= f) = (y >>= g) := by
  rw [hx]
  congr 1
  funext a
  exact hf a

omit [FreshNames] in
private theorem loop_eq {β γ : Type} (xs : List β) (init : γ)
    {f g : β → γ → ElabM (ForInStep γ)} (h : ∀ a b, f a b = g a b) :
    forIn xs init f = forIn xs init g := by
  congr 1
  funext a b
  exact h a b

attribute [local irreducible] abiMemBytesWith elabStmtsPWith abiKind nctx freshCapture

/-- The plan interprets to the original encoder at `std=false`. -/
theorem run_encode
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr) :
    run k (encode C strs args marks sel) =
      abiEncodeWith C (callBodyRec C k) false strs args marks sel := by
  unfold encode abiEncodeWith
  extract_lets B S K P base parts len pad words hpos finish B' S' K' len' pad' finish' start
  have hB (a : RawExpr) : B' a = abiMemBytesWith C (fun s => k (.stmt s)) a := rfl
  have hS (ss : List RawStmt) : S' ss = elabStmtsPWith C (fun s => k (.stmt s)) ss := rfl
  have hlen : len' = len := rfl
  have hf (P : SProg C) (selW : Option String) : run k (finish P selW) = finish' P selW := by
    dsimp -zeta only [finish, finish']
    simp -zeta only [run_bind, run_forIn]
    congr 1
    · congr 1
      funext a acc
      rcases a with ⟨a, mark⟩
      extract_lets P0 ps0 arg arg'
      have ha : ∀ P ps kind, run k (arg P ps kind) = arg' P ps kind := by
        intro P ps kind
        dsimp -zeta only [arg, arg']
        extract_lets body body'
        have hb : ∀ P ps u, run k (body P ps u) = body' P ps u := by
          intro P ps u
          dsimp only [body, body']
          repeat' first
            | with_reducible rfl
            | simp only [*, run_bind, run_lift, run_pure, run_stmts, run_memBytes,
                B, S, pure_bind, Bool.not_false, ↓reduceIte]
            | split
            | (with_reducible apply bind_congr; intro)
        split <;> simp only [run_bind, run_lift, run_pure, pure_bind, hb]
      cases mark <;> simp only [run_bind, run_lift, run_pure, pure_bind, ha, K, K']
    · funext acc
      repeat' first
        | with_reducible rfl
        | simp only [*, run_bind, run_lift, run_pure, run_forIn, run_stmts,
            S, pure_bind, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
            Std.Range.forIn_eq_forIn_range']
        | split
        | (intro)
        | (with_reducible apply bind_eq)
        | (apply loop_eq; intros)
  dsimp only [start]
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  repeat' first
    | with_reducible rfl
    | simp only [*, run_bind, run_lift, run_pure, run_stmts, S, pure_bind]
    | split
    | (with_reducible apply bind_congr; intro)

/-- Complete production packed/string run agreement from strict decreases only
at the plan's actually reached statement requests, including failing requests.
No global rank, totality, or agreement with an external EVM is claimed. -/
theorem abiEncodePacked_cut_run {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (h : Below μ level k (encode C strs args marks sel) sc st memo) :
    abiEncodeWith C (callBodyRec C (ElabV2.cut μ level k)) false strs args marks sel sc st memo =
      abiEncodeWith C (callBodyRec C k) false strs args marks sel sc st memo := by
  rw [← run_encode, ← run_encode]
  exact cut_run μ level k _ sc st memo h

end Solidity.ElabAgree.Packed
