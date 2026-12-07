import Solidity.Correctness.Lowering.Total.Decode.Calls

/-! Full resolved-domain mode annotation for `Solidity.Goals.lowerLoopsCorrect`.
Paths follow the typed expression, not runtime order or raw syntax: pair slots
are 0/1, conditional slots 0/1/2, and argument lists have head 0/tail 1.
Conversions retain their own child slot. Raw provenance remains separate. -/
namespace Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
open Source Source.EM
open Solidity.Roadmap (Address Word Bytes Event Outcome Pipeline Strategy Fixed Move)
variable {E : Source.Env}
/-- Checkedness at each structural typed-expression path. -/
abbrev Mode := List Nat → Bool
/-- Descend a structural slot independently of evaluation order. -/
def Mode.child (m : Mode) (i : Nat) : Mode := fun path => m (i :: path)
/-- Assemble a node without imposing its mode on any structural child. -/
def Mode.node (checked : Bool) (children : Nat → Mode) : Mode | [] => checked | i :: path => children i path
theorem Mode.node_root (b : Bool) (cs : Nat → Mode) : Mode.node b cs [] = b := rfl
theorem Mode.child_node (b : Bool) (cs : Nat → Mode) (i : Nat) : (Mode.node b cs).child i = cs i := rfl
private theorem child_const (b : Bool) (i : Nat) : Mode.child (fun _ => b) i = (fun _ => b) := rfl
/-- Reuse the unchanged intrinsic tree: every resolved constructor is admitted. -/
structure Expr (E : Source.Env) (Γ : Source.RCtx) (τ : Source.STy) where
  term : Source.RExpr E Γ τ
  mode : Mode
/-- A typed view of every structural slot, including helper containers and lvalues. -/
inductive Term (E : Source.Env) (Γ : Source.RCtx) where
  | expr {τ} : RExpr E Γ τ → Term E Γ
  | args {τs} : RArgs E Γ τs → Term E Γ
  | convArgs {τs} : RConvArgs E Γ τs → Term E Γ
  | lval {τ} : RLVal E Γ τ → Term E Γ
/-- Actual structural edges. Conversion-argument conversions remain helper operations. -/
def Term.parts {Γ} : Term E Γ → List (Term E Γ)
  | .expr e => match e with
    | .const .. | .bytesLit .. | .addressLit .. | .bool .. | .str .. | .local ..
      | .state .. | .this .. | .compareConst .. | .magic .. => []
    | .tuple es | .builtin _ es _ | .abiEncode _ es => [.args es]
    | .conv a _ | .convExplicit a _ | .unary _ a | .length a _ | .payable a
      | .balance a | .member a _ _ | .abiDecode a _ _ | .newArray _ a _ => [.expr a]
    | .incDec _ _ l | .delete l => [.lval l]
    | .binary _ a b | .compare _ a b | .shiftLike _ a b _ | .indexArray a b _
      | .indexMapping a b | .indexBytes a b _ | .transfer a b | .send a b => [.expr a, .expr b]
    | .cond c a b | .slice c _ a _ b _ _ => [.expr c, .expr a, .expr b]
    | .assign l a | .compound _ l a _ | .assignCopy l a _ => [.lval l, .expr a]
    | .call _ _ es | .structNew _ es | .inlineArray es _ => [.convArgs es]
    | .extCall a _ _ v es => [.expr a, .expr v, .convArgs es]
  | .args .nil | .convArgs .nil => []
  | .args (.cons e es) => [.expr e, .args es]
  | .convArgs (.cons e _ es) => [.expr e, .convArgs es]
  | .lval l => match l with
    | .local .. | .state .. => []
    | .indexArray a _ i _ | .indexMapping a i | .indexBytes a _ i _ => [.expr a, .expr i]
    | .member a _ _ _ => [.expr a]
/-- Query the actual term; an absent or out-of-range path never fabricates a child. -/
def Term.at {Γ} (root : Term E Γ) : List Nat → Option (Term E Γ)
  | [] => some root
  | i :: path => root.parts[i]? >>= fun child => child.at path
/-- Nested occurrence queries concatenate structural paths. -/
theorem Term.at_append {Γ} (root : Term E Γ) (p q : List Nat) :
    root.at (p ++ q) = root.at p >>= fun child => child.at q := by
  induction p generalizing root with
  | nil => rfl
  | cons i p ih => simp only [List.cons_append, Term.at]; cases root.parts[i]? <;> simp_all
/-- A subtree retains all of its own descendant modes, independent of its parent. -/
def Mode.at (m : Mode) (path : List Nat) : Mode := fun suffix => m (path ++ suffix)
/-- Install an entire child mode at a structural path, retaining every sibling branch.
This constructs mode data only; an actual occurrence is still required for placement. -/
def Mode.replace (m : Mode) (path : List Nat) (subtree : Mode) : Mode :=
  match path with
  | [] => subtree
  | i :: rest => Mode.node (m []) fun j =>
      if j = i then (m.child i).replace rest subtree else m.child j
/-- The selected suffix is exactly the supplied complete mode, including all descendants. -/
theorem Mode.replace_at (m : Mode) (path : List Nat) (subtree : Mode) :
    (m.replace path subtree).at path = subtree := by
  induction path generalizing m with
  | nil => rfl
  | cons i rest ih =>
    funext suffix
    simpa [Mode.replace, Mode.at, Mode.node] using congrFun (ih (m.child i)) suffix
/-- Installing below a child leaves the current node flag unchanged. -/
theorem Mode.replace_root (m : Mode) (i : Nat) (path : List Nat) (subtree : Mode) :
    m.replace (i :: path) subtree [] = m [] := rfl
/-- A different immediate branch retains its entire mode, not merely its root flag. -/
theorem Mode.replace_child_ne (m : Mode) (i j : Nat) (path : List Nat) (subtree : Mode)
    (different : j ≠ i) : (m.replace (i :: path) subtree).child j = m.child j := by
  funext suffix
  simp [Mode.replace, Mode.child, Mode.node, different]
/-- Installation below a shared prefix is exactly local installation in that suffix mode. -/
theorem Mode.replace_at_prefix (m : Mode) (stem path : List Nat) (subtree : Mode) :
    (m.replace (stem ++ path) subtree).at stem = (m.at stem).replace path subtree := by
  induction stem generalizing m with
  | nil => rfl
  | cons i rest ih =>
    funext suffix
    simpa [Mode.replace, Mode.at, Mode.node] using congrFun (ih (m.child i)) suffix
/-- Divergent branches below any common stem retain complete modes independently.
No claim is made for overlapping paths or for existence of a typed occurrence. -/
theorem Mode.replace_at_diverge (m : Mode) (stem left right : List Nat)
    (i j : Nat) (subtree : Mode) (different : j ≠ i) :
    (m.replace (stem ++ i :: left) subtree).at (stem ++ j :: right) =
      m.at (stem ++ j :: right) := by
  induction stem generalizing m with
  | nil =>
    exact congrArg (fun mode => mode.at right) (Mode.replace_child_ne m i j left subtree different)
  | cons k rest ih =>
    funext suffix
    simpa [Mode.replace, Mode.at, Mode.node] using congrFun (ih (m.child k)) suffix
/-- Query an expression occurrence through any helper containers without losing its index. -/
def Expr.at {Γ τ} (root : Expr E Γ τ) (path : List Nat) : Option (Σ σ, Expr E Γ σ) := do
  match ← (Term.expr root.term).at path with
  | .expr e => some ⟨_, ⟨e, root.mode.at path⟩⟩
  | _ => none
/-- Replace only the written expression root's flag, retaining the intrinsic term and
all descendant modes. Dynamic initializer/callee delegation is still the evaluator's boundary. -/
def Expr.withRootMode {Γ τ} (root : Expr E Γ τ) (checked : Bool) : Expr E Γ τ :=
  ⟨root.term, Mode.node checked root.mode.child⟩
/-- Complete helper and expression child modes survive independently of the new root flag. -/
theorem Expr.withRootMode_child {Γ τ} (root : Expr E Γ τ) (checked : Bool) (i : Nat) :
    (root.withRootMode checked).mode.child i = root.mode.child i := rfl
/-- Every non-root expression query retains the exact indexed child and its full mode. -/
theorem Expr.withRootMode_at {Γ τ} (root : Expr E Γ τ) (checked : Bool) (i : Nat) (path : List Nat) :
    (root.withRootMode checked).at (i :: path) = root.at (i :: path) := rfl
/-- A successful expression query composes through arbitrary helper/conversion paths.
The successful prefix is essential: a helper endpoint is not itself an expression. -/
theorem Expr.at_after {Γ τ σ} {root : Expr E Γ τ} {child : Expr E Γ σ}
    {p : List Nat} (occurrence : root.at p = some ⟨σ, child⟩) (q : List Nat) :
    root.at (p ++ q) = child.at q := by
  unfold Expr.at at occurrence ⊢
  rw [Term.at_append]
  cases h : (Term.expr root.term).at p with
  | none => simp [h] at occurrence
  | some t =>
    cases t <;> simp only [h, Option.bind_some] at occurrence
    case expr e =>
      cases Option.some.inj occurrence
      have modes : root.mode.at (p ++ q) = (root.mode.at p).at q := by
        funext suffix; exact congrArg root.mode (List.append_assoc p q suffix)
      rw [modes]; rfl
    all_goals contradiction
/-- An actual expression occurrence retains its entire mode suffix, not only its root flag. -/
theorem Expr.mode_at_of_at {Γ τ σ} {root : Expr E Γ τ} {child : Expr E Γ σ}
    {path : List Nat} (occurrence : root.at path = some ⟨σ, child⟩) :
    root.mode.at path = child.mode := by
  unfold Expr.at at occurrence
  cases h : (Term.expr root.term).at path with
  | none => simp [h] at occurrence
  | some t =>
    cases t <;> simp only [h, Option.bind_some] at occurrence
    case expr e => cases Option.some.inj occurrence; rfl
    all_goals contradiction
/-- Reannotation preserves an actual intrinsic occurrence and selects the new complete suffix mode. -/
theorem Expr.at_reannotate {Γ τ σ} {root : Expr E Γ τ} {child : Expr E Γ σ}
    {path : List Nat} (occurrence : root.at path = some ⟨σ, child⟩) (m : Mode) :
    (Expr.mk root.term m).at path = some ⟨σ, Expr.mk child.term (m.at path)⟩ := by
  unfold Expr.at at occurrence ⊢
  cases h : (Term.expr root.term).at path with
  | none => simp [h] at occurrence
  | some t =>
    cases t <;> simp only [h, Option.bind_some] at occurrence
    case expr e => cases Option.some.inj occurrence; simp only [h, Option.bind_some]; rfl
    all_goals contradiction
/-- A real inserted conversion keeps its own inherited mode and the complete child annotation. -/
def Expr.convert {Γ σ τ} (checked : Bool) (a : Expr E Γ σ) (h : Conv E.isBase E.mapFree σ τ) : Expr E Γ τ :=
  ⟨.conv a.term h, Mode.node checked (fun _ => a.mode)⟩
/-- Assemble only the parent operator mode; both child subtrees keep their own modes. -/
def Expr.binary {Γ τ} (op : Source.BinOp) (checked : Bool) (a b : Expr E Γ τ) : Expr E Γ τ :=
  ⟨.binary op a.term b.term, Mode.node checked (fun i => if i = 0 then a.mode else b.mode)⟩
theorem Expr.convert_child {Γ σ τ} (checked : Bool) (a : Expr E Γ σ) (h : Conv E.isBase E.mapFree σ τ) :
    (a.convert checked h).at [0] = some ⟨σ, a⟩ := rfl
theorem Expr.binary_left {Γ τ} (op : Source.BinOp) (checked : Bool) (a b : Expr E Γ τ) :
    (Expr.binary op checked a b).at [0] = some ⟨τ, a⟩ := rfl
theorem Expr.binary_right {Γ τ} (op : Source.BinOp) (checked : Bool) (a b : Expr E Γ τ) :
    (Expr.binary op checked a b).at [1] = some ⟨τ, b⟩ := rfl
/-- Power and shifts retain the amount's own type and mode, without a synthetic conversion. -/
def Expr.shiftLike {Γ τ σ} (op : Source.BinOp) (checked : Bool) (a : Expr E Γ τ)
    (b : Expr E Γ σ) (amount : σ.isAmount = true) : Expr E Γ τ :=
  ⟨.shiftLike op a.term b.term amount, Mode.node checked (fun i => if i = 0 then a.mode else b.mode)⟩
theorem Expr.shiftLike_left {Γ τ σ} (op : Source.BinOp) (checked : Bool) (a : Expr E Γ τ)
    (b : Expr E Γ σ) (amount : σ.isAmount = true) : (Expr.shiftLike op checked a b amount).at [0] = some ⟨τ, a⟩ := rfl
theorem Expr.shiftLike_right {Γ τ σ} (op : Source.BinOp) (checked : Bool) (a : Expr E Γ τ)
    (b : Expr E Γ σ) (amount : σ.isAmount = true) : (Expr.shiftLike op checked a b amount).at [1] = some ⟨σ, b⟩ := rfl
/-- Conditional construction retains all three annotations without claiming both branches execute. -/
def Expr.conditional {Γ τ} (checked : Bool) (c : Expr E Γ .bool) (a b : Expr E Γ τ) : Expr E Γ τ :=
  ⟨.cond c.term a.term b.term, Mode.node checked (fun i => if i = 0 then c.mode else if i = 1 then a.mode else b.mode)⟩
theorem Expr.conditional_test {Γ τ} (checked : Bool) (c : Expr E Γ .bool) (a b : Expr E Γ τ) :
    (Expr.conditional checked c a b).at [0] = some ⟨.bool, c⟩ := rfl
theorem Expr.conditional_yes {Γ τ} (checked : Bool) (c : Expr E Γ .bool) (a b : Expr E Γ τ) :
    (Expr.conditional checked c a b).at [1] = some ⟨τ, a⟩ := rfl
theorem Expr.conditional_no {Γ τ} (checked : Bool) (c : Expr E Γ .bool) (a b : Expr E Γ τ) :
    (Expr.conditional checked c a b).at [2] = some ⟨τ, b⟩ := rfl
/-- Intrinsic ordinary arguments retain each expression's full mode subtree. -/
structure Args (E : Source.Env) (Γ : Source.RCtx) (τs : List Source.STy) where
  term : RArgs E Γ τs
  mode : Mode
/-- Helper roots have no operational flag; only their actual expression descendants do. -/
def Args.nil {Γ} : Args E Γ [] := ⟨.nil, fun _ => true⟩
def Args.cons {Γ τ τs} (a : Expr E Γ τ) (rest : Args E Γ τs) : Args E Γ (τ :: τs) :=
  ⟨.cons a.term rest.term, Mode.node false (fun i => if i = 0 then a.mode else rest.mode)⟩
/-- Query an expression through the real argument-list spine, retaining all suffix modes. -/
def Args.at {Γ τs} (args : Args E Γ τs) (path : List Nat) : Option (Σ τ, Expr E Γ τ) := do
  match ← (Term.args args.term).at path with
  | .expr e => some ⟨_, ⟨e, args.mode.at path⟩⟩
  | _ => none
theorem Args.cons_head {Γ τ τs} (a : Expr E Γ τ) (rest : Args E Γ τs) :
    (Args.cons a rest).at [0] = some ⟨τ, a⟩ := rfl
/-- Actual argument conversion preserves every expression occurrence and its path.
Conversion evidence stays in the helper; it never creates an expression-level conversion node. -/
theorem Term.convert_occurrence {Γ σs ps τ} (args : RArgs E Γ σs)
    (fit : argsFit E.isBase E.mapFree σs ps = true) (path : List Nat) (e : RExpr E Γ τ) :
    (Term.convArgs (args.convert ps fit)).at path = some (.expr e) ↔
      (Term.args args).at path = some (.expr e) := by
  cases args with
  | nil =>
    cases ps with
    | nil => cases path <;> simp [Term.at, Term.parts, RArgs.convert]
    | cons p ps => simp [argsFit] at fit
  | cons a rest =>
    cases ps with
    | nil => simp [argsFit] at fit
    | cons p ps =>
      cases path with
      | nil => simp [Term.at, RArgs.convert]
      | cons i path =>
        cases i with
        | zero => rfl
        | succ i =>
          cases i with
          | zero => exact Term.convert_occurrence rest _ path e
          | succ i => rfl
termination_by structural args
/-- Converted arguments keep helper conversions separate from their expression children. -/
structure ConvArgs (E : Source.Env) (Γ : Source.RCtx) (τs : List Source.STy) where
  term : RConvArgs E Γ τs
  mode : Mode
def ConvArgs.nil {Γ} : ConvArgs E Γ [] := ⟨.nil, fun _ => true⟩
def ConvArgs.cons {Γ σ τ τs} (a : Expr E Γ σ)
    (implicit : σ.implicit E.isBase E.mapFree τ = true) (rest : ConvArgs E Γ τs) : ConvArgs E Γ (τ :: τs) :=
  ⟨.cons a.term implicit rest.term, Mode.node false (fun i => if i = 0 then a.mode else rest.mode)⟩
def ConvArgs.at {Γ τs} (args : ConvArgs E Γ τs) (path : List Nat) : Option (Σ τ, Expr E Γ τ) := do
  match ← (Term.convArgs args.term).at path with
  | .expr e => some ⟨_, ⟨e, args.mode.at path⟩⟩
  | _ => none
theorem ConvArgs.cons_head {Γ σ τ τs} (a : Expr E Γ σ)
    (implicit : σ.implicit E.isBase E.mapFree τ = true) (rest : ConvArgs E Γ τs) :
    (ConvArgs.cons a implicit rest).at [0] = some ⟨σ, a⟩ := rfl
/-- Actual list conversion preserves the complete mode, including every expression suffix. -/
def Args.convert {Γ σs} (args : Args E Γ σs) (ps : List STy)
    (fit : argsFit E.isBase E.mapFree σs ps = true) : ConvArgs E Γ ps :=
  ⟨args.term.convert ps fit, args.mode⟩
theorem Args.convert_at {Γ σs} (args : Args E Γ σs) (ps : List STy)
    (fit : argsFit E.isBase E.mapFree σs ps = true) (path : List Nat) :
    (args.convert ps fit).at path = args.at path := by
  have occurrence := fun {τ} (e : RExpr E Γ τ) => Term.convert_occurrence args.term fit path e
  unfold ConvArgs.at Args.at Args.convert
  cases hc : (Term.convArgs (args.term.convert ps fit)).at path with
  | none =>
    cases ha : (Term.args args.term).at path with
    | none => rfl
    | some t =>
      cases t <;> simp_all
      exact occurrence _ rfl HEq.rfl
  | some t =>
    cases t with
    | expr e =>
      have ha := (occurrence e).mp hc
      simp [ha]
    | args es =>
      cases ha : (Term.args args.term).at path with
      | none => rfl
      | some t =>
        cases t <;> simp_all
        exact occurrence _ rfl HEq.rfl
    | convArgs es =>
      cases ha : (Term.args args.term).at path with
      | none => rfl
      | some t =>
        cases t <;> simp_all
        exact occurrence _ rfl HEq.rfl
    | lval l =>
      cases ha : (Term.args args.term).at path with
      | none => rfl
      | some t =>
        cases t <;> simp_all
        exact occurrence _ rfl HEq.rfl
/-- Builtins embed the actual argument container, not a flat list of raw child paths. -/
def Expr.builtin {Γ σs τ} (checked : Bool) (b : Builtin) (args : Args E Γ σs)
    (h : b.callTy E.isBase E.mapFree σs = some τ) : Expr E Γ τ :=
  ⟨.builtin b args.term h, Mode.node checked (fun _ => args.mode)⟩
theorem Expr.builtin_head {Γ σ σs τ} (checked : Bool) (b : Builtin)
    (a : Expr E Γ σ) (rest : Args E Γ σs) (h : b.callTy E.isBase E.mapFree (σ :: σs) = some τ) :
    (Expr.builtin checked b (Args.cons a rest) h).at [0,0] = some ⟨σ, a⟩ := rfl
/-- A concrete local child link, not an assumption of successful global decomposition. -/
structure ChildLink {Γ τ σ} (root : Expr E Γ τ) (child : Expr E Γ σ) where
  path : List Nat
  occurrence : root.at path = some ⟨σ, child⟩
/-- Compose real typed occurrences without imposing any raw-syntax correspondence. -/
def ChildLink.compose {Γ τ σ ρ} {root : Expr E Γ τ} {child : Expr E Γ σ}
    {grandchild : Expr E Γ ρ} (outer : ChildLink root child) (inner : ChildLink child grandchild) :
    ChildLink root grandchild where
  path := outer.path ++ inner.path
  occurrence := (Expr.at_after outer.occurrence inner.path).trans inner.occurrence
/-- Reannotate elsewhere while retaining the complete mode at this actual child.
The premise is subtree equality, not merely equality of the child's root flag. -/
def ChildLink.reannotate {Γ τ σ} {root : Expr E Γ τ} {child : Expr E Γ σ}
    (link : ChildLink root child) (m : Mode) (same : m.at link.path = child.mode) :
    ChildLink (Expr.mk root.term m) child where
  path := link.path
  occurrence := by
    have agree := same.trans (Expr.mode_at_of_at link.occurrence).symm
    unfold Expr.at
    dsimp only
    rw [agree]
    exact link.occurrence
/-- Install a new complete mode at an actual child occurrence, retaining its intrinsic term.
Changing operational flags may change evaluation; no semantic invariance is asserted. -/
def ChildLink.replaceMode {Γ τ σ} {root : Expr E Γ τ} {child : Expr E Γ σ}
    (link : ChildLink root child) (m : Mode) :
    ChildLink (Expr.mk root.term (root.mode.replace link.path m)) (Expr.mk child.term m) where
  path := link.path
  occurrence := by
    rw [Expr.at_reannotate link.occurrence, Mode.replace_at]
/-- Changing the parent flag retains an established non-root child in full.
The nonempty-path guard is essential: a root query would return the changed annotation. -/
def ChildLink.withRootMode {Γ τ σ} {root : Expr E Γ τ} {child : Expr E Γ σ}
    (link : ChildLink root child) (checked : Bool) (nonroot : link.path ≠ []) :
    ChildLink (root.withRootMode checked) child where
  path := link.path
  occurrence := by
    cases h : link.path with
    | nil => exact False.elim (nonroot h)
    | cons i path =>
      rw [Expr.withRootMode_at]
      simpa only [h] using link.occurrence
mutual
def evalE (G : Glob E) (F : Fr) (n : Nat) (m : Mode) {Γ : RCtx} {τ : STy} (e : RExpr E Γ τ) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) : EM E Γ (RVal E.layout τ) :=
  match n with
  | 0 => halt .timeout
  | n + 1 =>
  let F := { F with checked := m [] }; let run : EM E Γ (RVal E.layout τ) :=
    match e with
    | leaf@(.const ..) | leaf@(.bytesLit ..) | leaf@(.addressLit ..) | leaf@(.bool ..) | leaf@(.str ..)
      | leaf@(.local ..) | leaf@(.state ..) | leaf@(.this ..) | leaf@(.compareConst ..) | leaf@(.magic ..) =>
      Source.evalE G F (n + 1) leaf plan calldataKnown
    | .tuple es => do return .tuple (← evalArgs (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) es)
    | .conv (τ := τ) a _ => do convRV F n τ (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) a)
    | .convExplicit (τ := τ) a _ => do convExplicitRV F n τ (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) a)
    | .unary op a => do let x ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) a); return .val (← lift (unaryVal F.checked op x))
    | .incDec inc pre l => do let loc ← evalLoc (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) l; let old ← readLoc F loc; let new ← lift (incDecVal F.checked inc old); writeLoc F n loc new; return .val (if pre then new else old)
    | .delete l => do deleteLoc F n (← evalLoc (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) l); return RVal.unit
    | .binary op a b => do
      if op = .and || op = .or then
        let x ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) a)
        match x.key with
        | some kx =>
          if (op = .and && kx = 0) || (op = .or && kx = 1) then return .val x
          else return .val (← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 1) b))
        | none => halt (.stuck "logical operand")
      else
        let (x, y) ← evalPair (plan := plan) (calldataKnown := calldataKnown) G F n m a b; return .val (← lift (binVal F.checked op (← getV x) (← getV y)))
    | .compare op a b => do let (x, y) ← evalPair (plan := plan) (calldataKnown := calldataKnown) G F n m a b; return .val (.bool (← lift (cmpVal op (← getV x) (← getV y))))
    | .shiftLike op a b _ => do let (x, k) ← evalPair (plan := plan) (calldataKnown := calldataKnown) G F n m a b; return .val (← lift (shiftVal F.checked op (← lift k.amount) (← getV x)))
    | .cond c a b => do
      match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) c) with
      | .bool true => evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 1) a
      | _ => evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 2) b
    | .assign l rhs => do let v ← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 1) rhs; let loc ← evalLoc (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) l; let x ← getV v; writeLoc F n loc x; return .val x
    | .compound (τ := τ) op l rhs _ => do
      let v ← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 1) rhs; let loc ← evalLoc (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) l; let old ← readLoc F loc
      let new ← match op.kind? with
        | some .shift =>
          lift (shiftVal F.checked (if op = .shl then .shl else if op = .sar then .sar else .shr) (← lift v.amount) old)
        | _ => do
          let y ← getV (← convRV F n τ v)
          lift (binVal F.checked (AssignOp.binOp op) old y)
      writeLoc F n loc new; return .val new
    | .indexArray (τ := τ) a i _ => do let av ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) a); let k ← indexNat (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 1) i); let loc ← indexLoc F av k; return .val (← readLoc F loc)
    | .indexMapping (τv := τv) a k => do
      match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) a) with
      | .storRef _ p =>
        let s ← keyStep F n (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 1) k); return .val (← readLoc F (Source.Loc.stor (τ := τv) (p.go s)))
      | _ => halt (.stuck "mapping not in storage")
    | .indexBytes a i _ => do
      let av ← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) a; let k ← indexNat (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 1) i)
      match av with
      | .val (.fixedBytes bs _) =>
        match bs[k]? with
        | some b => return .val (Val.fixedBytes (n := 1) (h := by decide) [b] rfl)
        | none => lift (panic .index)
      | .val (.memRef _ addr) => return .val (← readLoc F (Source.Loc.memByte addr k))
      | .val (.storRef _ p) =>
        if k < (← readLen F p) then return .val (← readAt F (p.go (.index k)) (.fixedBytes 1 (by decide)))
        else lift (panic .index)
      | .val (.cdRef _ off len) => return .val (← lift (cdByte F off len k))
      | _ => halt (.stuck "byte index")
    | .length (ρ := ρ) a _ => do
      let k ← lengthOf F (← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) a))
      match ρ with
      | .int t => return .val (intWrap t k)
      | _ => halt (.stuck "length type")
    | .payable a => do
      match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) a) with
      | .address x | .contract x => return .val (.address x)
      | _ => halt (.stuck "payable")
    | .call (rs := rs) d _ args => do let vs ← evalConvArgs (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) args; let (r, _) ← sub (L0 E) (callInternal (plan := plan) (calldataKnown := calldataKnown) G F n d vs rs); return r
    | .balance a => do
      match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) a) with
      | .address x =>
        let s ← st
        let w := match (s.ex.world.accounts x).code with
          | some _ => Monetary.wordView (s.ex.world.accounts x).balance
          | none => G.fixed.ledger G.balance0 s.events x
        return .val (intWrap IntTy.u256 w.val)
    | .builtin (τ := τ) b args _ => evalBuiltin (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) b args τ
    | .member (τ := τ) a i _ => do
      match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) a) with
      | .storRef _ p => return .val (← readLoc F (Source.Loc.stor (τ := τ) (p.go (.field i))))
      | .memRef _ addr => return .val (← readLoc F (Source.Loc.mem (τ := τ) addr i))
      | _ => halt (.stuck "member of calldata")
    | .structNew (dn := dn) _ args => do let vs ← evalConvArgs (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) args; let fs ← fieldsOf vs (E.layout.fields dn); return .val (← allocRef (Data.struct (l := .memory) (d := dn) fs))
    | .extCall (rs := rs) target d _ value args => do
      let a ← match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) target) with
        | .contract x => pure x
      let v ← match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 1) value) with
        | .int x _ => pure x
      let vs ← evalConvArgs (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 2) args; let ps := match d.fnSig E with | some (ps, _) => ps | none => []; let input := G.selector (sigOf E.layout d.name ps) ++ (← encodeVals F n false vs.toR)
      if (← instanceAt G a).isNone && !G.hasCode (← st).events a then halt (.revert [])
      let (out, _) ← sub (L0 E) (callAddr (plan := plan) G F n a ⟨v.toNat % 2 ^ 256, Nat.mod_lt _ (by decide)⟩ input
        (d.fnMut == some .view || d.fnMut == some .pure))
      extReturn rs out
    | .transfer a v => do
      match ← pay (plan := plan) (calldataKnown := calldataKnown) G F n m a v with
      | .success _ => return RVal.unit
      | .revert d => halt (.revert d)
    | .send a v => do
      match ← pay (plan := plan) (calldataKnown := calldataKnown) G F n m a v with
      | .success _ => return .val (.bool true)
      | .revert _ => return .val (.bool false)
    | .abiEncode k args => do
      let vs ← evalArgs (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) args
      let data ← match k, vs with
        | .encode, vs => encodeVals F n false vs
        | .encodePacked, vs => encodeVals F n true vs
        | .encodeWithSelector, .cons s vs => do let sel := (← getV (← convRV F n (.fixedBytes 4 (by decide)) s)).bytesOf; pure (sel ++ (← encodeVals F n false vs))
        | .encodeWithSignature, .cons s vs => do let sig ← bytesOfRV F n s; pure ((wordBytes (G.fixed.hash sig)).take 4 ++ (← encodeVals F n false vs))
        | _, _ => halt (.stuck "abi arguments")
      return .val (← allocRef (Data.bytes (l := .memory) data))
    | .assignCopy (τ := τ) l rhs _ => do
      let v ← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 1) rhs
      match ← evalLoc (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) l with
      | .stor p =>
        copyInto F n τ p v
        return .val (← storRef τ p)
      | _ => halt (.stuck "copy target")
    | .abiDecode (τs := τs) data _ _ => do let v ← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) data; abiDecodeData (← bytesOfRV F n v) τs
    | .inlineArray args _ => do let vs ← evalConvArgs (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) args; return .val (← allocRef (inlineData vs))
    | .newArray (τ := τ) _ len _ => do
      let k ← indexNat (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) len)
      if 2 ^ 64 ≤ k then lift (panic .alloc)
      else return .val (← allocRef (← lift (newData τ k)))
    | .slice a _ s _ e _ toEnd => do let av ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) a); let si ← indexNat (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 1) s); let ei ← indexNat (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 2) e); return .val (← lift (sliceR av si ei toEnd))
  withLibraryCalldata calldataKnown τ run
termination_by structural n
def evalPair (G : Glob E) (F : Fr) (n : Nat) (m : Mode) {Γ : RCtx} {σ τ : STy} (a : RExpr E Γ σ) (b : RExpr E Γ τ) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) : EM E Γ (RVal E.layout σ × RVal E.layout τ) :=
  match n with
  | 0 => halt .timeout
  | n + 1 =>
    match G.pipeline with
    | .legacy => do let y ← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 1) b; let x ← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) a; pure (x, y)
    | .viaIR => do let x ← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) a; let y ← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 1) b; pure (x, y)
termination_by structural n
def evalArgs (G : Glob E) (F : Fr) (n : Nat) (m : Mode) {Γ : RCtx} {τs : List STy} (es : RArgs E Γ τs) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) : EM E Γ (RVals E.layout τs) :=
  match n, es with
  | 0, _ => halt .timeout
  | n + 1, .nil => pure .nil
  | n + 1, .cons e es => do let v ← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) e; pure (.cons v (← evalArgs (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 1) es))
termination_by structural n
def evalConvArgs (G : Glob E) (F : Fr) (n : Nat) (m : Mode) {Γ : RCtx} {τs : List STy} (es : RConvArgs E Γ τs) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) : EM E Γ (Vals E.layout τs) :=
  match n, es with
  | 0, _ => halt .timeout
  | n + 1, .nil => pure .nil
  | n + 1, .cons (τ := τ) e _ es => do let v ← getV (← convRV F n τ (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) e)); pure (.cons v (← evalConvArgs (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 1) es))
termination_by structural n
def evalLoc (G : Glob E) (F : Fr) (n : Nat) (m : Mode) {Γ : RCtx} {τ : STy} (l : RLVal E Γ τ) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) : EM E Γ (Source.Loc E.layout Γ τ) :=
  match n with
  | 0 => halt .timeout
  | n + 1 =>
    match l with
    | .local i => pure (.local i)
    | .state d _ _ => pure (.stor d.path)
    | .indexArray a _ i _ => do let av ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) a); let k ← indexNat (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 1) i); indexLoc F av k
    | .indexMapping a k => do
      match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) a) with
      | .storRef _ p => pure (.stor (p.go (← keyStep F n (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 1) k))))
      | _ => halt (.stuck "mapping not in storage")
    | .indexBytes a _ i _ => do
      let av ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) a); let k ← indexNat (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 1) i)
      match av with
      | .memRef _ addr => pure (.memByte addr k)
      | .storRef _ p =>
        if k < (← readLen F p) then pure (.stor (p.go (.index k))) else lift (panic .index)
      | _ => halt (.stuck "byte index")
    | .member a _ i _ => do
      match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) a) with
      | .storRef _ p => pure (.stor (p.go (.field i)))
      | .memRef _ addr => pure (.mem addr i)
      | _ => halt (.stuck "member")
termination_by structural n
def evalBuiltin (G : Glob E) (F : Fr) (n : Nat) (m : Mode) {Γ : RCtx} {σs : List STy} (b : Builtin)
    (args : RArgs E Γ σs) (τ : STy) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) : EM E Γ (RVal E.layout τ) :=
  match n with
  | 0 => halt .timeout
  | n + 1 => do
    let vs ← if (b = .addmod || b = .mulmod) && G.pipeline = .legacy then evalArgsRev (plan := plan) (calldataKnown := calldataKnown) G F n m args
      else evalArgs (plan := plan) (calldataKnown := calldataKnown) G F n m args
    let res : EM E Γ (RVal E.layout τ) := do if h : τ = .tuple [] then return h ▸ RVal.unit else halt (.stuck "builtin result")
    let none' : EM E Γ (RVal E.layout τ) := halt (.stuck "builtin")
    let hashArg : EM E Γ Bytes := match vs with | .cons x _ => do bytesOfRV F n (← convRV F n (.bytes .memory) x) | .nil => halt (.stuck "builtin")
    match b with
    | .require => match vs with
      | .cons c rest => do
        match ← getV c with
        | .bool true => res
        | _ =>
          match rest with
          | .cons m _ => halt (.revert (errorData (← bytesOfRV F n m)))
          | _ => halt (.revert [])
      | .nil => none'
    | .assert => match vs with
      | .cons c _ => do
        match ← getV c with
        | .bool true => res
        | _ => lift (panic .assert)
      | .nil => none'
    | .revert => match vs with
      | .nil => halt (.revert [])
      | .cons m _ => halt (.revert (errorData (← bytesOfRV F n m)))
    | .keccak256 => do ret32 τ (wordBytes (G.fixed.hash (← hashArg)))
    | .sha256 => do ret32 τ ((G.fixed.evm.precompile .sha256 (← hashArg)).getD [])
    | .ripemd160 => do ret32 τ (((G.fixed.evm.precompile .ripemd160 (← hashArg)).getD []).drop 12)
    | .addmod | .mulmod => match vs with | .nil => none' | .cons x r1 => match r1 with | .nil => none' | .cons y r2 => match r2 with | .nil => none' | .cons k _ => do
        let u := fun {σ : STy} (v : RVal E.layout σ) => do match ← getV (← convRV F n (.int IntTy.u256) v) with | .int i _ => pure i
        let (a, c, m) ← match G.pipeline with
          | .legacy => do let m ← u k; let c ← u y; let a ← u x; pure (a, c, m)
          | .viaIR => do let a ← u x; let c ← u y; let m ← u k; pure (a, c, m)
        if m = 0 then lift (panic .divZero)
        else
          let r := if b = .addmod then (a + c) % m else (a * c) % m
          match τ with | .int t => return .val (intWrap t r) | _ => halt (.stuck "addmod type")
    | .ecrecover => match vs with | .nil => none' | .cons h r1 => match r1 with | .nil => none' | .cons v r2 => match r2 with | .nil => none' | .cons r r3 => match r3 with | .nil => none' | .cons s _ => do
        let w := fun {σ : STy} (x : RVal E.layout σ) (ρ : STy) => do match (← getV (← convRV F n ρ x)).word with | some w => pure (wordBytes w) | none => halt (.stuck "ecrecover argument")
        let input := (← w h STy.bytes32) ++ (← w v (.int IntTy.u8)) ++ (← w r STy.bytes32) ++ (← w s STy.bytes32); let out := (G.fixed.evm.precompile .ecrecover input).getD []
        match τ with | .address _ => return .val (.address ⟨beValue out % 2 ^ 160, Nat.mod_lt _ (by decide)⟩) | _ => halt (.stuck "ecrecover type")
    | _ => none'
termination_by structural n
def evalArgsRev (G : Glob E) (F : Fr) (n : Nat) (m : Mode) {Γ : RCtx} {τs : List STy} (es : RArgs E Γ τs) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) : EM E Γ (RVals E.layout τs) :=
  match n, es with
  | 0, _ => halt .timeout
  | n + 1, .nil => pure .nil
  | n + 1, .cons e es => do let vs ← evalArgsRev (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 1) es; pure (.cons (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) e) vs)
termination_by structural n
def pay (G : Glob E) (F : Fr) (n : Nat) (m : Mode) {Γ : RCtx} (a : RExpr E Γ (.address true))
    (v : RExpr E Γ (.int IntTy.u256)) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) : EM E Γ Outcome :=
  match n with
  | 0 => halt .timeout
  | n + 1 => do
    let x ← match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 0) a) with | .address x => pure x
    let w ← match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n (m.child 1) v) with | .int i _ => pure i
    let (out, _) ← sub (L0 E) (callAddr (plan := plan) G F n x ⟨w.toNat % 2 ^ 256, Nat.mod_lt _ (by decide)⟩ [] false); pure out
termination_by structural n
end
private theorem guard_idem {Γ α} (known : Bool) (τ : STy) (run : EM E Γ α) :
    withLibraryCalldata known τ (withLibraryCalldata known τ run) = withLibraryCalldata known τ run := by
  cases known <;> simp only [withLibraryCalldata] <;> split <;> rfl
/-- Pair decomposition from the two immediate child computations at the actual helper fuel.
These local equations include all failures/state; neither is a parent correspondence premise. -/
theorem evalPair_children {Γ σ τ} (G : Glob E) (F : Fr) (n : Nat) (m : Mode)
    (a : RExpr E Γ σ) (b : RExpr E Γ τ) (p : FailureExecution.RuntimePlan) (known : Bool)
    (x : EM E Γ (RVal E.layout σ)) (y : EM E Γ (RVal E.layout τ))
    (ha : evalE G F n (m.child 0) a p known = x) (hb : evalE G F n (m.child 1) b p known = y) :
    evalPair G F (n + 1) m a b p known =
      (match G.pipeline with | .legacy => do let b ← y; let a ← x; pure (a, b)
                             | .viaIR => do let a ← x; let b ← y; pure (a, b)) := by
  unfold evalPair; rw [ha, hb]
/-- Same-horizon comparison with each unchanged Source expression helper. -/
structure Agreement (E : Source.Env) (n : Nat) : Prop where
  expr : ∀ (G : Glob E) (F : Fr) {Γ τ} (e : RExpr E Γ τ) (p : FailureExecution.RuntimePlan) (cd : Bool), evalE G F n (fun _ => F.checked) e p cd = Source.evalE G F n e p cd
  pair : ∀ (G : Glob E) (F : Fr) {Γ σ τ} (a : RExpr E Γ σ) (b : RExpr E Γ τ) (p : FailureExecution.RuntimePlan) (cd : Bool), evalPair G F n (fun _ => F.checked) a b p cd = Source.evalPair G F n a b p cd
  args : ∀ (G : Glob E) (F : Fr) {Γ τs} (es : RArgs E Γ τs) (p : FailureExecution.RuntimePlan) (cd : Bool), evalArgs G F n (fun _ => F.checked) es p cd = Source.evalArgs G F n es p cd
  convArgs : ∀ (G : Glob E) (F : Fr) {Γ τs} (es : RConvArgs E Γ τs) (p : FailureExecution.RuntimePlan) (cd : Bool), evalConvArgs G F n (fun _ => F.checked) es p cd = Source.evalConvArgs G F n es p cd
  loc : ∀ (G : Glob E) (F : Fr) {Γ τ} (l : RLVal E Γ τ) (p : FailureExecution.RuntimePlan) (cd : Bool), evalLoc G F n (fun _ => F.checked) l p cd = Source.evalLoc G F n l p cd
  builtin : ∀ (G : Glob E) (F : Fr) {Γ σs} (b : Builtin) (args : RArgs E Γ σs) (τ : STy) (p : FailureExecution.RuntimePlan) (cd : Bool), evalBuiltin G F n (fun _ => F.checked) b args τ p cd = Source.evalBuiltin G F n b args τ p cd
  rev : ∀ (G : Glob E) (F : Fr) {Γ τs} (es : RArgs E Γ τs) (p : FailureExecution.RuntimePlan) (cd : Bool), evalArgsRev G F n (fun _ => F.checked) es p cd = Source.evalArgsRev G F n es p cd
  payment : ∀ (G : Glob E) (F : Fr) {Γ} (a : RExpr E Γ (.address true)) (v : RExpr E Γ (.int IntTy.u256)) (p : FailureExecution.RuntimePlan) (cd : Bool), pay G F n (fun _ => F.checked) a v p cd = Source.pay G F n a v p cd
/-- Proved by fuel induction, without an evaluator-faithfulness hypothesis. -/
theorem agreement (n : Nat) : Agreement E n := by
  induction n with
  | zero => constructor <;> intros <;> rfl
  | succ n ih =>
    constructor
    · intro G F Γ τ e p cd
      cases e <;> simp only [evalE, Source.evalE, child_const, ih.expr, ih.pair, ih.args,
        ih.convArgs, ih.loc, ih.builtin, ih.payment, guard_idem] <;> rfl
    · intros; unfold evalPair Source.evalPair; simp only [child_const, ih.expr] <;> rfl
    · intro G F Γ τs es p cd; cases es <;> simp only [evalArgs, Source.evalArgs, child_const, ih.expr, ih.args] <;> rfl
    · intro G F Γ τs es p cd; cases es <;> simp only [evalConvArgs, Source.evalConvArgs, child_const, ih.expr, ih.convArgs] <;> rfl
    · intros; unfold evalLoc Source.evalLoc; simp only [child_const, ih.expr] <;> rfl
    · intros; unfold evalBuiltin Source.evalBuiltin; simp only [ih.args, ih.rev] <;> rfl
    · intro G F Γ τs es p cd; cases es <;> simp only [evalArgsRev, Source.evalArgsRev, child_const, ih.expr, ih.rev] <;> rfl
    · intros; unfold pay Source.pay; simp only [child_const, ih.expr] <;> rfl
/-- Expression entry uses its own annotation even when its caller changes checkedness. -/
theorem evalE_checked {Γ τ} (G : Glob E) (F : Fr) (b : Bool) (n : Nat) (m : Mode) (e : RExpr E Γ τ) (p : FailureExecution.RuntimePlan) (known : Bool) : evalE G {F with checked := b} n m e p known = evalE G F n m e p known := by cases n <;> rfl
abbrev Expr.erase {Γ τ} (a : Expr E Γ τ) : RExpr E Γ τ := a.term
/-- Evaluate the annotated tree, including state, failures and resource parameters. -/
def Expr.eval {Γ τ} (a : Expr E Γ τ) (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (plan : Source.FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) :
    Source.EM E Γ (Source.RVal E.layout τ) := evalE G F n a.mode a.erase plan calldataKnown
/-- Evaluate the actual argument container in either Source order, with no wrapper fuel. -/
def Args.eval {Γ τs} (args : Args E Γ τs) (G : Glob E) (F : Fr) (n : Nat)
    (p : FailureExecution.RuntimePlan) (known reverse : Bool) : EM E Γ (RVals E.layout τs) :=
  if reverse then evalArgsRev G F n args.mode args.term p known else evalArgs G F n args.mode args.term p known
/-- List recursion consumes its real helper step and preserves the returned head/tail shape. -/
theorem Args.eval_cons {Γ τ τs} (G : Glob E) (F : Fr) (n : Nat) (a : Expr E Γ τ)
    (rest : Args E Γ τs) (p : FailureExecution.RuntimePlan) (known reverse : Bool) :
    (Args.cons a rest).eval G F (n + 1) p known reverse =
      (if reverse then do let vs ← rest.eval G F n p known true; let v ← a.eval G F n p known; pure (.cons v vs)
       else do let v ← a.eval G F n p known; let vs ← rest.eval G F n p known false; pure (.cons v vs)) := by
  cases reverse <;> rfl
/-- Inherit the frame mode on the exact argument tree without changing helper fuel. -/
def Args.inherit {Γ τs} (checked : Bool) (args : RArgs E Γ τs) : Args E Γ τs := ⟨args, fun _ => checked⟩
theorem Args.eval_inherit {Γ τs} (G : Glob E) (F : Fr) (n : Nat) (args : RArgs E Γ τs)
    (p : FailureExecution.RuntimePlan) (known reverse : Bool) :
    (Args.inherit F.checked args).eval G F n p known reverse =
      (if reverse then Source.evalArgsRev G F n args p known else Source.evalArgs G F n args p known) := by
  cases reverse
  · exact (agreement n).args G F args p known
  · exact (agreement n).rev G F args p known
/-- Converted argument evaluation uses the original helper frame and horizon. -/
def ConvArgs.eval {Γ τs} (args : ConvArgs E Γ τs) (G : Glob E) (F : Fr) (n : Nat)
    (p : FailureExecution.RuntimePlan) (known : Bool) : EM E Γ (Vals E.layout τs) :=
  evalConvArgs G F n args.mode args.term p known
theorem ConvArgs.eval_cons {Γ σ τ τs} (G : Glob E) (F : Fr) (n : Nat) (a : Expr E Γ σ)
    (implicit : σ.implicit E.isBase E.mapFree τ = true) (rest : ConvArgs E Γ τs)
    (p : FailureExecution.RuntimePlan) (known : Bool) :
    (ConvArgs.cons a implicit rest).eval G F (n + 1) p known = (do
      let v ← getV (← convRV F n τ (← a.eval G F n p known))
      pure (.cons v (← rest.eval G F n p known))) := rfl
theorem ConvArgs.eval_inherit {Γ τs} (G : Glob E) (F : Fr) (n : Nat) (args : RConvArgs E Γ τs)
    (p : FailureExecution.RuntimePlan) (known : Bool) :
    (ConvArgs.mk args (fun _ => F.checked)).eval G F n p known =
      Source.evalConvArgs G F n args p known := (agreement n).convArgs G F args p known
/-- Preserve the builtin's own extra fuel layer, conversion/refusal behavior and pipeline order. -/
theorem Expr.eval_builtin {Γ σs τ} (G : Glob E) (F : Fr) (n : Nat) (checked : Bool)
    (b : Builtin) (args : Args E Γ σs) (h : b.callTy E.isBase E.mapFree σs = some τ)
    (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.builtin checked b args h).eval G F (n + 1) p known = withLibraryCalldata known τ
      (evalBuiltin G {F with checked := checked} n args.mode b args.term τ p known) := rfl
/-- Conversion uses the actual predecessor fuel and guard, without overriding its child. -/
theorem Expr.eval_convert {Γ σ τ} (G : Glob E) (F : Fr) (n : Nat) (checked : Bool)
    (a : Expr E Γ σ) (h : Conv E.isBase E.mapFree σ τ) (p : FailureExecution.RuntimePlan) (known : Bool) :
    (a.convert checked h).eval G F (n + 1) p known = withLibraryCalldata known τ
      (do convRV {F with checked := checked} n τ (← a.eval G F n p known)) := by
  simp only [Expr.eval, Expr.erase, Expr.convert, evalE, Mode.node_root, Mode.child_node, evalE_checked]
/-- Nonlogical binary composition preserves guard, helper fuel, extraction and pipeline order. -/
theorem Expr.eval_binary {Γ τ} (G : Glob E) (F : Fr) (n : Nat) (op : Source.BinOp)
    (nonlogical : (op = .and || op = .or) = false) (checked : Bool) (a b : Expr E Γ τ)
    (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.binary op checked a b).eval G F (n + 2) p known = withLibraryCalldata known τ (do
      let (x, y) ← match G.pipeline with
        | .legacy => do let y ← b.eval G F n p known; let x ← a.eval G F n p known; pure (x, y)
        | .viaIR => do let x ← a.eval G F n p known; let y ← b.eval G F n p known; pure (x, y)
      return .val (← lift (binVal checked op (← getV x) (← getV y)))) := by
  simp only [Expr.eval, Expr.erase, Expr.binary, evalE, nonlogical, Bool.false_eq_true, ↓reduceIte, Mode.node_root, evalPair, Mode.child_node, evalE_checked]; cases G.pipeline <;> simp [bind_assoc]
/-- Exact power/shift kernel order: evaluate the pair, extract the amount, then the base. -/
theorem Expr.eval_shiftLike {Γ τ σ} (G : Glob E) (F : Fr) (n : Nat) (op : Source.BinOp)
    (checked : Bool) (a : Expr E Γ τ) (b : Expr E Γ σ) (amount : σ.isAmount = true)
    (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.shiftLike op checked a b amount).eval G F (n + 2) p known = withLibraryCalldata known τ (do
      let (x, y) ← match G.pipeline with
        | .legacy => do let y ← b.eval G F n p known; let x ← a.eval G F n p known; pure (x, y)
        | .viaIR => do let x ← a.eval G F n p known; let y ← b.eval G F n p known; pure (x, y)
      return .val (← lift (shiftVal checked op (← lift y.amount) (← getV x)))) := by
  simp only [Expr.eval, Expr.erase, Expr.shiftLike, evalE, Mode.node_root, evalPair, Mode.child_node, evalE_checked]; cases G.pipeline <;> simp [bind_assoc]
/-- Conditional evaluation executes exactly the selected branch at the immediate predecessor fuel. -/
theorem Expr.eval_conditional {Γ τ} (G : Glob E) (F : Fr) (n : Nat) (checked : Bool)
    (c : Expr E Γ .bool) (a b : Expr E Γ τ) (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.conditional checked c a b).eval G F (n + 1) p known = withLibraryCalldata known τ (do
      match ← getV (← c.eval G F n p known) with
      | .bool true => a.eval G F n p known
      | _ => b.eval G F n p known) := by
  simp only [Expr.eval, Expr.erase, Expr.conditional, evalE, Mode.node_root, Mode.child_node, evalE_checked]; rfl
/-- Logical evaluation short-circuits without consuming the pair helper's extra fuel. -/
theorem Expr.eval_logical {Γ τ} (G : Glob E) (F : Fr) (n : Nat) (op : Source.BinOp)
    (logical : (op = .and || op = .or) = true) (checked : Bool) (a b : Expr E Γ τ)
    (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.binary op checked a b).eval G F (n + 1) p known = withLibraryCalldata known τ (do
      let x ← getV (← a.eval G F n p known)
      match x.key with
      | some k =>
        if (op = .and && k = 0) || (op = .or && k = 1) then pure (.val x)
        else do return .val (← getV (← b.eval G F n p known))
      | none => halt (.stuck "logical operand")) := by
  simp only [Expr.eval, Expr.erase, Expr.binary, evalE, Mode.node_root, Mode.child_node, logical, ↓reduceIte, evalE_checked]; rfl
/-- Inherit the frame mode without altering the intrinsic tree or its horizon. -/
def Expr.inherit {Γ τ} (checked : Bool) (e : RExpr E Γ τ) : Expr E Γ τ := ⟨e, fun _ => checked⟩
theorem Expr.erase_inherit {Γ τ} (b : Bool) (e : RExpr E Γ τ) : (Expr.inherit b e).erase = e := rfl
theorem Expr.eval_inherit {Γ τ} (G : Glob E) (F : Fr) (n : Nat) (e : RExpr E Γ τ) (p : FailureExecution.RuntimePlan) (known : Bool) : (Expr.inherit F.checked e).eval G F n p known = Source.evalE G F n e p known := (congrArg (fun (t : RExpr E Γ τ) => evalE G F n (fun _ => F.checked) t p known) (Expr.erase_inherit F.checked e)).trans ((agreement n).expr G F e p known)
/-- Local composition obligations at actual immediate slots, not a parent correspondence.
Helper containers retain their own evaluator and every horizon below the parent. -/
structure ChildEquations {Γ} (G : Glob E) (F : Fr) (root : Term E Γ) (fuel : Nat)
    (m m' : Mode) (p : FailureExecution.RuntimePlan) (known : Bool) : Prop where
  expr : ∀ {σ} (i : Nat) (a : RExpr E Γ σ) (k : Nat), root.parts[i]? = some (.expr a) → k < fuel →
    evalE G F k (m.child i) a p known = evalE G F k (m'.child i) a p known
  args : ∀ {σs} (i : Nat) (a : RArgs E Γ σs) (k : Nat), root.parts[i]? = some (.args a) → k < fuel →
    evalArgs G F k (m.child i) a p known = evalArgs G F k (m'.child i) a p known
  rev : ∀ {σs} (i : Nat) (a : RArgs E Γ σs) (k : Nat), root.parts[i]? = some (.args a) → k < fuel →
    evalArgsRev G F k (m.child i) a p known = evalArgsRev G F k (m'.child i) a p known
  convArgs : ∀ {σs} (i : Nat) (a : RConvArgs E Γ σs) (k : Nat), root.parts[i]? = some (.convArgs a) → k < fuel →
    evalConvArgs G F k (m.child i) a p known = evalConvArgs G F k (m'.child i) a p known
  loc : ∀ {σ} (i : Nat) (a : RLVal E Γ σ) (k : Nat), root.parts[i]? = some (.lval a) → k < fuel →
    evalLoc G F k (m.child i) a p known = evalLoc G F k (m'.child i) a p known
/-- Every resolved expression composes its real child computations with the same root mode.
This preserves the complete EM action, including dynamic Source delegation and failures. -/
theorem evalE_congr_children {Γ τ} (G : Glob E) (F : Fr) (n : Nat) (m m' : Mode)
    (e : RExpr E Γ τ) (p : FailureExecution.RuntimePlan) (known : Bool) (root : m [] = m' [])
    (children : ChildEquations G {F with checked := m []} (.expr e) n m m' p known) :
    evalE G F n m e p known = evalE G F n m' e p known := by
  cases n with
  | zero => rfl
  | succ n =>
    have he := @children.expr
    have ha := @children.args
    have hc := @children.convArgs
    have hl := @children.loc
    have pair {σ ρ} (a : RExpr E Γ σ) (b : RExpr E Γ ρ)
        (sa : (Term.expr e).parts[0]? = some (.expr a))
        (sb : (Term.expr e).parts[1]? = some (.expr b)) :
        evalPair G {F with checked := m []} n m a b p known =
          evalPair G {F with checked := m []} n m' a b p known := by
      cases n with
      | zero => rfl
      | succ k => simp only [evalPair, he 0 a k sa (by omega), he 1 b k sb (by omega)]
    have payment (a : RExpr E Γ (.address true)) (b : RExpr E Γ (.int IntTy.u256))
        (sa : (Term.expr e).parts[0]? = some (.expr a))
        (sb : (Term.expr e).parts[1]? = some (.expr b)) :
        pay G {F with checked := m []} n m a b p known =
          pay G {F with checked := m []} n m' a b p known := by
      cases n with
      | zero => rfl
      | succ k => simp only [pay, he 0 a k sa (by omega), he 1 b k sb (by omega)]
    have builtin {σs} (b : Builtin) (a : RArgs E Γ σs) (ρ : STy)
        (sa : (Term.expr e).parts[0]? = some (.args a)) :
        evalBuiltin G {F with checked := m []} n (m.child 0) b a ρ p known =
          evalBuiltin G {F with checked := m []} n (m'.child 0) b a ρ p known := by
      cases n with
      | zero => rfl
      | succ k => simp only [evalBuiltin, ha 0 a k sa (by omega), children.rev 0 a k sa (by omega)]
    cases e <;> (conv => lhs; rw [evalE]) <;> (conv => rhs; rw [evalE])
    all_goals simp (disch := simp [Term.parts]) only [← root, he, ha, hc, hl, pair, payment, builtin]
/-- Argument containers compose their actual head and tail, at all horizons including zero. -/
theorem evalArgs_congr_children {Γ τs} (G : Glob E) (F : Fr) (n : Nat) (m m' : Mode)
    (es : RArgs E Γ τs) (p : FailureExecution.RuntimePlan) (known : Bool)
    (children : ChildEquations G F (.args es) n m m' p known) :
    evalArgs G F n m es p known = evalArgs G F n m' es p known := by
  cases n with
  | zero => rfl
  | succ n =>
    have he := @children.expr; have ha := @children.args
    cases es <;> (conv => lhs; rw [evalArgs]) <;> (conv => rhs; rw [evalArgs])
    all_goals simp (disch := simp [Term.parts]) only [he, ha]
/-- Reverse argument evaluation preserves the returned list while composing tail before head. -/
theorem evalArgsRev_congr_children {Γ τs} (G : Glob E) (F : Fr) (n : Nat) (m m' : Mode)
    (es : RArgs E Γ τs) (p : FailureExecution.RuntimePlan) (known : Bool)
    (children : ChildEquations G F (.args es) n m m' p known) :
    evalArgsRev G F n m es p known = evalArgsRev G F n m' es p known := by
  cases n with
  | zero => rfl
  | succ n =>
    have he := @children.expr; have ha := @children.rev
    cases es <;> (conv => lhs; rw [evalArgsRev]) <;> (conv => rhs; rw [evalArgsRev])
    all_goals simp (disch := simp [Term.parts]) only [he, ha]
/-- Conversion-argument composition retains the actual conversion, frame, fuel and getV step. -/
theorem evalConvArgs_congr_children {Γ τs} (G : Glob E) (F : Fr) (n : Nat) (m m' : Mode)
    (es : RConvArgs E Γ τs) (p : FailureExecution.RuntimePlan) (known : Bool)
    (children : ChildEquations G F (.convArgs es) n m m' p known) :
    evalConvArgs G F n m es p known = evalConvArgs G F n m' es p known := by
  cases n with
  | zero => rfl
  | succ n =>
    have he := @children.expr; have ha := @children.convArgs
    cases es <;> (conv => lhs; rw [evalConvArgs]) <;> (conv => rhs; rw [evalConvArgs])
    all_goals simp (disch := simp [Term.parts]) only [he, ha]
/-- Every lvalue constructor composes expression children without changing its storage operations. -/
theorem evalLoc_congr_children {Γ τ} (G : Glob E) (F : Fr) (n : Nat) (m m' : Mode)
    (l : RLVal E Γ τ) (p : FailureExecution.RuntimePlan) (known : Bool)
    (children : ChildEquations G F (.lval l) n m m' p known) :
    evalLoc G F n m l p known = evalLoc G F n m' l p known := by
  cases n with
  | zero => rfl
  | succ n =>
    have he := @children.expr
    cases l <;> (conv => lhs; rw [evalLoc]) <;> (conv => rhs; rw [evalLoc])
    all_goals simp (disch := simp [Term.parts]) only [he]
/-- Only actual expression occurrences carry operational modes; helper roots have no flag. -/
def Term.ModesAgree {Γ} (root : Term E Γ) (m m' : Mode) : Prop :=
  ∀ (path : List Nat) {τ} (e : RExpr E Γ τ), root.at path = some (.expr e) → m path = m' path
/-- Agreement descends the actual slot, retaining the complete suffix-mode functions. -/
theorem Term.ModesAgree.child {Γ} {root child : Term E Γ} {m m' : Mode}
    (h : root.ModesAgree m m') {i : Nat} (slot : root.parts[i]? = some child) :
    child.ModesAgree (m.child i) (m'.child i) := by
  intro path τ e occurrence
  exact h (i :: path) e (by simp only [Term.at, slot, Option.bind_some]; exact occurrence)
/-- Agreement follows any actual query, including paths ending at helpers.
No expression flag is required at the helper endpoint itself. -/
theorem Term.ModesAgree.at {Γ} {root child : Term E Γ} {m m' : Mode}
    (h : root.ModesAgree m m') (path : List Nat) (found : root.at path = some child) :
    child.ModesAgree (m.at path) (m'.at path) := by
  intro suffix τ e occurrence
  exact h (path ++ suffix) e (by rw [Term.at_append, found]; exact occurrence)
/-- Local occurrence agreement suffices for replacing one actual subtree's mode.
Helper-root and nonexistent flags need not agree; every reached expression still must. -/
theorem Term.ModesAgree.replace {Γ} {root child : Term E Γ} (m subtree : Mode)
    (path : List Nat) (found : root.at path = some child)
    (agree : child.ModesAgree (m.at path) subtree) :
    root.ModesAgree m (m.replace path subtree) := by
  induction path generalizing root m with
  | nil =>
    cases found
    simpa only [Mode.at, List.nil_append, Mode.replace] using agree
  | cons i path ih =>
    cases slot : root.parts[i]? with
    | none => simp [Term.at, slot] at found
    | some next =>
      have nextFound : next.at path = some child := by simpa [Term.at, slot] using found
      have nextAgree := ih (m.child i) nextFound (by
        simpa only [Mode.at, Mode.child, List.cons_append] using agree)
      intro query τ e occurrence
      cases query with
      | nil => rfl
      | cons j suffix =>
        by_cases same : j = i
        · subst j
          have reached : next.at suffix = some (.expr e) := by
            simpa [Term.at, slot] using occurrence
          simpa only [Mode.replace, Mode.node, if_pos rfl, Mode.child] using
            nextAgree suffix e reached
        · simp only [Mode.replace, Mode.node, if_neg same, Mode.child]
/-- Actual helper conversion preserves precisely the expression occurrences that carry modes.
No expression-level conversion node or flag at a helper endpoint is introduced. -/
theorem Term.ModesAgree.convert_iff {Γ σs ps} (args : RArgs E Γ σs)
    (fit : argsFit E.isBase E.mapFree σs ps = true) (m m' : Mode) :
    (Term.convArgs (args.convert ps fit)).ModesAgree m m' ↔ (Term.args args).ModesAgree m m' := by
  constructor
  · intro agree path τ e found
    exact agree path e ((Term.convert_occurrence args fit path e).mpr found)
  · intro agree path τ e found
    exact agree path e ((Term.convert_occurrence args fit path e).mp found)
/-- The result type of a real expression/helper occurrence retains its intrinsic indices. -/
def Term.Result {Γ} : Term E Γ → Type
  | .expr (τ := τ) _ => RVal E.layout τ
  | .args (τs := τs) _ => RVals E.layout τs
  | .convArgs (τs := τs) _ => Vals E.layout τs
  | .lval (τ := τ) _ => Source.Loc E.layout Γ τ
/-- Evaluate an actual occurrence; reverse order applies only to ordinary argument containers. -/
def Term.eval {Γ} (root : Term E Γ) (G : Glob E) (F : Fr) (n : Nat) (m : Mode)
    (p : FailureExecution.RuntimePlan) (known reverse : Bool) : EM E Γ root.Result :=
  match root with
  | .expr e => evalE G F n m e p known
  | .args es => if reverse then evalArgsRev G F n m es p known else evalArgs G F n m es p known
  | .convArgs es => evalConvArgs G F n m es p known
  | .lval l => evalLoc G F n m l p known
/-- Tags at nonexistent paths cannot affect any expression or helper computation.
The premise is equality of flags at computed occurrences, not semantic correspondence. -/
theorem Term.eval_congr_modes (n : Nat) : ∀ {Γ} (root : Term E Γ) (G : Glob E) (F : Fr)
    (m m' : Mode) (p : FailureExecution.RuntimePlan) (known reverse : Bool),
    root.ModesAgree m m' → root.eval G F n m p known reverse = root.eval G F n m' p known reverse := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Γ root G F m m' p known reverse modes
    have children (frame : Fr) : ChildEquations G frame root n m m' p known := by
      constructor
      · intro σ i a k slot fuel
        exact ih k fuel (.expr a) G frame _ _ p known false (modes.child slot)
      · intro σs i a k slot fuel
        exact ih k fuel (.args a) G frame _ _ p known false (modes.child slot)
      · intro σs i a k slot fuel
        exact ih k fuel (.args a) G frame _ _ p known true (modes.child slot)
      · intro σs i a k slot fuel
        exact ih k fuel (.convArgs a) G frame _ _ p known false (modes.child slot)
      · intro σ i a k slot fuel
        exact ih k fuel (.lval a) G frame _ _ p known false (modes.child slot)
    cases root with
    | expr e => exact evalE_congr_children G F n m m' e p known (modes [] e rfl) (children _)
    | args es =>
      cases reverse
      · exact evalArgs_congr_children G F n m m' es p known (children F)
      · exact evalArgsRev_congr_children G F n m m' es p known (children F)
    | convArgs es => exact evalConvArgs_congr_children G F n m m' es p known (children F)
    | lval l => exact evalLoc_congr_children G F n m m' l p known (children F)
/-- Installing locally agreeing flags preserves the entire parent action at its real horizon.
This covers expression, argument and lvalue helpers without changing delegated frames. -/
theorem Term.eval_replace_modes {Γ} {root child : Term E Γ} (m subtree : Mode)
    (path : List Nat) (found : root.at path = some child)
    (agree : child.ModesAgree (m.at path) subtree)
    (G : Glob E) (F : Fr) (n : Nat) (p : FailureExecution.RuntimePlan) (known reverse : Bool) :
    root.eval G F n m p known reverse = root.eval G F n (m.replace path subtree) p known reverse :=
  Term.eval_congr_modes n root G F _ _ p known reverse (Term.ModesAgree.replace m subtree path found agree)
/-- A local complete-action equation composes through an actual structural path.
Every frame and helper direction is retained, at all horizons up to the parent fuel;
for a proper descendant no whole-parent equation is assumed. The child's flags may differ. -/
theorem Term.eval_replace_action {Γ} {root child : Term E Γ} (m subtree : Mode)
    (path : List Nat) (found : root.at path = some child)
    (G : Glob E) (F : Fr) (n : Nat) (p : FailureExecution.RuntimePlan) (known reverse : Bool)
    (localAction : ∀ frame k, k ≤ n → ∀ rev,
      child.eval G frame k (m.at path) p known rev = child.eval G frame k subtree p known rev) :
    root.eval G F n m p known reverse = root.eval G F n (m.replace path subtree) p known reverse := by
  induction path generalizing root m F n reverse with
  | nil =>
    cases found
    exact localAction F n (Nat.le_refl n) reverse
  | cons i path ih =>
    cases slot : root.parts[i]? with
    | none => simp [Term.at, slot] at found
    | some next =>
      have nextFound : next.at path = some child := by simpa [Term.at, slot] using found
      have actions (frame : Fr) (k : Nat) (fuel : k < n) (rev : Bool)
          (j : Nat) (part : Term E Γ) (atPart : root.parts[j]? = some part) :
          part.eval G frame k (m.child j) p known rev =
            part.eval G frame k ((m.replace (i :: path) subtree).child j) p known rev := by
        by_cases same : j = i
        · subst j
          have eqPart : part = next := by rw [slot] at atPart; exact (Option.some.inj atPart).symm
          subst part
          have installed := ih (m.child i) nextFound frame k rev (fun fr horizon bound direction =>
            localAction fr horizon (by omega) direction)
          simpa only [Mode.replace, Mode.child_node, if_pos rfl] using installed
        · rw [Mode.replace_child_ne m i j path subtree same]
      have children (frame : Fr) :
          ChildEquations G frame root n m (m.replace (i :: path) subtree) p known := by
        constructor
        · intro τ j a k atPart fuel; exact actions frame k fuel false j (.expr a) atPart
        · intro τs j a k atPart fuel; exact actions frame k fuel false j (.args a) atPart
        · intro τs j a k atPart fuel; exact actions frame k fuel true j (.args a) atPart
        · intro τs j a k atPart fuel; exact actions frame k fuel false j (.convArgs a) atPart
        · intro τ j a k atPart fuel; exact actions frame k fuel false j (.lval a) atPart
      cases root with
      | expr e => exact evalE_congr_children G F n m _ e p known rfl (children _)
      | args es =>
        cases reverse
        · exact evalArgs_congr_children G F n m _ es p known (children F)
        · exact evalArgsRev_congr_children G F n m _ es p known (children F)
      | convArgs es => exact evalConvArgs_congr_children G F n m _ es p known (children F)
      | lval l => exact evalLoc_congr_children G F n m _ l p known (children F)
/-- Lift an established expression child's bounded complete-action equation to its parent.
At the empty path this is the supplied equation itself; proper descendants compose through
all actual helpers, using the complete mode retained by the occurrence witness. -/
theorem ChildLink.eval_replace {Γ τ σ} {root : Expr E Γ τ} {child : Expr E Γ σ}
    (link : ChildLink root child) (m : Mode) (G : Glob E) (F : Fr) (n : Nat)
    (p : FailureExecution.RuntimePlan) (known : Bool)
    (localAction : ∀ frame k, k ≤ n →
      child.eval G frame k p known = (Expr.mk child.term m).eval G frame k p known) :
    root.eval G F n p known = (Expr.mk root.term (root.mode.replace link.path m)).eval G F n p known := by
  have found : (Term.expr root.term).at link.path = some (.expr child.term) := by
    have occurrence := link.occurrence
    unfold Expr.at at occurrence
    cases h : (Term.expr root.term).at link.path with
    | none => simp [h] at occurrence
    | some t =>
      cases t <;> simp only [h, Option.bind_some] at occurrence
      case expr e =>
        have aligned := congrArg (fun (a : Σ τ, Expr E Γ τ) => (Term.expr a.2.term : Term E Γ))
          (Option.some.inj occurrence)
        simpa only [h] using congrArg some aligned
      all_goals contradiction
  apply Term.eval_replace_action root.mode m link.path found G F n p known false
  intro frame k fuel reverse
  rw [Expr.mode_at_of_at link.occurrence]
  exact localAction frame k fuel
/-- A reached resolved constant discharges its complete local equation by computation.
All of its mode flags may change, without a child inference or success-only premise. -/
theorem ChildLink.eval_replace_const {Γ τ} {root : Expr E Γ τ} {q : Source.Q} {mode : Mode}
    (link : ChildLink root (Expr.mk (.const q) mode)) (m : Mode)
    (G : Glob E) (F : Fr) (n : Nat) (p : FailureExecution.RuntimePlan) (known : Bool) :
    root.eval G F n p known = (Expr.mk root.term (root.mode.replace link.path m)).eval G F n p known := by
  apply link.eval_replace m G F n p known
  intro frame k fuel
  cases k <;> cases known <;> rfl
/-- A local-variable read also discharges its complete equation independently of node flags.
The real indexed lookup, state, timeout and outer calldata guard remain unchanged. -/
theorem ChildLink.eval_replace_local {Γ τ σ} {root : Expr E Γ τ} {i : Source.Idx Γ σ} {mode : Mode}
    (link : ChildLink root (Expr.mk (.local i) mode)) (m : Mode)
    (G : Glob E) (F : Fr) (n : Nat) (p : FailureExecution.RuntimePlan) (known : Bool) :
    root.eval G F n p known = (Expr.mk root.term (root.mode.replace link.path m)).eval G F n p known := by
  apply link.eval_replace m G F n p known
  intro frame k fuel
  cases k <;> cases known <;> rfl
/-- Adding a local shifts the actual index while retaining the complete read result and state.
This relates two intrinsic contexts; it does not assert general expression weakening. -/
theorem Expr.eval_local_cons {Γ σ τ} (i : Source.Idx Γ τ) (m : Mode)
    (G : Glob E) (F : Fr) (n : Nat) (p : FailureExecution.RuntimePlan) (known : Bool)
    (extra : Source.Val E.layout σ) (locals : Source.Locals E.layout Γ) (state : Source.St E) :
    ((Expr.mk (.local (.there i)) m).eval G F n p known).run (.cons extra locals, state) =
      let result := ((Expr.mk (.local i) m).eval G F n p known).run (locals, state)
      (result.1, (.cons extra result.2.1, result.2.2)) := by
  cases n <;> cases known <;> cases h : τ.containsCalldata <;>
    simp only [Expr.eval, Expr.erase, evalE, Source.evalE, withLibraryCalldata, h] <;> rfl
/-- Shift an intrinsic local index by the entire ordered type prefix. -/
def prefixIndex {Γ τ} : (types : Source.RCtx) → Source.Idx Γ τ → Source.Idx (types ++ Γ) τ
  | [], i => i
  | _ :: rest, i => .there (prefixIndex rest i)
/-- Retain every value of an added typed prefix, in its actual context order. -/
def prefixLocals {Γ} : {types : Source.RCtx} → Source.Locals E.layout types →
    Source.Locals E.layout Γ → Source.Locals E.layout (types ++ Γ)
  | _, .nil, locals => locals
  | _, .cons extra rest, locals => .cons extra (prefixLocals rest locals)
/-- Repeated local extension transports complete reads at all horizons, including refusal.
No name lookup or callback-generated context relation is assumed to follow from this index map. -/
theorem Expr.eval_local_prefix {Γ types τ} (i : Source.Idx Γ τ) (m : Mode)
    (G : Glob E) (F : Fr) (n : Nat) (p : FailureExecution.RuntimePlan) (known : Bool)
    (added : Source.Locals E.layout types) (locals : Source.Locals E.layout Γ) (state : Source.St E) :
    ((Expr.mk (.local (prefixIndex types i)) m).eval G F n p known).run
        (prefixLocals added locals, state) =
      let result := ((Expr.mk (.local i) m).eval G F n p known).run (locals, state)
      (result.1, (prefixLocals added result.2.1, result.2.2)) := by
  induction added with
  | nil => rfl
  | cons extra rest ih =>
    simp only [prefixIndex, prefixLocals]
    rw [Expr.eval_local_cons (prefixIndex _ i) m G F n p known extra (prefixLocals rest locals) state, ih]
/-- An actual implicit integer conversion transports its indexed local operand across one binding.
The real conversion node and predecessor fuel are retained, rather than erased as a read. -/
theorem Expr.eval_convert_int_local_cons {Γ ρ} (σ τ : Source.IntTy) (i : Source.Idx Γ (.int σ))
    (conversion : (Source.STy.int σ).implicit E.isBase E.mapFree (.int τ) = true) (m : Mode)
    (G : Glob E) (F : Fr) (n : Nat) (p : FailureExecution.RuntimePlan) (known : Bool)
    (extra : Source.Val E.layout ρ) (locals : Source.Locals E.layout Γ) (state : Source.St E) :
    ((Expr.mk (.conv (.local (.there i)) (.inl conversion)) m).eval G F n p known).run
        (.cons extra locals, state) =
      let result := ((Expr.mk (.conv (.local i) (.inl conversion)) m).eval G F n p known).run
        (locals, state)
      (result.1, (.cons extra result.2.1, result.2.2)) := by
  rcases n with _ | (_ | n) <;> cases known <;>
    simp only [Expr.eval, evalE, Source.evalE, withLibraryCalldata, STy.containsCalldata] <;> try rfl
  all_goals
    by_cases same : σ = τ
    · subst τ; simp only [convRV, ↓reduceDIte]; rfl
    · change (convRV (Γ := ρ :: Γ) {F with checked := m []} (n + 1) (.int τ)
          (.val (locals.get i))).run (.cons extra locals, state) =
        let result := (convRV (Γ := Γ) {F with checked := m []} (n + 1) (.int τ)
          (.val (locals.get i))).run (locals, state)
        (result.1, (.cons extra result.2.1, result.2.2))
      cases value : locals.get i with
      | int v hv =>
        simp only [convRV, STy.int.injEq, same, ↓reduceDIte]
        cases result : convVal (.int τ) (Val.int (D := E.layout) v hv) <;>
          simp only [result, EM.lift] <;> rfl
      | memRef impossible _ => cases impossible
      | storRef impossible _ => cases impossible
      | cdRef impossible _ _ => cases impossible
/-- Agreement on original argument expression occurrences preserves the converted helper action.
The real conversion and value extraction still run under the unchanged caller frame. -/
theorem Args.eval_convert_congr {Γ σs ps} (args : Args E Γ σs)
    (fit : argsFit E.isBase E.mapFree σs ps = true) (m : Mode)
    (agree : (Term.args args.term).ModesAgree args.mode m)
    (G : Glob E) (F : Fr) (n : Nat) (p : FailureExecution.RuntimePlan) (known : Bool) :
    (args.convert ps fit).eval G F n p known =
      ((Args.mk args.term m).convert ps fit).eval G F n p known :=
  Term.eval_congr_modes n (.convArgs (args.term.convert ps fit)) G F _ _ p known false
    ((Term.ModesAgree.convert_iff args.term fit args.mode m).mpr agree)
/-- Transport a bounded child equation from its original argument path through actual argsFit
conversion. The entire converted action, including conversions and failures, is retained. -/
theorem Args.eval_convert_replace {Γ σs ps τ} (args : Args E Γ σs)
    (fit : argsFit E.isBase E.mapFree σs ps = true) (child : RExpr E Γ τ)
    (path : List Nat) (found : (Term.args args.term).at path = some (.expr child)) (m : Mode)
    (G : Glob E) (F : Fr) (n : Nat) (p : FailureExecution.RuntimePlan) (known : Bool)
    (localAction : ∀ frame k, k ≤ n →
      (Expr.mk child (args.mode.at path)).eval G frame k p known =
        (Expr.mk child m).eval G frame k p known) :
    (args.convert ps fit).eval G F n p known =
      ((Args.mk args.term (args.mode.replace path m)).convert ps fit).eval G F n p known := by
  apply Term.eval_replace_action args.mode m path ((Term.convert_occurrence args.term fit path child).mpr found)
    G F n p known false
  intro frame k fuel reverse
  exact localAction frame k fuel
/-- A queried expression or helper retains its complete computation under occurrence-mode
agreement. The caller supplies its real horizon and frame; path length is not fuel. -/
theorem Term.eval_at_congr_modes {Γ} {root child : Term E Γ} {m m' : Mode}
    (h : root.ModesAgree m m') (path : List Nat) (found : root.at path = some child)
    (G : Glob E) (F : Fr) (n : Nat) (p : FailureExecution.RuntimePlan) (known reverse : Bool) :
    child.eval G F n (m.at path) p known reverse =
      child.eval G F n (m'.at path) p known reverse :=
  Term.eval_congr_modes n child G F _ _ p known reverse (h.at path found)
/-- Map the actual inference result; retain its chosen derivation, including constant collapse. -/
def inferN (n : Nat) (Γ : Source.Ctx) (s : Syn .expr) (m : Mode) : Option (Σ τ, Expr Γ.env Γ.tys τ) := (Typed.inferN n Γ s).map fun ⟨τ, d⟩ => ⟨τ, ⟨d.toR, m⟩⟩
theorem inferN_isSome (n : Nat) (Γ : Source.Ctx) (s : Syn .expr) (m : Mode) : (inferN n Γ s m).isSome = (Typed.inferN n Γ s).isSome := Option.isSome_map
/-- Intrinsic lvalue annotations retain modes only for their actual expression descendants.
The lvalue helper itself keeps its caller's frame; its root flag is not an override. -/
structure LValue (E : Source.Env) (Γ : Source.RCtx) (τ : Source.STy) where
  term : Source.RLVal E Γ τ
  mode : Mode
/-- Location resolution adds no annotation-wrapper fuel or frame replacement. -/
def LValue.eval {Γ τ} (lhs : LValue E Γ τ) (G : Glob E) (F : Fr) (n : Nat)
    (p : FailureExecution.RuntimePlan) (known : Bool) : EM E Γ (Source.Loc E.layout Γ τ) :=
  evalLoc G F n lhs.mode lhs.term p known
/-- Uniform lvalue annotations recover the complete original helper computation. -/
theorem LValue.eval_inherit {Γ τ} (G : Glob E) (F : Fr) (n : Nat) (lhs : RLVal E Γ τ)
    (p : FailureExecution.RuntimePlan) (known : Bool) :
    (LValue.mk lhs (fun _ => F.checked)).eval G F n p known = Source.evalLoc G F n lhs p known :=
  (agreement n).loc G F lhs p known
/-- Assignment's structural lvalue/RHS slots are independent of its RHS-first execution. -/
def Expr.assign {Γ τ} (checked : Bool) (lhs : LValue E Γ τ) (rhs : Expr E Γ τ) : Expr E Γ τ :=
  ⟨.assign lhs.term rhs.term, Mode.node checked (fun i => if i = 0 then lhs.mode else rhs.mode)⟩
theorem Expr.assign_lvalue {Γ τ} (checked : Bool) (lhs : LValue E Γ τ) (rhs : Expr E Γ τ) :
    (Term.expr (Expr.assign checked lhs rhs).term).at [0] = some (.lval lhs.term) ∧
      (Expr.assign checked lhs rhs).mode.child 0 = lhs.mode := ⟨rfl, rfl⟩
theorem Expr.assign_rhs {Γ τ} (checked : Bool) (lhs : LValue E Γ τ) (rhs : Expr E Γ τ) :
    (Expr.assign checked lhs rhs).at [1] = some ⟨τ, rhs⟩ := rfl
/-- Preserve RHS-before-location order, parent-frame helper/write behavior and all EM effects. -/
theorem Expr.eval_assign {Γ τ} (G : Glob E) (F : Fr) (n : Nat) (checked : Bool)
    (lhs : LValue E Γ τ) (rhs : Expr E Γ τ) (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.assign checked lhs rhs).eval G F (n + 1) p known = withLibraryCalldata known τ (do
      let v ← rhs.eval G F n p known
      let loc ← lhs.eval G {F with checked := checked} n p known
      let x ← getV v
      writeLoc {F with checked := checked} n loc x
      pure (.val x)) := by
  simp only [Expr.eval, Expr.erase, Expr.assign, evalE, Mode.node_root, Mode.child_node,
    evalE_checked, LValue.eval, ↓reduceIte]
  rfl
/-- A local-to-local assignment shifts both indices under an added binding.
The updated original store, complete failure and machine state are transported together. -/
theorem Expr.eval_assign_locals_cons {Γ σ τ} (dst src : Source.Idx Γ τ) (m : Mode)
    (G : Glob E) (F : Fr) (n : Nat) (p : FailureExecution.RuntimePlan) (known : Bool)
    (extra : Source.Val E.layout σ) (locals : Source.Locals E.layout Γ) (state : Source.St E) :
    ((Expr.mk (.assign (.local (.there dst)) (.local (.there src))) m).eval G F n p known).run
        (.cons extra locals, state) =
      let result := ((Expr.mk (.assign (.local dst) (.local src)) m).eval G F n p known).run
        (locals, state)
      (result.1, (.cons extra result.2.1, result.2.2)) := by
  rcases n with _ | (_ | n) <;> cases known <;> cases h : τ.containsCalldata <;>
    simp only [Expr.eval, evalE, Source.evalE, evalLoc, withLibraryCalldata, h] <;> rfl
/-- Copy assignment retains its source type and the real storage-copy evidence. -/
def Expr.assignCopy {Γ τ σ} (checked : Bool) (lhs : LValue E Γ τ)
    (rhs : Expr E Γ σ) (copies : σ.copiesTo τ = true) : Expr E Γ τ :=
  ⟨.assignCopy lhs.term rhs.term copies,
    Mode.node checked (fun i => if i = 0 then lhs.mode else rhs.mode)⟩
theorem Expr.assignCopy_children {Γ τ σ} (checked : Bool) (lhs : LValue E Γ τ)
    (rhs : Expr E Γ σ) (copies : σ.copiesTo τ = true) :
    (Term.expr (Expr.assignCopy checked lhs rhs copies).term).at [0] = some (.lval lhs.term) ∧
    (Expr.assignCopy checked lhs rhs copies).mode.child 0 = lhs.mode ∧
    (Expr.assignCopy checked lhs rhs copies).at [1] = some ⟨σ, rhs⟩ := ⟨rfl, rfl, rfl⟩
/-- The copy kernel retains RHS-before-location order and the actual storage-target refusal. -/
theorem Expr.eval_assignCopy {Γ τ σ} (G : Glob E) (F : Fr) (n : Nat) (checked : Bool)
    (lhs : LValue E Γ τ) (rhs : Expr E Γ σ) (copies : σ.copiesTo τ = true)
    (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.assignCopy checked lhs rhs copies).eval G F (n + 1) p known =
      withLibraryCalldata known τ (do
        let v ← rhs.eval G F n p known
        match ← lhs.eval G {F with checked := checked} n p known with
        | .stor target =>
          copyInto {F with checked := checked} n τ target v
          return .val (← storRef τ target)
        | _ => halt (.stuck "copy target")) := by
  simp only [Expr.eval, Expr.erase, Expr.assignCopy, evalE, Mode.node_root,
    Mode.child_node, evalE_checked, LValue.eval, ↓reduceIte]
  rfl
/-- Compound assignment keeps RHS conversion inside the actual read/modify/write kernel. -/
def Expr.compound {Γ τ σ} (op : Source.AssignOp) (checked : Bool) (lhs : LValue E Γ τ)
    (rhs : Expr E Γ σ) (fits : op.fits E.isBase E.mapFree σ τ = true) : Expr E Γ τ :=
  ⟨.compound op lhs.term rhs.term fits,
    Mode.node checked (fun i => if i = 0 then lhs.mode else rhs.mode)⟩
theorem Expr.compound_children {Γ τ σ} (op : Source.AssignOp) (checked : Bool)
    (lhs : LValue E Γ τ) (rhs : Expr E Γ σ) (fits : op.fits E.isBase E.mapFree σ τ = true) :
    (Term.expr (Expr.compound op checked lhs rhs fits).term).at [0] = some (.lval lhs.term) ∧
    (Expr.compound op checked lhs rhs fits).mode.child 0 = lhs.mode ∧
    (Expr.compound op checked lhs rhs fits).at [1] = some ⟨σ, rhs⟩ := ⟨rfl, rfl, rfl⟩
/-- Complete compound action, including amount extraction versus value conversion and all writes. -/
theorem Expr.eval_compound {Γ τ σ} (G : Glob E) (F : Fr) (n : Nat) (op : Source.AssignOp)
    (checked : Bool) (lhs : LValue E Γ τ) (rhs : Expr E Γ σ)
    (fits : op.fits E.isBase E.mapFree σ τ = true) (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.compound op checked lhs rhs fits).eval G F (n + 1) p known =
      withLibraryCalldata known τ (do
        let v ← rhs.eval G F n p known
        let loc ← lhs.eval G {F with checked := checked} n p known
        let old ← readLoc {F with checked := checked} loc
        let new ← match op.kind? with
          | some .shift => lift (shiftVal checked
              (if op = .shl then .shl else if op = .sar then .sar else .shr) (← lift v.amount) old)
          | _ => do
            let y ← getV (← convRV {F with checked := checked} n τ v)
            lift (binVal checked op.binOp old y)
        writeLoc {F with checked := checked} n loc new
        pure (.val new)) := by
  simp only [Expr.eval, Expr.erase, Expr.compound, evalE, Mode.node_root,
    Mode.child_node, evalE_checked, LValue.eval, ↓reduceIte]
  rfl
/-- Increment/decrement annotates the real lvalue helper, without inventing an expression child. -/
def Expr.incDec {Γ τ} (inc pre checked : Bool) (lhs : LValue E Γ τ) : Expr E Γ τ :=
  ⟨.incDec inc pre lhs.term, Mode.node checked (fun _ => lhs.mode)⟩
theorem Expr.incDec_lvalue {Γ τ} (inc pre checked : Bool) (lhs : LValue E Γ τ) :
    (Term.expr (Expr.incDec inc pre checked lhs).term).at [0] = some (.lval lhs.term) ∧
    (Expr.incDec inc pre checked lhs).mode.child 0 = lhs.mode := ⟨rfl, rfl⟩
/-- Both prefix and postfix write the new value; only the returned value differs. -/
theorem Expr.eval_incDec {Γ τ} (G : Glob E) (F : Fr) (n : Nat)
    (inc pre checked : Bool) (lhs : LValue E Γ τ) (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.incDec inc pre checked lhs).eval G F (n + 1) p known =
      withLibraryCalldata known τ (do
        let loc ← lhs.eval G {F with checked := checked} n p known
        let old ← readLoc {F with checked := checked} loc
        let new ← lift (incDecVal checked inc old)
        writeLoc {F with checked := checked} n loc new
        pure (.val (if pre then new else old))) := rfl
/-- Deletion retains the actual location helper and returns the original empty tuple type. -/
def Expr.delete {Γ τ} (checked : Bool) (lhs : LValue E Γ τ) : Expr E Γ (.tuple []) :=
  ⟨.delete lhs.term, Mode.node checked (fun _ => lhs.mode)⟩
theorem Expr.delete_lvalue {Γ τ} (checked : Bool) (lhs : LValue E Γ τ) :
    (Term.expr (Expr.delete checked lhs).term).at [0] = some (.lval lhs.term) ∧
    (Expr.delete checked lhs).mode.child 0 = lhs.mode := ⟨rfl, rfl⟩
/-- Resolve before deleting, retaining all helper refusals, effects and the parent frame. -/
theorem Expr.eval_delete {Γ τ} (G : Glob E) (F : Fr) (n : Nat) (checked : Bool)
    (lhs : LValue E Γ τ) (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.delete checked lhs).eval G F (n + 1) p known =
      withLibraryCalldata known (.tuple []) (do
        deleteLoc {F with checked := checked} n
          (← lhs.eval G {F with checked := checked} n p known)
        pure RVal.unit) := rfl
/-- ABI type metadata has no runtime child; only the data expression is annotated. -/
def Expr.abiDecode {Γ σ} {τs : List STy} (checked : Bool) (data : Expr E Γ σ)
    (source : σ.decodeSrc = true) (allowed : τs.all (STy.decodable E) = true) :
    Expr E Γ (STy.ret τs) :=
  ⟨.abiDecode data.term source allowed, Mode.node checked (fun _ => data.mode)⟩
/-- The complete data annotation survives at the sole expression slot. -/
theorem Expr.abiDecode_data {Γ σ} {τs : List STy} (checked : Bool) (data : Expr E Γ σ)
    (source : σ.decodeSrc = true) (allowed : τs.all (STy.decodable E) = true) :
    (Expr.abiDecode checked data source allowed).at [0] = some ⟨σ, data⟩ := rfl
/-- Static type-list syntax cannot be queried as a second runtime expression. -/
theorem Expr.abiDecode_no_type_child {Γ σ} {τs : List STy} (checked : Bool) (data : Expr E Γ σ)
    (source : σ.decodeSrc = true) (allowed : τs.all (STy.decodable E) = true)
    (suffix : List Nat) :
    (Expr.abiDecode checked data source allowed).at (1 :: suffix) = none := rfl
/-- Decode retains actual byte extraction, predecessor fuel and all failure/state effects. -/
theorem Expr.eval_abiDecode {Γ σ} {τs : List STy} (G : Glob E) (F : Fr) (n : Nat)
    (checked : Bool) (data : Expr E Γ σ) (source : σ.decodeSrc = true)
    (allowed : τs.all (STy.decodable E) = true) (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.abiDecode checked data source allowed).eval G F (n + 1) p known =
      withLibraryCalldata known (STy.ret τs) (do
        let v ← data.eval G F n p known
        abiDecodeData (← bytesOfRV {F with checked := checked} n v) τs) := by
  simp only [Expr.eval, Expr.erase, Expr.abiDecode, evalE, Mode.node_root,
    Mode.child_node, evalE_checked]
/-- ABI encoding contains an argument helper, not an evaluated namespace receiver. -/
def Expr.abiEncode {Γ σs} (checked : Bool) (kind : Source.AbiKind) (args : Args E Γ σs) :
    Expr E Γ (.bytes .memory) :=
  ⟨.abiEncode kind args.term, Mode.node checked (fun _ => args.mode)⟩
/-- Every actual argument occurrence retains its complete annotation through the helper. -/
theorem Expr.abiEncode_at {Γ σs} (checked : Bool) (kind : Source.AbiKind) (args : Args E Γ σs)
    (path : List Nat) : (Expr.abiEncode checked kind args).at (0 :: path) = args.at path := rfl
/-- The helper itself is not a value-typed namespace receiver. -/
theorem Expr.abiEncode_args {Γ σs} (checked : Bool) (kind : Source.AbiKind) (args : Args E Γ σs) :
    (Term.expr (Expr.abiEncode checked kind args).term).at [0] = some (.args args.term) ∧
      (Expr.abiEncode checked kind args).mode.child 0 = args.mode := ⟨rfl, rfl⟩
/-- All four kinds retain argument fuel, prefix conversion/hash and actual heap allocation. -/
theorem Expr.eval_abiEncode {Γ σs} (G : Glob E) (F : Fr) (n : Nat) (checked : Bool)
    (kind : Source.AbiKind) (args : Args E Γ σs) (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.abiEncode checked kind args).eval G F (n + 1) p known =
      withLibraryCalldata known (.bytes .memory) (do
        let frame := {F with checked := checked}
        let vs ← args.eval G frame n p known false
        let data ← match kind, vs with
          | .encode, vs => encodeVals frame n false vs
          | .encodePacked, vs => encodeVals frame n true vs
          | .encodeWithSelector, .cons s vs => do
            let sel := (← getV (← convRV frame n (.fixedBytes 4 (by decide)) s)).bytesOf
            pure (sel ++ (← encodeVals frame n false vs))
          | .encodeWithSignature, .cons s vs => do
            let sig ← bytesOfRV frame n s
            pure ((wordBytes (G.fixed.hash sig)).take 4 ++ (← encodeVals frame n false vs))
          | _, _ => halt (.stuck "abi arguments")
        return .val (← allocRef (Data.bytes (l := .memory) data))) := by
  simp only [Expr.eval, Expr.erase, Expr.abiEncode, evalE, Mode.node_root,
    Mode.child_node, Args.eval, Bool.false_eq_true, ↓reduceIte]
  congr 1
  congr 1
  funext vs
  cases kind <;> cases vs <;> rfl
/-- Payments retain two independent operand annotations; their helper is not evalPair. -/
def Expr.payment {Γ} (send checked : Bool) (a : Expr E Γ (.address true))
    (v : Expr E Γ (.int IntTy.u256)) : Expr E Γ (if send then .bool else .tuple []) :=
  match send with
  | true => ⟨.send a.term v.term, Mode.node checked (fun i => if i = 0 then a.mode else v.mode)⟩
  | false => ⟨.transfer a.term v.term, Mode.node checked (fun i => if i = 0 then a.mode else v.mode)⟩
/-- Both actual expression slots keep the full operand modes. -/
theorem Expr.payment_children {Γ} (send checked : Bool) (a : Expr E Γ (.address true))
    (v : Expr E Γ (.int IntTy.u256)) :
    (Expr.payment send checked a v).at [0] = some ⟨.address true, a⟩ ∧
      (Expr.payment send checked a v).at [1] = some ⟨.int IntTy.u256, v⟩ := by
  cases send <;> exact ⟨rfl, rfl⟩
/-- Immediate payment child equations retain recipient-before-amount order in both pipelines. -/
theorem pay_children {Γ} (G : Glob E) (F : Fr) (n : Nat) (m : Mode)
    (a : RExpr E Γ (.address true)) (v : RExpr E Γ (.int IntTy.u256))
    (p : FailureExecution.RuntimePlan) (known : Bool)
    (recipient : EM E Γ (RVal E.layout (.address true)))
    (amount : EM E Γ (RVal E.layout (.int IntTy.u256)))
    (ha : evalE G F n (m.child 0) a p known = recipient)
    (hv : evalE G F n (m.child 1) v p known = amount) :
    pay G F (n + 1) m a v p known = (do
      let x ← match ← getV (← recipient) with | .address x => pure x
      let w ← match ← getV (← amount) with | .int i _ => pure i
      let (out, _) ← sub (L0 E) (callAddr (plan := p) G F n x
        ⟨w.toNat % 2 ^ 256, Nat.mod_lt _ (by decide)⟩ [] false)
      pure out) := by
  unfold pay
  rw [ha, hv]
/-- Returned reverts become false for send, but transfer preserves their data.
Failures outside the returned Outcome still propagate through the enclosing bind. -/
theorem Expr.eval_payment {Γ} (G : Glob E) (F : Fr) (n : Nat) (send checked : Bool)
    (a : Expr E Γ (.address true)) (v : Expr E Γ (.int IntTy.u256))
    (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.payment send checked a v).eval G F (n + 1) p known =
      withLibraryCalldata known (if send then .bool else .tuple []) (do
        let outcome ← pay G {F with checked := checked} n
          (Mode.node checked (fun i => if i = 0 then a.mode else v.mode)) a.term v.term p known
        match (motive := (send : Bool) → Outcome →
          EM E Γ (RVal E.layout (if send then .bool else .tuple []))) send, outcome with
        | false, .success _ => pure RVal.unit
        | false, .revert data => halt (.revert data)
        | true, .success _ => pure (.val (.bool true))
        | true, .revert _ => pure (.val (.bool false))) := by
  cases send <;> simp only [Expr.payment, Expr.eval, Expr.erase, evalE, Mode.node_root,
    Bool.false_eq_true, ↓reduceIte]
  all_goals
    congr 1
    congr 1
    funext outcome
    cases outcome <;> rfl
/-- Inline arrays contain actual converted arguments; allocation is not an expression child. -/
def Expr.inlineArray {Γ σ n} (checked : Bool) (args : ConvArgs E Γ (List.replicate n σ))
    (word : σ.oneWord = true) : Expr E Γ (.array .memory σ (some n)) :=
  ⟨.inlineArray args.term word, Mode.node checked (fun _ => args.mode)⟩
theorem Expr.inlineArray_at {Γ σ n} (checked : Bool) (args : ConvArgs E Γ (List.replicate n σ))
    (word : σ.oneWord = true) (path : List Nat) :
    (Expr.inlineArray checked args word).at (0 :: path) = args.at path := rfl
theorem Expr.inlineArray_args {Γ σ n} (checked : Bool) (args : ConvArgs E Γ (List.replicate n σ))
    (word : σ.oneWord = true) :
    (Term.expr (Expr.inlineArray checked args word).term).at [0] = some (.convArgs args.term) ∧
      (Expr.inlineArray checked args word).mode.child 0 = args.mode := ⟨rfl, rfl⟩
/-- The parent consumes one tick before actual conversions and memory allocation. -/
theorem Expr.eval_inlineArray {Γ σ len} (G : Glob E) (F : Fr) (n : Nat) (checked : Bool)
    (args : ConvArgs E Γ (List.replicate len σ)) (word : σ.oneWord = true)
    (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.inlineArray checked args word).eval G F (n + 1) p known =
      withLibraryCalldata known (.array .memory σ (some len)) (do
        let vs ← args.eval G {F with checked := checked} n p known
        pure (.val (← allocRef (inlineData vs)))) := rfl
/-- Struct construction retains actual field-fit evidence and converted argument modes. -/
def Expr.structNew {Γ dn ps} (checked : Bool)
    (fields : (E.structFields dn .memory).map (·.map Prod.snd) = some ps) (args : ConvArgs E Γ ps) :
    Expr E Γ (.struct .memory dn) :=
  ⟨.structNew fields args.term, Mode.node checked (fun _ => args.mode)⟩
theorem Expr.structNew_at {Γ dn ps} (checked : Bool)
    (fields : (E.structFields dn .memory).map (·.map Prod.snd) = some ps) (args : ConvArgs E Γ ps)
    (path : List Nat) : (Expr.structNew checked fields args).at (0 :: path) = args.at path := rfl
theorem Expr.structNew_args {Γ dn ps} (checked : Bool)
    (fields : (E.structFields dn .memory).map (·.map Prod.snd) = some ps) (args : ConvArgs E Γ ps) :
    (Term.expr (Expr.structNew checked fields args).term).at [0] = some (.convArgs args.term) ∧
      (Expr.structNew checked fields args).mode.child 0 = args.mode := ⟨rfl, rfl⟩
/-- Field validation and allocation remain actual EM actions after argument conversion. -/
theorem Expr.eval_structNew {Γ dn ps} (G : Glob E) (F : Fr) (n : Nat) (checked : Bool)
    (fields : (E.structFields dn .memory).map (·.map Prod.snd) = some ps) (args : ConvArgs E Γ ps)
    (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.structNew checked fields args).eval G F (n + 1) p known =
      withLibraryCalldata known (.struct .memory dn) (do
        let vs ← args.eval G {F with checked := checked} n p known
        let fs ← fieldsOf vs (E.layout.fields dn)
        pure (.val (← allocRef (Data.struct (l := .memory) (d := dn) fs)))) := rfl
/-- Internal calls retain actual signature evidence and converted caller arguments. -/
def Expr.internalCall {Γ ps rs} (checked : Bool) (d : Decl)
    (signature : d.fnSig E = some (ps, rs)) (args : ConvArgs E Γ ps) : Expr E Γ (STy.ret rs) :=
  ⟨.call d signature args.term, Mode.node checked (fun _ => args.mode)⟩
theorem Expr.internalCall_at {Γ ps rs} (checked : Bool) (d : Decl)
    (signature : d.fnSig E = some (ps, rs)) (args : ConvArgs E Γ ps) (path : List Nat) :
    (Expr.internalCall checked d signature args).at (0 :: path) = args.at path := rfl
theorem Expr.internalCall_args {Γ ps rs} (checked : Bool) (d : Decl)
    (signature : d.fnSig E = some (ps, rs)) (args : ConvArgs E Γ ps) :
    (Term.expr (Expr.internalCall checked d signature args).term).at [0] = some (.convArgs args.term) ∧
      (Expr.internalCall checked d signature args).mode.child 0 = args.mode := ⟨rfl, rfl⟩
/-- Called bodies remain delegated at the actual helper horizon under closed callee locals. -/
theorem Expr.eval_internalCall {Γ ps rs} (G : Glob E) (F : Fr) (n : Nat) (checked : Bool) (d : Decl)
    (signature : d.fnSig E = some (ps, rs)) (args : ConvArgs E Γ ps)
    (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.internalCall checked d signature args).eval G F (n + 1) p known =
      withLibraryCalldata known (STy.ret rs) (do
        let vs ← args.eval G {F with checked := checked} n p known
        let (r, _) ← sub (L0 E) (Source.callInternal G {F with checked := checked} n d vs rs p known)
        pure r) := rfl
/-- Dynamic allocation retains the actual length expression and original type guards. -/
def Expr.newArray {Γ} {τ σ : STy} (checked : Bool) (newable : τ.newable = true)
    (len : Expr E Γ σ) (index : σ.isIndex = true) : Expr E Γ τ :=
  ⟨.newArray newable len.term index, Mode.node checked (fun _ => len.mode)⟩
theorem Expr.newArray_length {Γ} {τ σ : STy} (checked : Bool) (newable : τ.newable = true)
    (len : Expr E Γ σ) (index : σ.isIndex = true) :
    (Expr.newArray checked newable len index).at [0] = some ⟨σ, len⟩ := rfl
/-- Length conversion, the allocation bound, initialization and heap effects stay exact. -/
theorem Expr.eval_newArray {Γ} {τ σ : STy} (G : Glob E) (F : Fr) (n : Nat) (checked : Bool)
    (newable : τ.newable = true) (len : Expr E Γ σ) (index : σ.isIndex = true)
    (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.newArray checked newable len index).eval G F (n + 1) p known =
      withLibraryCalldata known τ (do
        let k ← indexNat (← len.eval G F n p known)
        if 2 ^ 64 ≤ k then lift (panic .alloc)
        else pure (.val (← allocRef (← lift (newData τ k))))) := by
  simp only [Expr.newArray, Expr.eval, Expr.erase, evalE, Mode.node_root,
    Mode.child_node, evalE_checked]
/-- Slices retain all three real operands, even when the end is interpreted as the source length. -/
def Expr.slice {Γ τ σ ρ} (checked toEnd : Bool) (a : Expr E Γ τ) (sliceable : τ.sliceable = true)
    (start : Expr E Γ σ) (hs : σ.isIndex = true) (finish : Expr E Γ ρ) (he : ρ.isIndex = true) : Expr E Γ τ :=
  ⟨.slice a.term sliceable start.term hs finish.term he toEnd,
    Mode.node checked (fun i => if i = 0 then a.mode else if i = 1 then start.mode else finish.mode)⟩
theorem Expr.slice_children {Γ τ σ ρ} (checked toEnd : Bool) (a : Expr E Γ τ) (sliceable : τ.sliceable = true)
    (start : Expr E Γ σ) (hs : σ.isIndex = true) (finish : Expr E Γ ρ) (he : ρ.isIndex = true) :
    (Expr.slice checked toEnd a sliceable start hs finish he).at [0] = some ⟨τ, a⟩ ∧
      (Expr.slice checked toEnd a sliceable start hs finish he).at [1] = some ⟨σ, start⟩ ∧
      (Expr.slice checked toEnd a sliceable start hs finish he).at [2] = some ⟨ρ, finish⟩ := ⟨rfl, rfl, rfl⟩
/-- Both pipelines evaluate receiver, start and end in that order before the actual slice check. -/
theorem Expr.eval_slice {Γ τ σ ρ} (G : Glob E) (F : Fr) (n : Nat) (checked toEnd : Bool)
    (a : Expr E Γ τ) (sliceable : τ.sliceable = true) (start : Expr E Γ σ) (hs : σ.isIndex = true)
    (finish : Expr E Γ ρ) (he : ρ.isIndex = true) (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.slice checked toEnd a sliceable start hs finish he).eval G F (n + 1) p known =
      withLibraryCalldata known τ (do
        let av ← getV (← a.eval G F n p known)
        let si ← indexNat (← start.eval G F n p known)
        let ei ← indexNat (← finish.eval G F n p known)
        pure (.val (← lift (sliceR av si ei toEnd)))) := by
  simp only [Expr.slice, Expr.eval, Expr.erase, evalE, Mode.node_root,
    Mode.child_node, ↓reduceIte, evalE_checked]
  rfl
/-- Tuple construction keeps actual argument expressions and their complete helper mode. -/
def Expr.tuple {Γ τs} (checked : Bool) (args : Args E Γ τs) : Expr E Γ (.tuple τs) :=
  ⟨.tuple args.term, Mode.node checked (fun _ => args.mode)⟩
theorem Expr.tuple_at {Γ τs} (checked : Bool) (args : Args E Γ τs) (path : List Nat) :
    (Expr.tuple checked args).at (0 :: path) = args.at path := rfl
theorem Expr.tuple_args {Γ τs} (checked : Bool) (args : Args E Γ τs) :
    (Term.expr (Expr.tuple checked args).term).at [0] = some (.args args.term) ∧
      (Expr.tuple checked args).mode.child 0 = args.mode := ⟨rfl, rfl⟩
/-- Tuple arguments use forward helper order in both pipelines and retain the whole EM action. -/
theorem Expr.eval_tuple {Γ τs} (G : Glob E) (F : Fr) (n : Nat) (checked : Bool)
    (args : Args E Γ τs) (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.tuple checked args).eval G F (n + 1) p known =
      withLibraryCalldata known (.tuple τs) (do
        pure (.tuple (← args.eval G {F with checked := checked} n p known false))) := rfl
/-- Unary operators select their own checkedness without changing the operand annotation. -/
def Expr.unary {Γ τ} (op : Source.PrefixOp) (checked : Bool) (a : Expr E Γ τ) : Expr E Γ τ :=
  ⟨.unary op a.term, Mode.node checked (fun _ => a.mode)⟩
theorem Expr.unary_child {Γ τ} (op : Source.PrefixOp) (checked : Bool) (a : Expr E Γ τ) :
    (Expr.unary op checked a).at [0] = some ⟨τ, a⟩ := rfl
/-- The actual unary value operation follows operand evaluation and extraction at predecessor fuel. -/
theorem Expr.eval_unary {Γ τ} (G : Glob E) (F : Fr) (n : Nat) (op : Source.PrefixOp)
    (checked : Bool) (a : Expr E Γ τ) (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.unary op checked a).eval G F (n + 1) p known = withLibraryCalldata known τ (do
      let x ← getV (← a.eval G F n p known)
      pure (.val (← lift (unaryVal checked op x)))) := by
  simp only [Expr.unary, Expr.eval, Expr.erase, evalE, Mode.node_root, Mode.child_node, evalE_checked]
/-- Explicit conversions retain their own Source guard and the operand's full annotation. -/
def Expr.convertExplicit {Γ σ τ} (checked : Bool) (a : Expr E Γ σ)
    (conversion : σ.explicit E.isBase E.mapFree τ = true) : Expr E Γ τ :=
  ⟨.convExplicit a.term conversion, Mode.node checked (fun _ => a.mode)⟩
theorem Expr.convertExplicit_child {Γ σ τ} (checked : Bool) (a : Expr E Γ σ)
    (conversion : σ.explicit E.isBase E.mapFree τ = true) :
    (Expr.convertExplicit checked a conversion).at [0] = some ⟨σ, a⟩ := rfl
/-- The actual explicit converter keeps the parent frame and predecessor fuel. -/
theorem Expr.eval_convertExplicit {Γ σ τ} (G : Glob E) (F : Fr) (n : Nat) (checked : Bool)
    (a : Expr E Γ σ) (conversion : σ.explicit E.isBase E.mapFree τ = true)
    (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.convertExplicit checked a conversion).eval G F (n + 1) p known =
      withLibraryCalldata known τ (do
        convExplicitRV {F with checked := checked} n τ (← a.eval G F n p known)) := by
  simp only [Expr.convertExplicit, Expr.eval, Expr.erase, evalE, Mode.node_root, Mode.child_node, evalE_checked]
/-- Length construction retains the actual result-type guard and complete receiver annotation. -/
def Expr.length {Γ τ ρ} (checked : Bool) (a : Expr E Γ τ) (result : τ.lengthTy = some ρ) : Expr E Γ ρ :=
  ⟨.length a.term result, Mode.node checked (fun _ => a.mode)⟩
theorem Expr.length_child {Γ τ ρ} (checked : Bool) (a : Expr E Γ τ) (result : τ.lengthTy = some ρ) :
    (Expr.length checked a result).at [0] = some ⟨τ, a⟩ := rfl
/-- Actual length access retains the parent frame, result conversion and failure branches. -/
theorem Expr.eval_length {Γ τ ρ} (G : Glob E) (F : Fr) (n : Nat) (checked : Bool)
    (a : Expr E Γ τ) (result : τ.lengthTy = some ρ) (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.length checked a result).eval G F (n + 1) p known = withLibraryCalldata known ρ (do
      let k ← lengthOf {F with checked := checked} (← getV (← a.eval G F n p known))
      match (motive := (ty : STy) → EM E Γ (RVal E.layout ty)) ρ with
      | .int t => pure (.val (intWrap t k))
      | _ => halt (.stuck "length type")) := by
  simp only [Expr.length, Expr.eval, Expr.erase, evalE, Mode.node_root, Mode.child_node, evalE_checked]
  cases ρ <;> rfl
end Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
