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
/-- Query an expression occurrence through any helper containers without losing its index. -/
def Expr.at {Γ τ} (root : Expr E Γ τ) (path : List Nat) : Option (Σ σ, Expr E Γ σ) := do
  match ← (Term.expr root.term).at path with
  | .expr e => some ⟨_, ⟨e, root.mode.at path⟩⟩
  | _ => none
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
/-- A concrete local child link, not an assumption of successful global decomposition. -/
structure ChildLink {Γ τ σ} (root : Expr E Γ τ) (child : Expr E Γ σ) where
  path : List Nat
  occurrence : root.at path = some ⟨σ, child⟩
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
/-- Map the actual inference result; retain its chosen derivation, including constant collapse. -/
def inferN (n : Nat) (Γ : Source.Ctx) (s : Syn .expr) (m : Mode) : Option (Σ τ, Expr Γ.env Γ.tys τ) := (Typed.inferN n Γ s).map fun ⟨τ, d⟩ => ⟨τ, ⟨d.toR, m⟩⟩
theorem inferN_isSome (n : Nat) (Γ : Source.Ctx) (s : Syn .expr) (m : Mode) : (inferN n Γ s m).isSome = (Typed.inferN n Γ s).isSome := Option.isSome_map
end Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
