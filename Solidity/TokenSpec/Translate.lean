import Solidity.TokenSpec.Clauses
import Solidity.Calculus.Sum.Spec

/-! # Which token clauses are accepted, and their translation

Each rule pairs what must hold with what is reported where it does not. -/
namespace Solidity.TokenSpec
open Semantics MappingSum
structure Rule where (holds : Prop) [dec : Decidable holds] (fault : String)
/-- The first rule that fails is reported. -/
def Rule.check : List Rule → Except String Unit
  | [] => .ok ()
  | r :: rs => have := r.dec; if r.holds then Rule.check rs else .error r.fault
/-- `e` names an array, struct or mapping parameter. The specification compiler misses one of
narrow elements (`uint8[] x`) and would read a state variable of its name. -/
def namesRef (d : FunDecl) (e : SpecExpr) : Bool :=
  e.any fun | .name x => some (d.params.any fun p => p.1 == x && !p.2 matches .prim _) | _ => none
/-- `e` is a `uint` read on entry, by the specification compiler itself. `\old`, `\result`,
memory contents and `this.balance`, which has no entry snapshot, are not. -/
def isUint (C : Contract) (d : FunDecl) (e : SpecExpr) : Bool :=
  let ctx : SpecCtx C := {
    storage := .storage, ensures := true, result := none
    locals := d.params.filterMap fun (n, T) => match T with | .prim p => some (n, p) | _ => none
    refs := (d.paramCtx.toOption.getD []).filter fun (_, t) => t matches .alias _ | .mem _ }
  !e.any (fun | .field (.name "this") "balance" => some true | _ => none) &&
    !namesRef d e && match (atEntry C d e).term C ctx with | .ok (.prim .uint, _) => true | _ => false
/-- A sender or receiver: a name, a literal, `this` or `msg.sender`. Any other expression
may overflow, and an equation of two undefined reads holds, so it could hide a credit. -/
def isParty (C : Contract) (d : FunDecl) (e : SpecExpr) : Bool :=
  isUint C d e && match e with
    | .num _ | .uintLit _ | .name _ => true
    | .field (.name "msg") "sender" => undeclared C d "msg"
    | _ => false
/-- `x` is an `address`, `bytesN` or enum, which the model reads as a `uint`. -/
def erased (rows : List (Name × Nat)) (x : Name) : Bool := rows.any (·.1.startsWith (x ++ "#"))
def isAmount (C : Contract) (d : FunDecl) (e : SpecExpr) : Bool :=
  isUint C d e && match e with
    | .name x => !erased (d.widths ++ C.widths) x
    | .field (.name "msg") "sender" => false
    | _ => true
def Token.rules (C : Contract) : Token → List Rule
  | .own t => [
    ⟨C.rootType t.balances = some MapTy ∧ !erased C.widths (t.balances ++ "[]"),
      s!"token {t.name}: {t.balances} is not a mapping to uint state variable"⟩,
    ⟨C.rootType t.supply = some (.prim .uint) ∧ !erased C.widths t.supply,
      s!"token {t.name}: supply {t.supply} is not a uint state variable"⟩]
  | .ext t => [
    ⟨C.rootType t.held = some (.prim .uint) ∧ !erased C.widths t.held,
      s!"token {t.name}: held {t.held} is not a uint state variable"⟩,
    ⟨isUint C { params := [], body := [] } t.address,
      s!"token {t.name}: the argument of {t.interface}(…) is not an address"⟩]
def Op.rules (C : Contract) (d : FunDecl) (loc : String) (t : Token) (op : Op) : List Rule :=
  let fault e s := if namesRef d e then s!"{loc}: an array, struct or mapping parameter is not an operand"
    else s!"{loc}: {s}"
  let amount a : Rule := ⟨isAmount C d a, fault a "the amount is not a uint read on entry"⟩
  let party x : Rule := ⟨isParty C d x,
    fault x "a party is not an address: write a variable, a literal, this or msg.sender"⟩
  match t, op with
  | .own _, .moves a x y => [amount a, party x, party y]
  | .own _, .mints a x | .own _, .burns a x => [amount a, party x]
  | .ext t, .moves a x y => [amount a, party x, party y,
      ⟨isThis C d x ≠ isThis C d y,
        s!"{loc}: a move of another contract's token needs `this` on exactly one side"⟩] ++
    (needs (isThis C d y)).map fun p => ⟨p ∈ t.assumes,
      s!"{loc}: this move needs the assumption {p.key} on the token's line"⟩
  | .ext _, _ => [⟨False, s!"{loc}: another contract's token can only be moved"⟩]
/-- The source declares an entry: a selected public or external function, a getter, or a selected
`receive` or `fallback`. -/
def _root_.Solidity.SourceFunction.entered (v : SourceFunction) : Bool :=
  v.externalEntry || v.callable matches .receive .selected | .fallback .selected
def FnClauses.rules (C : Contract) (s : TokenData) (f : FnClauses) : List Rule :=
  match lookupBy f.fn C.funs with
  | none => [⟨False, s!"{f.fn} is not a function of the contract"⟩]
  | some d => [
      ⟨f.clauses.isEmpty ∨ f.abi.isSome,
        s!"{f.fn}: a token clause on a function that is not public or external"⟩,
      ⟨d.sourceDecl.all fun v => f.abi.isSome == v.entered, s!"{f.fn}: not the declared visibility"⟩,
      ⟨f.fn ≠ "constructor", "constructor: the specification compiler reads it as the deployment"⟩,
      ⟨(f.clauses.map (·.token)).Nodup, s!"{f.fn}: two clauses on one token"⟩] ++
    (s.tokens.flatMap (·.vars)).map (fun x => ⟨x ∉ (d.params ++ d.rets).map (·.1),
      s!"{f.fn}: a parameter or return hides the state variable {x} of a token"⟩) ++
    f.clauses.flatMap fun c => match s.find c.token with
      | none => [⟨False, s!"{f.fn}: unknown token {c.token}"⟩]
      | some t => c.op.rules C d s!"{f.fn}, token {c.token}" t
/-- Every function is listed, so none escapes for want of a visibility. -/
def TokenData.rules (C : Contract) (s : TokenData) : List Rule :=
  [⟨(s.tokens.map (·.name)).Nodup, "two tokens of one name"⟩,
   ⟨(C.funs.map (·.1)).Nodup, "two functions of one name"⟩,
   ⟨(s.fns.map (·.fn)).Nodup, "a function listed twice"⟩] ++
  C.funs.map (fun f => ⟨f.1 ∈ s.fns.map (·.fn), s!"function {f.1} is not listed"⟩) ++
  s.tokens.flatMap (·.rules C) ++ s.fns.flatMap (·.rules C s)
def TokenData.Ok (C : Contract) (s : TokenData) : Prop := ∀ r ∈ s.rules C, r.holds
/-- The generated specifications of accepted data, or the first fault. -/
def translate (C : Contract) (s : TokenData) : Except String (List FnSpec) :=
  (Rule.check (s.rules C)).map fun _ => s.specs C
/-- Translation succeeds exactly on accepted data, with exactly its clauses. -/
theorem translate_ok_iff {C : Contract} {s : TokenData} {out : List FnSpec} :
    translate C s = .ok out ↔ s.Ok C ∧ out = s.specs C := by
  have check : ∀ rs, Rule.check rs = .ok () ↔ ∀ r ∈ rs, r.holds := by
    intro rs; induction rs <;> simp only [Rule.check, List.forall_mem_cons]
    · simp
    · split <;> simp_all
  unfold translate TokenData.Ok
  rw [← check]
  cases Rule.check (s.rules C) <;> simp [Except.map, eq_comm]
end Solidity.TokenSpec
