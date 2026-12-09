import Solidity.Source.Infer
import Solidity.Source.UserOps

/-!
# Source inference v2: UDVT `wrap` and `unwrap`

Additive beside the frozen v1 `Typed`, `Typed.infer`, `HasType` and `UdvtTyped`
(H128/H314; assignment H9303).  `TypedV2` embeds every v1 derivation and adds
`T.wrap(x)` and `T.unwrap(x)` with the premises of `UdvtTyped.wrap` and
`UdvtTyped.unwrap` (`Solidity/Source/UserOps.lean`): exact nominal resolution
`Γ.resolve T = some (.decls [d])`, the underlying element `d.underlying?` and,
for `wrap`, the implicit conversion to it.  The operand is again a v2
derivation, so conversions nest, also through parentheses.

`TypedV2.infer` is the executable judgment.  It returns the v1 answer whenever
v1 has one and tries the conversions only where v1 refuses.  Conversions below
other v1 operators are not typed here; a consumer captures them first.
The bridge and soundness statements are in `Solidity/Source/InferV2/UdvtTyping.lean`.
-/

namespace Solidity.Source.InferV2

/-- `T.wrap(x)`. -/
abbrev wrapE (T : String) (x : Syn .expr) : Syn .expr :=
  .call (.member (.ident T) "wrap") (.positional (.cons x .nil))

/-- `T.unwrap(x)`. -/
abbrev unwrapE (T : String) (x : Syn .expr) : Syn .expr :=
  .call (.member (.ident T) "unwrap") (.positional (.cons x .nil))

/-- v2 expression typing: v1 derivations, UDVT conversions over v2 operands, parentheses. -/
inductive TypedV2 (Γ : Ctx) : Syn .expr → STy → Type where
  | v1 {e : Syn .expr} {τ : STy} : Typed Γ e τ → TypedV2 Γ e τ
  | wrap {T : String} {x : Syn .expr} {d : Decl} {el : Elem} {σ : STy} :
      Γ.resolve T = Option.some (.decls [d]) → d.underlying? = Option.some el → TypedV2 Γ x σ →
      σ.implicit Γ.isBase Γ.mapFree (el.ty .memory) = true →
      TypedV2 Γ (wrapE T x) (.udvt ⟨d.scope, d.name⟩)
  | unwrap {T : String} {x : Syn .expr} {d : Decl} {el : Elem} :
      Γ.resolve T = Option.some (.decls [d]) → d.underlying? = Option.some el →
      TypedV2 Γ x (.udvt ⟨d.scope, d.name⟩) → TypedV2 Γ (unwrapE T x) (el.ty .memory)
  | paren {e : Syn .expr} {τ : STy} : TypedV2 Γ e τ → TypedV2 Γ (.tuple (.some e) .nil) τ

abbrev InferredV2 (Γ : Ctx) (e : Syn .expr) := (τ : STy) × TypedV2 Γ e τ

/-- The v1 answer, embedded. -/
def ofV1 {Γ : Ctx} {e : Syn .expr} (r : Inferred Γ e) : InferredV2 Γ e := ⟨r.1, .v1 r.2⟩

/-- `T.wrap(x)` from the operand's answer. -/
def wrapStep (Γ : Ctx) (T : String) (x : Syn .expr) (rx : Option (InferredV2 Γ x)) :
    Option (InferredV2 Γ (wrapE T x)) :=
  match hr : Γ.resolve T with
  | Option.some (.decls [d]) =>
    match hl : d.underlying? with
    | Option.some el =>
      match rx with
      | Option.some ⟨σ, dx⟩ =>
        if hi : σ.implicit Γ.isBase Γ.mapFree (el.ty .memory) = true then
          Option.some ⟨.udvt ⟨d.scope, d.name⟩, .wrap hr hl dx hi⟩
        else Option.none
      | Option.none => Option.none
    | Option.none => Option.none
  | _ => Option.none

/-- `T.unwrap(x)` from the operand's answer: the operand's identity is exactly `T`'s. -/
def unwrapStep (Γ : Ctx) (T : String) (x : Syn .expr) (rx : Option (InferredV2 Γ x)) :
    Option (InferredV2 Γ (unwrapE T x)) :=
  match hr : Γ.resolve T with
  | Option.some (.decls [d]) =>
    match hl : d.underlying? with
    | Option.some el =>
      match rx with
      | Option.some ⟨.udvt T', dx⟩ =>
        if hT : T' = ⟨d.scope, d.name⟩ then
          Option.some ⟨el.ty .memory, .unwrap hr hl (hT ▸ dx)⟩
        else Option.none
      | _ => Option.none
    | Option.none => Option.none
  | _ => Option.none

/-- A member call `T.m(x)` as a conversion, by the member's name. -/
def convStep (Γ : Ctx) (T m : String) (x : Syn .expr) (rx : Option (InferredV2 Γ x)) :
    Option (InferredV2 Γ (.call (.member (.ident T) m) (.positional (.cons x .nil)))) :=
  match m with
  | "wrap" => wrapStep Γ T x rx
  | "unwrap" => unwrapStep Γ T x rx
  | _ => Option.none

/-- The v1 answer where v1 has one, else `alt`. -/
def v1OrElse (Γ : Ctx) (e : Syn .expr) (alt : Option (InferredV2 Γ e)) : Option (InferredV2 Γ e) :=
  match Typed.infer Γ e with
  | Option.some r => Option.some (ofV1 r)
  | Option.none => alt

/-- Result of the syntax traversal: an answer at expressions, nothing elsewhere. -/
def Out (Γ : Ctx) : (c : Cat) → Syn c → Type
  | .expr, e => Option (InferredV2 Γ e)
  | _, _ => Unit

/-- Outside the conversion shapes there is no new answer. -/
def Out.none (Γ : Ctx) : (c : Cat) → (s : Syn c) → Out Γ c s
  | .expr, _ => Option.none
  | .unit, _ | .top, _ | .importAlias, _ | .part _, _ | .inherit, _ | .callArgs, _ | .namedArg, _
  | .modInv, _ | .param, _ | .structMember, _ | .eventParam, _ | .errorParam, _ | .usingAlias, _
  | .using, _ | .fallbackSig, _ | .typeName, _ | .varDecl, _ | .simple, _ | .stmt _, _ | .item _, _
  | .block _, _ | .catchClause _, _ | .yulStmt, _ | .yulExpr, _ | .yulCase, _ | .list _, _
  | .opt _, _ => ()

/-- The answers v2 adds, structural on the syntax: a conversion or parentheses
over the operand's v2 answer. -/
def inferNew (Γ : Ctx) : {c : Cat} → (s : Syn c) → Out Γ c s
  | _, .call (.member (.ident T) m) (.positional (.cons x .nil)) =>
    convStep Γ T m x (v1OrElse Γ x (inferNew Γ x))
  | _, .tuple (.some a) .nil => (v1OrElse Γ a (inferNew Γ a)).map fun r => ⟨r.1, .paren r.2⟩
  | c, s => Out.none Γ c s

/-- **v2 inference**: the v1 answer where v1 has one, else what `inferNew` adds. -/
def TypedV2.infer (Γ : Ctx) (e : Syn .expr) : Option (InferredV2 Γ e) :=
  v1OrElse Γ e (inferNew Γ e)

/-- The inferred v2 type. -/
def inferTy (Γ : Ctx) (e : Syn .expr) : Option STy := (TypedV2.infer Γ e).map Sigma.fst

end Solidity.Source.InferV2
