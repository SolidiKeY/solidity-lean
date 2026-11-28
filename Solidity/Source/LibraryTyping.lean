import Solidity.Source.ExpressionTyping

namespace Solidity.Source

def Ctx.libraryQualifier (C : Ctx) (receiver : Syn .expr) : Option String := by
  apply Syn.casesOn (motive := fun {_} _ => Option String) receiver
  case ident =>
    intro name
    exact match C.resolve name with
    | Option.some (.decls [d]) => if d.kind == .library then Option.some d.name else Option.none
    | _ => Option.none
  all_goals (intros; exact Option.none)

def Syn.libraryUsings (E : Env) (scope : Option String) (ty : STy)
    {c : Cat} (s : Syn c) : List IdPath := by
  apply Syn.casesOn (motive := fun {_} _ => List IdPath) s
  case unit => intro xs; exact xs.libraryUsings E scope ty
  case cons => intro _ x xs; exact x.libraryUsings E scope ty ++ xs.libraryUsings E scope ty
  case topPart => intro x; exact x.libraryUsings E scope ty
  case contract => intro _ _ _ _ body; exact body.libraryUsings E scope ty
  case library => intro _ body; exact body.libraryUsings E scope ty
  case usingPart => intro _ u; exact u.libraryUsings E scope ty
  case usingPath =>
    intro lib target _
    cases target with
    | none => exact [lib]
    | some t => exact if (t.ty E scope .storage).any (fun actual => actual.same (ty.withLoc .storage)) then [lib] else []
  all_goals (intros; exact [])
termination_by structural s

def Ctx.libraryArgs (C : Ctx) (receiver : Syn .expr) (args : Syn (.list .expr)) : Syn (.list .expr) :=
  if (C.libraryQualifier receiver).isSome then args else .cons receiver args

example (C : Ctx) (receiver : Syn .expr) (args : Syn (.list .expr))
    (h : (C.libraryQualifier receiver).isSome = true) :
    C.libraryArgs receiver args = args := if_pos h

example (C : Ctx) (receiver : Syn .expr) (args : Syn (.list .expr))
    (h : (C.libraryQualifier receiver).isSome ≠ true) :
    C.libraryArgs receiver args = .cons receiver args := if_neg h

def Ctx.libraryOverloads (C : Ctx) (receiver : Syn .expr) (f : String) (sigmas : List STy) : List Decl :=
  let libs := match C.libraryQualifier receiver with
    | some name => [name]
    | none => match sigmas with
      | [] => []
      | ty :: _ => (C.env.decls.filter (fun (d : Decl) => Option.some d.name == C.scope &&
          (d.kind == DeclKind.contract || d.kind == DeclKind.library))).flatMap fun (d : Decl) =>
          (d.node.libraryUsings C.env C.scope ty).filterMap fun path =>
            match C.env.lookupPath C.scope path with
            | [lib] => if lib.kind == DeclKind.library then Option.some lib.name else none
            | _ => none
  libs.eraseDups.flatMap fun name => extOverloads C.env C.isBase C.mapFree ⟨none, name⟩ f sigmas

def libraryBoundary (ps rs : List STy) : Bool :=
  ps.all (fun ty => ty.isValue || match ty with
    | .bytes .storage | .string .storage | .array .storage _ _ | .struct .storage _ | .mapping _ _ => true
    | _ => false) && rs.all STy.isValue

end Solidity.Source
