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

/-- Contract functions, payable-address payments, storage push/pop and struct
    fields that compete with using-for calls. The argument list excludes the receiver. -/
def Ctx.nativeLibraryMemberFits (C : Ctx) (receiver : STy) (f : String) (args : List STy) : Bool :=
  match receiver with
  | .contract dn => !(extOverloads C.env C.isBase C.mapFree dn f args).isEmpty
  | .address true => (f == "transfer" || f == "send") &&
      argsFit C.isBase C.mapFree args [.int IntTy.u256]
  | .array .storage elem none =>
      (f == "pop" && args.isEmpty) ||
        (f == "push" && (args.isEmpty || argsFit C.isBase C.mapFree args [elem]))
  | .bytes .storage =>
      (f == "pop" && args.isEmpty) ||
        (f == "push" && (args.isEmpty || argsFit C.isBase C.mapFree args [(.fixedBytes 1 (by decide))]))
  | .struct loc dn => (C.env.fieldAt dn loc f).isSome
  | _ => false

def Ctx.inLibrary (C : Ctx) : Bool :=
  match C.scope with
  | none => false
  | some name => (C.env.declared none name).any (·.kind == .library)

private def Ctx.libraryCandidatesOKV2 (C : Ctx) (receiver : Syn .expr) (f : String)
    (sigmas : List STy) (candidates : List Decl) : Bool :=
  let noNative := match C.libraryQualifier receiver, sigmas with
    | none, ty :: args => !C.nativeLibraryMemberFits ty f args
    | _, _ => true
  noNative && !(C.inLibrary && candidates.any (fun d => d.scope == C.scope))

/-- The extra checks on the v1 candidate list. A qualified call has no
    implicit receiver argument, while an attached call has it at the head. -/
def Ctx.libraryTargetOKV2 (C : Ctx) (receiver : Syn .expr) (f : String) (sigmas : List STy) : Bool :=
  C.libraryCandidatesOKV2 receiver f sigmas (C.libraryOverloads receiver f sigmas)

def Ctx.libraryOverloadsV2 (C : Ctx) (receiver : Syn .expr) (f : String) (sigmas : List STy) : List Decl :=
  let candidates := C.libraryOverloads receiver f sigmas
  if C.libraryCandidatesOKV2 receiver f sigmas candidates then candidates else []

theorem Ctx.libraryOverloadsV2_eq_v1 {C : Ctx} {receiver : Syn .expr} {f : String} {sigmas : List STy}
    (ok : C.libraryTargetOKV2 receiver f sigmas = true) :
    C.libraryOverloadsV2 receiver f sigmas = C.libraryOverloads receiver f sigmas := by
  unfold libraryTargetOKV2 at ok
  simp only [libraryOverloadsV2, ok, if_true]

theorem Ctx.libraryOverloadsV2_refused {C : Ctx} {receiver : Syn .expr} {f : String} {sigmas : List STy}
    (refused : C.libraryTargetOKV2 receiver f sigmas = false) :
    C.libraryOverloadsV2 receiver f sigmas = [] := by
  unfold libraryTargetOKV2 at refused
  simp only [libraryOverloadsV2, refused, Bool.false_eq_true, if_false]

/-- Admission after argument typing. The v1 boundary already refuses memory
    copies and is checked after overload resolution. -/
def Ctx.admitLibraryCallV2 (C : Ctx) (receiver : Syn .expr) (f : String) (sigmas : List STy) : Option Decl :=
  match C.libraryOverloadsV2 receiver f sigmas with
  | [d] => do
      let (ps, rs) ← d.fnSig C.env
      if libraryBoundary ps rs then some d else none
  | _ => none

theorem Ctx.admitLibraryCallV2_eq {C : Ctx} {receiver : Syn .expr} {f : String} {sigmas ps rs : List STy}
    {d : Decl} (ok : C.libraryTargetOKV2 receiver f sigmas = true)
    (overload : C.libraryOverloads receiver f sigmas = [d]) (signature : d.fnSig C.env = some (ps, rs)) :
    C.admitLibraryCallV2 receiver f sigmas = if libraryBoundary ps rs then some d else none := by
  simp only [admitLibraryCallV2, libraryOverloadsV2_eq_v1 ok, overload, signature]
  rfl

/-- A target that fails the extra checks is not admitted. -/
example {C : Ctx} {receiver : Syn .expr} {f : String} {sigmas : List STy}
    (refused : C.libraryTargetOKV2 receiver f sigmas = false) :
    C.admitLibraryCallV2 receiver f sigmas = none := by
  simp only [Ctx.admitLibraryCallV2, Ctx.libraryOverloadsV2_refused refused]

/-- A library function with a `bytes memory` parameter is not admitted. -/
example {C : Ctx} {receiver : Syn .expr} {f : String} {sigmas rs : List STy} {d : Decl}
    (ok : C.libraryTargetOKV2 receiver f sigmas = true)
    (overload : C.libraryOverloads receiver f sigmas = [d])
    (signature : d.fnSig C.env = some ([.bytes .memory], rs)) :
    C.admitLibraryCallV2 receiver f sigmas = none :=
  Ctx.admitLibraryCallV2_eq ok overload signature

end Solidity.Source
