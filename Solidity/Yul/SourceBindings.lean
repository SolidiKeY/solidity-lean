import Solidity.Source.Resolved

/-! Actual S01 local bindings for Yul adapters. Resolve in the original Ctx
before constructing the intrinsic Idx. No declaration filtering, solc-ID
provenance, value classification, physical view or execution meaning is supplied
by this module. In particular an unsupported local must not expose a declaration
with the same name. -/
namespace Solidity.Yul

structure SourceLocalRef (ctx : Solidity.Source.Ctx) where
  {ty : Solidity.Source.STy}
  index : Solidity.Source.Idx ctx.tys ty

/-- Independent S01 name resolution and exact type-at-position premises. -/
inductive SourceLocalD (ctx : Solidity.Source.Ctx) (name : String) :
    SourceLocalRef ctx → Type where
  | intro (position : Nat) {ty : Solidity.Source.STy}
      (resolution : Solidity.Source.Resolves ctx.env (ctx.locals.map Prod.fst)
        ctx.scope name (.loc position))
      (typed : ctx.tys[position]? = some ty) :
      SourceLocalD ctx name ⟨Solidity.Source.Idx.ofGet? ctx.tys position typed⟩

def checkSourceLocal (ctx : Solidity.Source.Ctx) (name : String) :
    Option ((ref : SourceLocalRef ctx) × SourceLocalD ctx name ref) :=
  match hr : ctx.resolve name with
  | none => none
  | some (.decls _) => none
  | some (.builtin _) => none
  | some (.loc position) =>
    match ht : ctx.tys[position]? with
    | none => none
    | some _ty => some ⟨⟨Solidity.Source.Idx.ofGet? ctx.tys position ht⟩,
        .intro position (Solidity.Source.Env.resolve_sound hr) ht⟩

theorem SourceLocalD.complete {ctx name ref} (d : SourceLocalD ctx name ref) :
    checkSourceLocal ctx name = some ⟨ref, d⟩ := by
  cases d with
  | intro position resolution typed =>
    unfold checkSourceLocal
    have hr : ctx.resolve name = some (.loc position) := resolution.resolve
    split
    · next found => rw [hr] at found; cases found
    · next ds found => rw [hr] at found; cases found
    · next builtin found => rw [hr] at found; cases found
    · next selected found =>
      have same := Option.some.inj (found.symm.trans hr)
      cases same
      split
      · next absent => rw [typed] at absent; cases absent
      · next actual foundType =>
        have same := Option.some.inj (foundType.symm.trans typed)
        cases same
        rfl

def SourceLocalD.typed {ctx name ref} (d : SourceLocalD ctx name ref) :
    Solidity.Source.Typed ctx (.ident name) ref.ty :=
  SourceLocalD.casesOn (motive := fun ref _ =>
    Solidity.Source.Typed ctx (.ident name) ref.ty) d
    (intro := fun _ _ resolution typed => .loc resolution.resolve typed)

theorem SourceLocalD.typed_toR {ctx name ref} (d : SourceLocalD ctx name ref) :
    d.typed.toR = Solidity.Source.RExpr.local ref.index := by
  cases d
  rfl



end Solidity.Yul
