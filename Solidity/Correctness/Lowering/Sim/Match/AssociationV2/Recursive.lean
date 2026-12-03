import Solidity.Correctness.Lowering.Sim.Match.AssociationV2.Provenance
import Solidity.Correctness.Lowering.Sim.Match.AssociationV2
import Solidity.Goals.ElabTotal

/-! Recursive association composition for `Solidity.Goals.loweringBySimulation`.
The public equations below use exactly the existing kernel obligation. Trace
existence retains an optional event: it does not assert fresh-frame presence.
Existential Coverage and the universal recursive TotalV2 obligation are distinct.
-/
namespace Solidity.Correctness.Lowering.Sim.AssociationV2.Recursive

open Solidity.ElabCallTrace
open Solidity.Goals.Shrink.Lowering

/-- Actual body binding starts in the selected Source frame's full local
context, including every parameter and return slot. No empty-context premise
or independent body receipt replaces the producer's successful computation. -/
theorem binding_frame {res : Source.Resolution} {d : Source.Decl}
    {s : BindingOutput}
    (h : Total.Version.CalleeBinding.fromResolution res d = some s) :
    s.body.ps = s.frame.ps ∧ s.body.rs = s.frame.rs ∧
      s.body.inModifier = s.frame.inModifier ∧
      s.body.locals = Source.tysOf s.frame.locals := by
  obtain ⟨_, _, _, hf, _, hb⟩ :=
    Total.Version.CalleeBinding.fromResolution_bound h
  have derived : Source.RBody.Derived s.source.res.env d s.body :=
    Source.mem_of_map_val hb
  obtain ⟨frame, after, hf', ⟨D, hps, hrs, hm, hl, _, _⟩, _⟩ := derived
  have same : frame = s.frame := Option.some.inj (hf'.symm.trans hf)
  subst frame
  exact ⟨hps, hrs, hm, hl⟩

/-- The selected producer fixes the complete original parameter/return context.
This preserves slot order and does not infer caller placement or target names. -/
theorem binding_named_context
    {T : Total.Decode.Tables} {R : Total.CallSpellExt.Registry}
    {settings : Source.Settings} {scope : String}
    {leadingParts : Source.Syn (.list (.part false))}
    {fs : List (Name × FunDecl)} {index : Nat} {alias : Name} {d : FunDecl}
    {s : BindingOutput}
    (h : Total.Version.CalleeBinding.fromFunctions T R settings scope leadingParts
      fs index = some s) (hi : fs[index]? = some (alias, d)) :
    s.body.inModifier = false ∧
      s.body.locals = Source.tysOf
        ((((d.params.map (fun p => some p.1) ++ d.rets.map (fun p => some p.1)).zip
          (s.frame.ps ++ s.frame.rs)).map (fun (n, τ) => (n.getD "", τ))).reverse) := by
  obtain ⟨_, _, _, _, _, hb⟩ :=
    Total.Version.CalleeBinding.fromFunctions_bound h hi
  obtain ⟨_, _, _, _, _, _, _, hn, hrn, _, _, _, hm⟩ :=
    Total.Version.CalleeBinding.fromFunctions_frame h hi
  have frame := binding_frame hb
  refine ⟨frame.2.2.1.trans hm, ?_⟩
  rw [frame.2.2.2, Source.Frame.locals, hn, hrn]

/-- Recursive association binds the site's declaration in the contract itself.
A different scope-selected declaration cannot be substituted to obtain Coverage. -/
theorem recursive_declaration {b : Body} {u : Emitted} {alias : Name}
    {d : FunDecl} {ρ : List (String × String)} {ctor selfFrame : Bool}
    {Γf : ECtx} {funs : List (Name × FunDecl)} {k₀ : Nat}
    {sc : ElabScope} {rf : RecFrame}
    (site : b.site = .recursive d ρ ctor selfFrame Γf funs k₀ sc rf)
    (h : CalleeAt b u alias) : Semantics.lookupBy alias u.C.funs = some d := by
  obtain ⟨bindingSite, c, s, _, bound, _, _, _⟩ := h
  have hc : c = ⟨d, ρ, ctor, selfFrame, Γf, funs, k₀⟩ := by
    apply Option.some.inj
    simpa only [request, site, siteCallee] using bound.callee.symm
  subst c
  exact bound.lookup

variable (hk : Solidity.Goals.elabKernelTotal) (C : Solidity.Contract) [FreshNames]
include hk

/-- Extract the public call equation without replacing the kernel obligation
by an assumed producer equation or dropping any call-header parameter. -/
theorem public_call_eq (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (targets ctor fresh self : Bool) :
    elabCallRet C f args res w targets ctor fresh self =
      elabCallRetWith C (elabRec C ()) f args res w targets ctor fresh self := by
  have hn := (hk.1 C).2.1
  rcases hn with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, h⟩
  exact h f args res w targets ctor fresh self

/-- Public erasure is an equality of complete computations, including errors
and both mutable state layers. It does not choose or invent an event. -/
theorem public_trace_erase (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (targets ctor fresh self : Bool) :
    Prod.fst <$> elabCallRetWithTraceV2 C (elabRec C ())
        f args res w targets ctor fresh self =
      elabCallRet C f args res w targets ctor fresh self := by
  rw [elabCallRetWithTraceV2_erase, public_call_eq hk]

/-- The public successful computation and its traced counterpart have exactly
the same result, local context, fresh counter and memo. -/
theorem public_success_iff_trace (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (targets ctor fresh self : Bool)
    (sc : ElabScope) (st finalSt : ECtx × Nat) (memo finalMemo : CallMemo)
    (out : CallResult C) :
    elabCallRet C f args res w targets ctor fresh self sc st memo =
        .ok ((out, finalSt), finalMemo) ↔
      ∃ event, elabCallRetWithTraceV2 C (elabRec C ())
        f args res w targets ctor fresh self sc st memo =
          .ok (((out, event), finalSt), finalMemo) := by
  rw [public_call_eq hk]
  exact elabCallRetWith_eq_ok_iff_traceV2 C (elabRec C ())
    f args res w targets ctor fresh self sc st finalSt memo finalMemo out

end Solidity.Correctness.Lowering.Sim.AssociationV2.Recursive
