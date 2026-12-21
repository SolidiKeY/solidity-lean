import Solidity.Theory.Progress.Calls
import Solidity.Theory.Progress.Leaves
import Solidity.Lowering.P9.FunctionCatalog


namespace Solidity.Theory.Progress

open Solidity.Source Solidity.Source.Progress EM

variable {E : Env} {X : StmtExt E} {A : Decl → Prop} {G : Glob E} {c : String}


theorem stmt_progress (hG : CallsOKX X A G c) (hS : X.Sound G A (· = c)) (F : Fr) (hc : F.contract = c)
    (n nps : Nat) (ph : Option (Ph E)) {R : List STy} {M : Bool} {k : SCtx} {Γ Γ' : RCtx}
    (s : RStmt E R M k Γ Γ') (l : Locals E.layout Γ) (hf : SFrag X A s) (ho : s.OpsOK)
    (hfr : BodyFrame nps R Γ) (x : Locals E.layout [] × St E) : Ends ((execS G F n nps ph s l).run x).1 :=
  NS.ends ((fragXAt hG hS n).stmt.execS F hc nps ph s l hf ho hfr).ns x




theorem callsOKX_none (X : StmtExt E) (G : Glob E) (c : String) : CallsOKX X (fun _ => False) G c :=
  fun _ _ _ _ h => h.elim

theorem tuple_stmt_progress (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Ph E)) {R : List STy} {M : Bool}
    {k : SCtx} {Γ Γ' : RCtx} (s : RStmt E R M k Γ Γ') (l : Locals E.layout Γ)
    (hf : SFrag (StmtExt.none E) (fun _ => False) s) (ho : s.OpsOK) (hfr : BodyFrame nps R Γ)
    (x : Locals E.layout [] × St E) : Ends ((execS G F n nps ph s l).run x).1 :=
  stmt_progress (c := F.contract) (callsOKX_none _ G F.contract) (StmtExt.none_sound G _ _) F rfl n nps ph s l hf ho hfr x


theorem SFrag.cast_out {X : StmtExt E} {A : Decl → Prop} {R : List STy} {M : Bool} {k : SCtx} {Γ Γ₁ Γ₂ : RCtx}
    (h : Γ₁ = Γ₂) (s : RStmt E R M k Γ Γ₁) (hs : SFrag X A s) :
    SFrag X A (cast (congrArg (RStmt E R M k Γ) h) s) := by
  subst h
  exact hs

theorem StmtD.declTuple_frag {C : Source.Ctx} {X : StmtExt C.env} {A : Decl → Prop} {k : SCtx} {L : List (String × STy)}
    {h : Nat} {d : Syn .varDecl} {ds : Syn (.list (.opt .varDecl))} {e : Syn .expr}
    {slots : List (Option (String × STy))} {σs : List STy}
    (hs : C.tupleSlots h d ds = some slots) (de : Typed (C.at L) e (.tuple σs))
    (hf : slotsFit C.isBase C.mapFree (slots.map (Option.map Prod.snd)) σs = true)
    (hi : TupleInit A de.toR) (ho : SlotsOK (slots.map (Option.map Prod.snd)) σs) :
    SFrag X A (StmtD.declTuple (k := k) hs de hf).toR :=
  SFrag.cast_out (pushSlots_tys slots L).symm _ (.declTuple _ _ _ hi ho)

section
open Solidity.Lowering.P9

variable {res : Resolution} {G : Glob res.env} {c : String}




end

end Solidity.Theory.Progress
