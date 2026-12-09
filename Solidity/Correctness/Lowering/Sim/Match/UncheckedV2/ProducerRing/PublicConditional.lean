import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.ProducerRing.KnotV2Production
import Solidity.Goals.ElabTotal

/-! The local ring fragment at the public `elabStmtP`, from the one hypothesis
`hk : Solidity.Goals.elabKernelTotal`. The public statement and hoister equations are read
off `hk`'s clauses. The public run equals the V2 run: unsigned at every measure, signed
under the three measure admissions (met by `level`). The actual `unchecked { d = a op b; }`
block, entered from any scope, is composed with lowering, placement and the simulations.
No emitted-program equation is assumed, and `hk` is not discharged here. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing
open Solidity.Goals.Shrink.Lowering Solidity.Lowering.G16.Arithmetic Solidity.Lowering.V07
open Solidity.ElabAgree
local instance : FreshNames := productionNames
namespace Public
open KnotV2
/-- A measure admitting the signed chain: statement, generated cast, word conversion. -/
def level : ElabV2.Call → ElabScope → Nat
  | .stmt _, _ => 2
  | .hoist (.call _ [.name _]), _ => 0
  | .hoist _, _ => 1
  | _, _ => 0

variable (hk : Solidity.Goals.elabKernelTotal) (K : Contract)
include hk

/-- The public statement entry's defining equation, from `hk`'s clauses. -/
theorem stmt_eq : elabStmtP K = elabStmtPWith K (elabRec K ()) := by
  obtain ⟨⟨_, _, hP, _⟩, names, _⟩ := hk.1 K
  exact names.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hP

/-- The public record's hoister satisfies its defining equation, from `hk`. -/
theorem rec_hoist_eq : (elabRec K ()).hoist = hoistWith K (elabRec K ()) :=
  (hk.1 K).1.2.2.2.2.2

/-- The public hoister's defining equation, from `hk`'s clauses. -/
theorem hoist_eq : hoist K = hoistWith K (elabRec K ()) :=
  (hk.1 K).2.1.1.symm.trans (rec_hoist_eq hk K)

/-- The public call dispatch sends a local's word conversion to the cast capture. -/
theorem hoist_uint (x : String) (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo)
    (plain : Semantics.lookupBy "uint" K.enums = none) :
    hoist K (.call "uint" [.name x]) sc st m = castCapture K "uint" (.name x) sc st m := by
  rw [hoist_eq hk K, Conversion.hoistWith_conversion_single K _ sc st m "uint" (.name x) .cast
    (by rw [UncheckedQuotRemProducerV2.select_uint, plain])]
  change (castCapture K "uint" (.name x) sc st m >>= _) = _
  cases castCapture K "uint" (.name x) sc st m <;> rfl

theorem binop_uint (op : RingOp) (a b : String) (sc : ElabScope) (st : ECtx × Nat)
    (m : CallMemo) (plain : Semantics.lookupBy "uint" K.enums = none) :
    hoistBinopWith K (hoist K) (rawOp op) (.call "uint" [.name a]) (.call "uint" [.name b])
        sc st m =
      (wordPair K a b >>= fun (P, u, v) => pure (P, RawExpr.binop (rawOp op)
        (if K.evalOrder.binaryLeftToRight then u else v)
        (if K.evalOrder.binaryLeftToRight then v else u))) sc st m := by
  have leaf (x : String) (st : ECtx × Nat) (m : CallMemo) := hoist_uint hk K x sc st m plain
  rw [hoistBinop_uint_names]
  cases order : K.evalOrder.binaryLeftToRight <;>
    simp only [wordPair, order, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  · exact bind_eq (leaf b _ _) fun _ _ _ _ => bind_eq (leaf a _ _) fun _ _ _ _ => rfl
  · exact bind_eq (leaf a _ _) fun _ _ _ _ => bind_eq (leaf b _ _) fun _ _ _ _ => rfl

omit hk in
/-- One public statement run is one public block run, and likewise at V2. -/
theorem block_eq {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : ElabV2.Call → ElabScope → α)
    (s : RawStmt) (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo)
    (h : elabStmtP K s sc st m = elabStmtPV2 μ K s sc st m) :
    elabStmtsP K [s] sc st m = elabStmtsPV2 μ K [s] sc st m := by
  change (elabStmtP K s sc st m >>= fun p => _) = (elabStmtPV2 μ K s sc st m >>= fun p => _)
  rw [h]
  rfl

omit hk in
/-- An `unchecked` block passes the statement entry unchanged, for any callback record
whose statement hoister keeps it. -/
theorem unchecked_entry (rc : ElabRec K) (ss : List RawStmt) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (hh : rc.hoistStmt (.unchecked ss) = pure ([], .unchecked ss)) :
    elabStmtPWith K rc (.unchecked ss) sc st memo = rc.elabStmt1 (.unchecked ss) sc st memo := by
  have hmap {m : Type → Type} [Monad m] (f : RawExpr → m RawExpr) :
      RawStmt.mapExprsM f (.unchecked ss) = pure (.unchecked ss) := rfl
  have hbytes (Γ : ECtx) : bytesStmt K Γ (.unchecked ss) = pure (.unchecked ss) := rfl
  have lift_pure {β : Type} (x : β) : ElabM.lift (pure x) = (pure x : ElabM β) := rfl
  revert st memo
  change Agree sc _ _
  intro st memo
  simp [hmap, hbytes, lift_pure, elabStmtPWith, RawStmt.exprs, hh]
  rfl

/-- The public `unchecked` wrapper, entered from any scope: its block run is the public
run of the rewritten assignment in the unchecked scope, with the outer context restored. -/
theorem wrapper_eq (op : RingOp) (d a b : String) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) :
    elabStmtsP K [.unchecked [originalAssignment op d a b]] sc st memo =
      (elabStmtsP K [rawAssignment op d a b] {sc with unchecked := true, top := false}
        st memo >>= fun r => pure ((r.1.1 ++ [], (st.1, r.1.2.2)), r.2)) := by
  change (elabStmtP K _ sc st memo >>= fun p => _) = _
  rw [stmt_eq hk K, unchecked_entry K _ _ sc st memo rfl]
  change ((do let body ← ElabM.lift (uncheckStmts [originalAssignment op d a b])
              withReader (fun sc : ElabScope => {sc with unchecked := true})
                (elabBranchWith K (elabStmtP K) body)) sc st memo >>= fun p => _) = _
  rw [show uncheckStmts [originalAssignment op d a b] = .ok [rawAssignment op d a b] from
    uncheck_assignment op d a b]
  cases inner : elabStmtsP K [rawAssignment op d a b]
    {sc with unchecked := true, top := false} st memo <;>
  · change ((elabStmtsP K _ _ st memo >>= _) >>= _) = _
    rw [inner]
    rfl

/-- A public receipt of the wrapped block is the public receipt of the rewritten
assignment in the unchecked scope: same parts, counter and memo, outer context restored. -/
theorem wrapper_receipt (op : RingOp) (d a b : String) (sc : ElabScope) (st st' : ECtx × Nat)
    (memo m : CallMemo) (parts : SProg K)
    (receipt : elabStmtsP K [.unchecked [originalAssignment op d a b]] sc st memo =
      .ok ((parts, st'), m)) :
    ∃ inner : ECtx × Nat, elabStmtsP K [rawAssignment op d a b]
        {sc with unchecked := true, top := false} st memo = .ok ((parts, inner), m) ∧
      st' = (st.1, inner.2) := by
  rw [wrapper_eq hk K] at receipt
  cases h : elabStmtsP K [rawAssignment op d a b] {sc with unchecked := true, top := false}
      st memo with
  | error e => rw [h] at receipt; cases receipt
  | ok v =>
    rw [h] at receipt
    cases receipt
    exact ⟨v.1.2, by rw [List.append_nil], rfl⟩

section Signed
variable (Γ : ECtx) (d a b : String) (bits k : Nat)
  (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (op : RingOp)
  (separateSecond : Var.ofName (toString (Var.fresh "se" k)) ≠
    Var.ofName (if K.evalOrder.binaryLeftToRight then b else a))
  (ha : Semantics.lookupBy a Γ = some (.val .int bits)) (hb : Semantics.lookupBy b Γ = some (.val .int bits))
  (ia ib : Idx Γ.toNCtx.ctx (.val .int)) (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
  (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
  (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
  (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib) (sc : ElabScope) (memo : CallMemo)
  (plainU : Semantics.lookupBy "uint" K.enums = none)
  (plainI : Semantics.lookupBy (tyName .int bits) K.enums = none)
include valid separateSecond ha hb hta hia htb hib plainU plainI

/-- The public call dispatch is exactly the three signed captures of the generated cast. -/
theorem signed_hoist :
    hoist K (.call (tyName .int bits)
        [.binop (rawOp op) (.call "uint" [.name a]) (.call "uint" [.name b])]) sc (Γ, k) memo =
      signedHoisted K bits op a b sc (Γ, k) memo := by
  rw [hoist_eq hk K, Conversion.hoistWith_conversion_single K _ sc _ memo _ _ .cast
      (by rw [UncheckedQuotRemProducerV2.select_signed_width K sc bits valid, plainI]),
    rec_hoist_eq hk K, hoistWith_ring K _ op _ _ (by cases op <;> rfl)]
  change ((hoistBinopWith K (hoist K) _ _ _ >>= _) >>= _) sc (Γ, k) memo = _
  simp only [bind_assoc, pure_bind]
  unfold signedHoisted
  refine bind_eq (binop_uint hk K op a b sc _ memo plainU) ?_
  rintro ⟨P, e⟩ st m run
  obtain ⟨⟨P', u, v⟩, st', m', hw, hp⟩ := bind_ok run
  obtain ⟨rfl, rfl, rfl, rfl⟩ := wordPair_ok K Γ a b bits k separateSecond ha hb ia ib
    hta hia htb hib sc memo P' u v st' m' hw
  cases hp
  clear hw run
  cases order : K.evalOrder.binaryLeftToRight <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    (refine (bind_val (narrowCapture_ring K op _ _ sc _ m)).trans ?_
     dsimp only
     rw [List.append_nil]
     rfl)

variable (hd : Semantics.lookupBy d Γ = some (.val .int bits)) (id : Idx Γ.toNCtx.ctx (.val .int))
  (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .int))
  (hid : Γ.toNCtx.idx (Var.ofName d) (.val .int) = .ok id)
  (separateDest : ∀ j ∈ [k, k + 1, k + 2], Var.ofName (toString (Var.fresh "se" j)) ≠ Var.ofName d)
  (unchecked : sc.unchecked = true)
include hd htd hid separateDest unchecked

/-- The public statement entry of the signed assignment is exactly the capture helpers,
then writeback. -/
theorem signed_stmt :
    elabStmtP K (rawAssignment op d a b) sc (Γ, k) memo =
      (signedHoisted K bits op a b >>= fun (P, r) =>
        elabStmt1 K (.assign (.name d) r) >>= fun R => pure (P ++ R)) sc (Γ, k) memo := by
  have sep (j) (hj : j ∈ [k, k + 1, k + 2]) : d ≠ toString (Var.fresh "se" j) :=
    fun h => separateDest j hj (congrArg Var.ofName h.symm)
  rw [stmt_eq hk K]
  obtain ⟨T, eq, spec⟩ := stmt_factor K (elabRec K ()) Γ op d a b .int bits k _ sc memo
    unchecked hd ha hb (narrow_signed_local_ring K Γ op a b bits ha hb)
  rw [eq, bind_run]
  dsimp only
  rw [show (elabRec K ()).hoistStmt = hoistStmtWith K (elabRec K ()) from (hk.1 K).1.2.2.2.2.1,
    hoistStmt_name K _ Γ d _ .int id sc k memo
    (by rw [synth, htd]; simp only [hid, bind, Except.bind, pure, Except.pure])
    (by show (castTy? _).isSome = true; rw [signed_ring_cast_type bits valid]; rfl)]
  change (hoistAssignWith K (hoist K) _ _ sc (Γ, k) memo >>= _) = _
  obtain ⟨T', eq', spec'⟩ := hoistAssign_name K (hoist K) d _ rfl
  rw [eq', bind_run, hoistTop_call K _ _ _ (by cases op <;> rfl),
    signed_hoist hk K Γ a b bits k valid op separateSecond ha hb ia ib hta hia htb hib sc memo
      plainU plainI, bind_run]
  cases run : signedHoisted K bits op a b sc (Γ, k) memo with
  | error e => rfl
  | ok v =>
    obtain ⟨⟨⟨P, e⟩, st⟩, m⟩ := v
    obtain ⟨rfl, rfl, rfl⟩ := signedHoisted_ok K Γ a b bits k valid op separateSecond ha hb ia ib
      hta hia htb hib sc memo _ _ _ _ run
    have ty3 : (signedCtx Γ bits k).toNCtx.lookupTy (Var.ofName d) = some (.val .int) := by
      change (if Var.ofName _ = Var.ofName d then _ else if Var.ofName _ = Var.ofName d then _
        else if Var.ofName _ = Var.ofName d then _ else _) = _
      simp only [separateDest _ (List.mem_cons_self), separateDest (k + 1) (by simp),
        separateDest (k + 2) (by simp), ↓reduceIte]
      exact htd
    dsimp only [bind, Except.bind]
    rw [spec' _ _ sc _ _ .int ty3]
    dsimp only
    rw [spec _ _ _ _ (by simp [widthPath?, Semantics.lookupBy, sep k (by simp),
      sep (k + 1) (by simp), sep (k + 2) (by simp), hd])]
    rfl
/-- Public signed receipt: under the three measure admissions the public statement run is
the V2 run. -/
theorem signed_stmt_v2 {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : ElabV2.Call → ElabScope → α)
    (wa : WellFoundedRelation.rel (μ (.hoist (.call "uint" [.name a])) sc)
      (μ (.hoist (.call (tyName .int bits)
        [.binop (rawOp op) (.call "uint" [.name a]) (.call "uint" [.name b])])) sc))
    (wb : WellFoundedRelation.rel (μ (.hoist (.call "uint" [.name b])) sc)
      (μ (.hoist (.call (tyName .int bits)
        [.binop (rawOp op) (.call "uint" [.name a]) (.call "uint" [.name b])])) sc))
    (wc : WellFoundedRelation.rel (μ (.hoist (.call (tyName .int bits)
        [.binop (rawOp op) (.call "uint" [.name a]) (.call "uint" [.name b])])) sc)
      (μ (.stmt (rawAssignment op d a b)) sc)) :
    elabStmtP K (rawAssignment op d a b) sc (Γ, k) memo =
      elabStmtPV2 μ K (rawAssignment op d a b) sc (Γ, k) memo :=
  (signed_stmt hk K Γ d a b bits k valid op separateSecond ha hb ia ib hta hia htb hib sc memo
    plainU plainI hd id htd hid separateDest unchecked).trans
    (signed_stmt_eq μ K Γ d a b bits k valid op separateSecond ha hb ia ib hta hia htb hib sc
      memo plainU plainI wa wb hd id htd hid separateDest unchecked wc).symm

variable (st : ECtx × Nat) (m : CallMemo) (parts : SProg K)
  (placed : (Δ : Ctx) × Prog K Γ.toNCtx.ctx Δ)
  (chain : SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx parts = .ok placed)
  (C : Source.Ctx) (L : List (String × Source.STy))
  (member : LocalRing C L (SignedWidthCasts.ty bits valid) d a b)
  (G : Source.Glob C.env) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph C.env))
  (src : Source.EMState C.env (Source.tysOf L)) (tgt : State K Γ.toNCtx.ctx)
  (cm : ContextMap (Source.tysOf L) Γ.toNCtx.ctx)
  (related : cm.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
  (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
  (destMap : cm.slot (Source.Idx.ofGet? _ member.destIndex member.destType) = ⟨.val .int, id⟩)
  (leftMap : cm.slot (Source.Idx.ofGet? _ member.leftIndex member.leftType) = ⟨.val .int, ia⟩)
  (rightMap : cm.slot (Source.Idx.ofGet? _ member.rightIndex member.rightType) = ⟨.val .int, ib⟩)
  (x y : Int)
  (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧ x ≤ (SignedWidthCasts.ty bits valid).hi)
  (hy : (SignedWidthCasts.ty bits valid).lo ≤ y ∧ y ≤ (SignedWidthCasts.ty bits valid).hi)
  (readA : src.1.get (Source.Idx.ofGet? _ member.leftIndex member.leftType) = .int x hx)
  (readB : src.1.get (Source.Idx.ofGet? _ member.rightIndex member.rightType) = .int y hy)
include chain related glob frame destMap leftMap rightMap readA readB

omit unchecked in
/-- Public output of the actual block `unchecked { d = a op b; }`, entered from any scope:
its lowering result, public receipt and placement give the Source spelling, the emitted
program, the restored context and the four simulation exports. -/
theorem signed_wrapped_production (tables : Total.Decode.Tables) (raw : List RawStmt)
    (after : ECtx × Nat) (memo' : CallMemo)
    (lowered : (((lowerAt none [.unchecked [originalAssignment op d a b]]).run sc).run
      (Γ, k)).run memo = .ok ((raw, after), memo'))
    (receipt : elabStmtsP K raw sc after memo' = .ok ((parts, st), m)) :
    Total.Spells.ItemsT tables .body raw (sourceItems op d a b) ∧
    ∃ program : Prog K Γ.toNCtx.ctx (.val .int :: .val .uint :: .val .uint :: Γ.toNCtx.ctx),
      placed = ⟨_, program⟩ ∧ m = memo ∧ st = (Γ, k + 3) ∧
      (let thin : Thin Γ.toNCtx.ctx (.val .int :: .val .uint :: .val .uint :: Γ.toNCtx.ctx) :=
         .drop (.drop (.drop .refl))
       let run := fun n => (Source.execS G F n nps ph
         (.block (member.derivation op).toR) src.1).run (.nil, src.2)
       (∀ n, (run n).1 ≠ .error .timeout →
         diagramV3.Final cm thin (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
       (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
       (∀ n, program.runF n tgt ≠ .error .diverge →
         ∃ j, diagramV3.Final cm thin (run j) (program.runF n tgt)) ∧
       (∀ n, ∃ post, program.runF n tgt = .ok post ∧ FrameRel G F post.st)) := by
  cases Except.ok.inj ((lower_unchecked_assignment op d a b sc ⟨(Γ, k), memo⟩).symm.trans lowered)
  obtain ⟨inner, run, rfl⟩ := wrapper_receipt hk K op d a b sc _ st memo m parts receipt
  obtain ⟨program, hp, hm, hs, sim⟩ := KnotV2.signed_production level K Γ d a b bits k valid op
    separateSecond ha hb ia ib hta hia htb hib {sc with unchecked := true, top := false} memo
    plainU plainI hd id htd hid separateDest rfl _ _ inner _ m parts placed
    (lower_assignment op d a b _ ⟨(Γ, k), memo⟩) ((block_eq K level _ _ _ memo (signed_stmt_v2
      hk K Γ d a b bits k valid op separateSecond ha hb ia ib hta hia htb hib _ memo plainU plainI
      hd id htd hid separateDest rfl level Nat.one_pos Nat.one_pos (Nat.lt_succ_self 1))).symm.trans
      run) chain C L member G F nps ph src tgt cm related glob frame destMap leftMap rightMap x y
    hx hy readA readB
  exact ⟨source_spelling tables op d a b, program, hp, hm, by rw [hs], sim⟩
end Signed

section Unsigned
variable (Γ : ECtx) (d a b : String) (bits k : Nat)
  (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (op : RingOp)
  (hd : Semantics.lookupBy d Γ = some (.val .uint bits))
  (ha : Semantics.lookupBy a Γ = some (.val .uint bits))
  (hb : Semantics.lookupBy b Γ = some (.val .uint bits))
  (id ia ib : Idx Γ.toNCtx.ctx (.val .uint))
  (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .uint))
  (hid : Γ.toNCtx.idx (Var.ofName d) (.val .uint) = .ok id)
  (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
  (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
  (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .uint))
  (hib : Γ.toNCtx.idx (Var.ofName b) (.val .uint) = .ok ib)
  (sc : ElabScope) (memo : CallMemo) (unchecked : sc.unchecked = true)
include hd ha hb htd hid unchecked

/-- Public unsigned receipt: the public statement run is the V2 run, at every measure. -/
theorem unsigned_stmt_v2 {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : ElabV2.Call → ElabScope → α) :
    elabStmtP K (rawAssignment op d a b) sc (Γ, k) memo =
      elabStmtPV2 μ K (rawAssignment op d a b) sc (Γ, k) memo := by
  have wd : widthPath? K Γ (.name d) = none := by simp [widthPath?, hd]
  have narrow := narrow_unsigned_local_ring K Γ op a b bits ha hb
  have pubH := hoistStmt_unsigned_ring K op d a b bits Γ id htd hid sc k memo
  rw [KnotV2.unsigned_stmt μ K Γ d a b bits k op hd ha hb id htd hid sc memo unchecked,
    stmt_eq hk K]
  obtain ⟨T, eq, spec⟩ := stmt_factor K (elabRec K ()) Γ op d a b .uint bits k _ sc memo
    unchecked hd ha hb narrow
  rw [eq, narrow, bind_run]
  have hs : (elabRec K ()).hoistStmt = hoistStmt K := (hk.1 K).2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : (elabRec K ()).elabStmt1 = elabStmt1 K := (hk.1 K).2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have okb {β γ : Type} (v : β) (f : β → Except String γ) : (Except.ok v >>= f) = f v := rfl
  have s2 := fun P e => spec P e (Γ, k) memo wd
  dsimp only at pubH ⊢
  by_cases wide : 256 ≤ bits <;> simp only [wide, ↓reduceIte] at pubH ⊢ <;>
    simp only [hs, h1, okb, bind_run, pubH, s2]

variable (st : ECtx × Nat) (m : CallMemo) (parts : SProg K)
  (placed : (Δ : Ctx) × Prog K Γ.toNCtx.ctx Δ)
  (chain : SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx parts = .ok placed)
  (C : Source.Ctx) (L : List (String × Source.STy))
  (member : LocalRing C L (UnsignedNarrowing.ty bits valid) d a b)
  (G : Source.Glob C.env) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph C.env))
  (src : Source.EMState C.env (Source.tysOf L)) (tgt : State K Γ.toNCtx.ctx)
  (cm : ContextMap (Source.tysOf L) Γ.toNCtx.ctx)
  (related : cm.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
  (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
  (destMap : cm.slot (Source.Idx.ofGet? _ member.destIndex member.destType) = ⟨.val .uint, id⟩)
  (leftMap : cm.slot (Source.Idx.ofGet? _ member.leftIndex member.leftType) = ⟨.val .uint, ia⟩)
  (rightMap : cm.slot (Source.Idx.ofGet? _ member.rightIndex member.rightType) = ⟨.val .uint, ib⟩)
  (x y : Int)
  (hx : (UnsignedNarrowing.ty bits valid).lo ≤ x ∧ x ≤ (UnsignedNarrowing.ty bits valid).hi)
  (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
  (readA : src.1.get (Source.Idx.ofGet? _ member.leftIndex member.leftType) = .int x hx)
  (readB : src.1.get (Source.Idx.ofGet? _ member.rightIndex member.rightType) = .int y hy)
include hta hia htb hib chain related glob frame destMap leftMap rightMap readA readB

omit unchecked in
/-- Public output of the actual block `unchecked { d = a op b; }`, entered from any scope:
its lowering result, public receipt and placement give the Source spelling, the emitted
program, the unchanged states and the four simulation exports. -/
theorem unsigned_wrapped_production (tables : Total.Decode.Tables) (raw : List RawStmt)
    (after : ECtx × Nat) (memo' : CallMemo)
    (lowered : (((lowerAt none [.unchecked [originalAssignment op d a b]]).run sc).run
      (Γ, k)).run memo = .ok ((raw, after), memo'))
    (receipt : elabStmtsP K raw sc after memo' = .ok ((parts, st), m)) :
    Total.Spells.ItemsT tables .body raw (sourceItems op d a b) ∧
    ∃ program : Prog K Γ.toNCtx.ctx Γ.toNCtx.ctx,
      placed = ⟨_, program⟩ ∧ m = memo ∧ st = (Γ, k) ∧
      (let run := fun n => (Source.execS G F n nps ph
        (.block (member.derivation op).toR) src.1).run (.nil, src.2)
       (∀ n, (run n).1 ≠ .error .timeout →
         diagramV3.Final cm .refl (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
       (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
       (∀ n, program.runF n tgt ≠ .error .diverge →
         ∃ j, diagramV3.Final cm .refl (run j) (program.runF n tgt)) ∧
       FrameRel G F (tgt.setLocal id (integerValue (UnsignedNarrowing.ty bits valid)
         ((UnsignedNarrowing.ty bits valid).wrap (op.calculate x y))
         ((UnsignedNarrowing.ty bits valid).wrap_mem (op.calculate x y))))) := by
  cases Except.ok.inj ((lower_unchecked_assignment op d a b sc ⟨(Γ, k), memo⟩).symm.trans lowered)
  obtain ⟨inner, run, rfl⟩ := wrapper_receipt hk K op d a b sc _ st memo m parts receipt
  obtain ⟨program, hp, hm, hs, sim⟩ := KnotV2.unsigned_production level K Γ d a b bits k valid op
    hd ha hb id ia ib htd hid hta hia htb hib {sc with unchecked := true, top := false} memo rfl
    _ _ inner _ m parts placed (lower_assignment op d a b _ ⟨(Γ, k), memo⟩)
    ((block_eq K level _ _ _ memo (unsigned_stmt_v2 hk K Γ d a b bits k op hd ha hb id htd hid
      _ memo rfl level)).symm.trans run) chain C L member G F nps ph src tgt cm related glob frame
    destMap leftMap rightMap x y hx hy readA readB
  exact ⟨source_spelling tables op d a b, program, hp, hm, by rw [hs], sim⟩
end Unsigned

end Public
end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing
