import Solidity.Correctness.Lowering.Total.Contract
import Solidity.Semantics.ExecutionObservation
import Solidity.Semantics.Ends
import Solidity.Semantics.AllocBytes

/-! Exact exhaustion propagation for the intrinsic executor. These lemmas use
actual results and states; a finite loop horizon witnesses termination here,
not a Source timeout. Producer coverage and pipeline provenance are separate
obligations, not consequences of these propagation lemmas. -/
namespace Solidity.Correctness.Lowering.Total.IntrinsicExhaustionSites

/-- Mapping a result preserves exhaustion. -/
theorem map_exhausted_iff {α β : Type} (f : α → β) (r : TRes α) :
    r.map f = .error .exhausted ↔ r = .error .exhausted := by
  cases r <;> simp only [Except.map, Except.error.injEq, reduceCtorEq]

/-- Monadic failure retains the exact earlier result or successful operand. -/
theorem bind_exhausted_iff {α β : Type} (r : TRes α) (k : α → TRes β) :
    (r >>= k) = .error .exhausted ↔
      r = .error .exhausted ∨ ∃ a, r = .ok a ∧ k a = .error .exhausted := by
  cases r with
  | error e => simp only [error_bind, Except.error.injEq, reduceCtorEq,
      false_and, exists_false, or_false]
  | ok a =>
    simp only [ok_bind, reduceCtorEq, false_or, Except.ok.injEq]
    constructor
    · intro h; exact ⟨a, rfl, h⟩
    · rintro ⟨_, rfl, h⟩; exact h

/-- Sequence exhaustion retains the exact intermediate state and heap extension. -/
theorem seq_exhausted_iff {C Γ Δ Ω} (first : TStep C Γ Δ) (rest : TStep C Δ Ω)
    (s : State C Γ) :
    TRun.seq first rest s = .error .exhausted ↔
      first s = .error .exhausted ∨
      ∃ o, first s = .ok o ∧ rest o.st = .error .exhausted := by
  have hb := bind_exhausted_iff (first s) fun o => (rest o.st).map
    (fun u => (⟨u.st, o.ext.trans u.ext⟩ : Out C s.H Ω))
  cases hf : first s <;>
    simpa only [TRun.seq, hf, bind, Except.bind, map_exhausted_iff] using hb

/-- Assumption refusal is intrinsic exhaustion, independently of any loop bound. -/
theorem assumeFalse_exhausted {C Γ} (s : State C Γ) :
    Stmt.run s (.assumeFalse : Stmt C Γ Γ) = .error .exhausted := rfl

/-- An exhausted full loop has a finite terminal horizon; the nonterminating
case of the existing executor is divergence, never exhaustion. -/
theorem loop_exhausted_iff {α : Type} (body : α → TRes α) (cond : α → TRes Bool)
    (s : α) :
    TLoop.run body cond s = .error .exhausted ↔
      ∃ n, TLoop.iterN body cond n s = .inr (.error .exhausted) := by
  constructor
  · intro h
    unfold TLoop.run at h
    split at h
    · rename_i done
      obtain ⟨n, hn⟩ := Classical.choose_spec done
      exact ⟨n, h ▸ hn⟩
    · cases h
  · rintro ⟨n, hn⟩
    exact TLoop.run_of_iterN hn

/-- A terminal loop step records whether its guard or its selected body refused. -/
theorem loop_step_exhausted_iff {α : Type} (body : α → TRes α)
    (cond : α → TRes Bool) (s : α) :
    TLoop.step body cond s = .inr (.error .exhausted) ↔
      cond s = .error .exhausted ∨
      cond s = .ok true ∧ body s = .error .exhausted := by
  unfold TLoop.step
  cases hc : cond s with
  | error e => simp only [Sum.inr.injEq, Except.error.injEq, reduceCtorEq,
      false_and, or_false]
  | ok b =>
    cases b with
    | false => simp only [Sum.inr.injEq, Except.ok.injEq, reduceCtorEq, Bool.false_eq_true,
        false_and, or_self]
    | true =>
      cases hb : body s <;>
        simp only [Sum.inr.injEq, Except.error.injEq, reduceCtorEq, true_and,
          false_or]

/-- A finite path of successful loop steps, preserving every intermediate state. -/
inductive LoopPrefix {α : Type} (body : α → TRes α) (cond : α → TRes Bool) :
    α → α → Prop where
  | refl (s) : LoopPrefix body cond s s
  | next {s t u} : TLoop.step body cond s = .inl t →
      LoopPrefix body cond t u → LoopPrefix body cond s u

private theorem terminal_prefix {α : Type} {body : α → TRes α}
    {cond : α → TRes Bool} {s : α} {n : Nat}
    (h : TLoop.iterN body cond n s = .inr (.error .exhausted)) :
    ∃ t, LoopPrefix body cond s t ∧ TLoop.step body cond t = .inr (.error .exhausted) := by
  induction n generalizing s with
  | zero => cases h
  | succ n ih =>
    simp only [TLoop.iterN] at h
    cases hs : TLoop.step body cond s with
    | inl t =>
      rw [hs] at h
      obtain ⟨u, hp, hu⟩ := ih h
      exact ⟨u, .next hs hp, hu⟩
    | inr r =>
      rw [hs] at h
      cases h
      exact ⟨s, .refl s, hs⟩

private theorem prefix_terminal {α : Type} {body : α → TRes α}
    {cond : α → TRes Bool} {s t : α} (hp : LoopPrefix body cond s t)
    (ht : TLoop.step body cond t = .inr (.error .exhausted)) :
    ∃ n, TLoop.iterN body cond n s = .inr (.error .exhausted) := by
  induction hp with
  | refl s => exact ⟨1, by simp only [TLoop.iterN, ht]⟩
  | next hs hp ih =>
    obtain ⟨n, hn⟩ := ih ht
    exact ⟨n + 1, by simp only [TLoop.iterN, hs, hn]⟩

/-- Exact origin at a reachable terminal head, rather than a horizon alone.
The generic guard alternative is eliminated for intrinsic values by their Ends law. -/
theorem loop_origin_iff {α : Type} (body : α → TRes α) (cond : α → TRes Bool)
    (s : α) :
    TLoop.run body cond s = .error .exhausted ↔
      ∃ t, LoopPrefix body cond s t ∧
        (cond t = .error .exhausted ∨ cond t = .ok true ∧ body t = .error .exhausted) := by
  rw [loop_exhausted_iff]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨t, hp, ht⟩ := terminal_prefix hn
    exact ⟨t, hp, (loop_step_exhausted_iff body cond t).mp ht⟩
  · rintro ⟨t, hp, ht⟩
    exact prefix_terminal hp ((loop_step_exhausted_iff body cond t).mpr ht)

/-- For the actual intrinsic loop, exhaustion originates in a reached body;
the guard cannot manufacture it. The path preserves the exact local drops and heap growth. -/
theorem intrinsic_loop_origin_iff {C Γ Δ} (c : Val C Γ .bool) (h : Ext Γ Δ)
    (body : TStep C Γ Δ) (s : State C Γ) :
    TRun.loop c h body s = .error .exhausted ↔
      ∃ t : Out C s.H Γ,
        LoopPrefix
          (fun o : Out C s.H Γ => (body o.st).map fun u => ⟨u.st.drop h, o.ext.trans u.ext⟩)
          (fun o => c.evalT o.st) ⟨s, List.prefix_refl _⟩ t ∧
        c.evalT t.st = .ok true ∧ body t.st = .error .exhausted := by
  simp only [TRun.loop, loop_origin_iff, map_exhausted_iff]
  apply exists_congr
  intro t
  have hn := (Val.evalT_ends t.st c).2
  simp only [hn, false_or]

private theorem bind_ends_exhausted {α β : Type} {r : TRes α}
    (h : r.Ends) (k : α → TRes β) :
    (r >>= k) = .error .exhausted ↔ ∃ a, r = .ok a ∧ k a = .error .exhausted := by
  rw [bind_exhausted_iff]
  simp only [h.2, false_or]

private theorem full_exhausted {α : Type} (full : Bool) (r : TRes α) (h : r.Ends) :
    (if full then .error .exhausted else r) = .error .exhausted ↔ full = true := by
  cases full <;> simp only [Bool.false_eq_true, if_false, if_true, h.2]

/-- A storage-alias push refuses exactly at its successfully resolved full array. -/
theorem alias_push_exhausted_iff {C Γ R} (b : SPath C Γ (.array (.ref R)))
    (hd : (Ty.ref R).defaultOkS = true) (s : State C Γ) :
    (ARhs.push b hd).evalT s = .error .exhausted ↔
      ∃ ref, b.resolveT s = .ok ref ∧ s.storage.full ref = true := by
  rw [ARhs.evalT, bind_ends_exhausted (SPath.resolveT_ends s b)]
  apply exists_congr
  intro ref
  apply and_congr_right
  intro _
  apply full_exhausted
  exact (TRes.Ends.ofOpt _).bind fun _ => TRes.Ends.ok _

/-- Compound push reads its RHS before resolving the receiver. Capacity refusal
occurs before the arithmetic operation on the fresh slot. -/
theorem pushOpAssign_exhausted_iff {C Γ p} (op : BinOp)
    (b : SPath C Γ (.array (.prim p))) (rhs : Val C Γ p) (s : State C Γ) :
    TRun.pushOpAssign op b rhs s = .error .exhausted ↔
      ∃ value, rhs.evalT s = .ok value ∧
        ∃ ref, b.resolveT s = .ok ref ∧ s.storage.full ref = true := by
  rw [TRun.pushOpAssign, bind_ends_exhausted (Val.evalT_ends s rhs)]
  apply exists_congr
  intro value
  apply and_congr_right
  intro _
  rw [bind_ends_exhausted (SPath.resolveT_ends s b)]
  apply exists_congr
  intro ref
  apply and_congr_right
  intro _
  apply full_exhausted
  exact (TRes.Ends.ofOpt _).bind fun a => opStoreT_ends (s.withStorage a.1) op _ value

/-- Increment push refuses after receiver resolution, before appending or bumping. -/
theorem pushIncDec_exhausted_iff {C Γ p} (op : IncDec)
    (b : SPath C Γ (.array (.prim p))) (s : State C Γ) :
    TRun.pushIncDec op b s = .error .exhausted ↔
      ∃ ref, b.resolveT s = .ok ref ∧ s.storage.full ref = true := by
  rw [TRun.pushIncDec, bind_ends_exhausted (SPath.resolveT_ends s b)]
  apply exists_congr
  intro ref
  apply and_congr_right
  intro _
  apply full_exhausted
  exact (TRes.Ends.ofOpt _).bind fun a =>
    (bumpStoreT_ends (s.withStorage a.1) op _).bind fun _ => TRes.Ends.ok _

/-- Ordinary push evaluates the receiver and optional source before checking capacity. -/
theorem push_exhausted_iff {C Γ E} (b : SPath C Γ (.array E))
    (value : Option (Src C Γ E)) (s : State C Γ) :
    TRun.push b value s = .error .exhausted ↔
      ∃ ref, b.resolveT s = .ok ref ∧ ∃ x,
        (match value with
          | none => pure none
          | some r => do pure (some (← r.valueT s).strip) : TRes (Option (SVal E))) = .ok x ∧
        s.storage.full ref = true := by
  rw [TRun.push, bind_ends_exhausted (SPath.resolveT_ends s b)]
  apply exists_congr
  intro ref
  apply and_congr_right
  intro _
  cases value with
  | none =>
    simp only [pure, Except.pure, ok_bind, Except.ok.injEq, exists_eq_left']
    apply full_exhausted
    exact (TRes.Ends.ofOpt _).bind fun _ => TRes.Ends.ok _
  | some r =>
    cases hv : r.valueT s with
    | error e =>
      have hn := (Src.valueT_ends s r).2
      simp only [hv] at hn
      simp only [hv, error_bind, Except.error.injEq, reduceCtorEq, false_and,
        exists_false]
      constructor
      · intro he; cases he; exact hn rfl
      · intro hf; cases hf
    | ok v =>
      simp only [hv, ok_bind, pure, Except.pure, Except.ok.injEq, exists_eq_left']
      apply full_exhausted
      exact (TRes.Ends.ofOpt _).bind fun _ => TRes.Ends.ok _

/-- Deferred push either propagates prefix exhaustion or refuses at the saved
receiver in the prefix result storage, after successfully reading its source. -/
theorem pushAfterPrefix_exhausted_iff {C Γ Δ E} (h : Ext Γ Δ)
    (code : TStep C Γ Δ) (value : Src C Δ E) (ref : SRef C (.ref (.array E)))
    (s : State C Γ) :
    TRun.pushAfterPrefix h code value ref s = .error .exhausted ↔
      code s = .error .exhausted ∨ ∃ o, code s = .ok o ∧
        ∃ v, value.valueT o.st = .ok v ∧ o.st.storage.full ref = true := by
  rw [TRun.pushAfterPrefix, bind_exhausted_iff]
  apply or_congr_right
  apply exists_congr
  intro o
  apply and_congr_right
  intro _
  rw [bind_ends_exhausted (Src.valueT_ends o.st value)]
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  apply full_exhausted
  exact (TRes.Ends.ofOpt _).bind fun _ => TRes.Ends.ok _

/-- Only the branch selected by the successfully evaluated condition can exhaust. -/
theorem ite_exhausted_iff {C Γ Δ Ω} (c : Val C Γ .bool) (ht : Ext Γ Δ)
    (thn : TStep C Γ Δ) (he : Ext Γ Ω) (els : TStep C Γ Ω) (s : State C Γ) :
    TRun.ite c ht thn he els s = .error .exhausted ↔
      ∃ v, c.evalT s = .ok v ∧
        (if boolT v then thn s = .error .exhausted else els s = .error .exhausted) := by
  rw [TRun.ite, bind_ends_exhausted (Val.evalT_ends s c)]
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  cases v <;> simp only [boolT, Bool.false_eq_true, if_false, if_true, map_exhausted_iff]

/-- A call exhausts precisely in the body entered with its evaluated arguments;
caller restoration is performed only on successful return. -/
theorem call_exhausted_iff {C Γ Δ ps rs Γf} (args : Args C Γ ps)
    (ret : CallRet Γ rs Δ) (hb : Ext (rs ++ ps) Γf)
    (body : TStep C (rs ++ ps) Γf) (s : State C Γ) :
    TRun.call args ret hb body s = .error .exhausted ↔
      ∃ a, args.evalT s = .ok a ∧
        body (ret.enterT (s.withEnv a)).st = .error .exhausted := by
  rw [TRun.call, bind_ends_exhausted (Args.evalT_revertOnly s args).ends]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  cases hr : body (ret.enterT (s.withEnv a)).st <;>
    simp only [hr, ok_bind, error_bind, pure, Except.pure, Except.error.injEq, reduceCtorEq]

/-- The getter executes once; only its successful return enters the receiver operation. -/
theorem callReceiver_exhausted_iff {C Γ ps Γf E} (args : Args C Γ ps) (r : Var)
    (h : Ext ([.alias (.array E)] ++ ps) Γf)
    (body : TStep C ([.alias (.array E)] ++ ps) Γf) (op : ReceiverOp C Γ E)
    (s : State C Γ) :
    TRun.callReceiver args r h body op s = .error .exhausted ↔
      TRun.call args (.storage (.array E) r) h body s = .error .exhausted ∨
      ∃ o, TRun.call args (.storage (.array E) r) h body s = .ok o ∧
        TRun.receiverOp (op.wk (.drop .refl)) (.alias .here) o.st = .error .exhausted := by
  rw [TRun.callReceiver, bind_exhausted_iff]
  apply or_congr_right
  apply exists_congr
  intro o
  apply and_congr_right
  intro _
  cases hr : TRun.receiverOp (op.wk (.drop .refl)) (.alias .here) o.st <;>
    simp only [ok_bind, error_bind, pure, Except.pure, Except.error.injEq, reduceCtorEq]

/-- Alias validation succeeds before the deferred prefix starts. The source and
capacity test use the prefix result, while the receiver reference stays fixed. -/
theorem afterReceiverPrefix_exhausted_iff {C Γ Γv E} (he : Ext Γ Γv)
    (code : TStep C Γ Γv) (value : Src C Γv E)
    (s : State C (.alias (.array E) :: Γ)) :
    TRun.afterReceiverPrefix he code value s = .error .exhausted ↔
      ∃ ref, SPath.resolveT s (.alias .here) = .ok ref ∧
        (code (s.drop (.push .refl)) = .error .exhausted ∨
          ∃ o, code (s.drop (.push .refl)) = .ok o ∧
            ∃ v, value.valueT o.st = .ok v ∧ o.st.storage.full ref = true) := by
  rw [TRun.afterReceiverPrefix,
    bind_ends_exhausted (SPath.resolveT_ends s (.alias .here))]
  simp only [pushAfterPrefix_exhausted_iff]

/-- Deferred receiver calls preserve both the getter result and the exact state
in which alias validation and operand effects run. -/
theorem callReceiverPush_exhausted_iff {C Γ ps Γf Γv E} (args : Args C Γ ps) (r : Var)
    (hb : Ext ([.alias (.array E)] ++ ps) Γf)
    (body : TStep C ([.alias (.array E)] ++ ps) Γf)
    (he : Ext Γ Γv) (code : TStep C Γ Γv) (value : Src C Γv E) (s : State C Γ) :
    TRun.callReceiverPush args r hb body he code value s = .error .exhausted ↔
      TRun.call args (.storage (.array E) r) hb body s = .error .exhausted ∨
      ∃ o, TRun.call args (.storage (.array E) r) hb body s = .ok o ∧
        TRun.afterReceiverPrefix he code value o.st = .error .exhausted := by
  rw [TRun.callReceiverPush, bind_exhausted_iff]
  simp only [map_exhausted_iff]

/-- Literal allocation and writes cannot originate exhaustion; the body enters
at the exact freshly allocated byte object. -/
theorem litBytes_exhausted_iff {C Γ Δ} (s : State C Γ) (bs : List UInt8)
    (hn : bs.length < 2 ^ 256) (body : TStep C (.mem bytesR :: Γ) Δ) :
    TRun.litBytesT bs body s = .error .exhausted ↔
      body (s.allocPush (bytesObj s.H bs hn)) = .error .exhausted := by
  rw [← map_exhausted_iff (fun o => o.st) (TRun.litBytesT bs body s),
    TRun.litBytesT_alloc s bs hn body, map_exhausted_iff]

/-- Catch-data failure either propagates the call's exhaustion or reaches the
body after successful payload decoding and exact byte-object initialization. -/
theorem catchData_exhausted_iff {C Γ ρ ps Γf Δ} (c : ExtCall C Γ)
    (rets : Binders ρ) (args : Args C Γ ps) (hs : Ext (ρ ++ ps) Γf)
    (callee : TStep C (ρ ++ ps) Γf) (self : Bool) (kind : CatchKind)
    (hb : Ext (.mem bytesR :: Γ) Δ) (body : TStep C (.mem bytesR :: Γ) Δ)
    (s : State C Γ) :
    TRun.catchData c rets args hs callee self kind hb body s = .error .exhausted ↔
      TRun.catchBytes c rets args hs callee self s = .error .exhausted ∨
      ∃ d, TRun.catchBytes c rets args hs callee self s = .ok d ∧
        ∃ bs, ∃ hd : kind.decode d = some bs,
          body (s.allocPush (bytesObj s.H bs (CatchKind.decode_lt hd))) = .error .exhausted := by
  rw [TRun.catchData, bind_exhausted_iff]
  apply or_congr_right
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  constructor
  · intro h
    split at h
    · cases h
    · rename_i bs hd
      exact ⟨bs, hd, (litBytes_exhausted_iff s bs (CatchKind.decode_lt hd) body).mp
        ((map_exhausted_iff _ _).mp h)⟩
  · rintro ⟨bs, hd, h⟩
    rw [hd, map_exhausted_iff]
    exact (litBytes_exhausted_iff s bs (CatchKind.decode_lt hd) body).mpr h

/-- Catch bytes can exhaust only through the actual self callee; external
oracle results and decoding do not manufacture this halt. -/
theorem catchBytes_exhausted_iff {C Γ ρ ps Γf} (c : ExtCall C Γ)
    (rets : Binders ρ) (args : Args C Γ ps) (hs : Ext (ρ ++ ps) Γf)
    (callee : TStep C (ρ ++ ps) Γf) (self : Bool) (s : State C Γ) :
    TRun.catchBytes c rets args hs callee self s = .error .exhausted ↔
      (c.addr.evalT s).1 ≠ 0 ∧
      (self && decide ((c.addr.evalT s).1 = s.tx.selfAddress.1)) = true ∧
      TRun.call args (.rets rets.toRet) hs callee s = .error .exhausted := by
  unfold TRun.catchBytes
  split
  · simp_all only [Except.error.injEq, reduceCtorEq, ne_eq, not_true_eq_false, Bool.and_eq_true,
      decide_eq_true_eq, false_and]
  · split
    · cases hr : TRun.call args (.rets rets.toRet) hs callee s with
      | ok o => simp_all only [Bool.and_eq_true, decide_eq_true_eq, Except.error.injEq,
          reduceCtorEq, ne_eq, decide_true, Bool.and_self, and_false]
      | error e => cases e <;> simp_all only [Bool.and_eq_true, decide_eq_true_eq,
          Except.error.injEq, reduceCtorEq, ne_eq, decide_true, Bool.and_self, and_false, and_self,
          and_true, true_iff, not_false_eq_true]
    · cases hl : Semantics.lookupBy (c.keyT s) s.tx.ext with
      | none => simp_all only [Bool.and_eq_true, decide_eq_true_eq, not_and, Except.error.injEq,
          reduceCtorEq, ne_eq, not_false_eq_true, true_and, false_iff, and_imp, false_implies,
          implies_true]
      | some outcome => cases outcome <;> simp_all only [Bool.and_eq_true, decide_eq_true_eq,
          not_and, Except.error.injEq, reduceCtorEq, ne_eq, not_false_eq_true, true_and, false_iff,
          and_imp, false_implies, implies_true]

/-- Return decoding can revert, but cannot originate exhaustion or divergence. -/
theorem binders_decodeT_ends {C : Contract} {H : HTy} :
    {ρ : Ctx} → (bs : Binders ρ) → (vs : List Semantics.Word) →
      (Binders.decodeT (C := C) (H := H) bs vs).Ends
  | _, .nil, _ => TRes.Ends.ok _
  | _, .snoc bs p _, vs =>
    (binders_decodeT_ends (C := C) (H := H) bs vs).bind fun (_, rest) => by
      dsimp only
      split
      · split
        · exact TRes.Ends.ok _
        · exact ⟨nofun, nofun⟩
      · exact ⟨nofun, nofun⟩

/-- Dropping block locals preserves exactly the body's exhaustion. -/
theorem block_exhausted_iff {C Γ Δ} (h : Ext Γ Δ)
    (body : TStep C Γ Δ) (s : State C Γ) :
    TRun.block h body s = .error .exhausted ↔ body s = .error .exhausted :=
  map_exhausted_iff _ _

/-- Recursive-call quotation depth is not fuel; exhaustion comes from the
exact body entered with the successfully evaluated arguments. -/
theorem callRec_exhausted_iff {C Γ Δ ps rs} (f : Name) (d : Nat)
    (args : Args C Γ ps) (ret : CallRet Γ rs Δ)
    (body : Unit → Prog C (rs ++ ps) (rs ++ ps)) (s : State C Γ) :
    Stmt.run s (.callRec f d args ret body) = .error .exhausted ↔
      ∃ a, args.evalT s = .ok a ∧
        Prog.run (ret.enterT (s.withEnv a)).st (body ()) = .error .exhausted :=
  call_exhausted_iff args ret (body ()).ext (body ()).runR s

/-- Require can return or revert, but cannot diverge or exhaust. -/
theorem require_ends {C Γ} (c : Val C Γ .bool) (s : State C Γ) : (TRun.require c s).Ends := by
  unfold TRun.require
  exact (Val.evalT_ends s c).bind fun v => by split <;> exact ⟨nofun, nofun⟩

/-- Assert can return, revert while reading, or panic, but cannot diverge or exhaust. -/
theorem assert_ends {C Γ} (c : Val C Γ .bool) (s : State C Γ) : (TRun.assert c s).Ends := by
  unfold TRun.assert
  exact (Val.evalT_ends s c).bind fun v => by split <;> exact ⟨nofun, nofun⟩


private theorem clear_ends {C Γ} (s : State C Γ) : {T : Ty} → (a : MAddr s.H T) →
    (hm : T.mapFree = true) → (TRun.clearT s a hm).Ends
  | .prim _, _, _ => (TRes.Ends.ofOpt _).bind fun _ => TRes.Ends.ok _
  | .ref _, _, _ => by
    simp only [TRun.clearT]
    split <;> exact ⟨nofun, nofun⟩

private theorem revertData_ends {C Γ} (d : List (RevPart C Γ)) (s : State C Γ) :
    (TRun.revertData d s).Ends := by
  unfold TRun.revertData
  have hm : ∀ l : List (RevPart C Γ), (l.mapM (fun p : RevPart C Γ => p.evalT s)).Ends := by
    intro l
    induction l with
    | nil => exact TRes.Ends.ok _
    | cons a l ih =>
      rw [List.mapM_cons]
      refine TRes.Ends.bind ?_ fun _ => ih.bind fun _ => TRes.Ends.ok _
      cases a with
      | bytes => exact TRes.Ends.ok _
      | sel => exact TRes.Ends.ok _
      | word v => exact (Val.evalT_ends s v).bind fun _ => TRes.Ends.ok _
      | mem kind src => exact (MPath.mvalT_ends s (.var src rfl)).bind fun _ => TRes.Ends.ok _
  refine (hm d).bind fun bs => ?_
  cases h : bs.flatten <;> exact ⟨nofun, nofun⟩

/-- Atomic syntax whose execution cannot produce exhaustion or divergence. -/
def AtomicNonproducer {C Γ Δ} : Stmt C Γ Δ → Prop
  | .assign .. | .assignLocal .. | .declLocal .. | .opAssign .. | .incDec ..
  | .assignIncDec .. | .pop .. | .transfer .. | .send .. | .declMem .. | .rebindMem ..
  | .assignFromMem .. | .assignMem .. | .delete .. | .deleteMem .. | .assignNew ..
  | .require .. | .assert .. | .revert | .revertData .. => True
  | _ => False

theorem atomicNonproducer_ends {C} : {Γ Δ : Ctx} → (st : Stmt C Γ Δ) →
    AtomicNonproducer st → (s : State C Γ) → (Stmt.run s st).Ends
  | _, _, .assign l r, _, s => (Src.valueT_ends s r).bind fun _ =>
      (Loc.resolveT_ends s l).bind fun _ => (TRes.Ends.ofOpt _).bind fun _ => TRes.Ends.ok _
  | _, _, .assignLocal _ r, _, s => (Val.evalT_ends s r).bind fun _ => TRes.Ends.ok _
  | _, _, .declLocal _ _ init, _, s => by
    cases init with
    | none => exact TRes.Ends.ok _
    | some e => exact (Val.evalT_ends s e).bind fun _ => TRes.Ends.ok _
  | _, _, .opAssign op _ _ l r, _, s =>
      (Val.evalT_ends s r).bind fun v => OpLoc.storeT_ends s op l v
  | _, _, .incDec op _ l, _, s => (OpLoc.bumpT_ends s op l).bind fun _ => TRes.Ends.ok _
  | _, _, .assignIncDec _ op _ l _, _, s =>
      (OpLoc.bumpT_ends s op l).bind fun _ => TRes.Ends.ok _
  | _, _, .pop b, _, s => (SPath.resolveT_ends s b).bind fun _ =>
      (TRes.Ends.ofOpt _).bind fun _ => TRes.Ends.ok _
  | _, _, .transfer r a, _, s => by
    refine (Val.evalT_ends s r).bind fun _ => (Val.evalT_ends s a).bind fun _ => ?_
    split <;> exact ⟨nofun, nofun⟩
  | _, _, .send _ r a _, _, s => (Val.evalT_ends s r).bind fun _ =>
      (Val.evalT_ends s a).bind fun _ => TRes.Ends.ok _
  | _, _, .declMem _ _ init _ _, _, s => by
    cases init with
    | none => exact TRes.Ends.ok _
    | some r => exact (MRhs.evalT_ends s r).bind fun _ => TRes.Ends.ok _
  | _, _, .rebindMem _ r, _, s => (MRhs.evalT_ends s r).bind fun _ => TRes.Ends.ok _
  | _, _, .assignFromMem l p, _, s => (MPath.mvalT_ends s p).bind fun _ =>
      (Loc.resolveT_ends s l).bind fun _ => (TRes.Ends.ofOpt _).bind fun _ => TRes.Ends.ok _
  | _, _, .assignMem l r, _, s => (MSrc.mvalT_ends s r).bind fun _ =>
      (MLoc.addrT_ends s l).bind fun _ => (TRes.Ends.ofOpt _).bind fun _ => TRes.Ends.ok _
  | _, _, .delete l, _, s => (Loc.resolveT_ends s l).bind fun _ =>
      (TRes.Ends.ofOpt _).bind fun _ => TRes.Ends.ok _
  | _, _, .deleteMem p _, _, s => by
    cases p with
    | var _ _ => exact TRes.Ends.ok _
    | loc l => exact (MLoc.addrT_ends s l).bind fun a => clear_ends s a l.mapFree
  | _, _, .assignNew l n h, _, s => by
    change (TRun.assignNew l n h s).Ends
    unfold TRun.assignNew
    cases l with
    | store l => exact (Loc.resolveT_ends _ l).bind fun _ =>
        (TRes.Ends.ofOpt _).bind fun _ => TRes.Ends.ok _
    | mem l => exact (MLoc.addrT_ends _ l).bind fun _ =>
        (TRes.Ends.ofOpt _).bind fun _ => TRes.Ends.ok _
  | _, _, .require c, _, s => require_ends c s
  | _, _, .assert c, _, s => assert_ends c s
  | _, _, .revert, _, _ => ⟨nofun, nofun⟩
  | _, _, .revertData d, _, s => revertData_ends d s
  | _, _, .rebind .., h, _ | _, _, .declStorage .., h, _
  | _, _, .assignLocalPush .., h, _ | _, _, .push .., h, _ | _, _, .ite .., h, _
  | _, _, .assumeFalse, h, _ | _, _, .call .., h, _ | _, _, .tryCall .., h, _
  | _, _, .loop .., h, _ | _, _, .block .., h, _ | _, _, .pushOpAssign .., h, _
  | _, _, .pushIncDec .., h, _ | _, _, .callReceiver .., h, _
  | _, _, .callReceiverPush .., h, _ | _, _, .callRec .., h, _
  | _, _, .catchData .., h, _ => False.elim h

theorem arhs_exhausted_iff {C Γ R} (r : ARhs C Γ R) (s : State C Γ) :
    r.evalT s = .error .exhausted ↔ match r with
      | .path _ => False
      | .push b _ => ∃ ref, b.resolveT s = .ok ref ∧ s.storage.full ref = true := by
  cases r with
  | path p => exact iff_false_intro (((SPath.resolveT_ends s p).bind fun _ => TRes.Ends.ok _).2)
  | push b hd => exact alias_push_exhausted_iff b hd s

theorem rebind_exhausted_iff {C Γ R} (i : Idx Γ (.alias R)) (r : ARhs C Γ R)
    (s : State C Γ) : TRun.rebind i r s = .error .exhausted ↔ r.evalT s = .error .exhausted := by
  unfold TRun.rebind
  cases hr : r.evalT s <;>
    simp only [ok_bind, error_bind, pure, Except.pure, Except.error.injEq, reduceCtorEq]

theorem declStorage_exhausted_iff {C Γ} (R : RefTy) (init : Option (ARhs C Γ R))
    (s : State C Γ) : TRun.declStorage R init s = .error .exhausted ↔
      match init with | none => False | some r => r.evalT s = .error .exhausted := by
  cases init with
  | none => simp only [TRun.declStorage, pure, Except.pure, reduceCtorEq]
  | some r =>
    unfold TRun.declStorage
    cases hr : r.evalT s <;>
      simp only [hr, ok_bind, error_bind, pure, Except.pure, Except.error.injEq, reduceCtorEq]

theorem assignLocalPush_exhausted_iff {C Γ p} (i : Idx Γ (.val p))
    (b : SPath C Γ (.array (.prim p))) (s : State C Γ) :
    TRun.assignLocalPush i b s = .error .exhausted ↔ TRun.push b none s = .error .exhausted := by
  unfold TRun.assignLocalPush
  cases hr : TRun.push b none s <;>
    simp only [ok_bind, error_bind, pure, Except.pure, Except.error.injEq, reduceCtorEq]

theorem receiverOp_exhausted_iff {C Γ E} (op : ReceiverOp C Γ E)
    (b : SPath C Γ (.array E)) (s : State C Γ) :
    TRun.receiverOp op b s = .error .exhausted ↔
      match op with | .push v _ => TRun.push b v s = .error .exhausted | .pop => False := by
  cases op with
  | push => rfl
  | pop => exact iff_false_intro ((atomicNonproducer_ends (.pop b) trivial s).2)

/-- Exact selected-clause algebra with predicates for recursive composition.
This algebra alone does not supply syntax-indexed terminal extraction. -/
def tryOrigin {C : Contract} {Γ ρ κ ps Γf : Ctx}
    (call : ExtCall C Γ) (rets : Binders ρ) (code : CodeBinder κ)
    (sargs : Args C Γ ps) (hs : Ext (ρ ++ ps) Γf)
    (sbody : TStep C (ρ ++ ps) Γf) (self : Bool)
    (P0 : State C (ρ ++ Γ) → Prop) (P1 : State C Γ → Prop)
    (P2 : State C (κ ++ Γ) → Prop) (P3 : State C Γ → Prop)
    (Ps : State C (ρ ++ ps) → Prop) (σ : State C Γ) : Prop :=
  if (call.addr.evalT σ).1 = 0 then False else
  if self && decide ((call.addr.evalT σ).1 = σ.tx.selfAddress.1) then
    match TRun.call sargs (.rets rets.toRet) hs sbody σ with
    | .ok o => P0 o.st
    | .error .revert => P3 σ
    | .error (.revertWith d) =>
      match Semantics.decodeError d with
      | some _ => P1 σ
      | none => match Semantics.decodePanic d with
        | some c => P2 (σ.withEnv (TEnv.append κ (code.decodeT (H := σ.H) c) σ.env))
        | none => P3 σ
    | .error .panic =>
      P2 (σ.withEnv (TEnv.append κ (code.decodeT (H := σ.H) (TRun.selfPanicCode call σ)) σ.env))
    | .error .exhausted => ∃ a, sargs.evalT σ = .ok a ∧
        Ps ((CallRet.rets (Γ := Γ) rets.toRet).enterT (σ.withEnv a)).st
    | .error .diverge => False
  else match Semantics.lookupBy (call.keyT σ) σ.tx.ext with
  | none => False
  | some (.ok vs) => match rets.decodeT (C := C) (H := σ.H) vs with
    | .error _ => False
    | .ok (r, _) => P0 (σ.withEnv (TEnv.append ρ r σ.env))
  | some (.error _) => P1 σ
  | some (.panic c) => P2 (σ.withEnv (TEnv.append κ (code.decodeT (H := σ.H) c) σ.env))
  | some (.other _) => P3 σ

/-- The selected-origin algebra is exact for every dispatch path, including
callee refusal and handler refusal, with no restriction on caller states. -/
theorem tryCall_origin_iff {C : Contract} {Γ ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Ctx}
    (call : ExtCall C Γ) (rets : Binders ρ)
    (h₁ : Ext (ρ ++ Γ) Γ₁) (ok : TStep C (ρ ++ Γ) Γ₁)
    (h₂ : Ext Γ Γ₂) (err : TStep C Γ Γ₂) (code : CodeBinder κ)
    (h₃ : Ext (κ ++ Γ) Γ₃) (pnc : TStep C (κ ++ Γ) Γ₃)
    (h₄ : Ext Γ Γ₄) (other : TStep C Γ Γ₄) (sargs : Args C Γ ps)
    (hs : Ext (ρ ++ ps) Γf) (sbody : TStep C (ρ ++ ps) Γf) (self : Bool)
    (P0 : State C (ρ ++ Γ) → Prop) (P1 : State C Γ → Prop)
    (P2 : State C (κ ++ Γ) → Prop) (P3 : State C Γ → Prop)
    (Ps : State C (ρ ++ ps) → Prop)
    (h0 : ∀ s, ok s = .error .exhausted ↔ P0 s)
    (h1 : ∀ s, err s = .error .exhausted ↔ P1 s)
    (h2 : ∀ s, pnc s = .error .exhausted ↔ P2 s)
    (h3 : ∀ s, other s = .error .exhausted ↔ P3 s)
    (hb : ∀ s, sbody s = .error .exhausted ↔ Ps s) (σ : State C Γ) :
    TRun.tryCall call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self σ =
      .error .exhausted ↔ tryOrigin call rets code sargs hs sbody self P0 P1 P2 P3 Ps σ := by
  have hc : TRun.call sargs (.rets rets.toRet) hs sbody σ = .error .exhausted ↔
      ∃ a, sargs.evalT σ = .ok a ∧
        Ps ((CallRet.rets (Γ := Γ) rets.toRet).enterT (σ.withEnv a)).st := by
    rw [call_exhausted_iff]
    simp only [hb]
  unfold TRun.tryCall tryOrigin
  split
  · simp only [Except.error.injEq, reduceCtorEq]
  · split
    · cases hr : TRun.call sargs (.rets rets.toRet) hs sbody σ with
      | ok o => simp only [map_exhausted_iff, h0]
      | error e =>
        cases e with
        | revert => simp only [map_exhausted_iff, h3]
        | panic => simp only [map_exhausted_iff, h2]
        | diverge => simp only [Except.error.injEq, reduceCtorEq]
        | exhausted => simpa only [hr] using hc
        | revertWith d =>
          cases hd : Semantics.decodeError d with
          | some reason => simp only [hd, map_exhausted_iff, h1]
          | none =>
            cases hp : Semantics.decodePanic d with
            | some c => simp only [hd, hp, map_exhausted_iff, h2]
            | none => simp only [hd, hp, map_exhausted_iff, h3]
    · cases hl : Semantics.lookupBy (call.keyT σ) σ.tx.ext with
      | none => simp only [Except.error.injEq, reduceCtorEq]
      | some outcome =>
        cases outcome with
        | error reason => simp only [map_exhausted_iff, h1]
        | panic c => simp only [map_exhausted_iff, h2]
        | other data => simp only [map_exhausted_iff, h3]
        | ok vs =>
          cases hd : rets.decodeT (C := C) (H := σ.H) vs with
          | error e =>
            have hn := (binders_decodeT_ends (C := C) (H := σ.H) rets vs).2
            simp only [hd] at hn
            simpa only [hd, bind, Except.bind, Except.error.injEq] using (iff_false_intro hn)
          | ok pair =>
            rcases pair with ⟨r, rest⟩
            simp only [hd, bind, Except.bind, map_exhausted_iff, h0]


structure OriginSpec {C Γ Δ} (run : TStep C Γ Δ) where
  predicate : State C Γ → Prop
  «exact» : ∀ s, run s = .error .exhausted ↔ predicate s

variable {C : Contract} {Γ Δ Ω : Ctx}

def atomicSpec (st : Stmt C Γ Δ) (h : AtomicNonproducer st) : OriginSpec st.runR :=
  ⟨fun _ => False, fun s => iff_false_intro (atomicNonproducer_ends st h s).2⟩

def arhsOrigin {R} (r : ARhs C Γ R) (s : State C Γ) : Prop := match r with
  | .path _ => False
  | .push b _ => ∃ ref, b.resolveT s = .ok ref ∧ s.storage.full ref = true

def rebindSpec {R} (i : Idx Γ (.alias R)) (r : ARhs C Γ R) : OriginSpec (TRun.rebind i r) :=
  ⟨arhsOrigin r, fun s => (rebind_exhausted_iff i r s).trans (arhs_exhausted_iff r s)⟩

def declStorageSpec (R) (init : Option (ARhs C Γ R)) : OriginSpec (TRun.declStorage R init) :=
  ⟨fun s => match init with | none => False | some r => arhsOrigin r s, fun s => by
    rw [declStorage_exhausted_iff]
    cases init with
    | none => rfl
    | some r => exact arhs_exhausted_iff r s⟩

def pushOrigin {E} (b : SPath C Γ (.array E)) (value : Option (Src C Γ E))
    (s : State C Γ) : Prop :=
  ∃ ref, b.resolveT s = .ok ref ∧ ∃ x,
    (match value with
      | none => pure none
      | some r => do pure (some (← r.valueT s).strip) : TRes (Option (SVal E))) = .ok x ∧
    s.storage.full ref = true

def pushSpec {E} (b : SPath C Γ (.array E)) (value : Option (Src C Γ E)) :
    OriginSpec (TRun.push b value) := ⟨pushOrigin b value, push_exhausted_iff b value⟩

def assignLocalPushSpec {p} (i : Idx Γ (.val p)) (b : SPath C Γ (.array (.prim p))) :
    OriginSpec (TRun.assignLocalPush i b) :=
  ⟨pushOrigin b none, fun s => (assignLocalPush_exhausted_iff i b s).trans ((pushSpec b none).«exact» s)⟩

def pushOpSpec {p} (op : BinOp) (b : SPath C Γ (.array (.prim p))) (rhs : Val C Γ p) :
    OriginSpec (TRun.pushOpAssign op b rhs) :=
  ⟨fun s => ∃ v, rhs.evalT s = .ok v ∧ ∃ ref, b.resolveT s = .ok ref ∧
    s.storage.full ref = true, pushOpAssign_exhausted_iff op b rhs⟩

def pushIncSpec {p} (op : IncDec) (b : SPath C Γ (.array (.prim p))) :
    OriginSpec (TRun.pushIncDec op b) :=
  ⟨fun s => ∃ ref, b.resolveT s = .ok ref ∧ s.storage.full ref = true, pushIncDec_exhausted_iff op b⟩

def receiverOrigin {E} (op : ReceiverOp C Γ E) (b : SPath C Γ (.array E)) (s : State C Γ) :
    Prop := match op with | .push v _ => pushOrigin b v s | .pop => False

def receiverSpec {E} (op : ReceiverOp C Γ E) (b : SPath C Γ (.array E)) :
    OriginSpec (TRun.receiverOp op b) :=
  ⟨receiverOrigin op b, fun s => by
    rw [receiverOp_exhausted_iff]
    cases op with
    | push v _ => exact (pushSpec b v).«exact» s
    | pop => rfl⟩

def seqSpec {first : TStep C Γ Δ} {rest : TStep C Δ Ω}
    (a : OriginSpec first) (b : OriginSpec rest) : OriginSpec (TRun.seq first rest) :=
  ⟨fun s => a.predicate s ∨ ∃ o, first s = .ok o ∧ b.predicate o.st,
    fun s => by simpa only [a.«exact», b.«exact»] using seq_exhausted_iff first rest s⟩

def iteSpec (c : Val C Γ .bool) (ht : Ext Γ Δ) (he : Ext Γ Ω)
    {thn : TStep C Γ Δ} {els : TStep C Γ Ω} (a : OriginSpec thn) (b : OriginSpec els) :
    OriginSpec (TRun.ite c ht thn he els) :=
  ⟨fun s => ∃ v, c.evalT s = .ok v ∧ (if boolT v then a.predicate s else b.predicate s),
    fun s => by simpa only [a.«exact», b.«exact»] using ite_exhausted_iff c ht thn he els s⟩

def loopSpec (c : Val C Γ .bool) (h : Ext Γ Δ) {body : TStep C Γ Δ}
    (a : OriginSpec body) : OriginSpec (TRun.loop c h body) :=
  ⟨fun s => ∃ t : Out C s.H Γ,
    LoopPrefix (fun o : Out C s.H Γ => (body o.st).map fun u => ⟨u.st.drop h, o.ext.trans u.ext⟩)
      (fun o => c.evalT o.st) ⟨s, List.prefix_refl _⟩ t ∧ c.evalT t.st = .ok true ∧ a.predicate t.st,
    fun s => by simpa only [a.«exact»] using intrinsic_loop_origin_iff c h body s⟩

def blockSpec (h : Ext Γ Δ) {body : TStep C Γ Δ} (a : OriginSpec body) :
    OriginSpec (TRun.block h body) :=
  ⟨a.predicate, fun s => (block_exhausted_iff h body s).trans (a.«exact» s)⟩

def callSpec {ps rs Γf} (args : Args C Γ ps) (ret : CallRet Γ rs Δ) (h : Ext (rs ++ ps) Γf)
    {body : TStep C (rs ++ ps) Γf} (a : OriginSpec body) : OriginSpec (TRun.call args ret h body) :=
  ⟨fun s => ∃ v, args.evalT s = .ok v ∧ a.predicate (ret.enterT (s.withEnv v)).st,
    fun s => by simpa only [a.«exact»] using call_exhausted_iff args ret h body s⟩

def callReceiverSpec {ps Γf E} (args : Args C Γ ps) (r : Var)
    (h : Ext ([.alias (.array E)] ++ ps) Γf) {body : TStep C ([.alias (.array E)] ++ ps) Γf}
    (a : OriginSpec body) (op : ReceiverOp C Γ E) : OriginSpec (TRun.callReceiver args r h body op) :=
  ⟨fun s => (callSpec args (.storage (.array E) r) h a).predicate s ∨
    ∃ o, TRun.call args (.storage (.array E) r) h body s = .ok o ∧
      receiverOrigin (op.wk (.drop .refl)) (.alias .here) o.st,
    fun s => by
      simpa only [(callSpec args (.storage (.array E) r) h a).«exact»,
        (receiverSpec (op.wk (.drop .refl)) (.alias .here)).«exact»]
        using callReceiver_exhausted_iff args r h body op s⟩

def callReceiverPushSpec {ps Γf Γv E} (args : Args C Γ ps) (r : Var)
    (hb : Ext ([.alias (.array E)] ++ ps) Γf) {body : TStep C ([.alias (.array E)] ++ ps) Γf}
    (a : OriginSpec body) (he : Ext Γ Γv) {code : TStep C Γ Γv} (b : OriginSpec code)
    (value : Src C Γv E) : OriginSpec (TRun.callReceiverPush args r hb body he code value) :=
  ⟨fun s => (callSpec args (.storage (.array E) r) hb a).predicate s ∨
    ∃ o, TRun.call args (.storage (.array E) r) hb body s = .ok o ∧
      ∃ ref, SPath.resolveT o.st (.alias .here) = .ok ref ∧
        (b.predicate (o.st.drop (.push .refl)) ∨
          ∃ u, code (o.st.drop (.push .refl)) = .ok u ∧
            ∃ v, value.valueT u.st = .ok v ∧ u.st.storage.full ref = true),
    fun s => by
      simpa only [afterReceiverPrefix_exhausted_iff, b.«exact»,
        (callSpec args (.storage (.array E) r) hb a).«exact»]
        using callReceiverPush_exhausted_iff args r hb body he code value s⟩

def catchSpec {ρ ps Γf Γb} (c : ExtCall C Γ) (rets : Binders ρ) (args : Args C Γ ps)
    (hs : Ext (ρ ++ ps) Γf) {callee : TStep C (ρ ++ ps) Γf} (a : OriginSpec callee)
    (self : Bool) (kind : CatchKind) (hb : Ext (.mem bytesR :: Γ) Γb)
    {body : TStep C (.mem bytesR :: Γ) Γb} (b : OriginSpec body) :
    OriginSpec (TRun.catchData c rets args hs callee self kind hb body) :=
  ⟨fun s => ((c.addr.evalT s).1 ≠ 0 ∧
      (self && decide ((c.addr.evalT s).1 = s.tx.selfAddress.1)) = true ∧
      (callSpec args (.rets rets.toRet) hs a).predicate s) ∨
    ∃ d, TRun.catchBytes c rets args hs callee self s = .ok d ∧
      ∃ bs, ∃ hd : kind.decode d = some bs,
        b.predicate (s.allocPush (bytesObj s.H bs (CatchKind.decode_lt hd))),
    fun s => by
      simpa only [catchBytes_exhausted_iff, b.«exact», (callSpec args (.rets rets.toRet) hs a).«exact»]
        using catchData_exhausted_iff c rets args hs callee self kind hb body s⟩

/-! The mutually recursive syntax traversal builds only concrete producer leaves
and recursively selected child origins. Loop traversal retains a finite prefix;
recursive-call quotation depth is never used as execution fuel. -/
mutual
noncomputable def stmtSpec {C} : {Γ Δ : Ctx} → (q : Stmt C Γ Δ) → OriginSpec q.runR
  | _, _, .assign l r => atomicSpec (.assign l r) trivial
  | _, _, .assignLocal i r => atomicSpec (.assignLocal i r) trivial
  | _, _, .declLocal p x init => atomicSpec (.declLocal p x init) trivial
  | _, _, .opAssign op hop hp l r => atomicSpec (.opAssign op hop hp l r) trivial
  | _, _, .incDec op hp l => atomicSpec (.incDec op hp l) trivial
  | _, _, .assignIncDec i op hp l hs => atomicSpec (.assignIncDec i op hp l hs) trivial
  | _, _, .pop b => atomicSpec (.pop b) trivial
  | _, _, .transfer r a => atomicSpec (.transfer r a) trivial
  | _, _, .send i r a full => atomicSpec (.send i r a full) trivial
  | _, _, .declMem R x init hd hm => atomicSpec (.declMem R x init hd hm) trivial
  | _, _, .rebindMem i r => atomicSpec (.rebindMem i r) trivial
  | _, _, .assignFromMem l p => atomicSpec (.assignFromMem l p) trivial
  | _, _, .assignMem l r => atomicSpec (.assignMem l r) trivial
  | _, _, .delete l => atomicSpec (.delete l) trivial
  | _, _, .deleteMem p hd => atomicSpec (.deleteMem p hd) trivial
  | _, _, .assignNew l n h => atomicSpec (.assignNew l n h) trivial
  | _, _, .require c => atomicSpec (.require c) trivial
  | _, _, .assert c => atomicSpec (.assert c) trivial
  | _, _, .revert => atomicSpec (.revert) trivial
  | _, _, .revertData d => atomicSpec (.revertData d) trivial
  | _, _, .assumeFalse => ⟨fun _ => True, fun _ => iff_true_intro rfl⟩
  | _, _, .rebind i r => rebindSpec i r
  | _, _, .declStorage R _ init => declStorageSpec R init
  | _, _, .assignLocalPush i b => assignLocalPushSpec i b
  | _, _, .push b v _ => pushSpec b v
  | _, _, .pushOpAssign op _ _ b r => pushOpSpec op b r
  | _, _, .pushIncDec op _ b => pushIncSpec op b
  | _, _, .ite c thn els => iteSpec c thn.ext els.ext (progSpec thn) (progSpec els)
  | _, _, .loop _ c body => loopSpec c body.ext (progSpec body)
  | _, _, .block body => blockSpec body.ext (progSpec body)
  | _, _, .call _ args ret body => callSpec args ret body.ext (progSpec body)
  | _, _, .callRec _ _ args ret body => callSpec args ret (body ()).ext (progSpec (body ()))
  | _, _, .callReceiver _ args r body op => callReceiverSpec args r body.ext (progSpec body) op
  | _, _, .callReceiverPush _ args r body code v =>
      callReceiverPushSpec args r body.ext (progSpec body) code.ext (progSpec code) v
  | _, _, .catchData c rets args body self kind _ handler =>
      catchSpec c rets args body.ext (progSpec body) self kind handler.ext (progSpec handler)
  | _, _, .tryCall c rets ok err code pnc other args body self =>
      let a := progSpec ok; let b := progSpec err; let d := progSpec pnc
      let e := progSpec other; let f := progSpec body
      ⟨tryOrigin c rets code args body.ext body.runR self
          a.predicate b.predicate d.predicate e.predicate f.predicate,
        tryCall_origin_iff c rets ok.ext ok.runR err.ext err.runR code pnc.ext pnc.runR
          other.ext other.runR args body.ext body.runR self _ _ _ _ _
          a.«exact» b.«exact» d.«exact» e.«exact» f.«exact»⟩
noncomputable def progSpec {C} : {Γ Δ : Ctx} → (p : Prog C Γ Δ) → OriginSpec p.runR
  | _, _, .nil => ⟨fun _ => False, fun _ => iff_false_intro nofun⟩
  | _, _, .cons q p => seqSpec (stmtSpec q) (progSpec p)
end

/-- Finite syntax-indexed origin witnesses, including exact path and state premises. -/
def StmtOrigin {C Γ Δ} (q : Stmt C Γ Δ) (s : State C Γ) : Prop := (stmtSpec q).predicate s
def ProgOrigin {C Γ Δ} (p : Prog C Γ Δ) (s : State C Γ) : Prop := (progSpec p).predicate s

theorem stmt_exhausted_iff_origin {C Γ Δ} (q : Stmt C Γ Δ) (s : State C Γ) :
    Stmt.run s q = .error .exhausted ↔ StmtOrigin q s := (stmtSpec q).«exact» s

theorem prog_exhausted_iff_origin {C Γ Δ} (p : Prog C Γ Δ) (s : State C Γ) :
    Prog.run s p = .error .exhausted ↔ ProgOrigin p s := (progSpec p).«exact» s


theorem origin_cons_iff {C Γ Δ Ω} (q : Stmt C Γ Δ) (p : Prog C Δ Ω) (s : State C Γ) :
    ProgOrigin (.cons q p) s ↔ StmtOrigin q s ∨
      ∃ o, Stmt.run s q = .ok o ∧ ProgOrigin p o.st := Iff.rfl

theorem origin_callRec_iff {C Γ Δ ps rs} (f : Name) (d : Nat) (args : Args C Γ ps)
    (ret : CallRet Γ rs Δ) (body : Unit → Prog C (rs ++ ps) (rs ++ ps)) (s : State C Γ) :
    StmtOrigin (.callRec f d args ret body) s ↔
      ∃ a, args.evalT s = .ok a ∧ ProgOrigin (body ()) (ret.enterT (s.withEnv a)).st := Iff.rfl

open Solidity.ExecutionObservation

/-- An observation of exactly the program emitted by this successful request.
No initial-state restriction, program substitution, or outcome quotient is used.
This is intrinsic evidence for observation/V3 consumers, not a Source bridge. -/
structure PipelineObservation (r : Request) (o : ProductionOutput)
    (after : Checker.Snapshot) (parts : SProg r.contract)
    (p : Blk r.contract r.context.ctx) (s : State r.contract r.context.ctx)
    (obs : Observation r.contract s.H p.1) : Prop where
  pipeline : r.pipeline o after parts p
  result : obs.result = p.2.run s

/-- Extraction and reconstruction retain the exact elaboration receipt and observation. -/
theorem pipelineObservation_iff (r : Request) (o : ProductionOutput)
    (after : Checker.Snapshot) (parts : SProg r.contract)
    (p : Blk r.contract r.context.ctx) (s : State r.contract r.context.ctx)
    (obs : Observation r.contract s.H p.1) :
    PipelineObservation r o after parts p s obs ↔
      r.pipeline o after parts p ∧ obs = execute p.2 s := by
  constructor
  · intro h
    refine ⟨h.pipeline, ?_⟩
    cases obs
    exact congrArg observe h.result
  · rintro ⟨hp, rfl⟩
    exact ⟨hp, execute_result _ _⟩

/-- No halt tags, heap extension, output context, or final state are discarded. -/
theorem PipelineObservation.result_iff {r : Request} {o : ProductionOutput}
    {after : Checker.Snapshot} {parts : SProg r.contract}
    {p : Blk r.contract r.context.ctx} {s : State r.contract r.context.ctx}
    {obs : Observation r.contract s.H p.1}
    (h : PipelineObservation r o after parts p s obs)
    (result : TRes (Out r.contract s.H p.1)) :
    obs.result = result ↔ p.2.run s = result := by rw [h.result]

/-- The selected producer retains all local/call frames and successful path premises
through the transparent recursive ProgOrigin predicate. -/
theorem PipelineObservation.exhausted_iff_origin {r : Request} {o : ProductionOutput}
    {after : Checker.Snapshot} {parts : SProg r.contract}
    {p : Blk r.contract r.context.ctx} {s : State r.contract r.context.ctx}
    {obs : Observation r.contract s.H p.1}
    (h : PipelineObservation r o after parts p s obs) :
    Exhausted obs ↔ ProgOrigin p.2 s := by
  change obs.result = .error .exhausted ↔ _
  rw [h.result]
  exact prog_exhausted_iff_origin _ _

/-- Every successful request has its exact lossless observation, with no admission premise. -/
theorem pipelineObservation_execute {r : Request} {o : ProductionOutput}
    {after : Checker.Snapshot} {parts : SProg r.contract}
    {p : Blk r.contract r.context.ctx} (hp : r.pipeline o after parts p)
    (s : State r.contract r.context.ctx) :
    PipelineObservation r o after parts p s (execute p.2 s) :=
  ⟨hp, execute_result _ _⟩

/-- The complete observation recovers the actual run, independently of any pipeline. -/
theorem execution_exhausted_iff_origin {C Γ Δ} (p : Prog C Γ Δ) (s : State C Γ) :
    Exhausted (execute p s) ↔ ProgOrigin p s := prog_exhausted_iff_origin p s

/-- Distinguishes every non-exhaustion halt, including divergence and revert payloads. -/
theorem origin_excludes_other_halt {C Γ Δ} {p : Prog C Γ Δ} {s : State C Γ}
    (h : ProgOrigin p s) {halt : THalt} (hne : halt ≠ .exhausted) :
    p.run s ≠ .error halt := by
  intro he
  have eq := (prog_exhausted_iff_origin p s).mpr h
  rw [he] at eq
  exact hne (Except.error.inj eq)

end Solidity.Correctness.Lowering.Total.IntrinsicExhaustionSites
