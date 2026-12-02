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

end Solidity.Correctness.Lowering.Total.IntrinsicExhaustionSites
