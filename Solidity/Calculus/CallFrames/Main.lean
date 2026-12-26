import Solidity.Goals.EffectfulCallFrames

/-!
# Effectful calls with checked frames

The proof of the goal `Solidity.Goals.effectfulCallFrames`: what the check of a
callee against `assignable` and `reads` gives (`assigns_sound`, `reads_framed`),
the rule that uses it at a call (`Contract.lean`) and the facts of the caller it
keeps (`Keep.lean`).
-/

namespace Solidity.CallFrames

/-- **Effectful calls with checked frames**, the plan goal. -/
theorem effectful_call_frames : Solidity.Goals.effectfulCallFrames := fun _ =>
  ⟨fun hc hm σ _ h => let k := assigns_sound hc hm σ h
      ⟨k.storage.find, k.storage.size, k.net, k.selfBalance⟩,
    fun hc hm σ _ _ hd h => (reads_framed hc hm σ hd h).2,
    fun hF hc p q hA hμ hw hm => useContractFrameC_of_valid hc hF p q hA hμ hw hm,
    keep_frame,
    fun hψ hc p k q hA hμ hw hm => useContractKeep hψ hc p k q hA hμ hw hm,
    fun ht _ hv h => .loc ht hv h⟩

end Solidity.CallFrames
