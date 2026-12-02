import Solidity.Goals.AuditData

namespace Solidity.AuditData

theorem regeneration_check_sound : Solidity.Goals.auditDataRegenerable := by
  intro inventory retained manifest files h
  simp only [Solidity.Goals.AuditData.regenerationCheck, Bool.and_eq_true] at h
  constructor
  · intro original ho
    have hm := (List.all_eq_true.mp h.1.2) original ho
    exact beq_iff_eq.mp hm
  · intro original ho
    have hm := (List.all_eq_true.mp h.2) original ho
    exact beq_iff_eq.mp hm

end Solidity.AuditData
