import Solidity.Calculus.CallPatterns.Sound

/-! Axiom prints for the external-call patterns, kept from the cut ERC20 and
ProtocolPolicy examples (archive tag `archive/full-before-end-cleanup`). -/

#print axioms Solidity.CallPatterns.externalCallPatterns_sound
#print axioms Solidity.CallPatterns.SafeCall.run_safe
#print axioms Solidity.CallPatterns.SafeCall.callbackFree
#print axioms Solidity.CallPatterns.ValueCall.callbackAccounting
