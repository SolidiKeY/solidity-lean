import Solidity.Evm.MemoryRecursiveCompile

namespace Solidity.Evm.Memory.Recursive
variable {C : Contract}

mutual
private def stmtallocatesM {b Γ Δ F G s code} : StmtCert (C:=C) b (Γ:=Γ) (Δ:=Δ) F G s code → Bool
  | .base cert => cert.allocates
  | .block cert => (progallocatesM cert)
  | .ite _ yes no => (progallocatesM yes) || (progallocatesM no)
  | .loop _ _ cert _ => (progallocatesM cert)
termination_by structural hs => hs
private def progallocatesM {b Γ Δ F G P code} : ProgCert (C:=C) b (Γ:=Γ) (Δ:=Δ) F G P code → Bool
  | .nil _ => false
  | .cons hs hp => (stmtallocatesM hs) || (progallocatesM hp)
termination_by structural hp => hp
end

@[implemented_by stmtallocatesM]
def StmtCert.allocates {b Γ Δ F G s code} (hs : StmtCert (C:=C) b (Γ:=Γ) (Δ:=Δ) F G s code) : Bool := by
  induction hs using StmtCert.rec (motive_2 := fun F G x code _=>Bool) with
  | base cert=>exact cert.allocates
  | @block Γ Δ F G body code cert ih=>exact ih
  | @ite Γ Δ Ξ F G K c yes no cond lc rc hc ht he iht ihe=>exact iht || ihe
  | @loop Γ Δ F G c body cond code a hc cert stable ih=>exact ih
  | @nil Γ F=>exact false
  | cons hs hp ihs ihp=>exact ihs || ihp

@[implemented_by progallocatesM]
def ProgCert.allocates {b Γ Δ F G P code} (hp : ProgCert (C:=C) b (Γ:=Γ) (Δ:=Δ) F G P code) : Bool := by
  induction hp using ProgCert.rec (motive_1 := fun F G x code _=>Bool) with
  | base cert=>exact cert.allocates
  | @block Γ Δ F G body code cert ih=>exact ih
  | @ite Γ Δ Ξ F G K c yes no cond lc rc hc ht he iht ihe=>exact iht || ihe
  | @loop Γ Δ F G c body cond code a hc cert stable ih=>exact ih
  | @nil Γ F=>exact false
  | cons hs hp ihs ihp=>exact ihs || ihp












end Solidity.Evm.Memory.Recursive
