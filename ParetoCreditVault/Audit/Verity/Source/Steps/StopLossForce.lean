import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossPreview
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def stopForceState (s : ContractState) (strat tok : Address) : ContractState :=
  let u := s.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1
  let v := updateAccountingState sdEpoch u strat tok
  if uaShutdown u strat tok then v
  else v.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot (s.readSlot IdleCDOEpochVariant.skipDefaultCheck.slot)

set_option maxHeartbeats 1500000 in
theorem stopForce_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (h : IdleCDOEpochVariant._forceUpdateAccounting ctx s = .success () t) :
    Jrnl (stopForceState s strat tok) t := by
  simp only [stopForceState]
  generalize hX : updateAccountingState sdEpoch
    (s.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1) strat tok = X
  unfold IdleCDOEpochVariant._forceUpdateAccounting at h
  peel was u1 hwas
  obtain ⟨hv, hu1⟩ := getStorage_inv hwas
  subst u1
  subst was
  peel ignored u2 hw
  have hu2 := setStorage_inv hw
  subst u2
  peel shut u3 haccount
  obtain ⟨hs, -, hj⟩ := epochUpdateAccounting_success (s := s.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1) href hI.base.this_ne_strat hI.base.this_ne_tok
    hI.base.tok_ne_strat.symm (by change s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat; exact hST)
    (by change s.readAddrSlot tokenSlot = tok; exact hI.base.tok_eq) haccount
  rw [hX] at hj
  rw [hs] at h
  split at h
  · rename_i hc
    rw [if_pos hc]
    obtain ⟨-, ht⟩ := pure_success.mp h
    subst t
    exact hj
  · rename_i hc
    rw [if_neg hc]
    have ht := setStorage_inv h
    subst t
    exact hj.write _ _

end ParetoCreditVault.Audit.Verity.Source.Steps
