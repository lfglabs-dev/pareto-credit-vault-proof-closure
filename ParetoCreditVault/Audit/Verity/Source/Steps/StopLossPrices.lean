import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossFinish
import ParetoCreditVault.Audit.Verity.Source.Steps.Projections
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

theorem stopForceState_priceAA (s : ContractState) (strat tok : Address) :
    (stopForceState s strat tok).readSlot priceAASlot =
      let u := s.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1
      if uaShutdown u strat tok && uaNav u strat tok == 0 then 0 else (uaAA u strat tok).1 := by
  simp only [stopForceState]
  split
  · exact updateAccounting_priceAA sdEpoch _ strat tok
  · rw [ContractState.readSlot_writeSlot_other _
      (by decide : priceAASlot ≠ IdleCDOEpochVariant.skipDefaultCheck.slot)]
    exact updateAccounting_priceAA sdEpoch _ strat tok

theorem stopForceState_priceBB (s : ContractState) (strat tok : Address) :
    (stopForceState s strat tok).readSlot priceBBSlot =
      (uaBB (s.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1) strat tok).1 := by
  simp only [stopForceState]
  split
  · exact updateAccounting_priceBB sdEpoch _ strat tok
  · rw [ContractState.readSlot_writeSlot_other _
      (by decide : priceBBSlot ≠ IdleCDOEpochVariant.skipDefaultCheck.slot)]
    exact updateAccounting_priceBB sdEpoch _ strat tok

theorem stopForceState_navAA (s : ContractState) (strat tok : Address) :
    (stopForceState s strat tok).readSlot lastNAVAASlot =
      uaNewNavAA (s.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1) strat tok := by
  simp only [stopForceState]
  split
  · exact updateAccounting_lastNAVAA sdEpoch sdEpoch_nav_aa _ strat tok
  · rw [ContractState.readSlot_writeSlot_other _
      (by decide : lastNAVAASlot ≠ IdleCDOEpochVariant.skipDefaultCheck.slot)]
    exact updateAccounting_lastNAVAA sdEpoch sdEpoch_nav_aa _ strat tok

theorem stopForceState_navBB (s : ContractState) (strat tok : Address) :
    (stopForceState s strat tok).readSlot lastNAVBBSlot =
      uaNewNavBB (s.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1) strat tok := by
  simp only [stopForceState]
  split
  · exact updateAccounting_lastNAVBB sdEpoch sdEpoch_nav_bb _ strat tok
  · rw [ContractState.readSlot_writeSlot_other _
      (by decide : lastNAVBBSlot ≠ IdleCDOEpochVariant.skipDefaultCheck.slot)]
    exact updateAccounting_lastNAVBB sdEpoch sdEpoch_nav_bb _ strat tok

theorem stopForceState_unclaimedFees (s : ContractState) (strat tok : Address) :
    (stopForceState s strat tok).readSlot unclaimedFeesSlot =
      uaUnclaimedFees (s.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1) strat tok := by
  simp only [stopForceState]
  split
  · exact updateAccounting_unclaimedFees sdEpoch sdEpoch_unclaimedFees _ strat tok
  · rw [ContractState.readSlot_writeSlot_other _
      (by decide : unclaimedFeesSlot ≠ IdleCDOEpochVariant.skipDefaultCheck.slot)]
    exact updateAccounting_unclaimedFees sdEpoch sdEpoch_unclaimedFees _ strat tok

set_option maxHeartbeats 1000000 in
theorem stopForce_success_values {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (h : IdleCDOEpochVariant._forceUpdateAccounting ctx s = .success () t) :
    let u := s.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1
    t.readSlot priceAASlot = (if uaShutdown u strat tok && uaNav u strat tok == 0 then 0 else (uaAA u strat tok).1) ∧
      t.readSlot priceBBSlot = (uaBB u strat tok).1 ∧
      t.readSlot lastNAVAASlot = uaNewNavAA u strat tok ∧
      t.readSlot lastNAVBBSlot = uaNewNavBB u strat tok ∧
      t.readSlot unclaimedFeesSlot = uaUnclaimedFees u strat tok := by
  have hj := stopForce_success href hI hST h
  exact ⟨(stopJrnl_readSlot hj _).trans (stopForceState_priceAA _ _ _),
    (stopJrnl_readSlot hj _).trans (stopForceState_priceBB _ _ _),
    (stopJrnl_readSlot hj _).trans (stopForceState_navAA _ _ _),
    (stopJrnl_readSlot hj _).trans (stopForceState_navBB _ _ _),
    (stopJrnl_readSlot hj _).trans (stopForceState_unclaimedFees _ _ _)⟩

end ParetoCreditVault.Audit.Verity.Source.Steps
