import ParetoCreditVault.Audit.Verity.Source.Steps.StopSummaryWitness
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.Steps.StopWitness
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
abbrev borrowerAddr : Address := (10 : Address)
def word (s : ContractState) (k : StorageKey) (v : Uint256) : ContractState :=
  {s with storageWords := fun key => if key == k then v else s.storageWords key}
def fundedState : ContractState :=
  let s := stopState.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot 100
  let s := s.writeSlot IdleCDOEpochVariant.pendingWithdrawFees.slot 10
  let s := s.writeSlot IdleCDOEpochVariant.lastNAVAA.slot 100
  let s := s.writeSlot IdleCDOEpochVariant.priceAA.slot 1000000000000000000
  let s := s.writeSlot IdleCDOEpochVariant.trancheAPRSplitRatio.slot 100000
  let s := Links.writeScopedAddr s stratAddr IdleCreditVault.borrower.slot borrowerAddr
  let s := s.writeContractSlot stratAddr.toNat IdleCreditVault.pendingWithdraws.slot 20
  let s := s.writeContractSlot stratAddr.toNat IdleCreditVault.defaultRecoveryInitialized.slot 1
  let s := s.writeContractSlot stratAddr.toNat IdleCreditVault._totalSupply.slot 100
  let s := word s (.scoped stratAddr.toNat (.map IdleCreditVault._balances.slot cdoAddr)) 100
  let s := word s (.scoped aaAddr.toNat (.slot 2)) 100
  let s := word s (.scoped tokAddr.toNat (.map 0 borrowerAddr)) 1000
  let s := word s (.scoped tokAddr.toNat (.map2 1 borrowerAddr cdoAddr)) 1000
  word s (.scoped tokAddr.toNat (.map2 1 cdoAddr stratAddr)) 1000
abbrev ctx := Links.paretoCtx cdoAddr stratAddr tokAddr

def entry := runStagePost stopNormalEntry fundedState
def preparation := runStagePost (stopNormalPreparation ctx stratAddr) entry
def accrual := runStagePost (stopNormalAccrual ctx stratAddr 100 10) preparation
def pulled := runStagePost (stopNormalPull ctx 100 20) accrual
def settlement := runStagePost (stopCashSettlement ctx stratAddr 20 10 100) pulled
def net := runStagePost (stopCashNet 100 10 9) settlement
def finished := runStagePost (stopCashFinish ctx 7 stratAddr 100 0 19 81) net

theorem entry_check : runStageCheck stopNormalEntry stratAddr fundedState = true := by decide +kernel
theorem preparation_check : runStageCheck (stopNormalPreparation ctx stratAddr)
    (⟨0, 100, 10, 20, false⟩ : StopPreparationPacket) entry = true := by decide +kernel
theorem accrual_check : runStageCheck (stopNormalAccrual ctx stratAddr 100 10) (20, 0) preparation = true := by decide +kernel
theorem pull_check : runStageCheck (stopNormalPull ctx 100 20) () accrual = true := by decide +kernel
theorem settlement_check : runStageCheck (stopCashSettlement ctx stratAddr 20 10 100) 9 pulled = true := by decide +kernel
theorem net_check : runStageCheck (stopCashNet 100 10 9) (19, 81) settlement = true := by decide +kernel
theorem finish_check : runStageCheck (stopCashFinish ctx 7 stratAddr 100 0 19 81) () net = true := by decide +kernel

theorem funded_stopInv : StopInv stratAddr tokAddr aaAddr fundedState where
  base := {
    strat_eq := by decide +kernel
    tok_eq := by decide +kernel
    this_ne_strat := by decide +kernel
    this_ne_tok := by decide +kernel
    tok_ne_strat := by decide +kernel
    wired := ⟨by decide +kernel, by decide +kernel⟩
    pb0 := by decide +kernel }
  aa_eq := by decide +kernel
  this_ne_aa := by decide +kernel
  aa_ne_strat := by decide +kernel

theorem accrual_pb0 : accrual.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel

theorem funded_run : IdleCDOEpochVariant._stopEpoch ctx 7 0 0 fundedState = .success () finished := by
  rw [stopEpoch_segments, stopS0_normal_factor]
  apply bindM_success.mpr
  refine ⟨stratAddr, entry, runStage_success entry_check, ?_⟩
  rw [stopS1_normal_factor]
  apply bindM_success.mpr
  refine ⟨⟨0, 100, 10, 20, false⟩, preparation, runStage_success preparation_check, ?_⟩
  dsimp only
  rw [stopS2_cash_factor]
  apply bindM_success.mpr
  refine ⟨(20, 0), accrual, runStage_success accrual_check, ?_⟩
  dsimp only
  apply stopS3_pb0_of_pull accrual_pb0 (runStage_success pull_check)
  rw [stopS5_cash_settlement_factor]
  apply bindM_success.mpr
  refine ⟨9, settlement, runStage_success settlement_check, ?_⟩
  rw [stopS7_cash_factor]
  apply bindM_success.mpr
  exact ⟨(19, 81), net, runStage_success net_check, runStage_success finish_check⟩

theorem funded_pullReady : StopNormalCashPullReady ctx fundedState stratAddr tokAddr := by
  intro e c r
  exact ⟨_, rfl⟩

theorem funded_summary : Jrnl (stopNormalCashState fundedState stratAddr tokAddr 7) finished := by
  apply stopEpoch_normal_cash_success (aa := aaAddr)
  · exact pareto_refines cdoAddr stratAddr tokAddr
  · exact funded_stopInv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact funded_pullReady
  · exact funded_run

theorem funded_arithmetic :
    fundedState.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot = 100 ∧
    fundedState.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot = 10 ∧
    fundedState.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.pendingWithdraws.slot) = 20 ∧
    finished.readSlot IdleCDOEpochVariant.lastEpochInterest.slot = 81 ∧
    finished.readSlot IdleCDOEpochVariant.unclaimedFees.slot = 0 ∧
    finished.storageWords (.scoped tokAddr.toNat (.map 0 feeAddr)) = 9 ∧
    finished.storageWords (.scoped tokAddr.toNat (.map 0 ownerAddr)) = 10 := by
  decide +kernel

end ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness
