import ParetoCreditVault.Audit.Verity.Source.Steps.StopModeStages
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.Steps.StopWitness
open ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness
open ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def state := fundedState
def entry := runStagePost (stopNormalEntry) state
def preparation := runStagePost (stopInterest0Preparation ctx stratAddr 20) entry
def accrual := runStagePost (interest0Accrual ctx stratAddr 20 10 10) preparation
def pulled := runStagePost (stopNormalPull ctx 10 17) accrual
def funding := runStagePost (stopCashFunding ctx stratAddr 17 10 10) pulled
def accounting := runStagePost (stopCashAccounting ctx 10 10) funding
def netted := runStagePost (stopCashNet 10 10 0) accounting
def finish := runStagePost (stopCashFinish ctx 7 stratAddr 10 0 10 0) netted
def finished := runStagePost (stopLossFinal ctx stratAddr 17) finish

theorem entry_check : runStageCheck (stopNormalEntry) stratAddr state = true := by decide +kernel

theorem preparation_check : runStageCheck (stopInterest0Preparation ctx stratAddr 20) (⟨0, 10, 10, 20, false⟩ : StopPreparationPacket) entry = true := by decide +kernel

theorem accrual_check : runStageCheck (interest0Accrual ctx stratAddr 20 10 10) (17, 17) preparation = true := by decide +kernel

theorem pulled_check : runStageCheck (stopNormalPull ctx 10 17) () accrual = true := by decide +kernel

theorem funding_check : runStageCheck (stopCashFunding ctx stratAddr 17 10 10) () pulled = true := by decide +kernel

theorem accounting_check : runStageCheck (stopCashAccounting ctx 10 10) 0 funding = true := by decide +kernel

theorem netted_check : runStageCheck (stopCashNet 10 10 0) (10, 0) accounting = true := by decide +kernel

theorem finish_check : runStageCheck (stopCashFinish ctx 7 stratAddr 10 0 10 0) () netted = true := by decide +kernel

theorem finished_check : runStageCheck (stopLossFinal ctx stratAddr 17) () finish = true := by decide +kernel

theorem accrual_pb0 : accrual.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel

theorem run : IdleCDOEpochVariant._stopEpoch ctx 7 0 20 state = .success () finished := by
  rw [stopEpoch_segments, stopS0_interest0_factor]
  apply bindM_success.mpr
  refine ⟨stratAddr, entry, runStage_success entry_check, ?_⟩
  rw [stopS1_interest0_factor]
  apply bindM_success.mpr
  refine ⟨⟨0, 10, 10, 20, false⟩, preparation, runStage_success preparation_check, ?_⟩
  dsimp only
  rw [stopS2_interest0_factor]
  apply bindM_success.mpr
  refine ⟨(17, 17), accrual, runStage_success accrual_check, ?_⟩
  dsimp only
  apply stopS3_interest0_of_pull accrual_pb0 (runStage_success pulled_check)
  rw [stopS5_loss_cash_factor]
  apply bindM_success.mpr
  refine ⟨(), funding, runStage_success funding_check, ?_⟩
  rw [stopS6_loss_cash_factor]
  apply bindM_success.mpr
  refine ⟨0, accounting, runStage_success accounting_check, ?_⟩
  rw [stopS7_loss_cash_factor]
  apply bindM_success.mpr
  refine ⟨(10, 0), netted, runStage_success netted_check, ?_⟩
  apply bindM_success.mpr
  exact ⟨(), finish, runStage_success finish_check, runStage_success finished_check⟩

theorem stopInv : StopInv stratAddr tokAddr aaAddr state where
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

theorem pullReady : StopLossCashPullReady ctx state stratAddr tokAddr 20 := by
  intro e c r
  exact ⟨_, rfl⟩

theorem summary : Jrnl (stopLossCashState state stratAddr tokAddr 7 20) finished := by
  apply stopEpoch_loss_cash_success (aa := aaAddr)
  · exact pareto_refines cdoAddr stratAddr tokAddr
  · exact stopInv
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact pullReady
  · exact run

theorem nondegenerate :
    state.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot = 100 ∧
    state.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot = 10 ∧
    state.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.pendingWithdraws.slot) = 20 ∧
    state.readSlot IdleCDOEpochVariant.fee.slot = 10000 ∧
    state.readSlot IdleCDOEpochVariant.feeSplit.slot = 50000 ∧
    state.storageWords (.scoped tokAddr.toNat (.map Tokens.ERC20._balances.slot borrowerAddr)) = 1000 := by
  decide +kernel

end ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness
