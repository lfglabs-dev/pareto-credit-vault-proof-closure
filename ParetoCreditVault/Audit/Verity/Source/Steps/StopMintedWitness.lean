import ParetoCreditVault.Audit.Verity.Source.Steps.StopModeStages
import ParetoCreditVault.Audit.Verity.Source.Steps.StopStrategySlots
/-! A funded minted stop with a zero-decimal underlying (`oneToken = 1`).
The real tranche mint executes its first-mint liquidity reservation. The
borrower pull, both fee channels, net interest and final APR write are live. -/
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopMintedWitness
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.Steps.StopWitness
open ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness
open ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def state := Links.writeScopedAddr
  (((fundedState.writeSlot IdleCDOEpochVariant.isInterestMinted.slot 1).writeSlot IdleCDOEpochVariant.oneToken.slot 1).writeContractSlot stratAddr.toNat IdleCreditVault.oneToken.slot 1) aaAddr Tokens.IdleCDOTranche.minter.slot cdoAddr
def entry := runStagePost (stopNormalEntry) state
def preparation := runStagePost (stopNormalPreparation ctx stratAddr) entry
def accrual := runStagePost (interest0Accrual ctx stratAddr 0 100 10) preparation
def pulled := runStagePost (stopNormalPull ctx 0 20) accrual
def funding := runStagePost (stopMintFunding ctx stratAddr 20 10 100) pulled
def accounting := runStagePost (stopMintAccounting ctx) funding
def netted := runStagePost (stopMintNet 100 19) accounting
def finished := runStagePost (stopFinishWithDeposit ctx 7 stratAddr 100 0 19 81 0) netted

theorem entry_check : runStageCheck (stopNormalEntry) stratAddr state = true := by decide +kernel

theorem preparation_check : runStageCheck (stopNormalPreparation ctx stratAddr) (⟨0, 100, 10, 20, true⟩ : StopPreparationPacket) entry = true := by decide +kernel

theorem accrual_check : runStageCheck (interest0Accrual ctx stratAddr 0 100 10) (20, 0) preparation = true := by decide +kernel

theorem pulled_check : runStageCheck (stopNormalPull ctx 0 20) () accrual = true := by decide +kernel

theorem funding_check : runStageCheck (stopMintFunding ctx stratAddr 20 10 100) () pulled = true := by decide +kernel

theorem accounting_check : runStageCheck (stopMintAccounting ctx) 19 funding = true := by decide +kernel

theorem netted_check : runStageCheck (stopMintNet 100 19) 81 accounting = true := by decide +kernel

theorem finished_check : runStageCheck (stopFinishWithDeposit ctx 7 stratAddr 100 0 19 81 0) () netted = true := by decide +kernel

theorem accrual_pb0 : accrual.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel

theorem run : IdleCDOEpochVariant._stopEpoch ctx 7 0 0 state = .success () finished := by
  rw [stopEpoch_segments, stopS0_interest0_factor]
  apply bindM_success.mpr
  refine ⟨stratAddr, entry, runStage_success entry_check, ?_⟩
  rw [stopS1_interest0_factor]
  apply bindM_success.mpr
  refine ⟨⟨0, 100, 10, 20, true⟩, preparation, runStage_success preparation_check, ?_⟩
  dsimp only
  rw [stopS2_interest0_factor]
  apply bindM_success.mpr
  refine ⟨(20, 0), accrual, runStage_success accrual_check, ?_⟩
  dsimp only
  apply stopS3_interest0_of_pull accrual_pb0 (runStage_success pulled_check)
  rw [stopS5_loss_minted_factor]
  apply bindM_success.mpr
  refine ⟨(), funding, runStage_success funding_check, ?_⟩
  rw [stopS6_loss_minted_factor]
  apply bindM_success.mpr
  refine ⟨19, accounting, runStage_success accounting_check, ?_⟩
  rw [stopS7_minted_factor]
  apply bindM_success.mpr
  exact ⟨81, netted, runStage_success netted_check, runStage_success finished_check⟩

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

theorem pullReady : StopNormalMintPullReady ctx state stratAddr tokAddr := by
  intro e c r
  exact ⟨_, rfl⟩

theorem summary : Jrnl (stopNormalMintState state stratAddr tokAddr aaAddr 7) finished := by
  apply stopEpoch_normal_minted_success (aa := aaAddr)
  · exact pareto_refines cdoAddr stratAddr tokAddr
  · exact stopInv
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
    strategySlot state stratAddr IdleCreditVault.pendingWithdraws.slot = 20 ∧
    state.readSlot IdleCDOEpochVariant.fee.slot = 10000 ∧
    state.readSlot IdleCDOEpochVariant.feeSplit.slot = 50000 ∧
    state.storageWords (.scoped tokAddr.toNat (.map Tokens.ERC20._balances.slot borrowerAddr)) = 1000 := by
  decide +kernel

end ParetoCreditVault.Audit.Verity.Source.Steps.StopMintedWitness
