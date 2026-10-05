import ParetoCreditVault.Audit.Verity.Source.G1Apr0Deltas
import ParetoCreditVault.Audit.Verity.Source.Apr0Full
set_option autoImplicit false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0Witness
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Apr0Full Steps Cdo Strategy
open ParetoCreditVault.Audit.Common.Exec
open Steps.StopWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 32000000
set_option Elab.async false

/-- Exercise L571-573 on the open old principal produced by the generated
cash episode. There is no intervening settlement before this request. -/
def restamped := runStagePost (IdleCreditVault._requestWithdrawApr0 50 (9 : Address)) Episode.beforeSettle

theorem restamp_check : runStageCheck (IdleCreditVault._requestWithdrawApr0 50 (9 : Address))
    () Episode.beforeSettle = true := by decide +kernel

theorem old_open_restamp :
    principal Episode.beforeSettle 9 = 100 ∧ requestEpoch Episode.beforeSettle 9 = 1 ∧
    epoch Episode.beforeSettle = 2 ∧
    IdleCreditVault._requestWithdrawApr0 50 (9 : Address) Episode.beforeSettle = .success () restamped ∧
    principal restamped 9 = 50 ∧ requestEpoch restamped 9 = 2 ∧
    settledPrincipal restamped 9 = 100 ∧ settledInterest restamped 9 = 90 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    runStage_success restamp_check, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Replace the historical synthetic settlement witness with the real
beforeSettle world of the generated cash episode. -/
theorem episode_settlement_premises :
    principal Episode.beforeSettle 9 ≠ 0 ∧
    ¬ requestEpoch Episode.beforeSettle 9 ≥ epoch Episode.beforeSettle ∧
    settledPrincipal Episode.beforeSettle 9 = 0 ∧ settledInterest Episode.beforeSettle 9 = 0 ∧
    IdleCreditVault._settleApr0 (9 : Address) Episode.beforeSettle = .success () Episode.settled :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, runStage_success Episode.settle_check⟩

namespace PositiveLater
abbrev ctx := Episode.ctx
/-- The first minted episode leaves live strategy principal. A second real
epoch requests a positive amount for user 10 and realizes override interest.
No storage word or epoch number is patched between these generated calls. -/
def initial := Episode.tick (MintEpisode.finished.exitHop MintEpisode.settled cdoAddr stratAddr) 13
def started := runStagePost (IdleCDOEpochVariant.startEpoch ctx) initial
def beforeRequest := Episode.tick started 14
def requested := runStagePost (IdleCDOEpochVariant._strategyRequestWithdraw ctx stratAddr 50 (10 : Address) 50) beforeRequest
def beforeStop := Episode.tick requested 24
-- This is the original generated body, not a replacement effect function.
def finished := runStagePost (IdleCDOEpochVariant._stopEpoch ctx 0 100 0) beforeStop
def beforeSettle := finished.enterHop cdoAddr stratAddr
def settled := runStagePost (IdleCreditVault._settleApr0 (10 : Address)) beforeSettle

theorem start_check : runStageCheck (IdleCDOEpochVariant.startEpoch ctx) () initial = true := by decide +kernel
theorem request_check : runStageCheck (IdleCDOEpochVariant._strategyRequestWithdraw ctx stratAddr 50 (10 : Address) 50) () beforeRequest = true := by decide +kernel
theorem stop_check : runStageCheck (IdleCDOEpochVariant._stopEpoch ctx 0 100 0) () beforeStop = true := by decide +kernel
theorem settle_check : runStageCheck (IdleCreditVault._settleApr0 (10 : Address)) () beforeSettle = true := by decide +kernel

theorem second_positive_trace :
    IdleCDOEpochVariant.startEpoch ctx initial = .success () started ∧
    started.blockTimestamp < beforeRequest.blockTimestamp ∧
    IdleCDOEpochVariant._strategyRequestWithdraw ctx stratAddr 50 (10 : Address) 50 beforeRequest = .success () requested ∧
    requested.blockTimestamp < beforeStop.blockTimestamp ∧
    IdleCDOEpochVariant._stopEpoch ctx 0 100 0 beforeStop = .success () finished ∧
    IdleCreditVault._settleApr0 (10 : Address) beforeSettle = .success () settled :=
  ⟨runStage_success start_check, by decide +kernel, runStage_success request_check,
    by decide +kernel, runStage_success stop_check, runStage_success settle_check⟩

theorem second_positive_observations :
    epoch beforeSettle = 3 ∧ requestEpoch (requested.enterHop cdoAddr stratAddr) 10 = 2 ∧
    settledPrincipal settled 10 = 50 ∧ settledInterest settled 10 = 50 ∧
    settledPrincipal settled 9 = 50 ∧ settledInterest settled 9 = 50 ∧
    settled.readMapUint 220 1 = 1000000000000000000 ∧
    settled.readMapUint 220 2 = 1000000000000000000 := by decide +kernel
theorem realized_allocation :
    (apr0PreparationValues (beforeStop.enterHop cdoAddr stratAddr)
      cdoAddr stratAddr tokAddr 100).1 = 50 := by decide +kernel

/-- Joint witness for every original realized-share lemma premise. Both bucket
and net are 50, with net independently computed by generated preparation. -/
theorem realized_share_nonvacuous :
    let bucket := (beforeStop.enterHop cdoAddr stratAddr).readSlot 218
    let net := (apr0PreparationValues (beforeStop.enterHop cdoAddr stratAddr)
      cdoAddr stratAddr tokAddr 100).1
    bucket = 50 ∧ net = 50 ∧ 0 < bucket.val ∧
    IdleCreditVault._settleApr0 (10 : Address) beforeSettle = .success () settled ∧
    principal beforeSettle 10 ≠ 0 ∧
    ¬ requestEpoch beforeSettle 10 ≥ epoch beforeSettle ∧
    settledPrincipal beforeSettle 10 = 0 ∧ settledInterest beforeSettle 10 = 0 ∧
    beforeSettle.readMapUint 220 (requestEpoch beforeSettle 10) =
      EVM.Uint256.div (EVM.Uint256.mul net 1000000000000000000) bucket := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    runStage_success settle_check, ?_⟩
  decide +kernel

/-- The generalized delta lemma instantiated with the actual positive episode
allocation, rather than freely chosen net/bucket variables. -/
theorem realized_share_deltas :
    ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
      (principal beforeSettle 10).val
      ((settledPrincipal settled 10).val - (settledPrincipal beforeSettle 10).val)
      ((settledInterest settled 10).val - (settledInterest beforeSettle 10).val)
      ((principal beforeSettle 10).val *
        (apr0PreparationValues (beforeStop.enterHop cdoAddr stratAddr)
          cdoAddr stratAddr tokAddr 100).1.val /
        ((beforeStop.enterHop cdoAddr stratAddr).readSlot 218).val) ∧
      principal settled 10 = 0 ∧ requestEpoch settled 10 = 0 := by
  have h := realized_share_nonvacuous
  exact G1Apr0.generated_settlement_realized_deltas _ _ h.2.2.1
    h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2

end PositiveLater
end ParetoCreditVault.Audit.Verity.Source.G1Apr0Witness
