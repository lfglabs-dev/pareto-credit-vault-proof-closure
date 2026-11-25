import ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness
import ParetoCreditVault.Audit.Verity.Source.BackingShardStop

/-!
Gen-2 Backing, stop shard (B6): obstruction to deriving `BackingStopNe` from
`UpdateAccountingBackingNe`.

On the cash channel of `_stopEpoch`, the `_updateAccounting` inside
`stopCashAccounting` runs after `stopCashFunding` has collected the pending
withdrawals into the CDO (underlying cash `≠ 0`) and booked the
performance/withdraw fees (`unclaimedFees` up, strategy balance unchanged).
Both premises of `UpdateAccountingBackingNe` (`BackingInv entry` and zero CDO
cash) then fail, although the full `stopEpoch` succeeds and re-establishes
`BackingInv` after the final strategy deposit. `wstate` below is a
`BackingInv` world (nonempty AA tranche) for which all of this is
kernel-checked.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingShardStopEpochProof
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.Steps
open Steps.StopWitness Steps.StopFundedWitness

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

/-- The funded stop world with a nonempty AA tranche (supply 100 for navAA 100). -/
def wstate : ContractState :=
  fundedState.writeContractSlot aaAddr.toNat Tokens.IdleCDOTranche._totalSupply.slot 100

def invB (s : ContractState) : Bool :=
  decide (BackingDefs.pendingMgmtFeesOf s ≤ BackingDefs.unclaimedFeesOf s) &&
  decide (BackingDefs.navAAOf s + BackingDefs.navBBOf s +
    (BackingDefs.unclaimedFeesOf s - BackingDefs.pendingMgmtFeesOf s) ≤ BackingDefs.stratBalOf s) &&
  decide ((Price1Proof.supplyOf s (s.readAddrSlot IdleCDOCreditVault.AATranche.slot)).val = 0 →
    BackingDefs.navAAOf s = 0) &&
  decide ((Price1Proof.supplyOf s (s.readAddrSlot IdleCDOCreditVault.BBTranche.slot)).val = 0 →
    BackingDefs.navBBOf s = 0) &&
  decide (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ≠ s.thisAddress) &&
  decide (s.readAddrSlot IdleCDOEpochVariant._owner.slot ≠ s.thisAddress)

def wEntry := runStagePost stopNormalEntry wstate
def wPrep := runStagePost (stopNormalPreparation ctx stratAddr) wEntry
def wAccrual := runStagePost (stopNormalAccrual ctx stratAddr 100 10) wPrep
def wPulled := runStagePost (stopNormalPull ctx 100 20) wAccrual
/-- State at the `_updateAccounting` call of `stopCashAccounting`. -/
def wFunded := runStagePost (stopCashFunding ctx stratAddr 20 10 100) wPulled

theorem entry_check : runStageCheck stopNormalEntry stratAddr wstate = true := by decide +kernel
theorem prep_check : runStageCheck (stopNormalPreparation ctx stratAddr)
    (⟨0, 100, 10, 20, false⟩ : StopPreparationPacket) wEntry = true := by decide +kernel
theorem accrual_check : runStageCheck (stopNormalAccrual ctx stratAddr 100 10) (20, 0) wPrep = true := by
  decide +kernel
theorem pull_check : runStageCheck (stopNormalPull ctx 100 20) () wAccrual = true := by decide +kernel
theorem funding_check : runStageCheck (stopCashFunding ctx stratAddr 20 10 100) () wPulled = true := by
  decide +kernel

/-- The entry world satisfies `BackingInv` and the wiring/distinctness facts. -/
theorem wstate_inv : invB wstate = true := by decide +kernel

theorem wstate_wiring :
    wstate.readAddrSlot 212 = stratAddr ∧ wstate.readAddrSlot 213 = stratAddr ∧
    wstate.readAddrSlot 207 = tokAddr ∧ wstate.readAddrSlot 214 = aaAddr ∧
    wstate.readAddrSlot 215 = bbAddr ∧ aaAddr ≠ bbAddr ∧
    wstate.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel

/-- At the accounting call both `UpdateAccountingBackingNe` premises fail:
CDO cash is 90 and `navAA + (unclaimedFees - pendingMgmtFees) = 109 > 100 = stratBal`. -/
theorem acct_entry_cash : BackingDefs.tokenBalOf wFunded = 90 := by decide +kernel
theorem acct_entry_not_backed : invB wFunded = false := by decide +kernel
theorem acct_entry_values :
    BackingDefs.navAAOf wFunded = 100 ∧ BackingDefs.unclaimedFeesOf wFunded = 9 ∧
    BackingDefs.pendingMgmtFeesOf wFunded = 0 ∧ BackingDefs.stratBalOf wFunded = 100 := by
  decide +kernel

/-- Yet the full public `stopEpoch` succeeds and ends backed (navAA 181 = stratBal 181). -/
def finalOk {α : Type} : ContractResult α → Bool
  | .success _ t => invB t
  | .revert _ _ => false

theorem stop_backed : finalOk (IdleCDOEpochVariant.stopEpoch ctx 7 0 wstate) = true := by
  decide +kernel

end ParetoCreditVault.Audit.Verity.Source.BackingShardStopEpochProof
