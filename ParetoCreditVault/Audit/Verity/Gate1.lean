import ParetoCreditVault.Audit.Verity.EpochVariant

/-!
Gate-1 vertical-slice lemmas. These are infrastructure facts about the
canonical APR and finalize/claim bodies. They do not claim any of the seven
independent specification predicates.
-/
namespace ParetoCreditVault.Audit.Verity.Gate1
open _root_.Verity
open ParetoCreditVault.Audit.Common
open ParetoCreditVault.Audit.Common.Arithmetic
open ParetoCreditVault.Audit.Common.Calls
open ParetoCreditVault.Audit.Verity.World
open ParetoCreditVault.Audit.Verity.Tokens
open ParetoCreditVault.Audit.Verity.Strategy
open ParetoCreditVault.Audit.Verity.CreditVault
open ParetoCreditVault.Audit.Verity.EpochVariant

theorem live_getApr_reads_lastApr (s : ContractState) :
    Strategy.getApr s = ContractResult.success (s.readSlot strategyLastAprSlot) s := rfl

theorem live_cdo__getStrategyApr_is_external_getApr
    (s after : ContractState) (value : Uint256)
    (h : Strategy.getApr (enter (s.readAddrSlot cdoStrategySlot) s) = ContractResult.success value after) :
    CreditVault._getStrategyApr s = ContractResult.success value (commit s after) := by
  simp [CreditVault._getStrategyApr, Calls.external, getStorageAddr, h]

theorem setApr_rejected_caller_rolls_back
    (s : ContractState) (apr : Uint256)
    (hcdo : s.readAddrSlot strategyIdleCDOSlot ≠ zeroAddress)
    (hsender : s.sender ≠ s.readAddrSlot strategyIdleCDOSlot)
    (hmanager : s.sender ≠ s.readAddrSlot strategyManagerSlot) :
    (Strategy.setApr apr).run s = ContractResult.revert notAllowed s := by
  simp [Strategy.setApr, Contract.run, hcdo, hsender, hmanager]

theorem setApr_above_cap_rolls_back
    (s : ContractState) (apr : Uint256)
    (hcdo : s.readAddrSlot strategyIdleCDOSlot = zeroAddress)
    (hcap : (s.readSlot strategyMaxAprSlot).val ≠ 0)
    (habove : (s.readSlot strategyMaxAprSlot).val < apr.val) :
    (Strategy.setApr apr).run s = ContractResult.revert notAllowed s := by
  simp [Strategy.setApr, Contract.run, hcdo]
  simp [hcap, habove]

theorem setAprs_auth_failure_rolls_back_unscaled
    (s : ContractState) (newUnscaled newApr : Uint256)
    (hcdo : s.readAddrSlot strategyIdleCDOSlot ≠ zeroAddress)
    (hsender : s.sender ≠ s.readAddrSlot strategyIdleCDOSlot)
    (hmanager : s.sender ≠ s.readAddrSlot strategyManagerSlot) :
    (Strategy.setAprs newUnscaled newApr).run s = ContractResult.revert notAllowed s := by
  have hset := setApr_rejected_caller_rolls_back
    (s.writeSlot strategyUnscaledAprSlot newUnscaled) newApr
    (by simpa [ContractState.writeSlot] using hcdo)
    (by simpa [ContractState.writeSlot] using hsender)
    (by simpa [ContractState.writeSlot] using hmanager)
  simp [Strategy.setAprs, setStorage, Contract.run, _root_.Verity.bind] at hset ⊢
  simpa using hset

theorem setAprsWithBuffer_zero_duration_uses_unscaled
    (s : ContractState) (newUnscaled buffer : Uint256)
    (hcdo : s.readAddrSlot strategyIdleCDOSlot = zeroAddress)
    (hcap : s.readSlot strategyMaxAprSlot = (0 : Uint256)) :
    (Strategy.setAprsWithBuffer newUnscaled 0 buffer).run s =
      ContractResult.success ()
        (((s.writeSlot strategyUnscaledAprSlot newUnscaled).writeSlot
            strategyLastAprSlot newUnscaled)) := by
  simp [Strategy.setAprsWithBuffer, Strategy.setApr, setStorage, getStorageAddr,
    getStorage, Contract.run, hcdo, hcap]

theorem setMaxApr_rejected_caller_rolls_back
    (s : ContractState) (newMax : Uint256)
    (howner : s.sender ≠ s.readAddrSlot strategyOwnerSlot) :
    (Strategy.setMaxApr newMax).run s = ContractResult.revert ownableUnauthorized s := by
  simp [Strategy.setMaxApr, Strategy._onlyOwner, getStorageAddr, msgSender,
    require, Contract.run, howner]

theorem late_transfer_failure_rolls_back_world
    (first : Contract Unit) (continuation : Unit → Contract Unit)
    (s middle attempted : ContractState) (reason : String)
    (hp : first s = ContractResult.success () middle)
    (hf : continuation () middle = ContractResult.revert reason attempted) :
    (_root_.Verity.bind first continuation).run s = ContractResult.revert reason s :=
  Calls.late_failure first continuation s middle attempted () reason hp hf

theorem finalizeDefaultRecovery_late_transfer_rolls_back
    (s attempted : ContractState) (recoveredAmount : Uint256)
    (recoverySource : Address) (reason : String)
    (h : Strategy.finalizeDefaultRecovery recoveredAmount recoverySource s =
      ContractResult.revert reason attempted) :
    (Strategy.finalizeDefaultRecovery recoveredAmount recoverySource).run s =
      ContractResult.revert reason s :=
  Calls.transaction_failure _ s attempted reason h

theorem finalizeDefault_failure_rolls_back
    (s attempted : ContractState) (recoveredAmount : Uint256)
    (recoverySource : Address) (reason : String)
    (h : EpochVariant.finalizeDefault recoveredAmount recoverySource s =
      ContractResult.revert reason attempted) :
    (EpochVariant.finalizeDefault recoveredAmount recoverySource).run s =
      ContractResult.revert reason s :=
  Calls.transaction_failure _ s attempted reason h

theorem claimWithdrawRequest_failure_rolls_back
    (s attempted : ContractState) (user : Address) (reason : String)
    (h : Strategy.claimWithdrawRequest user s = ContractResult.revert reason attempted) :
    (Strategy.claimWithdrawRequest user).run s = ContractResult.revert reason s :=
  Calls.transaction_failure _ s attempted reason h

theorem caught_self_call_starts_at_pre_call_snapshot
    (s attempted : ContractState) (amount : Uint256) (reason : String)
    (onSuccess : Unit → Contract Unit) (onFailure : String → Contract Unit)
    (h : sendFundsToBorrower amount (enter s.thisAddress s) = ContractResult.revert reason attempted) :
    tryExternal s.thisAddress (sendFundsToBorrower amount) onSuccess onFailure s =
      onFailure reason s :=
  Calls.caught_failure_starts_at_snapshot s.thisAddress
    (sendFundsToBorrower amount) onSuccess onFailure s attempted reason h

theorem sendFunds_success_body_failure_is_not_caught
    (s after attempted : ContractState) (amount : Uint256) (reason : String)
    (onSuccess : Unit → Contract Unit) (onFailure : String → Contract Unit)
    (hc : sendFundsToBorrower amount (enter s.thisAddress s) = ContractResult.success () after)
    (hf : onSuccess () (commit s after) = ContractResult.revert reason attempted) :
    (tryExternal s.thisAddress (sendFundsToBorrower amount) onSuccess onFailure).run s =
      ContractResult.revert reason s :=
  Calls.success_body_failure_is_not_caught s.thisAddress
    (sendFundsToBorrower amount) onSuccess onFailure s after attempted () reason hc hf

theorem trySendFundsToBorrower_failed_call_keeps_outer_snapshot_as_catch_start
    (s attempted : ContractState) (amount : Uint256) (reason : String)
    (onSuccess : Contract Unit)
    (h : sendFundsToBorrower amount (enter s.thisAddress s) = ContractResult.revert reason attempted) :
    EpochVariant.trySendFundsToBorrower amount onSuccess s =
      (do
        let strat ← cdoStrategy
        CreditVault._transferUnderlyings strat amount
        Calls.external strat (Strategy.reserveDefaultRecovery amount)
        _handleBorrowerDefault amount) s := by
  simp [EpochVariant.trySendFundsToBorrower, contractAddress, Calls.tryExternal,
    Calls.external, h]

end ParetoCreditVault.Audit.Verity.Gate1
