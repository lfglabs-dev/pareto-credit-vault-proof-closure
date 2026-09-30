import ParetoCreditVault.Audit.Verity.Source.Steps.StopFinalSlots
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def strategySlot (s : ContractState) (strat : Address) (n : Nat) : Uint256 :=
  s.storageWords (.contractSlot strat.toNat n)

def strategyRate (s : ContractState) (strat : Address) (epoch : Uint256) : Uint256 :=
  s.storageWords (.scoped strat.toNat (.mapUint IdleCreditVault.apr0RateByEpoch.slot epoch))

theorem hop_strategySlot (s : ContractState) (strat : Address) (f : ContractState → ContractState) (n : Nat) :
    strategySlot (hopEffect s strat f) strat n = (f (s.enterHop s.thisAddress strat)).readSlot n := by
  exact ContractState.exitHop_contractSlot_callee s _ s.thisAddress strat n

theorem writeSlot_strategySlot (s : ContractState) (strat : Address) (n m : Nat) (v : Uint256) :
    strategySlot (s.writeSlot m v) strat n = strategySlot s strat n := by
  simp [strategySlot, ContractState.writeSlot]

theorem flags_strategySlot (s : ContractState) (strat : Address) (n : Nat) :
    strategySlot (stopCashFlagsState s) strat n = strategySlot s strat n := by
  simp only [stopCashFlagsState]
  split <;> simp only [writeSlot_strategySlot]

theorem setApr_unscaled (s : ContractState) (strat : Address) (apr : Uint256) :
    strategySlot (stopSetScaledAprState s strat apr) strat IdleCreditVault.unscaledApr.slot = apr := by
  unfold stopSetScaledAprState
  rw [hop_strategySlot]
  exact stopAprState_unscaled _ _ _ _

theorem setApr_scaled (s : ContractState) (strat : Address) (apr : Uint256) :
    strategySlot (stopSetScaledAprState s strat apr) strat IdleCreditVault.lastApr.slot =
      stopScaledAprValue apr (s.readSlot IdleCDOEpochVariant.epochDuration.slot)
        (s.readSlot IdleCDOEpochVariant.bufferPeriod.slot) := by
  unfold stopSetScaledAprState
  rw [hop_strategySlot]
  exact stopAprState_scaled _ _ _ _

theorem setApr_other (s : ContractState) (strat : Address) (apr : Uint256) (n : Nat)
    (h1 : n ≠ IdleCreditVault.unscaledApr.slot) (h2 : n ≠ IdleCreditVault.lastApr.slot) :
    strategySlot (stopSetScaledAprState s strat apr) strat n = strategySlot s strat n := by
  unfold stopSetScaledAprState
  rw [hop_strategySlot]
  unfold stopAprState
  rw [ContractState.readSlot_writeSlot_other _ h2, ContractState.readSlot_writeSlot_other _ h1]
  rfl

theorem deposit_other (s : ContractState) (strat : Address) (amount : Uint256) (n : Nat)
    (h1 : n ≠ 213) (h2 : n ≠ 216) (h3 : n ≠ 103) :
    strategySlot (stopStrategyDepositState s strat amount) strat n = strategySlot s strat n := by
  unfold stopStrategyDepositState
  rw [hop_strategySlot]
  apply strategyDepositState_sw
  · simp [OwnAlias]
  · trivial
  · exact fun he => h1 (StorageKey.slot.inj he)
  · exact fun he => h2 (StorageKey.slot.inj he)
  · exact fun he => h3 (StorageKey.slot.inj he)
  all_goals simp

theorem finish_unscaled (s : ContractState) (strat : Address) (apr net deposit : Uint256) :
    strategySlot (stopFinishWithDepositState s strat apr net deposit) strat IdleCreditVault.unscaledApr.slot = apr := by
  unfold stopFinishWithDepositState
  rw [flags_strategySlot]
  exact setApr_unscaled _ _ _

theorem finish_scaled (s : ContractState) (strat : Address) (apr net deposit : Uint256)
    (hne : s.thisAddress ≠ strat) :
    strategySlot (stopFinishWithDepositState s strat apr net deposit) strat IdleCreditVault.lastApr.slot =
      stopScaledAprValue apr (s.readSlot IdleCDOEpochVariant.epochDuration.slot)
        (s.readSlot IdleCDOEpochVariant.bufferPeriod.slot) := by
  unfold stopFinishWithDepositState
  rw [flags_strategySlot, setApr_scaled]
  congr 1
  all_goals rw [ContractState.readSlot_writeSlot_other _ (by decide),
    stopStrategyDepositState_readSlot (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot net) strat deposit hne,
    ContractState.readSlot_writeSlot_other _ (by decide)]

theorem finish_other (s : ContractState) (strat : Address) (apr net deposit : Uint256) (n : Nat)
    (h1 : n ≠ IdleCreditVault.unscaledApr.slot) (h2 : n ≠ IdleCreditVault.lastApr.slot)
    (h3 : n ≠ 213) (h4 : n ≠ 216) (h5 : n ≠ 103) :
    strategySlot (stopFinishWithDepositState s strat apr net deposit) strat n = strategySlot s strat n := by
  unfold stopFinishWithDepositState
  rw [flags_strategySlot, setApr_other _ _ _ _ h1 h2, writeSlot_strategySlot,
    deposit_other _ _ _ _ h3 h4 h5, writeSlot_strategySlot]
end ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
