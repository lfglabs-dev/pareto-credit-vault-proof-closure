import ParetoCreditVault.Audit.Verity.Source.InvFinalizeReserve
import ParetoCreditVault.Audit.Verity.Source.InvFinalizeCollectedCE

/-!
INV-1 track I-c, iteration 3, part (2b): from the strategy hop of the public
`finalizeDefault` to the CDO post-state, every strategy-world word and every
underlying-token word is the hop-exit word. The accounting seed/tail write
only CDO plain slots; the trailing APR hop writes only strategy slots 205+
(`unscaledApr`, `lastApr`), not 222 nor token words.
-/

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps StepsCdo

theorem defaultAccountingSeed_scoped (s : ContractState) (strat : Address) (bb : Uint256) (c : Nat) (k : StorageKey) :
    (defaultAccountingSeed s strat bb).storageWords (.scoped c k) = s.storageWords (.scoped c k) := by
  simp [defaultAccountingSeed,ContractState.writeSlot,ContractState.withStorageWords]

theorem defaultEpochTail_scoped (s : ContractState) (c : Nat) (k : StorageKey) :
    (defaultEpochTail s).storageWords (.scoped c k) = s.storageWords (.scoped c k) := by
  simp [defaultEpochTail,ContractState.writeSlot,ContractState.withStorageWords]

theorem forcedAccountingState_scoped (s : ContractState) (strat tok : Address) (c : Nat) (k : StorageKey) :
    (forcedAccountingState s strat tok).storageWords (.scoped c k) = s.storageWords (.scoped c k) := by
  unfold forcedAccountingState
  dsimp only
  split
  · rw [updateAccounting_sw sdEpoch sdEpoch_sw _ strat tok _ (by simp [AccW])]
    simp [ContractState.writeSlot,ContractState.withStorageWords]
  · simp only [ContractState.writeSlot]
    rw [updateAccounting_sw sdEpoch sdEpoch_sw _ strat tok _ (by simp [AccW])]
    simp [ContractState.writeSlot,ContractState.withStorageWords]

theorem defaultAprState_keep {s : ContractState} {strat : Address} (k : StorageKey)
    (hne : s.thisAddress ≠ strat) (hk : ¬ OwnAlias s.thisAddress.toNat k) (hp : HopKey strat.toNat k)
    (hw : toInner s.thisAddress.toNat strat.toNat k ≠ .slot IdleCreditVault.unscaledApr.slot ∧
      toInner s.thisAddress.toNat strat.toNat k ≠ .slot IdleCreditVault.lastApr.slot) :
    (defaultAprState s strat).storageWords k = s.storageWords k := by
  unfold defaultAprState
  apply hopEffect_sw k hk hp
  simp [ContractState.writeSlot,ContractState.withStorageWords,hw.1,hw.2]

end ParetoCreditVault.Audit.Verity.Source.Invariant
