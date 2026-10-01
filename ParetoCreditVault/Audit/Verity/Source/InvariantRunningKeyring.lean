import ParetoCreditVault.Audit.Verity.Source.InvariantOrdinaryDeposit
import ParetoCreditVault.Audit.Verity.Source.KeyringBridgeConfig

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem epoch_depositAA_not_running_keyring {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts) (hi : InvD s)
    (h : IdleCDOEpochVariantKeyring.depositAA (Keyring.context ctx allowed fails) amount s = .success v t) :
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 :=
  hi.2.running_paused.not_running_of_unpaused (KeyringBridge.epochDepositAA_success ctx allowed fails href hi.1.deployment.cdo h).1

theorem epoch_depositBB_not_running_keyring {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts) (hi : InvD s)
    (h : IdleCDOEpochVariantKeyring.depositBB (Keyring.context ctx allowed fails) amount s = .success v t) :
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 :=
  hi.2.running_paused.not_running_of_unpaused (KeyringBridge.epochDepositBB_success ctx allowed fails href hi.1.deployment.cdo h).2.1


theorem epoch_depositAA_preserves_runningPaused_keyring {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts) (hi : InvD s)
    (h : IdleCDOEpochVariantKeyring.depositAA (Keyring.context ctx allowed fails) amount s = .success v t) : RunningPaused t := by
  apply RunningPaused.of_not_running
  have hf := Keyring.epochDepositAA_frame ctx allowed fails href hi.1.deployment.cdo h
    (.slot IdleCDOEpochVariant.isEpochRunning.slot) (by simp [OwnAlias]) (by trivial)
    (by simp [EpochDepositW,DepositW,AccW,SkimW,IdleCDOEpochVariant.isEpochRunning,
      pausedSlot,trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot,allowBBWithdrawRequestSlot]
      <;> decide +kernel)
  exact hf.trans (epoch_depositAA_not_running_keyring href allowed fails hi h)

theorem epoch_depositBB_preserves_runningPaused_keyring {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts) (hi : InvD s)
    (h : IdleCDOEpochVariantKeyring.depositBB (Keyring.context ctx allowed fails) amount s = .success v t) : RunningPaused t := by
  apply RunningPaused.of_not_running
  have hf := Keyring.epochDepositBB_frame ctx allowed fails href hi.1.deployment.cdo h
    (.slot IdleCDOEpochVariant.isEpochRunning.slot) (by simp [OwnAlias]) (by trivial)
    (by simp [EpochDepositW,DepositW,AccW,SkimW,IdleCDOEpochVariant.isEpochRunning,
      pausedSlot,trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot,allowBBWithdrawRequestSlot]
      <;> decide +kernel)
  exact hf.trans (epoch_depositBB_not_running_keyring href allowed fails hi h)

theorem epoch_depositAA_preserves_distinctTranches_keyring {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts) (hi : InvD s)
    (h : IdleCDOEpochVariantKeyring.depositAA (Keyring.context ctx allowed fails) amount s = .success v t) : aaOf t ≠ bbOf t :=
  distinct_tranches_of_addrKeep hi ((epochDepositState_keep amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_aa).of_jrnl
    (KeyringBridge.epochDepositAA_success ctx allowed fails href hi.1.deployment.cdo h).2.2)

theorem epoch_depositBB_preserves_distinctTranches_keyring {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts) (hi : InvD s)
    (h : IdleCDOEpochVariantKeyring.depositBB (Keyring.context ctx allowed fails) amount s = .success v t) : aaOf t ≠ bbOf t :=
  distinct_tranches_of_addrKeep hi ((epochDepositState_keep amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_bb).of_jrnl
    (KeyringBridge.epochDepositBB_success ctx allowed fails href hi.1.deployment.cdo h).2.2.2)

theorem epoch_depositAA_preserves_epochNumber_keyring {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts) (hi : InvD s)
    (h : IdleCDOEpochVariantKeyring.depositAA (Keyring.context ctx allowed fails) amount s = .success v t) :
    t.storageWords (.contractSlot (strategyOf t).toNat 216) =
      s.storageWords (.contractSlot (strategyOf s).toNat 216) := by
  have hj := (KeyringBridge.epochDepositAA_success ctx allowed fails href hi.1.deployment.cdo h).2.2
  have hk := (epochDepositState_keep amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_aa).of_jrnl hj
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
  rw [hst,hj.sw]
  exact epochDepositState_epoch_frame amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_aa
    (epoch_depositAA_not_running_keyring href allowed fails hi h)

theorem epoch_depositBB_preserves_epochNumber_keyring {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts) (hi : InvD s)
    (h : IdleCDOEpochVariantKeyring.depositBB (Keyring.context ctx allowed fails) amount s = .success v t) :
    t.storageWords (.contractSlot (strategyOf t).toNat 216) =
      s.storageWords (.contractSlot (strategyOf s).toNat 216) := by
  have hj := (KeyringBridge.epochDepositBB_success ctx allowed fails href hi.1.deployment.cdo h).2.2.2
  have hk := (epochDepositState_keep amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_bb).of_jrnl hj
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
  rw [hst,hj.sw]
  exact epochDepositState_epoch_frame amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_bb
    (epoch_depositBB_not_running_keyring href allowed fails hi h)


open ParetoCreditVault.Audit.Common.Exec Steps.Witness Keyring.Witness in
theorem epoch_depositAA_keyring_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress ∧
    IdleCDOEpochVariantKeyring.depositAA yes 1000000 s = .success v t ∧
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 ∧
    RunningPaused t ∧ aaOf t ≠ bbOf t ∧
    t.storageWords (.contractSlot (strategyOf t).toNat 216) =
      s.storageWords (.contractSlot (strategyOf s).toNat 216) := by
  let s := withKeyring DepositNonvacuity.before
  have hi : InvD s := KeyringBridge.config_InvD DepositNonvacuity.before_InvD
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    have hc : s.thisAddress = cdo := by decide +kernel
    have hs : strategyOf s = strat := by decide +kernel
    have ht : tokenOf s = tok := by decide +kernel
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  have hok : okB ((IdleCDOEpochVariantKeyring.depositAA yes 1000000).run s) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨s,t,v,hi,href,withKeyring_nonzero _,hr,
    epoch_depositAA_not_running_keyring href (fun _ _ => true) (fun _ _ => false) hi hr,
    epoch_depositAA_preserves_runningPaused_keyring href (fun _ _ => true) (fun _ _ => false) hi hr,
    epoch_depositAA_preserves_distinctTranches_keyring href (fun _ _ => true) (fun _ _ => false) hi hr,
    epoch_depositAA_preserves_epochNumber_keyring href (fun _ _ => true) (fun _ _ => false) hi hr⟩

open ParetoCreditVault.Audit.Common.Exec Steps.Witness Keyring.Witness in
theorem epoch_depositBB_keyring_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress ∧
    IdleCDOEpochVariantKeyring.depositBB yes 1000000 s = .success v t ∧
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 ∧
    RunningPaused t ∧ aaOf t ≠ bbOf t ∧
    t.storageWords (.contractSlot (strategyOf t).toNat 216) =
      s.storageWords (.contractSlot (strategyOf s).toNat 216) := by
  let s := withKeyring DepositNonvacuity.before
  have hi : InvD s := KeyringBridge.config_InvD DepositNonvacuity.before_InvD
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    have hc : s.thisAddress = cdo := by decide +kernel
    have hs : strategyOf s = strat := by decide +kernel
    have ht : tokenOf s = tok := by decide +kernel
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  have hok : okB ((IdleCDOEpochVariantKeyring.depositBB yes 1000000).run s) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨s,t,v,hi,href,withKeyring_nonzero _,hr,
    epoch_depositBB_not_running_keyring href (fun _ _ => true) (fun _ _ => false) hi hr,
    epoch_depositBB_preserves_runningPaused_keyring href (fun _ _ => true) (fun _ _ => false) hi hr,
    epoch_depositBB_preserves_distinctTranches_keyring href (fun _ _ => true) (fun _ _ => false) hi hr,
    epoch_depositBB_preserves_epochNumber_keyring href (fun _ _ => true) (fun _ _ => false) hi hr⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
