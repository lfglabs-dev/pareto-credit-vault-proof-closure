import ParetoCreditVault.Audit.Verity.Source.InvariantRunningEntries
import ParetoCreditVault.Audit.Verity.Source.KeyringBridgeConfig

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem uaNavState_paused (s : ContractState) (strat tok : Address) :
    (uaNavState s strat tok).readSlot pausedSlot = s.readSlot pausedSlot := by
  unfold uaNavState uaFeeState
  simp [managementAccruedState, ContractState.readSlot, ContractState.storage,
    ContractState.writeSlot, pausedSlot, lastNAVAASlot, lastNAVBBSlot,
    unclaimedFeesSlot, latestHarvestBlockSlot, pendingManagementFeesSlot,
    IdleCDOCreditVault.lastNAVAA, IdleCDOCreditVault.lastNAVBB,
    IdleCDOCreditVault.unclaimedFees, IdleCDOCreditVault.latestHarvestBlock,
    IdleCDOCreditVault.pendingManagementFees]

theorem uaPostSplit_paused (s : ContractState) (strat tok : Address) :
    (uaPostSplit s strat tok).readSlot pausedSlot = s.readSlot pausedSlot := by
  unfold uaPostSplit
  split
  · exact uaNavState_paused s strat tok
  · unfold uaFullSplitState
    split
    · rw [ContractState.readSlot_writeSlot_other _ (by decide : pausedSlot ≠ trancheAPRSplitRatioSlot)]
      exact uaNavState_paused s strat tok
    · exact uaNavState_paused s strat tok

theorem accounting_preserves_paused_nonzero (s : ContractState) (strat tok : Address)
    (hp : s.readSlot pausedSlot ≠ 0) :
    (updateAccountingState sdEpoch s strat tok).readSlot pausedSlot ≠ 0 := by
  have hn := uaNavState_paused s strat tok
  have hps := uaPostSplit_paused s strat tok
  unfold updateAccountingState
  dsimp only
  split
  · simp only [ContractState.readSlot_writeSlot_other _ (by decide : pausedSlot ≠ priceBBSlot),
      ContractState.readSlot_writeSlot_other _ (by decide : pausedSlot ≠ priceAASlot)]
    unfold sdEpoch
    rw [ContractState.readSlot_writeSlot_other _ (by decide : pausedSlot ≠ skipDefaultCheckSlot),
      ContractState.readSlot_writeSlot_other _ (by decide : pausedSlot ≠ allowBBWithdrawRequestSlot)]
    split
    · simpa only [hps] using hp
    · simp only [ContractState.readSlot_writeSlot_same]; decide +kernel
  · simpa only [ContractState.readSlot_writeSlot_other _ (by decide : pausedSlot ≠ priceBBSlot),
      ContractState.readSlot_writeSlot_other _ (by decide : pausedSlot ≠ priceAASlot), hn] using hp

theorem epochPrelude_preserves_paused_nonzero {s : ContractState} {strat tok aa bb : Address}
    (hw : CdoWired strat tok aa bb s) (hp : s.readSlot pausedSlot ≠ 0) :
    (epochPrelude s strat tok).readSlot pausedSlot ≠ 0 := by
  apply accounting_preserves_paused_nonzero
  have hf := underlyingsTo_frame s (s.readAddrSlot feeReceiverSlot)
    (s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress))) (.slot pausedSlot)
    (by simp [OwnAlias]) (by trivial) (by simp)
  simpa only [skimState, readSlot_eq_sw, hf] using hp

theorem ddState_paused_nonzero {s : ContractState} {strat tok aa bb tr : Address}
    (amount : Uint256) (hw : CdoWired strat tok aa bb s) (htr : s.thisAddress ≠ tr)
    (hp : s.readSlot pausedSlot ≠ 0) :
    (ddState s strat tok tr amount).readSlot pausedSlot ≠ 0 := by
  unfold ddState
  split
  · exact hp
  · unfold ddTailState
    dsimp only
    generalize hmi : ddMinted (ddReceived s strat tok amount) strat tr amount s.blockTimestamp (supplyAt s tr) = mi
    generalize hen : EVM.Uint256.add ((ddReceived s strat tok amount).readSlot expectedEpochInterestSlot)
      (ddInterest (ddReceived s strat tok amount) strat amount s.blockTimestamp) = enx
    rw [readSlot_eq_sw, underlyingsTo_frame _ _ _ (.slot pausedSlot)
      (by simp [OwnAlias]) (by trivial) (by simp)]
    have hf := ddX4_relU amount hw htr mi enx (.slot pausedSlot)
      (by simp [OwnAlias]) (by trivial) (by decide) (by decide) (by decide)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [hf, ← readSlot_eq_sw]
    exact epochPrelude_preserves_paused_nonzero hw hp

theorem depositDuringEpoch_preserves_runningPaused_keyring {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {amount v : Uint256} {tr : Address}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (hi : InvD s)
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    RunningPaused t := by
  obtain ⟨htr,_,_,_,hj⟩ := KeyringBridge.depositDuringEpoch_success ctx allowed fails href hi.1.deployment.cdo h
  have hne : s.thisAddress ≠ tr := by
    rcases htr with he | he
    · rw [he]; exact hi.1.deployment.cdo.ne_aa
    · rw [he]; exact hi.1.deployment.cdo.ne_bb
  have hr := Keyring.depositDuringEpoch_frame ctx allowed fails href hi.1.deployment.cdo h
    (.slot IdleCDOEpochVariant.isEpochRunning.slot) (by simp [OwnAlias]) (by trivial)
    (by simp [DdW,DdW1,AccW,SkimW,IdleCDOEpochVariant.isEpochRunning,
      pausedSlot,allowBBWithdrawRequestSlot,skipDefaultCheckSlot,lastNAVAASlot,lastNAVBBSlot,
      priceAASlot,priceBBSlot,unclaimedFeesSlot,latestHarvestBlockSlot,expectedEpochInterestSlot] <;> decide +kernel)
  intro hn
  have hs : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by
    simpa only [readSlot_eq_sw,hr] using hn
  have hp := ddState_paused_nonzero amount hi.1.deployment.cdo hne (hi.2.running_paused hs)
  simpa only [readSlot_eq_sw,hj.sw,pausedSlot,IdleCDOEpochVariant._paused] using hp

theorem depositDuringEpoch_preserves_distinctTranches_keyring {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {amount v : Uint256} {tr : Address}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (hi : InvD s)
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    aaOf t ≠ bbOf t := by
  obtain ⟨htr,_,_,_,hj⟩ := KeyringBridge.depositDuringEpoch_success ctx allowed fails href hi.1.deployment.cdo h
  have hne : s.thisAddress ≠ tr := by
    rcases htr with he | he
    · rw [he]; exact hi.1.deployment.cdo.ne_aa
    · rw [he]; exact hi.1.deployment.cdo.ne_bb
  exact distinct_tranches_of_addrKeep hi ((ddState_keep amount hi.1.deployment.cdo hne).of_jrnl hj)

theorem depositDuringEpoch_preserves_nonprice_keyring {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {amount v : Uint256} {tr : Address}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (hi : InvD s)
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
    (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
    ReserveBound t ∧ CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t ∧
    RunningPaused t ∧ aaOf t ≠ bbOf t := by
  obtain ⟨hd,hf,ha,hn,he,hr,hc,hs,hp⟩ := KeyringBridge.depositDuringEpoch_preserves_nonprice allowed fails href hi.phase4 h
  exact ⟨hd,hf,ha,hn,he,hr,hc,hs,hp,
    depositDuringEpoch_preserves_runningPaused_keyring allowed fails href hi h,
    depositDuringEpoch_preserves_distinctTranches_keyring allowed fails href hi h⟩



private theorem invD_write_isBBDepositEnabled_zero {s : ContractState} (hi : InvD s) :
    InvD (s.writeSlot IdleCDOEpochVariant.isBBDepositEnabled.slot 0) := by
  let t := s.writeSlot IdleCDOEpochVariant.isBBDepositEnabled.slot 0
  have hd : DeployState t :=
    (cdoDeployFrm_writeSlot (tokenOf s) (strategyOf s) _ 0 (by decide +kernel) s ⟨hi.1, rfl, rfl⟩).2.1
  have haa : aaOf t = aaOf s := rfl
  have hbb : bbOf t = bbOf s := rfl
  have hst : strategyOf t = strategyOf s := rfl
  have htok : tokenOf t = tokenOf s := rfl
  have hc : t.thisAddress = s.thisAddress := rfl
  have hw (c n : Nat) : t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by simp [t, ContractState.writeSlot]
  have hm (c : Nat) (k : StorageKey) : t.storageWords (.scoped c k) = s.storageWords (.scoped c k) := by simp [t, ContractState.writeSlot]
  have hslot (n : Nat) (hn : n ≠ IdleCDOEpochVariant.isBBDepositEnabled.slot) : t.readSlot n = s.readSlot n :=
    ContractState.readSlot_writeSlot_other s hn 0
  have hsup (tr : Address) : Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr := by
    unfold Price1Proof.supplyOf
    rw [hc]
    split
    · exact hslot _ (by decide +kernel)
    · exact hw _ _
  have hp : Phase4InvD t := by
    refine ⟨hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold EmptyOrCheckpoint Checkpoint; rw [haa, hsup, hslot _ (by decide +kernel), hslot _ (by decide +kernel)]; exact hi.2.aa
    · unfold EmptyOrCheckpoint Checkpoint; rw [hbb, hsup, hslot _ (by decide +kernel), hslot _ (by decide +kernel)]; exact hi.2.bb
    · unfold FeeBound; rw [hslot _ (by decide +kernel)]; exact hi.2.fee
    · change PhaseAPR0Accounting t
      have hf := hi.2.apr0
      unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal at hf ⊢
      simp_rw [hst, hm, hw, hslot IdleCDOEpochVariant.defaulted.slot (by decide +kernel)]
      exact hf
    · change NoOrphanReceipts t
      have hf := hi.2.no_orphans
      unfold NoOrphanReceipts receiptShareBasis at hf ⊢
      simp_rw [hst, hm]
      exact hf
    · change ∀ e, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e
      have hf := hi.2.instant_epochs
      unfold instantEpochBucket instantReceipt at hf ⊢
      simp_rw [hst, hm]
      exact hf
    · change ReserveBound t
      have hf := hi.2.reserve
      unfold ReserveBound at hf ⊢
      simp_rw [hst, htok, hm, hw]
      exact hf
    · change CdoNoReceipts t
      have hf := hi.2.cdo_no_receipts
      unfold CdoNoReceipts receiptShareBasis at hf ⊢
      simp_rw [hc, hst, hm]
      exact hf
    · change APR0StampRange t
      have hf := hi.2.stamp_range
      unfold APR0StampRange at hf ⊢
      simp_rw [hst, hm, hw]
      exact hf
    · change ClosedPoolAPR0 t
      have hf := hi.2.closed_pool
      unfold ClosedPoolAPR0 openAPR0Principal at hf ⊢
      simp_rw [hst, hm, hw, hslot IdleCDOEpochVariant.epochEndDate.slot (by decide +kernel), hslot IdleCDOEpochVariant.defaulted.slot (by decide +kernel)]
      exact hf
  exact invD_of_phase4_addr_scalar hi hp (AddrKeep.writeSlot s _ 0)
    (hslot _ (by decide +kernel)) (hslot _ (by decide +kernel))

open Steps.Witness Keyring.Witness in
def pausedKeyringDepositBefore : ContractState :=
    withKeyring ((CE4Deployed.before.writeSlot IdleCDOEpochVariant._paused.slot 1).writeSlot
      IdleCDOEpochVariant.isBBDepositEnabled.slot 0)

open Steps.Witness Keyring.Witness in
theorem pausedKeyringDepositBefore_InvD : InvD pausedKeyringDepositBefore :=
    KeyringBridge.config_InvD
      (invD_write_isBBDepositEnabled_zero (invD_pause_repair CE4Deployed.before_Phase4InvD (by decide +kernel)))

open Steps.Witness Keyring.Witness in
theorem pausedKeyringDeposit_succeeds :
    okB ((IdleCDOEpochVariantKeyring.depositDuringEpoch yes 1000000 aa).run pausedKeyringDepositBefore) = true := by
  decide +kernel

open Steps.Witness Keyring.Witness in
theorem depositDuringEpoch_nonprice_keyring_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress ∧
    IdleCDOEpochVariantKeyring.depositDuringEpoch yes 1000000 aa s = .success v t ∧
    DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
    (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
    ReserveBound t ∧ CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t ∧
    RunningPaused t ∧ aaOf t ≠ bbOf t := by
  let s := pausedKeyringDepositBefore
  have hi : InvD s := pausedKeyringDepositBefore_InvD
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    have hc : s.thisAddress = cdo := by decide +kernel
    have hs : strategyOf s = strat := by decide +kernel
    have ht : tokenOf s = tok := by decide +kernel
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  have hok : okB ((IdleCDOEpochVariantKeyring.depositDuringEpoch yes 1000000 aa).run s) = true := pausedKeyringDeposit_succeeds
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  exact ⟨s,t,v,hi,href,withKeyring_nonzero _,hr,
    depositDuringEpoch_preserves_nonprice_keyring (fun _ _ => true) (fun _ _ => false) href hi hr⟩



open Steps.Witness in
def pausedKeyringDDState : ContractState :=
    ddState pausedKeyringDepositBefore (strategyOf pausedKeyringDepositBefore)
      (tokenOf pausedKeyringDepositBefore) aa 1000000

theorem pausedKeyringDDState_supply :
    (Price1Proof.supplyOf pausedKeyringDDState (aaOf pausedKeyringDDState)).val = 1001000282000000000000 := by
  decide +kernel

theorem pausedKeyringDDState_price :
    (pausedKeyringDDState.readSlot IdleCDOEpochVariant.priceAA.slot).val = 1000000 := by
  decide +kernel

theorem pausedKeyringDDState_nav :
    (pausedKeyringDDState.readSlot IdleCDOEpochVariant.lastNAVAA.slot).val = 1001000000 := by
  decide +kernel

theorem pausedKeyringDDState_bad_checkpoint : ¬ EmptyOrCheckpoint
    pausedKeyringDDState (aaOf pausedKeyringDDState)
    IdleCDOEpochVariant.priceAA.slot IdleCDOEpochVariant.lastNAVAA.slot := by
  intro hi
  rcases hi with hz | hc
  · have hv := congrArg (fun x : Uint256 => x.val) hz
    rw [pausedKeyringDDState_supply] at hv
    norm_num at hv
  · have h := hc.2
    rw [pausedKeyringDDState_price,pausedKeyringDDState_supply,pausedKeyringDDState_nav] at h
    norm_num at h


theorem checkpointAA_of_jrnl {X t : ContractState} {price nav : Nat}
    (hj : Jrnl X t) (hi : EmptyOrCheckpoint t (aaOf t) price nav) :
    EmptyOrCheckpoint X (aaOf X) price nav := by
  obtain ⟨e,c,r,rfl⟩ := hj.exists'
  simpa only [EmptyOrCheckpoint,Checkpoint,Price1Proof.supplyOf,aaOf,withJ,
    ContractState.readSlot,ContractState.storage,ContractState.readAddrSlot,ContractState.storageAddr] using hi

open Steps.Witness Keyring.Witness in
theorem depositDuringEpoch_price_counterexample_InvD : ∃ s t v,
    InvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress ∧
    IdleCDOEpochVariantKeyring.depositDuringEpoch yes 1000000 aa s = .success v t ∧ ¬ InvD t := by
  let s := pausedKeyringDepositBefore
  have hi : InvD s := pausedKeyringDepositBefore_InvD
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    have hc : s.thisAddress = cdo := by decide +kernel
    have hs : strategyOf s = strat := by decide +kernel
    have ht : tokenOf s = tok := by decide +kernel
    rw [hc,hs,ht]; exact pareto_refines cdo strat tok
  have hok : okB ((IdleCDOEpochVariantKeyring.depositDuringEpoch yes 1000000 aa).run s) = true := pausedKeyringDeposit_succeeds
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hr := run_success_iff.mp h
  have hj : Jrnl pausedKeyringDDState t :=
    (KeyringBridge.depositDuringEpoch_success ctx (fun _ _ => true) (fun _ _ => false)
      href hi.1.deployment.cdo hr).2.2.2.2
  exact ⟨s,t,v,hi,href,withKeyring_nonzero _,hr,
    fun hit => pausedKeyringDDState_bad_checkpoint (checkpointAA_of_jrnl hj hit.2.aa)⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
