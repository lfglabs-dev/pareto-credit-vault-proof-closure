import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossFundingValues
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def lossTransferState (s : ContractState) (amount : Uint256) : ContractState :=
  if amount != 0 then
    hopEffect s (s.readAddrSlot IdleCreditVault.underlyingToken.slot)
      (fun w => erc20TransferFromState w (s.readAddrSlot IdleCreditVault.idleCDO.slot) s.thisAddress amount)
  else s

def lossCollectState (s : ContractState) (amount : Uint256) : ContractState :=
  lossTransferState (lossCollectBasisState s amount) amount

def lossCollectTransfer (ctx : Contracts.ExecutableCallContext) (amount : Uint256) : Contract Unit :=
  if amount != 0 then do
    let token ← getStorageAddr IdleCreditVault.underlyingToken
    let cdo ← getStorageAddr IdleCreditVault.idleCDO
    let self ← contractAddress
    IdleCreditVault._safeTransferFrom ctx token cdo self amount
  else Pure.pure ()

def lossRecoveryFinishCps (price : Uint256) (k : Unit → Contract Unit) : Contract Unit :=
  have __do_jp : Unit → Contract Unit := fun _ => do
    setStorage IdleCreditVault.pendingWithdraws 0
    let epoch ← getStorage IdleCreditVault.epochNumber
    let y ← setMappingUint IdleCreditVault.lossRecoveryPriceByEpoch epoch price
    k y
  if price == 0 then do
    let y ← Contracts.revertCustomError "NotAllowed" []
    __do_jp y
  else do
    let y ← Pure.pure ()
    __do_jp y

def lossRecoveryCalcScaledCps (amount scale basis : Uint256) (k : Unit → Contract Unit) : Contract Unit := do
  let prod ← Verity.Stdlib.Math.mulPanic amount scale
  let price ← Verity.Stdlib.Math.divPanic prod basis
  lossRecoveryFinishCps price k

def lossRecoveryCalcCps (amount basis : Uint256) (k : Unit → Contract Unit) : Contract Unit :=
  lossRecoveryCalcScaledCps amount IdleCreditVault.RECOVERY_FULL basis k

def lossInitializedGuard (body : Contract Unit) : Contract Unit := do
  let initialized ← getStorage IdleCreditVault.defaultRecoveryInitialized
  have __do_jp : Unit → Contract Unit := fun _ => body
  if initialized == 0 then do
    let y ← Contracts.revertCustomError "NotAllowed" []
    __do_jp y
  else do
    let y ← Pure.pure ()
    __do_jp y

def lossCollectPartialCps (amount basis : Uint256) (k : Unit → Contract Unit) : Contract Unit :=
  lossInitializedGuard (lossRecoveryCalcCps amount basis k)

def lossCollectRestCps (amount basis : Uint256) (k : Unit → Contract Unit) : Contract Unit := do
  let rest ← Verity.Stdlib.Math.subPanic basis amount
  let y ← setStorage IdleCreditVault.pendingWithdraws rest
  k y


def lossCollectBasisCps (amount basis : Uint256) (k : Unit → Contract Unit) : Contract Unit :=
  if amount < basis then lossCollectPartialCps amount basis k else lossCollectRestCps amount basis k

set_option maxHeartbeats 200000 in
theorem lossCollect_cps_segments (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    IdleCreditVault.collectWithdrawFunds ctx amount = (do
      IdleCreditVault._onlyIdleCDO
      let basis ← getStorage IdleCreditVault.pendingWithdraws
      lossCollectBasisCps amount basis (fun _ => lossCollectTransfer ctx amount)) := by
  rfl

theorem lossRecoveryCommit_bind (price : Uint256) (k : Unit → Contract Unit) :
    (lossRecoveryCommit price >>= k) = (do
      setStorage IdleCreditVault.pendingWithdraws 0
      let epoch ← getStorage IdleCreditVault.epochNumber
      let y ← setMappingUint IdleCreditVault.lossRecoveryPriceByEpoch epoch price
      k y) := by
  simp only [lossRecoveryCommit, bind_assoc_c]

set_option maxHeartbeats 200000 in
theorem lossRecoveryFinishCps_success {price : Uint256} {s t : ContractState} {k : Unit → Contract Unit}
    (h : lossRecoveryFinishCps price k s = .success () t) :
    ∃ u, u = lossRecoveryCommitState s price ∧ k () u = .success () t := by
  simp only [lossRecoveryFinishCps, pure_bind_c] at h
  split at h
  · obtain ⟨x, u, hx, _⟩ := bind_success.mp h
    exact absurd hx revertCustomError_not_success
  · rw [← lossRecoveryCommit_bind] at h
    peel ignored u hcommit
    cases ignored
    exact ⟨u, lossRecoveryCommit_success hcommit, h⟩

set_option maxHeartbeats 200000 in
theorem lossRecoveryCalcScaledCps_success {amount scale basis : Uint256} {s t : ContractState} {k : Unit → Contract Unit}
    (h : lossRecoveryCalcScaledCps amount scale basis k s = .success () t) :
    ∃ u, u = lossRecoveryCommitState s
      (EVM.Uint256.div (EVM.Uint256.mul amount scale) basis) ∧
      k () u = .success () t := by
  unfold lossRecoveryCalcScaledCps at h
  peel prod u2 hm
  obtain ⟨hma, hu2⟩ := mulU_success.mp hm
  subst u2
  have hmv := request_mul_value hma
  peel price u3 hd
  obtain ⟨hda, hu3⟩ := divU_success.mp hd
  subst u3
  have hdv := request_div_value hda
  obtain ⟨u, hu, hk⟩ := lossRecoveryFinishCps_success h
  rw [hdv, hmv] at hu
  exact ⟨u, hu, hk⟩

theorem lossRecoveryCalcCps_success {amount basis : Uint256} {s t : ContractState} {k : Unit → Contract Unit}
    (h : lossRecoveryCalcCps amount basis k s = .success () t) :
    ∃ u, u = lossRecoveryCommitState s
      (EVM.Uint256.div (EVM.Uint256.mul amount IdleCreditVault.RECOVERY_FULL) basis) ∧
      k () u = .success () t :=
  lossRecoveryCalcScaledCps_success h

theorem lossInitializedGuard_success {body : Contract Unit} {s t : ContractState}
    (h : lossInitializedGuard body s = .success () t) : body s = .success () t := by
  simp only [lossInitializedGuard, pure_bind_c] at h
  peel initialized u hi
  obtain ⟨-, hu⟩ := getStorage_inv hi
  subst u
  split at h
  · obtain ⟨x, u, hx, _⟩ := bind_success.mp h
    exact absurd hx revertCustomError_not_success
  · exact h

theorem lossCollectPartialCps_success {amount basis : Uint256} {s t : ContractState} {k : Unit → Contract Unit}
    (h : lossCollectPartialCps amount basis k s = .success () t) :
    ∃ u, u = lossRecoveryCommitState s
      (EVM.Uint256.div (EVM.Uint256.mul amount IdleCreditVault.RECOVERY_FULL) basis) ∧
      k () u = .success () t :=
  lossRecoveryCalcCps_success (lossInitializedGuard_success h)

set_option maxHeartbeats 200000 in
theorem lossCollectRestCps_success {amount basis : Uint256} {s t : ContractState} {k : Unit → Contract Unit}
    (h : lossCollectRestCps amount basis k s = .success () t) :
    ∃ u, u = s.writeSlot IdleCreditVault.pendingWithdraws.slot (EVM.Uint256.sub basis amount) ∧
      k () u = .success () t := by
  unfold lossCollectRestCps at h
  peel rest u1 hs
  obtain ⟨hsa, hu1⟩ := subU_success.mp hs
  subst u1
  have hsv := request_sub_value hsa
  rw [hsv] at h
  peel ignored2 u2 hw
  cases ignored2
  have hu2 := setStorage_inv hw
  exact ⟨u2, hu2, h⟩

set_option maxHeartbeats 200000 in
theorem lossCollectBasisCps_success {amount : Uint256} {s t : ContractState} {k : Unit → Contract Unit}
    (h : lossCollectBasisCps amount (s.readSlot IdleCreditVault.pendingWithdraws.slot) k s = .success () t) :
    ∃ u, u = lossCollectBasisState s amount ∧ k () u = .success () t := by
  unfold lossCollectBasisCps at h
  simp only [lossCollectBasisState]
  split at h
  · rename_i hp
    rw [if_pos hp]
    exact lossCollectPartialCps_success h
  · rename_i hp
    rw [if_neg hp]
    exact lossCollectRestCps_success h

set_option maxHeartbeats 200000 in
theorem lossCollectTransfer_success {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {s t : ContractState}
    (hne : s.thisAddress ≠ s.readAddrSlot IdleCreditVault.underlyingToken.slot)
    (h : lossCollectTransfer ctx amount s = .success () t) : Jrnl (lossTransferState s amount) t := by
  unfold lossCollectTransfer lossTransferState at *
  split at h
  · rename_i hp
    rw [if_pos hp]
    gaddrK token htoken
    gaddrK cdo hcdo
    peel self u1 hself
    obtain ⟨hv, hu1⟩ := contractAddress_inv hself
    subst u1
    subst self
    subst token
    subst cdo
    unfold IdleCreditVault._safeTransferFrom at h
    obtain ⟨ok, u, hhop, hreq⟩ := bindM_success.mp h
    obtain ⟨-, heq⟩ := require_inv hreq
    subst u
    exact hopCall_effect hne (fun u t v hb => (erc20_transferFrom_success hb).2) hhop
  · rename_i hp
    rw [if_neg hp]
    obtain ⟨-, ht⟩ := pure_success.mp h
    subst t
    exact Jrnl.refl _

set_option maxHeartbeats 200000 in
theorem lossCollect_success {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {s t : ContractState}
    (hne : s.thisAddress ≠ s.readAddrSlot IdleCreditVault.underlyingToken.slot)
    (h : IdleCreditVault.collectWithdrawFunds ctx amount s = .success () t) :
    Jrnl (lossCollectState s amount) t := by
  rw [lossCollect_cps_segments] at h
  peel ignored s1 hown
  have hs1 := stopEpoch_onlyCdo_state _ _ _ hown
  subst s1
  peel basis s2 hb
  obtain ⟨hv, hs2⟩ := getStorage_inv hb
  subst s2
  subst basis
  obtain ⟨u, hu, htransfer⟩ := lossCollectBasisCps_success h
  subst u
  apply lossCollectTransfer_success ?_ htransfer
  have hthis : (lossCollectBasisState s amount).thisAddress = s.thisAddress := by
    simp only [lossCollectBasisState]
    split <;> rfl
  have haddr : (lossCollectBasisState s amount).readAddrSlot IdleCreditVault.underlyingToken.slot =
      s.readAddrSlot IdleCreditVault.underlyingToken.slot := by
    simp only [lossCollectBasisState]
    split <;> rfl
  rw [hthis, haddr]
  exact hne

def stopLossCollectHopState (s : ContractState) (strat : Address) (amount : Uint256) : ContractState :=
  hopEffect s strat (fun u => lossCollectState u amount)

theorem stopLossCollectHop_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {amount : Uint256} {s t : ContractState}
    (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : IdleCDOEpochVariant._strategyCollectWithdrawFunds ctx strat amount s = .success () t) :
    Jrnl (stopLossCollectHopState s strat amount) t := by
  change Contract.hopCall strat (IdleCreditVault.collectWithdrawFunds ctx amount) s = .success () t at h
  apply hopCall_effect' hI.base.this_ne_strat ?_ h
  intro u v hc
  cases v
  exact lossCollect_success (by
    change strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot
    exact hUT) hc

theorem lossRecoveryCommitState_withJ (s : ContractState) e c r (price : Uint256) :
    lossRecoveryCommitState (withJ s e c r) price = withJ (lossRecoveryCommitState s price) e c r := rfl

theorem lossCollectBasisState_withJ (s : ContractState) e c r (amount : Uint256) :
    lossCollectBasisState (withJ s e c r) amount = withJ (lossCollectBasisState s amount) e c r := by
  simp only [lossCollectBasisState, withJ_readSlot]
  split
  · exact lossRecoveryCommitState_withJ _ _ _ _ _
  · rfl

theorem lossTransferState_withJ (s : ContractState) e c r (amount : Uint256) :
    lossTransferState (withJ s e c r) amount = withJ (lossTransferState s amount) e c r := by
  simp only [lossTransferState, withJ_readAddrSlot, withJ_thisAddress]
  split
  · exact hopEffect_withJ (fun X e c r => erc20TransferFromState_withJ X e c r _ _ _) s e c r _
  · rfl

theorem lossCollectState_withJ (s : ContractState) e c r (amount : Uint256) :
    lossCollectState (withJ s e c r) amount = withJ (lossCollectState s amount) e c r := by
  unfold lossCollectState
  rw [lossCollectBasisState_withJ, lossTransferState_withJ]

theorem stopLossCollectHopState_withJ (s : ContractState) e c r (strat : Address) (amount : Uint256) :
    stopLossCollectHopState (withJ s e c r) strat amount =
      withJ (stopLossCollectHopState s strat amount) e c r := by
  unfold stopLossCollectHopState
  exact hopEffect_withJ (fun X e c r => lossCollectState_withJ X e c r amount) s e c r strat

theorem keep_lossCollectBasisState (s : ContractState) (amount : Uint256) :
    AddrKeep s (lossCollectBasisState s amount) := by
  simp only [lossCollectBasisState]
  split
  · unfold lossRecoveryCommitState
    exact (AddrKeep.writeSlot _ _ _).trans (keep_apr0MapUint _ _ _ _)
  · exact AddrKeep.writeSlot _ _ _

theorem keep_lossTransferState (s : ContractState) (amount : Uint256)
    (hne : s.thisAddress.toNat ≠ (s.readAddrSlot IdleCreditVault.underlyingToken.slot).toNat) :
    AddrKeep s (lossTransferState s amount) := by
  unfold lossTransferState
  split
  · exact AddrKeep.hop hne (keep_erc20TransferFrom _ _ _ _)
  · exact AddrKeep.refl _

theorem keep_lossCollectState (s : ContractState) (amount : Uint256)
    (hne : s.thisAddress.toNat ≠ (s.readAddrSlot IdleCreditVault.underlyingToken.slot).toNat) :
    AddrKeep s (lossCollectState s amount) := by
  have hk := keep_lossCollectBasisState s amount
  unfold lossCollectState
  apply hk.trans
  apply keep_lossTransferState
  rw [hk.this_eq]
  change s.thisAddress.toNat ≠ (wordToAddress _).toNat
  rw [hk.keys (.addr IdleCreditVault.underlyingToken.slot) trivial]
  exact hne

theorem keep_stopLossCollectHop {strat tok aa : Address} {s : ContractState} (amount : Uint256)
    (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot) :
    AddrKeep s (stopLossCollectHopState s strat amount) := by
  unfold stopLossCollectHopState
  apply AddrKeep.hop (natne hI.base.this_ne_strat)
  apply keep_lossCollectState
  change strat.toNat ≠ (stratTok s strat IdleCreditVault.underlyingToken.slot).toNat
  exact natne hUT

end ParetoCreditVault.Audit.Verity.Source.Steps
