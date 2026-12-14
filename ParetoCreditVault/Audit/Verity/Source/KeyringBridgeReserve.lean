import ParetoCreditVault.Audit.Verity.Source.KeyringBridgeInvariant

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
namespace ParetoCreditVault.Audit.Verity.Source.KeyringBridge
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Invariant Invariant.DepositClosure

theorem shared_transferUnderlyingsFrom (ctx : Contracts.ExecutableCallContext) (src dst : Address) (amount : Uint256) :
    IdleCDOEpochVariantKeyring._transferUnderlyingsFrom ctx src dst amount = IdleCDOEpochVariant._transferUnderlyingsFrom ctx src dst amount := by rfl

theorem shared_transferUnderlyings (ctx : Contracts.ExecutableCallContext) (dst : Address) (amount : Uint256) :
    IdleCDOEpochVariantKeyring._transferUnderlyings ctx dst amount = IdleCDOEpochVariant._transferUnderlyings ctx dst amount := by rfl

theorem shared_mintShares (ctx : Contracts.ExecutableCallContext) (tr dst : Address) (shares amount : Uint256) :
    IdleCDOEpochVariantKeyring._mintShares ctx tr dst shares amount = IdleCDOEpochVariant._mintShares ctx tr dst shares amount := by rfl

theorem shared_strategyMintStrategyTokens (ctx : Contracts.ExecutableCallContext) (strat : Address) (amount : Uint256) :
    IdleCDOEpochVariantKeyring._strategyMintStrategyTokens ctx strat amount = IdleCDOEpochVariant._strategyMintStrategyTokens ctx strat amount := by rfl

theorem cdoDeployFrm_wallet (tok strat : Address) (base : Contracts.ExecutableCallContext)
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts) (user : Address) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariantKeyring.isWalletAllowed (Keyring.context base allowed fails) user) := by
  intro s v t hi he
  obtain ⟨_, c, r, ht⟩ := Keyring.wallet_success base allowed fails user he
  subst ht
  exact cdoDeployFrm_withCallsRd tok strat s c r hi

theorem cashFrm_wallet (tok strat : Address) (base : Contracts.ExecutableCallContext)
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts) (user : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariantKeyring.isWalletAllowed (Keyring.context base allowed fails) user) := by
  intro s v t hi he
  obtain ⟨_, c, r, ht⟩ := Keyring.wallet_success base allowed fails user he
  subst ht
  exact cashFrm_withCallsRd tok strat s c r hi

theorem cdoFixedDeployFrm_depositDuringEpoch (cdo tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr) := by
  simp -zeta only [IdleCDOEpochVariantKeyring.depositDuringEpoch,
    IdleCDOEpochVariantKeyring._checkNotAllowed]
  repeat' (first
    | (deploy_call IdleCDOEpochVariantKeyring._mintShares => rw [shared_mintShares]; with_reducible exact cdoFixedDeployFrm_epoch_mintShares _ _ _ _ _ _ _ _ hne)
    | (deploy_call IdleCDOEpochVariantKeyring._skimDonatedAssets => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_skimDonatedAssets _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._guarded => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_guarded _ _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._updateAccounting => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_updateAccounting _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._transferUnderlyingsFrom => rw [shared_transferUnderlyingsFrom]; with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_transferUnderlyingsFrom _ _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._transferUnderlyings => rw [shared_transferUnderlyings]; with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_transferUnderlyings _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._calcInterest => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_calcInterest _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._calculateManagementFee => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_calculateManagementFee _ _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._netGainAfterFees => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_netGainAfterFees _ _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._calcTrancheInterestShare => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_calcTrancheInterestShare _ _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._lastSavedNAV => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_lastSavedNAV _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._borrower => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_borrower _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._trancheSupply => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_trancheSupply _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring.isWalletAllowed => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_wallet _ _ _ allowed fails _))
    | (deploy_call IdleCDOEpochVariantKeyring._strategyMintStrategyTokens => rw [shared_strategyMintStrategyTokens]; (with_reducible apply cdoFixedDeployFrm_epoch_strategyMint_read; simpa only [IdleCDOEpochVariantKeyring.strategy] using ha))
    | (deploy_call IdleCDOEpochVariantKeyring._isSingleTrancheFixedRate =>
        rw [show IdleCDOEpochVariantKeyring._isSingleTrancheFixedRate = IdleCDOEpochVariant._isSingleTrancheFixedRate from rfl];
        with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_isSingleTrancheFixedRate _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._projectedTrancheNAV =>
        rw [show IdleCDOEpochVariantKeyring._projectedTrancheNAV = IdleCDOEpochVariant._projectedTrancheNAV from rfl];
        with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_projectedTrancheNAV _ _ _ _))
    | deploy_assumption
    | deploy_join
    | with_reducible hoare_step)
  all_goals refine cdoFixedDeployFrm_writeSlot _ _ _ _ _ ?_
  all_goals decide +kernel

private theorem cashFrm_epoch_isSingleTrancheFixedRate (tok strat credit : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._isSingleTrancheFixedRate credit) := by
  simp -zeta only [IdleCDOEpochVariant._isSingleTrancheFixedRate, IdleCDOEpochVariant._getUnscaledApr,
    IdleCDOEpochVariant._strategyUnscaledApr, IdleCDOEpochVariant._trancheSupply]
  repeat' (first
    | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cashFrm_viewRet _ _

private theorem cashFrm_epoch_projectedTrancheNAV' (tok strat : Address) (interest amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._projectedTrancheNAV interest amount) := by
  simp -zeta only [IdleCDOEpochVariant._projectedTrancheNAV, IdleCDOEpochVariant._performanceFee]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._calculateManagementFee => exact cashFrm_epoch_calculateManagementFee _ _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cashFixedFrm_depositDuringEpoch (cdo tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (allowed : Keyring.Allowed) (fails : Keyring.Reverts) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr) := by
  simp -zeta only [IdleCDOEpochVariantKeyring.depositDuringEpoch,
    IdleCDOEpochVariantKeyring._checkNotAllowed]
  repeat' (first
    | (deploy_call IdleCDOEpochVariantKeyring._mintShares => rw [shared_mintShares]; with_reducible exact cashFixedFrm_epoch_mintShares _ _ _ _ _ _ _ _ hne)
    | (deploy_call IdleCDOEpochVariantKeyring._skimDonatedAssets => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_skimDonatedAssets _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._guarded => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_guarded _ _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._updateAccounting => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_updateAccounting _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._transferUnderlyingsFrom => rw [shared_transferUnderlyingsFrom]; with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_transferUnderlyingsFrom _ _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._transferUnderlyings => rw [shared_transferUnderlyings]; with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_transferUnderlyings _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._calcInterest => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_calcInterest _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._calculateManagementFee => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_calculateManagementFee _ _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._netGainAfterFees => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_netGainAfterFees _ _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._calcTrancheInterestShare => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_calcTrancheInterestShare _ _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._lastSavedNAV => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_lastSavedNAV _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._borrower => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_borrower _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._trancheSupply => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_trancheSupply _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring.isWalletAllowed => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_wallet _ _ _ allowed fails _))
    | (deploy_call IdleCDOEpochVariantKeyring._strategyMintStrategyTokens => rw [shared_strategyMintStrategyTokens]; (with_reducible apply cashFixedFrm_epoch_strategyMint_read; simpa only [IdleCDOEpochVariantKeyring.strategy] using ha))
    | (deploy_call IdleCDOEpochVariantKeyring._isSingleTrancheFixedRate =>
        rw [show IdleCDOEpochVariantKeyring._isSingleTrancheFixedRate = IdleCDOEpochVariant._isSingleTrancheFixedRate from rfl];
        with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_isSingleTrancheFixedRate _ _ _))
    | (deploy_call IdleCDOEpochVariantKeyring._projectedTrancheNAV =>
        rw [show IdleCDOEpochVariantKeyring._projectedTrancheNAV = IdleCDOEpochVariant._projectedTrancheNAV from rfl];
        with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_projectedTrancheNAV' _ _ _ _))
    | deploy_assumption
    | deploy_join
    | with_reducible hoare_step)
  all_goals refine cashFixedFrm_writeSlot _ _ _ _ _ ?_
  all_goals decide +kernel

theorem depositDuringEpoch_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {amount v : Uint256} {tr : Address}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : DeployState s)
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) : DeployState t := by
  have htr := (depositDuringEpoch_success ctx allowed fails href hi.deployment.cdo h).1
  have hne : s.thisAddress ≠ tr := by
    rcases htr with e | e
    · rw [e]; exact hi.deployment.cdo.ne_aa
    · rw [e]; exact hi.deployment.cdo.ne_bb
  exact (cdoFixedDeployFrm_depositDuringEpoch s.thisAddress (tokenOf s) (strategyOf s) tr ctx allowed fails amount hne
    _ _ _ ⟨⟨hi, rfl, rfl⟩, rfl⟩ h).2.1.1

theorem depositDuringEpoch_preserves_ledger {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts) {amount v : Uint256} {tr : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (hi : Phase4InvD s)
 (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) :
 DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
 (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
 CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t := by
 obtain ⟨htr,_,_,_,hj⟩ := KeyringBridge.depositDuringEpoch_success ctx allowed fails href hi.1.deployment.cdo h
 have hne : s.thisAddress ≠ tr := by
   rcases htr with e | e
   · rw [e]; exact hi.1.deployment.cdo.ne_aa
   · rw [e]; exact hi.1.deployment.cdo.ne_bb
 have hk := (ddState_keep amount hi.1.deployment.cdo hne).of_jrnl hj
 have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have hf := Keyring.depositDuringEpoch_frame ctx allowed fails href hi.1.deployment.cdo h
 have hns : (strategyOf s).toNat ≠ s.thisAddress.toNat := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have hss (n : Nat) (hn : n ≠ 2) (h103 : n ≠ 103) :
   t.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW,hn,h103])
 have hsm (n : Nat) (u : Address) (hn : n ≠ 0) (h101 : n ≠ 101) :
   t.storageWords (.scoped (strategyOf s).toNat (.map n u)) = s.storageWords (.scoped (strategyOf s).toNat (.map n u)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW,hn,h101])
 have hsc (n : Nat) (ks : List Nat) (o : Nat) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) = s.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW])
 have hsu (n : Nat) (e : Uint256) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) = s.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW])
 have hdefault : t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot := by
   exact hf _ (by simp [OwnAlias]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW]; decide +kernel)
 have hend : t.readSlot IdleCDOEpochVariant.epochEndDate.slot = s.readSlot IdleCDOEpochVariant.epochEndDate.slot := by
   exact hf _ (by simp [OwnAlias]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW]; decide +kernel)
 have hbasis (u : Address) : receiptShareBasis t u = receiptShareBasis s u := by
   unfold receiptShareBasis
   simp only [hst,hsm 209 _ (by decide) (by decide),hsm 210 _ (by decide) (by decide),hsm 227 _ (by decide) (by decide),hsc]
 have hc : CdoNoReceipts t := by unfold CdoNoReceipts; rw [hk.this_eq,hbasis]; exact hi.2.cdo_no_receipts
 refine ⟨KeyringBridge.depositDuringEpoch_preserves_DeployState allowed fails href hi.1 h,?_,?_,?_,?_,hc,?_,?_⟩
 · exact KeyringBridge.depositDuringEpoch_preserves_fee allowed fails href hi.1.deployment.cdo hi.2.fee h
 · unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal
   simp only [hst,hdefault,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,hss 218 (by decide) (by decide),hss 216 (by decide) (by decide),hsc]
   exact hi.2.apr0
 · intro u
   by_cases hu : u = s.thisAddress
   · subst u
     have hzero : receiptShareBasis t s.thisAddress = 0 := by rw [hbasis]; exact hi.2.cdo_no_receipts
     rw [hzero]
     exact Nat.zero_le _
   · have hsbal : t.storageWords (.scoped (strategyOf s).toNat (.map 101 u)) = s.storageWords (.scoped (strategyOf s).toNat (.map 101 u)) :=
       hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW,hu])
     change receiptShareBasis t u ≤ (t.storageWords (.scoped (strategyOf t).toNat (.map 101 u))).val
     rw [hbasis,hst,hsbal]
     exact hi.2.no_orphans u
 · intro e
   unfold instantEpochBucket instantReceipt
   simp only [hst,hsu,hsc]
   exact hi.2.instant_epochs e
 · unfold APR0StampRange
   simp only [hst,hsc,hss 216 (by decide) (by decide)]
   exact hi.2.stamp_range
 · unfold ClosedPoolAPR0 openAPR0Principal
   simp only [hst,hend,hdefault,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,hss 218 (by decide) (by decide),hss 216 (by decide) (by decide),hsc]
   exact hi.2.closed_pool

theorem depositDuringEpoch_preserves_reserve {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts) {amount v : Uint256} {tr : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hi : Phase4InvD s)
 (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) : ReserveBound t := by
 obtain ⟨htr,_,_,_,_⟩ := KeyringBridge.depositDuringEpoch_success ctx allowed fails href hi.1.deployment.cdo h
 have hne : s.thisAddress ≠ tr := by
   rcases htr with he | he
   · rw [he]; exact hi.1.deployment.cdo.ne_aa
   · rw [he]; exact hi.1.deployment.cdo.ne_bb
 have hc := cashFixedFrm_depositDuringEpoch s.thisAddress (tokenOf s) (strategyOf s) tr ctx allowed fails amount hne
   s v t ⟨⟨hi.1,rfl,rfl⟩,rfl⟩ h
 have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hc.1.1.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf t = tokenOf s := congrArg wordToAddress (hc.1.1.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have hf := Keyring.depositDuringEpoch_frame ctx allowed fails href hi.1.deployment.cdo h
 have hns := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have hr : t.storageWords (.contractSlot (strategyOf s).toNat 222) = s.storageWords (.contractSlot (strategyOf s).toNat 222) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey]) (by simp [DdW,DdW1,AccW,SkimW])
 change (t.storageWords (.contractSlot (strategyOf t).toNat 222)).val ≤
   (t.storageWords (.scoped (tokenOf t).toNat (.map 0 (strategyOf t)))).val
 rw [hst,htok,hr]
 exact hi.2.reserve.trans hc.1.2

theorem depositDuringEpoch_preserves_nonprice {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts) {amount v : Uint256} {tr : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hi : Phase4InvD s)
 (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) :
 DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
 (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
 ReserveBound t ∧ CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t := by
 obtain ⟨hd,hf,ha,hn,he,hc,hs,hp⟩ := KeyringBridge.depositDuringEpoch_preserves_ledger allowed fails href hi h
 exact ⟨hd,hf,ha,hn,he,KeyringBridge.depositDuringEpoch_preserves_reserve allowed fails href hi h,hc,hs,hp⟩

end ParetoCreditVault.Audit.Verity.Source.KeyringBridge
