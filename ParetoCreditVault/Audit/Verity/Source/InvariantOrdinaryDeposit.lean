import ParetoCreditVault.Audit.Verity.Source.InvariantRunning
open scoped BigOperators
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps ClaimCore
open ParetoCreditVault.Audit.Common.Exec
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

theorem strategy_deposit_model_epoch_frame {u : ContractState} {cdo tok : Address}
    (hut : u.readAddrSlot 204 = tok) (huc : u.readAddrSlot 205 = cdo)
    (hne : u.thisAddress ≠ tok) (hc : cdo ≠ u.thisAddress) (hct : cdo ≠ tok)
    (hr : u.storageWords (.contractSlot cdo.toNat 286) = 0) (amount : Uint256) :
    (strategyDepositState u amount).readSlot 216 = u.readSlot 216 := by
  let f := fun w => erc20TransferFromState w u.sender u.thisAddress amount
  have hw : OwnWorld (u.enterHop u.thisAddress (u.readAddrSlot 204))
      (f (u.enterHop u.thisAddress (u.readAddrSlot 204))) := erc20TransferFromState_ownWorld _ _ _ _
  have hn : u.thisAddress.toNat ≠ (u.readAddrSlot 204).toNat := by rw [hut]; exact natne hne
  have he : (hopEffect u (u.readAddrSlot 204) f).readSlot 216 = u.readSlot 216 := hopEffect_readSlot hn hw _
  have hr' : (hopEffect u (u.readAddrSlot 204) f).storageWords (.contractSlot cdo.toNat 286) = 0 := by
    have hh := exitHop_contractSlot_other u
      (f (u.enterHop u.thisAddress (u.readAddrSlot 204))) u.thisAddress (u.readAddrSlot 204)
      hn hw cdo.toNat (natne hc) (by rw [hut]; exact natne hct) 286
    simpa only [hopEffect,withJ_storageWords,hr] using hh
  unfold strategyDepositState
  split
  · simp only [huc]
    simpa [strategyMint,hr',f,ContractState.readSlot,ContractState.storage,mapState_storageWords,
      ContractState.storageWords_writeMap,ContractState.storageWords_writeSlot] using he
  · simp [huc,hr,ContractState.readSlot_writeSlot_other]

theorem depositCore_epoch_frame {strat tok aa bb tr : Address} {u : ContractState} (amount : Uint256)
    (hw : CdoWired strat tok aa bb u) (htr : u.thisAddress ≠ tr)
    (hr : u.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0) :
    (depositCore u strat tok tr u.sender amount).storageWords (.contractSlot strat.toNat 216) =
      u.storageWords (.contractSlot strat.toNat 216) := by
  let u1 := underlyingsFromState u u.sender u.thisAddress amount
  let u2 := mintAtPriceState u1 (depositReceived u tok u.sender amount) u.sender tr
  let u3 := updateSplitState u2 (aaRatioInstant u2)
  have hut : u.readAddrSlot tokenAddrSlot = tok := hw.tok_eq
  have hUT : u.thisAddress.toNat ≠ (u.readAddrSlot tokenAddrSlot).toNat := by rw [hut]; exact natne hw.ne_tok
  have hk1 := keep_underlyingsFrom u u.sender u.thisAddress amount hUT
  have htr1 : u1.thisAddress.toNat ≠ tr.toNat := by rw [hk1.this_eq]; exact natne htr
  have hk2 := hk1.trans (keep_mintAtPrice u1 (depositReceived u tok u.sender amount) u.sender tr htr1)
  have hk3 := hk2.trans (keep_updateSplit u2 (aaRatioInstant u2))
  have hw3 : CdoWired strat tok aa bb u3 := hw.of_keep hk3
  have h1 : u1.storageWords (.contractSlot strat.toNat 216) = u.storageWords (.contractSlot strat.toNat 216) := by
    exact underlyingsFrom_frame u _ _ _ _ (by simp [OwnAlias,natne hw.ne_strat.symm]) (by trivial) (by simp)
  have h2 : u2.storageWords (.contractSlot strat.toNat 216) = u1.storageWords (.contractSlot strat.toNat 216) := by
    unfold u2 mintAtPriceState
    exact mintShares_frame _ _ _ _ _ _ (by simp [OwnAlias,u1,hk1.this_eq,natne hw.ne_strat.symm]) (by trivial) (by simp)
  have h3 : u3.storageWords (.contractSlot strat.toNat 216) = u2.storageWords (.contractSlot strat.toNat 216) :=
    updateSplit_frame _ _ _ (by simp)
  have r1 : u1.readSlot 286 = u.readSlot 286 := by
    exact underlyingsFrom_frame u _ _ _ _ (by simp [OwnAlias]) (by trivial) (by simp)
  have r2 : u2.readSlot 286 = u1.readSlot 286 := by
    exact mintSharesState_readSlot_other _ _ _ _ _ _ (by rw [hk1.this_eq]; exact htr) (by decide +kernel) (by decide +kernel)
  have r3 : u3.readSlot 286 = u2.readSlot 286 := updateSplit_frame _ _ _ (by decide +kernel)
  have r0 : u3.readSlot 286 = 0 := (r3.trans (r2.trans r1)).trans hr
  let e := u3.enterHop u3.thisAddress strat
  have hne : u3.thisAddress.toNat ≠ strat.toNat := natne hw3.ne_strat
  have hec : e.readAddrSlot 205 = u3.thisAddress := hw3.strat_cdo
  have het : e.readAddrSlot 204 = tok := hw3.strat_tok
  have hethis : e.thisAddress = strat := rfl
  have her : e.storageWords (.contractSlot u3.thisAddress.toNat 286) = 0 := by
    simpa [e,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,hne,ContractState.readSlot,ContractState.storage] using r0
  have hp := strategy_deposit_model_epoch_frame het hec
    (by rw [hethis]; exact hw3.strat_ne_tok)
    (by rw [hethis]; exact hw3.ne_strat)
    hw3.ne_tok her amount
  have hh : (hopEffect u3 strat (fun w => strategyDepositState w amount)).storageWords (.contractSlot strat.toNat 216) =
      u3.storageWords (.contractSlot strat.toNat 216) := by
    have hex := exitHop_contractSlot_callee u3 (strategyDepositState e amount) u3.thisAddress strat hne 216
    have hen := enterHop_slot u3 u3.thisAddress strat 216
    simpa only [hopEffect,withJ_storageWords] using hex.trans (hp.trans hen)
  exact hh.trans (h3.trans (h2.trans h1))

theorem epochDepositState_epoch_frame {strat tok aa bb tr : Address} {s : ContractState} (amount : Uint256)
    (hw : CdoWired strat tok aa bb s) (htr : s.thisAddress ≠ tr)
    (hr : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0) :
    (epochDepositState s strat tok tr amount).storageWords (.contractSlot strat.toNat 216) =
      s.storageWords (.contractSlot strat.toNat 216) := by
  have hp : (epochPrelude s strat tok).storageWords (.contractSlot strat.toNat 216) = s.storageWords (.contractSlot strat.toNat 216) :=
    prelude_frame hw _ (by simp [OwnAlias,natne hw.ne_strat.symm]) (by trivial) (by simp [AccW]) (by simp [SkimW])
  have hrp : (epochPrelude s strat tok).readSlot 286 = s.readSlot 286 :=
    prelude_frame hw _ (by simp [OwnAlias]) (by trivial) (by simp [AccW]; decide +kernel) (by simp [SkimW])
  have hk := epochPrelude_keep hw
  unfold epochDepositState
  split
  · unfold skimState
    exact underlyingsTo_frame _ _ _ _ (by simp [OwnAlias,natne hw.ne_strat.symm]) (by trivial) (by simp)
  · simpa only [hk.sender_eq] using (depositCore_epoch_frame amount (hw.of_keep hk)
      (by rw [hk.this_eq]; exact htr) (hrp.trans hr)).trans hp

theorem depositState_epoch_frame {strat tok aa bb tr : Address} {s : ContractState} (amount : Uint256)
    (hw : CdoWired strat tok aa bb s) (htr : s.thisAddress ≠ tr)
    (hr : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0) :
    (depositState s strat tok tr amount).storageWords (.contractSlot strat.toNat 216) =
      s.storageWords (.contractSlot strat.toNat 216) := by
  have hp : (updateAccountingState sdParent s strat tok).storageWords (.contractSlot strat.toNat 216) = s.storageWords (.contractSlot strat.toNat 216) :=
    updateAccounting_sw sdParent (fun _ _ _ => rfl) s strat tok _ (by simp [AccW])
  have hrp : (updateAccountingState sdParent s strat tok).readSlot 286 = s.readSlot 286 :=
    updateAccounting_sw sdParent (fun _ _ _ => rfl) s strat tok _ (by simp [AccW]; decide +kernel)
  have hk := keep_updateAccounting sdParent keep_sdParent s strat tok
  unfold depositState
  split
  · rfl
  · simpa only [hk.sender_eq] using (depositCore_epoch_frame amount (hw.of_keep hk)
      (by rw [hk.this_eq]; exact htr) (hrp.trans hr)).trans hp

theorem epoch_depositAA_preserves_epochNumber {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0) (hi : InvD s)
    (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) :
    t.storageWords (.contractSlot (strategyOf t).toNat 216) =
      s.storageWords (.contractSlot (strategyOf s).toNat 216) := by
  have hj := (epochDepositAA_success href hi.1.deployment.cdo hkey h).2.2
  have hk := (epochDepositState_keep amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_aa).of_jrnl hj
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
  rw [hst,hj.sw]
  exact epochDepositState_epoch_frame amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_aa
    (epoch_depositAA_not_running href hkey hi h)

theorem epoch_depositBB_preserves_epochNumber {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0) (hi : InvD s)
    (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) :
    t.storageWords (.contractSlot (strategyOf t).toNat 216) =
      s.storageWords (.contractSlot (strategyOf s).toNat 216) := by
  have hj := (epochDepositBB_success href hi.1.deployment.cdo hkey h).2.2.2
  have hk := (epochDepositState_keep amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_bb).of_jrnl hj
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
  rw [hst,hj.sw]
  exact epochDepositState_epoch_frame amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_bb
    (epoch_depositBB_not_running href hkey hi h)

theorem credit_depositAA_preserves_epochNumber {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : InvD s)
    (h : IdleCDOCreditVault.depositAA ctx amount s = .success v t) :
    t.storageWords (.contractSlot (strategyOf t).toNat 216) =
      s.storageWords (.contractSlot (strategyOf s).toNat 216) := by
  have hj := (depositAA_success href hi.1.deployment.cdo h).2
  have hk := (depositState_keep amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_aa).of_jrnl hj
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
  rw [hst,hj.sw]
  exact depositState_epoch_frame amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_aa
    (credit_depositAA_not_running hi h)

theorem credit_depositBB_preserves_epochNumber {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : InvD s)
    (h : IdleCDOCreditVault.depositBB ctx amount s = .success v t) :
    t.storageWords (.contractSlot (strategyOf t).toNat 216) =
      s.storageWords (.contractSlot (strategyOf s).toNat 216) := by
  have hj := (depositBB_success href hi.1.deployment.cdo h).2.2
  have hk := (depositState_keep amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_bb).of_jrnl hj
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
  rw [hst,hj.sw]
  exact depositState_epoch_frame amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_bb
    (credit_depositBB_not_running hi h)

theorem epoch_depositAA_preserves_ledger {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : InvD s)
 (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) :
 DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
 (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
 CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t := by
 have hj := (epochDepositAA_success href hi.1.deployment.cdo hkey h).2.2
 have hk := (epochDepositState_keep amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_aa).of_jrnl hj
 have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have hf := epochDepositAA_frame href hi.1.deployment.cdo hkey h
 have hns : (strategyOf s).toNat ≠ s.thisAddress.toNat := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have he : t.storageWords (.contractSlot (strategyOf s).toNat 216) = s.storageWords (.contractSlot (strategyOf s).toNat 216) := by
   simpa only [hst] using epoch_depositAA_preserves_epochNumber href hkey hi h
 have hss (n : Nat) (hn : n ≠ 2) (h103 : n ≠ 103) (h213 : n ≠ 213) :
   t.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) := by
   by_cases h216 : n = 216
   · subst n; exact he
   · exact hf _ (by simp [OwnAlias,hns]) (by simp [WfKey,StorageKey.isPlainNonSlot])
       (by simp [EpochDepositW,DepositW,AccW,SkimW,hn,h103,h213,h216])
 have hsm (n : Nat) (u : Address) (hn : n ≠ 0) (h101 : n ≠ 101) :
   t.storageWords (.scoped (strategyOf s).toNat (.map n u)) = s.storageWords (.scoped (strategyOf s).toNat (.map n u)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW,hn,h101])
 have hsc (n : Nat) (ks : List Nat) (o : Nat) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) = s.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW])
 have hsu (n : Nat) (e : Uint256) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) = s.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW])
 have hdefault : t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot := by
   exact hf _ (by simp [OwnAlias]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW]; decide +kernel)
 have hend : t.readSlot IdleCDOEpochVariant.epochEndDate.slot = s.readSlot IdleCDOEpochVariant.epochEndDate.slot := by
   exact hf _ (by simp [OwnAlias]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW]; decide +kernel)
 have hbasis (u : Address) : receiptShareBasis t u = receiptShareBasis s u := by
   unfold receiptShareBasis
   simp only [hst,hsm 209 _ (by decide) (by decide),hsm 210 _ (by decide) (by decide),hsm 227 _ (by decide) (by decide),hsc]
 have hc : CdoNoReceipts t := by unfold CdoNoReceipts; rw [hk.this_eq,hbasis]; exact hi.2.cdo_no_receipts
 refine ⟨cdo_epochDepositAA_preserves_DeployState hi.1 h,?_,?_,?_,?_,hc,?_,?_⟩
 · exact epochDepositAA_preserves_fee href hi.1.deployment.cdo hkey hi.2.fee h
 · unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal
   simp only [hst,hdefault,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,hss 218 (by decide) (by decide) (by decide),he,hsc]
   exact hi.2.apr0
 · intro u
   by_cases hu : u = s.thisAddress
   · subst u
     have hzero : receiptShareBasis t s.thisAddress = 0 := by rw [hbasis]; exact hi.2.cdo_no_receipts
     rw [hzero]
     exact Nat.zero_le _
   · have hsbal : t.storageWords (.scoped (strategyOf s).toNat (.map 101 u)) = s.storageWords (.scoped (strategyOf s).toNat (.map 101 u)) :=
       hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW,hu])
     change receiptShareBasis t u ≤ (t.storageWords (.scoped (strategyOf t).toNat (.map 101 u))).val
     rw [hbasis,hst,hsbal]
     exact hi.2.no_orphans u
 · intro e
   unfold instantEpochBucket instantReceipt
   simp only [hst,hsu,hsc]
   exact hi.2.instant_epochs e
 · unfold APR0StampRange
   simp only [hst,hsc,he]
   exact hi.2.stamp_range
 · unfold ClosedPoolAPR0 openAPR0Principal
   simp only [hst,hend,hdefault,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,hss 218 (by decide) (by decide) (by decide),he,hsc]
   exact hi.2.closed_pool

theorem epoch_depositBB_preserves_ledger {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : InvD s)
 (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) :
 DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
 (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
 CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t := by
 have hj := (epochDepositBB_success href hi.1.deployment.cdo hkey h).2.2.2
 have hk := (epochDepositState_keep amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_bb).of_jrnl hj
 have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have hf := epochDepositBB_frame href hi.1.deployment.cdo hkey h
 have hns : (strategyOf s).toNat ≠ s.thisAddress.toNat := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have he : t.storageWords (.contractSlot (strategyOf s).toNat 216) = s.storageWords (.contractSlot (strategyOf s).toNat 216) := by
   simpa only [hst] using epoch_depositBB_preserves_epochNumber href hkey hi h
 have hss (n : Nat) (hn : n ≠ 2) (h103 : n ≠ 103) (h213 : n ≠ 213) :
   t.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) := by
   by_cases h216 : n = 216
   · subst n; exact he
   · exact hf _ (by simp [OwnAlias,hns]) (by simp [WfKey,StorageKey.isPlainNonSlot])
       (by simp [EpochDepositW,DepositW,AccW,SkimW,hn,h103,h213,h216])
 have hsm (n : Nat) (u : Address) (hn : n ≠ 0) (h101 : n ≠ 101) :
   t.storageWords (.scoped (strategyOf s).toNat (.map n u)) = s.storageWords (.scoped (strategyOf s).toNat (.map n u)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW,hn,h101])
 have hsc (n : Nat) (ks : List Nat) (o : Nat) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) = s.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW])
 have hsu (n : Nat) (e : Uint256) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) = s.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW])
 have hdefault : t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot := by
   exact hf _ (by simp [OwnAlias]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW]; decide +kernel)
 have hend : t.readSlot IdleCDOEpochVariant.epochEndDate.slot = s.readSlot IdleCDOEpochVariant.epochEndDate.slot := by
   exact hf _ (by simp [OwnAlias]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW]; decide +kernel)
 have hbasis (u : Address) : receiptShareBasis t u = receiptShareBasis s u := by
   unfold receiptShareBasis
   simp only [hst,hsm 209 _ (by decide) (by decide),hsm 210 _ (by decide) (by decide),hsm 227 _ (by decide) (by decide),hsc]
 have hc : CdoNoReceipts t := by unfold CdoNoReceipts; rw [hk.this_eq,hbasis]; exact hi.2.cdo_no_receipts
 refine ⟨cdo_epochDepositBB_preserves_DeployState hi.1 h,?_,?_,?_,?_,hc,?_,?_⟩
 · exact epochDepositBB_preserves_fee href hi.1.deployment.cdo hkey hi.2.fee h
 · unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal
   simp only [hst,hdefault,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,hss 218 (by decide) (by decide) (by decide),he,hsc]
   exact hi.2.apr0
 · intro u
   by_cases hu : u = s.thisAddress
   · subst u
     have hzero : receiptShareBasis t s.thisAddress = 0 := by rw [hbasis]; exact hi.2.cdo_no_receipts
     rw [hzero]
     exact Nat.zero_le _
   · have hsbal : t.storageWords (.scoped (strategyOf s).toNat (.map 101 u)) = s.storageWords (.scoped (strategyOf s).toNat (.map 101 u)) :=
       hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW,hu])
     change receiptShareBasis t u ≤ (t.storageWords (.scoped (strategyOf t).toNat (.map 101 u))).val
     rw [hbasis,hst,hsbal]
     exact hi.2.no_orphans u
 · intro e
   unfold instantEpochBucket instantReceipt
   simp only [hst,hsu,hsc]
   exact hi.2.instant_epochs e
 · unfold APR0StampRange
   simp only [hst,hsc,he]
   exact hi.2.stamp_range
 · unfold ClosedPoolAPR0 openAPR0Principal
   simp only [hst,hend,hdefault,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,hss 218 (by decide) (by decide) (by decide),he,hsc]
   exact hi.2.closed_pool

theorem credit_depositAA_preserves_ledger {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hi : InvD s)
 (h : IdleCDOCreditVault.depositAA ctx amount s = .success v t) :
 DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
 (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
 CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t := by
 have hj := (depositAA_success href hi.1.deployment.cdo h).2
 have hk := (depositState_keep amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_aa).of_jrnl hj
 have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have hf := depositAA_frame href hi.1.deployment.cdo h
 have hns : (strategyOf s).toNat ≠ s.thisAddress.toNat := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have he : t.storageWords (.contractSlot (strategyOf s).toNat 216) = s.storageWords (.contractSlot (strategyOf s).toNat 216) := by
   simpa only [hst] using credit_depositAA_preserves_epochNumber href hi h
 have hss (n : Nat) (hn : n ≠ 2) (h103 : n ≠ 103) (h213 : n ≠ 213) :
   t.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) := by
   by_cases h216 : n = 216
   · subst n; exact he
   · exact hf _ (by simp [OwnAlias,hns]) (by simp [WfKey,StorageKey.isPlainNonSlot])
       (by simp [EpochDepositW,DepositW,AccW,SkimW,hn,h103,h213,h216])
 have hsm (n : Nat) (u : Address) (hn : n ≠ 0) (h101 : n ≠ 101) :
   t.storageWords (.scoped (strategyOf s).toNat (.map n u)) = s.storageWords (.scoped (strategyOf s).toNat (.map n u)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW,hn,h101])
 have hsc (n : Nat) (ks : List Nat) (o : Nat) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) = s.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW])
 have hsu (n : Nat) (e : Uint256) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) = s.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW])
 have hdefault : t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot := by
   exact hf _ (by simp [OwnAlias]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW]; decide +kernel)
 have hend : t.readSlot IdleCDOEpochVariant.epochEndDate.slot = s.readSlot IdleCDOEpochVariant.epochEndDate.slot := by
   exact hf _ (by simp [OwnAlias]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW]; decide +kernel)
 have hbasis (u : Address) : receiptShareBasis t u = receiptShareBasis s u := by
   unfold receiptShareBasis
   simp only [hst,hsm 209 _ (by decide) (by decide),hsm 210 _ (by decide) (by decide),hsm 227 _ (by decide) (by decide),hsc]
 have hc : CdoNoReceipts t := by unfold CdoNoReceipts; rw [hk.this_eq,hbasis]; exact hi.2.cdo_no_receipts
 refine ⟨cdo_depositAA_preserves_DeployState hi.1 h,?_,?_,?_,?_,hc,?_,?_⟩
 · exact depositAA_preserves_fee href hi.1.deployment.cdo hi.2.fee h
 · unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal
   simp only [hst,hdefault,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,hss 218 (by decide) (by decide) (by decide),he,hsc]
   exact hi.2.apr0
 · intro u
   by_cases hu : u = s.thisAddress
   · subst u
     have hzero : receiptShareBasis t s.thisAddress = 0 := by rw [hbasis]; exact hi.2.cdo_no_receipts
     rw [hzero]
     exact Nat.zero_le _
   · have hsbal : t.storageWords (.scoped (strategyOf s).toNat (.map 101 u)) = s.storageWords (.scoped (strategyOf s).toNat (.map 101 u)) :=
       hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW,hu])
     change receiptShareBasis t u ≤ (t.storageWords (.scoped (strategyOf t).toNat (.map 101 u))).val
     rw [hbasis,hst,hsbal]
     exact hi.2.no_orphans u
 · intro e
   unfold instantEpochBucket instantReceipt
   simp only [hst,hsu,hsc]
   exact hi.2.instant_epochs e
 · unfold APR0StampRange
   simp only [hst,hsc,he]
   exact hi.2.stamp_range
 · unfold ClosedPoolAPR0 openAPR0Principal
   simp only [hst,hend,hdefault,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,hss 218 (by decide) (by decide) (by decide),he,hsc]
   exact hi.2.closed_pool

theorem credit_depositBB_preserves_ledger {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hi : InvD s)
 (h : IdleCDOCreditVault.depositBB ctx amount s = .success v t) :
 DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
 (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
 CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t := by
 have hj := (depositBB_success href hi.1.deployment.cdo h).2.2
 have hk := (depositState_keep amount hi.1.deployment.cdo hi.1.deployment.cdo.ne_bb).of_jrnl hj
 have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have hf := depositBB_frame href hi.1.deployment.cdo h
 have hns : (strategyOf s).toNat ≠ s.thisAddress.toNat := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have he : t.storageWords (.contractSlot (strategyOf s).toNat 216) = s.storageWords (.contractSlot (strategyOf s).toNat 216) := by
   simpa only [hst] using credit_depositBB_preserves_epochNumber href hi h
 have hss (n : Nat) (hn : n ≠ 2) (h103 : n ≠ 103) (h213 : n ≠ 213) :
   t.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) := by
   by_cases h216 : n = 216
   · subst n; exact he
   · exact hf _ (by simp [OwnAlias,hns]) (by simp [WfKey,StorageKey.isPlainNonSlot])
       (by simp [EpochDepositW,DepositW,AccW,SkimW,hn,h103,h213,h216])
 have hsm (n : Nat) (u : Address) (hn : n ≠ 0) (h101 : n ≠ 101) :
   t.storageWords (.scoped (strategyOf s).toNat (.map n u)) = s.storageWords (.scoped (strategyOf s).toNat (.map n u)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW,hn,h101])
 have hsc (n : Nat) (ks : List Nat) (o : Nat) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) = s.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW])
 have hsu (n : Nat) (e : Uint256) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) = s.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW])
 have hdefault : t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot := by
   exact hf _ (by simp [OwnAlias]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW]; decide +kernel)
 have hend : t.readSlot IdleCDOEpochVariant.epochEndDate.slot = s.readSlot IdleCDOEpochVariant.epochEndDate.slot := by
   exact hf _ (by simp [OwnAlias]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW]; decide +kernel)
 have hbasis (u : Address) : receiptShareBasis t u = receiptShareBasis s u := by
   unfold receiptShareBasis
   simp only [hst,hsm 209 _ (by decide) (by decide),hsm 210 _ (by decide) (by decide),hsm 227 _ (by decide) (by decide),hsc]
 have hc : CdoNoReceipts t := by unfold CdoNoReceipts; rw [hk.this_eq,hbasis]; exact hi.2.cdo_no_receipts
 refine ⟨cdo_depositBB_preserves_DeployState hi.1 h,?_,?_,?_,?_,hc,?_,?_⟩
 · exact depositBB_preserves_fee href hi.1.deployment.cdo hi.2.fee h
 · unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal
   simp only [hst,hdefault,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,hss 218 (by decide) (by decide) (by decide),he,hsc]
   exact hi.2.apr0
 · intro u
   by_cases hu : u = s.thisAddress
   · subst u
     have hzero : receiptShareBasis t s.thisAddress = 0 := by rw [hbasis]; exact hi.2.cdo_no_receipts
     rw [hzero]
     exact Nat.zero_le _
   · have hsbal : t.storageWords (.scoped (strategyOf s).toNat (.map 101 u)) = s.storageWords (.scoped (strategyOf s).toNat (.map 101 u)) :=
       hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [EpochDepositW,DepositW,AccW,SkimW,hu])
     change receiptShareBasis t u ≤ (t.storageWords (.scoped (strategyOf t).toNat (.map 101 u))).val
     rw [hbasis,hst,hsbal]
     exact hi.2.no_orphans u
 · intro e
   unfold instantEpochBucket instantReceipt
   simp only [hst,hsu,hsc]
   exact hi.2.instant_epochs e
 · unfold APR0StampRange
   simp only [hst,hsc,he]
   exact hi.2.stamp_range
 · unfold ClosedPoolAPR0 openAPR0Principal
   simp only [hst,hend,hdefault,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,hss 218 (by decide) (by decide) (by decide),he,hsc]
   exact hi.2.closed_pool

theorem epoch_depositAA_ledger_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧
    IdleCDOEpochVariant.depositAA Steps.Witness.ctx 1000000 s = .success v t ∧
    t.storageWords (.contractSlot (strategyOf t).toNat 216) = s.storageWords (.contractSlot (strategyOf s).toNat 216) ∧
    DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
    (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
    CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t := by
  obtain ⟨s,t,v,hi,href,hk,h,_,_,_⟩ := epoch_depositAA_strengthened_nonvacuous
  exact ⟨s,t,v,hi,href,hk,h,epoch_depositAA_preserves_epochNumber href hk hi h,
    epoch_depositAA_preserves_ledger href hk hi h⟩

theorem epoch_depositBB_ledger_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧
    IdleCDOEpochVariant.depositBB Steps.Witness.ctx 1000000 s = .success v t ∧
    t.storageWords (.contractSlot (strategyOf t).toNat 216) = s.storageWords (.contractSlot (strategyOf s).toNat 216) ∧
    DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
    (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
    CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t := by
  obtain ⟨s,t,v,hi,href,hk,h,_,_,_⟩ := epoch_depositBB_strengthened_nonvacuous
  exact ⟨s,t,v,hi,href,hk,h,epoch_depositBB_preserves_epochNumber href hk hi h,
    epoch_depositBB_preserves_ledger href hk hi h⟩

theorem credit_depositAA_ledger_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧
    IdleCDOCreditVault.depositAA Steps.Witness.ctx 1000000 s = .success v t ∧
    t.storageWords (.contractSlot (strategyOf t).toNat 216) = s.storageWords (.contractSlot (strategyOf s).toNat 216) ∧
    DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
    (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
    CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t := by
  obtain ⟨s,t,v,hi,href,hk,h,_,_,_⟩ := credit_depositAA_strengthened_nonvacuous
  exact ⟨s,t,v,hi,href,hk,h,credit_depositAA_preserves_epochNumber href hi h,
    credit_depositAA_preserves_ledger href hi h⟩

theorem credit_depositBB_ledger_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧
    IdleCDOCreditVault.depositBB Steps.Witness.ctx 1000000 s = .success v t ∧
    t.storageWords (.contractSlot (strategyOf t).toNat 216) = s.storageWords (.contractSlot (strategyOf s).toNat 216) ∧
    DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
    (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
    CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t := by
  obtain ⟨s,t,v,hi,href,hk,h,_,_,_⟩ := credit_depositBB_strengthened_nonvacuous
  exact ⟨s,t,v,hi,href,hk,h,credit_depositBB_preserves_epochNumber href hi h,
    credit_depositBB_preserves_ledger href hi h⟩

open Steps.Witness in
theorem ordinary_deposit_transport_support_nonvacuous : ∃ s u : ContractState,
    CdoWired strat tok aa bb s ∧ s.thisAddress ≠ aa ∧ s.thisAddress ≠ bb ∧
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 ∧
    u.readAddrSlot 204 = tok ∧ u.readAddrSlot 205 = cdo ∧
    u.thisAddress ≠ tok ∧ cdo ≠ u.thisAddress ∧ cdo ≠ tok ∧
    u.storageWords (.contractSlot cdo.toNat 286) = 0 ∧
    (strategyDepositState u 1000000).readSlot 216 = u.readSlot 216 ∧
    (depositCore s strat tok aa s.sender 1000000).storageWords (.contractSlot strat.toNat 216) = s.storageWords (.contractSlot strat.toNat 216) ∧
    (depositState s strat tok aa 1000000).storageWords (.contractSlot strat.toNat 216) = s.storageWords (.contractSlot strat.toNat 216) ∧
    (epochDepositState s strat tok aa 1000000).storageWords (.contractSlot strat.toNat 216) = s.storageWords (.contractSlot strat.toNat 216) := by
  let s := DepositNonvacuity.before
  let u := s.enterHop s.thisAddress strat
  have hi := DepositNonvacuity.before_InvD
  have hw : CdoWired strat tok aa bb s := hi.1.deployment.cdo
  have hr : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 := by decide +kernel
  have hut : u.readAddrSlot 204 = tok := by decide +kernel
  have huc : u.readAddrSlot 205 = cdo := by decide +kernel
  have hne : u.thisAddress ≠ tok := by decide +kernel
  have hc : cdo ≠ u.thisAddress := by decide +kernel
  have hct : cdo ≠ tok := by decide +kernel
  have hrun : u.storageWords (.contractSlot cdo.toNat 286) = 0 := by decide +kernel
  exact ⟨s,u,hw,hw.ne_aa,hw.ne_bb,hr,hut,huc,hne,hc,hct,hrun,
    strategy_deposit_model_epoch_frame hut huc hne hc hct hrun 1000000,
    depositCore_epoch_frame 1000000 hw hw.ne_aa hr,
    depositState_epoch_frame 1000000 hw hw.ne_aa hr,
    epochDepositState_epoch_frame 1000000 hw hw.ne_aa hr⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
