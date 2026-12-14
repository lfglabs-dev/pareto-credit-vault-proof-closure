import ParetoCreditVault.Audit.Verity.Source.InvariantOrdinaryDeposit
open scoped BigOperators
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps ClaimCore DepositClosure CollectionClosure
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

theorem strategy_deposit_cash_nondec {u t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {amount v : Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hi : StrategyTokenState cdo strat tok u)
    (hne : cdo ≠ strat)
    (h : IdleCreditVault.deposit ctx amount u = .success v t) :
    (ubal u tok strat).val ≤ (ubal t tok strat).val := by
  have huc : u.thisAddress ≠ cdo := by rw [hi.this_eq]; exact hne.symm
  have hut : u.thisAddress ≠ u.readAddrSlot 204 := by
    rw [hi.this_eq,hi.underlying_eq]; exact ne_of_toNat_ne hi.ne_token
  have hj := (strategy_deposit_success href hi.cdo_eq huc hut h).2.2
  by_cases hp : amount > 0
  · have hs := h
    unfold IdleCreditVault.deposit at hs
    rw [bindM_success] at hs
    obtain ⟨_,s1,ho,hs⟩ := hs
    obtain ⟨he,_⟩ := request_onlyCDO_state ho
    subst s1
    rw [bindM_success] at hs
    obtain ⟨sender,s2,hsen,hs⟩ := hs
    obtain ⟨rfl,he⟩ := msgSender_inv hsen
    subst s2
    rw [if_pos hp] at hs
    rw [bindM_success] at hs
    obtain ⟨token,s3,hget,hs⟩ := hs
    obtain ⟨rfl,he⟩ := getStorageAddr_inv hget
    subst s3
    rw [bindM_success] at hs
    obtain ⟨self,s4,hself,hs⟩ := hs
    obtain ⟨rfl,he⟩ := contractAddress_inv hself
    subst s4
    rw [bindM_success] at hs
    obtain ⟨_,b,htrans,hs⟩ := hs
    have hf := htrans
    change IdleCreditVault._safeTransferFrom ctx (u.readAddrSlot 204) u.sender u.thisAddress amount u = .success _ b at hf
    rw [hi.underlying_eq,hi.sender_eq,hi.this_eq] at hf
    obtain ⟨hb,_,_,_,hh⟩ := safeTransferFrom_spec (by rw [hi.this_eq]; exact hi.ne_token) hf
    have hc := CollectionClosure.xfer_receiver_increases (ubal u tok) cdo strat amount
      (u.storageWords (.contractSlot tok.toNat 2)).val hi.underlying.balances_le_supply
      hi.underlying.supply_lt_word ((Core.Uint256.le_def _ _).mp hb) hne
    have hJ : Jrnl (hopEffect u (u.readAddrSlot 204)
        (fun w => erc20TransferFromState w u.sender u.thisAddress amount)) b := by
      have h := htrans
      unfold IdleCreditVault._safeTransferFrom at h
      peel ok b1 hh0
      obtain ⟨_,rfl⟩ := require_inv h
      exact hopCall_effect hut (fun _ _ _ hx => (erc20_transferFrom_success hx).2) hh0
    have ht : ubal t tok strat = ubal b tok strat := by
      unfold ubal
      rw [hj.sw,hJ.sw]
      unfold strategyDepositState
      rw [if_pos hp]
      dsimp only
      split <;> simp [strategyMint,ContractState.storageWords_writeSlot,mapState_storageWords,
        ContractState.storageWords_writeMap]
    rw [ht,hh.hbal,hc]
    exact Nat.le_add_right _ _
  · have ht : ubal t tok strat = ubal u tok strat := by
      unfold ubal
      rw [hj.sw]
      unfold strategyDepositState
      rw [if_neg hp]
      dsimp only
      split <;> simp [ContractState.storageWords_writeSlot]
    rw [ht]

theorem cashFixedFrm_strategyDeposit_read (cdo tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (href : RefinesPareto ctx cdo strat tok)
    (hread : ∃ s, (cashFixedFrm cdo tok strat).I s ∧ target = s.readAddrSlot 212) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOCreditVault._strategyDeposit ctx target amount) := by
  obtain ⟨w,hw,he⟩ := hread
  rw [he.trans hw.1.2.2]
  intro s v t hi h
  have hread' : ∃ w, (cdoFixedDeployFrm cdo tok strat).I w ∧ strat = w.readAddrSlot 212 :=
    ⟨s,hi,hi.1.2.2.symm⟩
  obtain ⟨ha,hd⟩ := cdoFixedDeployFrm_strategyDeposit_read cdo tok strat strat ctx amount hread' s v t hi h
  have hc : cashOf s tok strat ≤ cashOf t tok strat := by
    have h := h
    unfold IdleCDOCreditVault._strategyDeposit at h
    peel minted q hhop
    obtain ⟨b,hb,rfl⟩ := (hopCall_success (by rw [← hi.1.2.2]; exact hi.1.1.deployment.cdo.ne_strat)).mp hhop
    obtain ⟨_,rfl⟩ := pure_success.mp h
    have wi : StrategyTokenState cdo strat tok (s.enterHop s.thisAddress strat) := by
      simpa only [hi.2,hi.1.2.1,hi.1.2.2] using strategyTokenState_enter hi.1.1
    have hn : cdo ≠ strat := by rw [← hi.2,← hi.1.2.2]; exact hi.1.1.deployment.cdo.ne_strat
    have hc := strategy_deposit_cash_nondec href wi hn hb
    have hST : s.thisAddress.toNat ≠ strat.toNat := natne (by rw [← hi.1.2.2]; exact hi.1.1.deployment.cdo.ne_strat)
    have hTC : tok.toNat ≠ s.thisAddress.toNat := by rw [← hi.1.2.1]; exact natne hi.1.1.deployment.cdo.ne_tok.symm
    have hTS : tok.toNat ≠ strat.toNat := by rw [← hi.1.2.1,← hi.1.2.2]; exact natne hi.1.1.deployment.cdo.strat_ne_tok.symm
    unfold cashOf ubal
    rw [exitHop_scoped_third s b s.thisAddress strat tok.toNat hTC hTS]
    simpa [ubal,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
      hTC,hTS,StorageKey.isPlainNonSlot] using hc
  exact ⟨⟨ha,hc⟩,hd⟩

theorem cashFixedFrm_epoch_strategyDeposit_read (cdo tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (href : RefinesPareto ctx cdo strat tok)
    (hread : ∃ s, (cashFixedFrm cdo tok strat).I s ∧ target = s.readAddrSlot 212) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariant._strategyDeposit ctx target amount) := by
  intro s v t hi h
  have hb : IdleCDOCreditVault._strategyDeposit ctx target amount s = .success v t := by
    simpa only [IdleCDOCreditVault._strategyDeposit,IdleCDOEpochVariant._strategyDeposit] using h
  exact cashFixedFrm_strategyDeposit_read cdo tok strat target ctx amount href hread s v t hi hb

theorem cashFrm_accrueManagementFee (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOCreditVault._accrueManagementFee ctx) := by
  simp -zeta only [IdleCDOCreditVault._accrueManagementFee,
    IdleCDOCreditVault._managedContractValue, IdleCDOCreditVault._contractTokenBalance,
    IdleCDOCreditVault._calculateManagementFee, IdleCDOCreditVault._strategyEpochNumber]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact cashFrm_writeSlot _ _ _ _ (by decide +kernel)
    | exact cashFrm_withCallsRd _ _
    | exact cashFrm_viewRet _ _


theorem cashFrm_getContractValue (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOCreditVault.getContractValue ctx) := by
  simp only [IdleCDOCreditVault.getContractValue, IdleCDOCreditVault._erc20BalanceOf]
  repeat' hoare_step
  all_goals exact cashFrm_withCallsRd _ _


theorem cashFrm_virtualPriceAux (tok strat tr : Address)
    (nav lastNav lastTrancheNav split : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOCreditVault._virtualPriceAux tr nav lastNav lastTrancheNav split) := by
  simp -zeta only [IdleCDOCreditVault._virtualPriceAux, IdleCDOCreditVault._trancheSupply,
    IdleCDOCreditVault._tranchePrice, IdleCDOCreditVault._performanceFee]
  repeat' (first | exact cashFrm_mulI _ _ _ _ | exact cashFrm_divI _ _ _ _ | apply_assumption | hoare_jp | hoare_step)
  all_goals first | exact cashFrm_withCallsRd _ _ | exact cashFrm_viewRet _ _


private theorem cashFrm_updateSplitRatio' (tok strat : Address) (ratio : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOCreditVault._updateSplitRatio ratio) := by
  simp -zeta only [IdleCDOCreditVault._updateSplitRatio]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals exact cashFrm_writeSlot _ _ _ _ (by decide +kernel)

theorem cashFrm_updateAccounting (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOCreditVault._updateAccounting ctx) := by
  simp -zeta only [IdleCDOCreditVault._updateAccounting, IdleCDOCreditVault._emergencyShutdown]
  repeat' (first
    | exact cashFrm_accrueManagementFee _ _ _
    | exact cashFrm_getContractValue _ _ _
    | exact cashFrm_virtualPriceAux _ _ _ _ _ _ _
    | exact cashFrm_updateSplitRatio' _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals exact cashFrm_writeSlot _ _ _ _ (by decide +kernel)


theorem cashFrm_instantBalance (tok strat tr : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOCreditVault._virtualBalance ctx tr true) := by
  simp -zeta only [IdleCDOCreditVault._virtualBalance, IdleCDOCreditVault._trancheSupply,
    IdleCDOCreditVault._tranchePrice, ↓reduceIte]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals first | exact cashFrm_withCallsRd _ _ | exact cashFrm_viewRet _ _


theorem cashFrm_getAARatio_instant (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOCreditVault._getAARatio ctx true) := by
  simp -zeta only [IdleCDOCreditVault._getAARatio]
  repeat' (first | with_reducible exact cashFrm_instantBalance _ _ _ _ | apply_assumption | hoare_jp | hoare_step)


theorem cashFrm_updateSplitRatio (tok strat : Address) (ratio : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOCreditVault._updateSplitRatio ratio) := by
  simp -zeta only [IdleCDOCreditVault._updateSplitRatio]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals exact cashFrm_writeSlot _ _ _ _ (by decide +kernel)


theorem cashFrm_guarded (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) : Hoare (cashFrm tok strat) (IdleCDOCreditVault._guarded ctx amount) := by
  simp -zeta only [IdleCDOCreditVault._guarded]
  repeat' (first | with_reducible exact cashFrm_getContractValue _ _ _ | with_reducible hoare_step)


theorem cashFrm_epoch_instantBalance (tok strat tr : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._virtualBalance ctx tr true) := by
  simp -zeta only [IdleCDOEpochVariant._virtualBalance, IdleCDOEpochVariant._trancheSupply,
    IdleCDOEpochVariant._tranchePrice, ↓reduceIte]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals first | exact cashFrm_withCallsRd _ _ | exact cashFrm_viewRet _ _


theorem cashFrm_epoch_getAARatio_instant (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._getAARatio ctx true) := by
  simp -zeta only [IdleCDOEpochVariant._getAARatio]
  repeat' (first | with_reducible exact cashFrm_epoch_instantBalance _ _ _ _ | apply_assumption | hoare_jp | hoare_step)


theorem cashFrm_epoch_updateSplitRatio (tok strat : Address) (ratio : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._updateSplitRatio ratio) := by
  simp -zeta only [IdleCDOEpochVariant._updateSplitRatio]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals exact cashFrm_writeSlot _ _ _ _ (by decide +kernel)


theorem cashFixedFrm_mintShares (cdo tok strat tr dst : Address)
    (ctx : Contracts.ExecutableCallContext) (shares underlyings : Uint256) (hne : cdo ≠ tr) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOCreditVault._mintShares ctx tr dst shares underlyings) := by
  simp -zeta only [IdleCDOCreditVault._mintShares, IdleCDOCreditVault._trancheMint]
  refine Hoare.bind' (cashFixedFrm_trancheMint cdo tok strat tr dst shares hne) (fun _ => ?_)
  repeat' (first | with_reducible hoare_step)
  all_goals exact cashFixedFrm_writeSlot _ _ _ _ _ (by decide +kernel)


theorem cashFixedFrm_mintSharesAtCurrPrice (cdo tok strat tr dst : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOCreditVault._mintSharesAtCurrPrice ctx amount dst tr) := by
  simp -zeta only [IdleCDOCreditVault._mintSharesAtCurrPrice, IdleCDOCreditVault._lastSavedNAV, IdleCDOCreditVault._trancheSupply]
  refine Hoare.bind' (Hoare.bind' (Hoare.hopCallView' _ _ (cashFixedFrm_viewRet cdo tok strat)) (fun _ => Hoare.pure' _)) (fun supply => ?_)
  hoare_jp
  · refine Hoare.bind' (cashFixedFrm_mintShares cdo tok strat tr dst ctx _ _ hne) (fun _ => Hoare.pure' _)
  · repeat' (first | exact hjp _ _ | with_reducible hoare_step)


theorem cashFixedFrm_withCallsRd (cdo tok strat : Address) :
    ∀ s c r, (cashFixedFrm cdo tok strat).I s →
      (cashFixedFrm cdo tok strat).R s (withCallsRd s c r) ∧
      (cashFixedFrm cdo tok strat).I (withCallsRd s c r) := by
  intro s c r hi
  obtain ⟨ha, hd⟩ := cashFrm_withCallsRd tok strat s c r hi.1
  exact ⟨ha, hd, ha.1.this_eq.trans hi.2⟩


theorem cashFixedFrm_deposit (cdo tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) (href : RefinesPareto ctx cdo strat tok) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOCreditVault._deposit ctx amount tr) := by
  simp -zeta only [IdleCDOCreditVault._deposit,
    IdleCDOCreditVault._depositInStrategy,
    IdleCDOCreditVault._contractTokenBalance]
  repeat' (first
    | with_reducible exact cashFixedFrm_mintSharesAtCurrPrice _ _ _ _ _ _ _ hne
    | with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_guarded _ _ _ _)
    | with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_updateAccounting _ _ _)
    | with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_transferUnderlyingsFrom _ _ _ _ _ _)
    | with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_getAARatio_instant _ _ _)
    | with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_updateSplitRatio _ _ _)
    | (with_reducible apply cashFixedFrm_strategyDeposit_read _ _ _ _ _ _ href; simpa only [IdleCDOCreditVault.strategy] using ha)
    | with_reducible hoare_step)
  all_goals exact cashFixedFrm_withCallsRd _ _ _


theorem cashFixedFrm_epoch_deposit (cdo tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) (href : RefinesPareto ctx cdo strat tok) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariant._deposit ctx amount tr) := by
  simp -zeta only [IdleCDOEpochVariant._deposit, IdleCDOEpochVariant._depositInStrategy]
  repeat' (first
    | with_reducible exact cashFixedFrm_epoch_mintSharesAtCurrPrice _ _ _ _ _ _ _ hne
    | (deploy_call IdleCDOEpochVariant._guarded => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_guarded _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._updateAccounting => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_updateAccounting _ _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyingsFrom => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_transferUnderlyingsFrom _ _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyings => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_transferUnderlyings _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._getAARatio => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_getAARatio_instant _ _ _))
    | (deploy_call IdleCDOEpochVariant._updateSplitRatio => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_updateSplitRatio _ _ _))
    | (with_reducible apply cashFixedFrm_epoch_strategyDeposit_read _ _ _ _ _ _ href; simpa only [IdleCDOEpochVariant.strategy] using ha)
    | (deploy_call IdleCDOEpochVariant._contractTokenBalance => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_contractTokenBalance _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._keyringCheckCredential => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_keyringCheckCredential _ _ _ _ _))
    | with_reducible hoare_step)


theorem cashFixedFrm_depositAA (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (href : RefinesPareto ctx cdo strat tok) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOCreditVault.depositAA ctx amount) := by
  simp only [IdleCDOCreditVault.depositAA]
  repeat' (with_reducible hoare_step)
  obtain ⟨s, hi, he⟩ := ha
  apply cashFixedFrm_deposit (href := href)
  rw [← hi.2, he]
  exact hi.1.1.deployment.cdo.ne_aa


theorem cashFixedFrm_depositBB (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (href : RefinesPareto ctx cdo strat tok) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOCreditVault.depositBB ctx amount) := by
  simp -zeta only [IdleCDOCreditVault.depositBB, IdleCDOCreditVault._checkNotAuthorized]
  repeat' (with_reducible hoare_step)
  obtain ⟨s, hi, he⟩ := ha
  apply cashFixedFrm_deposit (href := href)
  rw [← hi.2, he]
  exact hi.1.1.deployment.cdo.ne_bb


theorem cashFixedFrm_epoch_depositAA (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (href : RefinesPareto ctx cdo strat tok) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariant.depositAA ctx amount) := by
  simp only [IdleCDOEpochVariant.depositAA]
  repeat' (with_reducible hoare_step)
  obtain ⟨s, hi, he⟩ := ha
  apply cashFixedFrm_epoch_deposit (href := href)
  rw [← hi.2, he]
  exact hi.1.1.deployment.cdo.ne_aa


theorem cashFixedFrm_epoch_depositBB (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (href : RefinesPareto ctx cdo strat tok) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariant.depositBB ctx amount) := by
  simp -zeta only [IdleCDOEpochVariant.depositBB, IdleCDOEpochVariant._checkNotAuthorized]
  repeat' (with_reducible hoare_step)
  obtain ⟨s, hi, he⟩ := ha
  apply cashFixedFrm_epoch_deposit (href := href)
  rw [← hi.2, he]
  exact hi.1.1.deployment.cdo.ne_bb


 theorem epoch_depositAA_preserves_reserve {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0) (hi : InvD s)
    (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) : ReserveBound t := by
  have hc := cashFixedFrm_epoch_depositAA s.thisAddress (tokenOf s) (strategyOf s) ctx amount href
    s v t ⟨⟨hi.1,rfl,rfl⟩,rfl⟩ h
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hc.1.1.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
  have htok : tokenOf t = tokenOf s := congrArg wordToAddress (hc.1.1.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
  have hf := epochDepositAA_frame href hi.1.deployment.cdo hkey h
  have hns := natne hi.1.deployment.cdo.ne_strat.symm
  have hr : t.storageWords (.contractSlot (strategyOf s).toNat 222) = s.storageWords (.contractSlot (strategyOf s).toNat 222) :=
    hf _ (by simp [OwnAlias,hns]) (by trivial) (by simp [EpochDepositW,DepositW,AccW,SkimW])
  change (t.storageWords (.contractSlot (strategyOf t).toNat 222)).val ≤
    (t.storageWords (.scoped (tokenOf t).toNat (.map 0 (strategyOf t)))).val
  rw [hst,htok,hr]
  exact hi.2.reserve.trans hc.1.2

 theorem epoch_depositAA_preserves_nonprice {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0) (hi : InvD s)
    (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) :
    DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
    (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
    ReserveBound t ∧ CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t ∧
    RunningPaused t ∧ aaOf t ≠ bbOf t := by
  obtain ⟨hd,hf,ha,hn,he,hc,hs,hp⟩ := epoch_depositAA_preserves_ledger href hkey hi h
  exact ⟨hd,hf,ha,hn,he,epoch_depositAA_preserves_reserve href hkey hi h,hc,hs,hp,
    epoch_depositAA_preserves_runningPaused href hkey hi h,
    epoch_depositAA_preserves_distinctTranches href hkey hi h⟩

 theorem epoch_depositAA_nonprice_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧
    IdleCDOEpochVariant.depositAA Steps.Witness.ctx 1000000 s = .success v t ∧
    DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
    (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
    ReserveBound t ∧ CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t ∧
    RunningPaused t ∧ aaOf t ≠ bbOf t := by
  obtain ⟨s,t,v,hi,href,hkey,h,_,_,_⟩ := epoch_depositAA_strengthened_nonvacuous
  exact ⟨s,t,v,hi,href,hkey,h,epoch_depositAA_preserves_nonprice href hkey hi h⟩

 theorem epoch_depositBB_preserves_reserve {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0) (hi : InvD s)
    (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) : ReserveBound t := by
  have hc := cashFixedFrm_epoch_depositBB s.thisAddress (tokenOf s) (strategyOf s) ctx amount href
    s v t ⟨⟨hi.1,rfl,rfl⟩,rfl⟩ h
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hc.1.1.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
  have htok : tokenOf t = tokenOf s := congrArg wordToAddress (hc.1.1.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
  have hf := epochDepositBB_frame href hi.1.deployment.cdo hkey h
  have hns := natne hi.1.deployment.cdo.ne_strat.symm
  have hr : t.storageWords (.contractSlot (strategyOf s).toNat 222) = s.storageWords (.contractSlot (strategyOf s).toNat 222) :=
    hf _ (by simp [OwnAlias,hns]) (by trivial) (by simp [EpochDepositW,DepositW,AccW,SkimW])
  change (t.storageWords (.contractSlot (strategyOf t).toNat 222)).val ≤
    (t.storageWords (.scoped (tokenOf t).toNat (.map 0 (strategyOf t)))).val
  rw [hst,htok,hr]
  exact hi.2.reserve.trans hc.1.2

 theorem epoch_depositBB_preserves_nonprice {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0) (hi : InvD s)
    (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) :
    DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
    (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
    ReserveBound t ∧ CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t ∧
    RunningPaused t ∧ aaOf t ≠ bbOf t := by
  obtain ⟨hd,hf,ha,hn,he,hc,hs,hp⟩ := epoch_depositBB_preserves_ledger href hkey hi h
  exact ⟨hd,hf,ha,hn,he,epoch_depositBB_preserves_reserve href hkey hi h,hc,hs,hp,
    epoch_depositBB_preserves_runningPaused href hkey hi h,
    epoch_depositBB_preserves_distinctTranches href hkey hi h⟩

 theorem epoch_depositBB_nonprice_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧
    IdleCDOEpochVariant.depositBB Steps.Witness.ctx 1000000 s = .success v t ∧
    DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
    (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
    ReserveBound t ∧ CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t ∧
    RunningPaused t ∧ aaOf t ≠ bbOf t := by
  obtain ⟨s,t,v,hi,href,hkey,h,_,_,_⟩ := epoch_depositBB_strengthened_nonvacuous
  exact ⟨s,t,v,hi,href,hkey,h,epoch_depositBB_preserves_nonprice href hkey hi h⟩

 theorem credit_depositAA_preserves_reserve {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
     (hi : InvD s)
    (h : IdleCDOCreditVault.depositAA ctx amount s = .success v t) : ReserveBound t := by
  have hc := cashFixedFrm_depositAA s.thisAddress (tokenOf s) (strategyOf s) ctx amount href
    s v t ⟨⟨hi.1,rfl,rfl⟩,rfl⟩ h
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hc.1.1.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
  have htok : tokenOf t = tokenOf s := congrArg wordToAddress (hc.1.1.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
  have hf := depositAA_frame href hi.1.deployment.cdo h
  have hns := natne hi.1.deployment.cdo.ne_strat.symm
  have hr : t.storageWords (.contractSlot (strategyOf s).toNat 222) = s.storageWords (.contractSlot (strategyOf s).toNat 222) :=
    hf _ (by simp [OwnAlias,hns]) (by trivial) (by simp [EpochDepositW,DepositW,AccW,SkimW])
  change (t.storageWords (.contractSlot (strategyOf t).toNat 222)).val ≤
    (t.storageWords (.scoped (tokenOf t).toNat (.map 0 (strategyOf t)))).val
  rw [hst,htok,hr]
  exact hi.2.reserve.trans hc.1.2

 theorem credit_depositAA_preserves_nonprice {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
     (hi : InvD s)
    (h : IdleCDOCreditVault.depositAA ctx amount s = .success v t) :
    DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
    (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
    ReserveBound t ∧ CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t ∧
    RunningPaused t ∧ aaOf t ≠ bbOf t := by
  obtain ⟨hd,hf,ha,hn,he,hc,hs,hp⟩ := credit_depositAA_preserves_ledger href hi h
  exact ⟨hd,hf,ha,hn,he,credit_depositAA_preserves_reserve href hi h,hc,hs,hp,
    credit_depositAA_preserves_runningPaused href hi h,
    credit_depositAA_preserves_distinctTranches href hi h⟩

 theorem credit_depositAA_nonprice_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    IdleCDOCreditVault.depositAA Steps.Witness.ctx 1000000 s = .success v t ∧
    DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
    (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
    ReserveBound t ∧ CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t ∧
    RunningPaused t ∧ aaOf t ≠ bbOf t := by
  obtain ⟨s,t,v,hi,href,h,_,_,_⟩ := credit_depositAA_strengthened_nonvacuous
  exact ⟨s,t,v,hi,href,h,credit_depositAA_preserves_nonprice href hi h⟩

 theorem credit_depositBB_preserves_reserve {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
     (hi : InvD s)
    (h : IdleCDOCreditVault.depositBB ctx amount s = .success v t) : ReserveBound t := by
  have hc := cashFixedFrm_depositBB s.thisAddress (tokenOf s) (strategyOf s) ctx amount href
    s v t ⟨⟨hi.1,rfl,rfl⟩,rfl⟩ h
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hc.1.1.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
  have htok : tokenOf t = tokenOf s := congrArg wordToAddress (hc.1.1.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
  have hf := depositBB_frame href hi.1.deployment.cdo h
  have hns := natne hi.1.deployment.cdo.ne_strat.symm
  have hr : t.storageWords (.contractSlot (strategyOf s).toNat 222) = s.storageWords (.contractSlot (strategyOf s).toNat 222) :=
    hf _ (by simp [OwnAlias,hns]) (by trivial) (by simp [EpochDepositW,DepositW,AccW,SkimW])
  change (t.storageWords (.contractSlot (strategyOf t).toNat 222)).val ≤
    (t.storageWords (.scoped (tokenOf t).toNat (.map 0 (strategyOf t)))).val
  rw [hst,htok,hr]
  exact hi.2.reserve.trans hc.1.2

 theorem credit_depositBB_preserves_nonprice {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
     (hi : InvD s)
    (h : IdleCDOCreditVault.depositBB ctx amount s = .success v t) :
    DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
    (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
    ReserveBound t ∧ CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t ∧
    RunningPaused t ∧ aaOf t ≠ bbOf t := by
  obtain ⟨hd,hf,ha,hn,he,hc,hs,hp⟩ := credit_depositBB_preserves_ledger href hi h
  exact ⟨hd,hf,ha,hn,he,credit_depositBB_preserves_reserve href hi h,hc,hs,hp,
    credit_depositBB_preserves_runningPaused href hi h,
    credit_depositBB_preserves_distinctTranches href hi h⟩

 theorem credit_depositBB_nonprice_nonvacuous : ∃ s t v,
    InvD s ∧ RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    IdleCDOCreditVault.depositBB Steps.Witness.ctx 1000000 s = .success v t ∧
    DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
    (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
    ReserveBound t ∧ CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t ∧
    RunningPaused t ∧ aaOf t ≠ bbOf t := by
  obtain ⟨s,t,v,hi,href,h,_,_,_⟩ := credit_depositBB_strengthened_nonvacuous
  exact ⟨s,t,v,hi,href,h,credit_depositBB_preserves_nonprice href hi h⟩

open Steps.Witness in
def ordinaryCashSupportChecks (s : ContractState) : List Bool := [
    okB ((IdleCDOCreditVault._strategyDeposit ctx strat 0).run s),
    okB ((IdleCDOCreditVault._deposit ctx 0 aa).run s),
    okB ((IdleCDOCreditVault.depositAA ctx 0).run s),
    okB ((IdleCDOCreditVault.depositBB ctx 0).run s),
    okB ((IdleCDOCreditVault._accrueManagementFee ctx).run s),
    okB ((IdleCDOCreditVault.getContractValue ctx).run s),
    okB ((IdleCDOCreditVault._virtualPriceAux aa 0 0 0 0).run s),
    okB ((IdleCDOCreditVault._updateAccounting ctx).run s),
    okB ((IdleCDOCreditVault._virtualBalance ctx aa true).run s),
    okB ((IdleCDOCreditVault._getAARatio ctx true).run s),
    okB ((IdleCDOCreditVault._updateSplitRatio 100000).run s),
    okB ((IdleCDOCreditVault._guarded ctx 0).run s),
    okB ((IdleCDOCreditVault._mintShares ctx aa user 1 1).run s),
    okB ((IdleCDOCreditVault._mintSharesAtCurrPrice ctx 1000000 user aa).run s),
    okB ((IdleCDOEpochVariant._strategyDeposit ctx strat 0).run s),
    okB ((IdleCDOEpochVariant._deposit ctx 0 aa).run s),
    okB ((IdleCDOEpochVariant.depositAA ctx 0).run s),
    okB ((IdleCDOEpochVariant.depositBB ctx 0).run s),
    okB ((IdleCDOEpochVariant._accrueManagementFee ctx).run s),
    okB ((IdleCDOEpochVariant.getContractValue ctx).run s),
    okB ((IdleCDOEpochVariant._virtualPriceAux aa 0 0 0 0).run s),
    okB ((IdleCDOEpochVariant._updateAccounting ctx).run s),
    okB ((IdleCDOEpochVariant._virtualBalance ctx aa true).run s),
    okB ((IdleCDOEpochVariant._getAARatio ctx true).run s),
    okB ((IdleCDOEpochVariant._updateSplitRatio 100000).run s),
    okB ((IdleCDOEpochVariant._guarded ctx 0).run s),
    okB ((IdleCDOEpochVariant._mintShares ctx aa user 1 1).run s),
    okB ((IdleCDOEpochVariant._mintSharesAtCurrPrice ctx 1000000 user aa).run s)]

open Steps.Witness in
theorem ordinaryCashSupportChecks_true :
    (ordinaryCashSupportChecks DepositNonvacuity.before).all id = true := by decide +kernel

open Steps.Witness in
theorem ordinary_cash_support_nonvacuous : ∃ s u t v,
    InvD s ∧ RefinesPareto ctx cdo strat tok ∧
    (cashFixedFrm cdo tok strat).I s ∧
    cdo ≠ aa ∧ cdo ≠ bb ∧ strat = s.readAddrSlot 212 ∧
    StrategyTokenState cdo strat tok u ∧ cdo ≠ strat ∧
    IdleCreditVault.deposit ctx 0 u = .success v t ∧
    (ubal u tok strat).val ≤ (ubal t tok strat).val ∧
    (ordinaryCashSupportChecks s).all id = true := by
  let s := DepositNonvacuity.before
  let u := s.enterHop s.thisAddress (strategyOf s)
  have hi := DepositNonvacuity.before_InvD
  have hc : s.thisAddress = cdo := by decide +kernel
  have ht : tokenOf s = tok := by decide +kernel
  have hs : strategyOf s = strat := by decide +kernel
  have wi : StrategyTokenState cdo strat tok u := by
    have wi' := strategyTokenState_enter hi.1
    change StrategyTokenState s.thisAddress (strategyOf s) (tokenOf s) u at wi'
    rw [hc,ht,hs] at wi'
    exact wi'
  have href := pareto_refines cdo strat tok
  have hn : cdo ≠ strat := by decide +kernel
  have hok : okB ((IdleCreditVault.deposit ctx 0).run u) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  have hrun : IdleCreditVault.deposit ctx 0 u = .success v t := run_success_iff.mp h
  refine ⟨s,u,t,v,hi,href,?_,by decide +kernel,by decide +kernel,by decide +kernel,wi,hn,hrun,
    strategy_deposit_cash_nondec href wi hn hrun,ordinaryCashSupportChecks_true⟩
  exact ⟨⟨hi.1,ht,hs⟩,hc⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
