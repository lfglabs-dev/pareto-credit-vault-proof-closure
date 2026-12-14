import ParetoCreditVault.Audit.Verity.Source.InvariantPreLoss
import ParetoCreditVault.Audit.Verity.Source.InvariantDuringLedger

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.DepositClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps ClaimCore
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem xfer_target_nondec (m : Address → Uint256) (src dst target : Address) (amount : Uint256)
 (supply : Nat) (hi : (∑ u : Fin (2^160), (m (Core.Address.ofNat u.val)).val) ≤ supply)
 (hS : supply < Core.Uint256.modulus) (hb : amount.val ≤ (m src).val)
 (hs : src = target → amount = 0) : (m target).val ≤ (xferMap m src dst amount target).val := by
 by_cases he : src = target
 · rw [hs he,Steps.xferMap_zero]
 · by_cases hd : dst = target
   · subst dst
     rw [CollectionClosure.xfer_receiver_increases m src target amount supply hi hS hb he]
     exact Nat.le_add_right _ _
   · simp [xferMap,Ne.symm hd,Ne.symm he]

theorem cdo_safeTransfer_cash_nondec {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {dst : Address} {amount : Uint256} {v : Unit} (hi : DeployState s)
 (h : IdleCDOCreditVault._safeTransfer ctx (tokenOf s) dst amount s = .success v t) :
 (ubal s (tokenOf s) (strategyOf s)).val ≤ (ubal t (tokenOf s) (strategyOf s)).val := by
 have hs : IdleCreditVault._safeTransfer ctx (tokenOf s) dst amount s = .success v t := by
   simpa only [IdleCDOCreditVault._safeTransfer,IdleCreditVault._safeTransfer] using h
 obtain ⟨hb,_,hh⟩ := safeTransfer_spec (Steps.natne hi.deployment.cdo.ne_tok) hs
 rw [hh.hbal]
 apply xfer_target_nondec (ubal s (tokenOf s)) s.thisAddress dst (strategyOf s) amount
   (s.storageWords (.contractSlot (tokenOf s).toNat 2)).val
   hi.underlying.balances_le_supply hi.underlying.supply_lt_word
 · exact (Core.Uint256.le_def _ _).mp hb
 · intro he; exact False.elim (hi.deployment.cdo.ne_strat he)

theorem cdo_safeTransferFrom_cash_nondec {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {src dst : Address} {amount : Uint256} {v : Unit} (hi : DeployState s)
 (h : IdleCDOCreditVault._safeTransferFrom ctx (tokenOf s) src dst amount s = .success v t) :
 (ubal s (tokenOf s) (strategyOf s)).val ≤ (ubal t (tokenOf s) (strategyOf s)).val := by
 have hs : IdleCreditVault._safeTransferFrom ctx (tokenOf s) src dst amount s = .success v t := by
   simpa only [IdleCDOCreditVault._safeTransferFrom,IdleCreditVault._safeTransferFrom] using h
 obtain ⟨hb,_,_,hal,hh⟩ := safeTransferFrom_spec (Steps.natne hi.deployment.cdo.ne_tok) hs
 rw [hh.hbal]
 apply xfer_target_nondec (ubal s (tokenOf s)) src dst (strategyOf s) amount
   (s.storageWords (.contractSlot (tokenOf s).toNat 2)).val
   hi.underlying.balances_le_supply hi.underlying.supply_lt_word
 · exact (Core.Uint256.le_def _ _).mp hb
 · intro he
   subst src
   have hz : uallow s (tokenOf s) (strategyOf s) s.thisAddress = 0 := hi.allowances.no_reverse_underlying
   have hn : uallow s (tokenOf s) (strategyOf s) s.thisAddress ≠ Tokens.ERC20.MAX_UINT256 := by
     rw [hz]; decide +kernel
   have hx := hal hn
   rw [hz] at hx
   apply Core.Uint256.ext
   change amount.val = 0
   exact Nat.eq_zero_of_le_zero ((Core.Uint256.le_def _ _).mp hx)

def cashOf (s : ContractState) (tok strat : Address) : Nat := (ubal s tok strat).val

def cashFrm (tok strat : Address) : Frm where
 R := fun s t => Steps.AddrKeep s t ∧ cashOf s tok strat ≤ cashOf t tok strat
 I := (cdoDeployFrm tok strat).I
 refl := fun s => ⟨Steps.AddrKeep.refl s,Nat.le_refl _⟩
 trans := fun h1 h2 => ⟨h1.1.trans h2.1,h1.2.trans h2.2⟩

theorem cashFrm_of {tok strat : Address} {s t : ContractState}
 (hi : (cashFrm tok strat).I s) (ha : Steps.AddrKeep s t) (hd : DeployState t)
 (hc : cashOf s tok strat ≤ cashOf t tok strat) :
 (cashFrm tok strat).R s t ∧ (cashFrm tok strat).I t :=
 ⟨⟨ha,hc⟩,(cdoDeployFrm_of hi ha hd).2⟩

theorem cashFrm_writeSlot (tok strat : Address) (n : Nat) (v : Uint256)
 (hn : n ≠ IdleCDOEpochVariant.isProgrammableBorrower.slot) :
 ∀ s, (cashFrm tok strat).I s → (cashFrm tok strat).R s (s.writeSlot n v) ∧ (cashFrm tok strat).I (s.writeSlot n v) := by
 intro s hi
 obtain ⟨ha,hd⟩ := cdoDeployFrm_writeSlot tok strat n v hn s hi
 exact ⟨⟨ha,by exact Nat.le_refl _⟩,hd⟩

theorem cashFrm_mapState (tok strat : Address) (n : Nat) (a : Address) (v : Uint256) :
 ∀ s, (cashFrm tok strat).I s → (cashFrm tok strat).R s (mapState s n a v) ∧ (cashFrm tok strat).I (mapState s n a v) := by
 intro s hi
 obtain ⟨ha,hd⟩ := cdoDeployFrm_mapState tok strat n a v s hi
 exact ⟨⟨ha,by exact Nat.le_refl _⟩,hd⟩

theorem cashFrm_withCallsRd (tok strat : Address) :
 ∀ s c r, (cashFrm tok strat).I s → (cashFrm tok strat).R s (withCallsRd s c r) ∧ (cashFrm tok strat).I (withCallsRd s c r) := by
 intro s c r hi
 obtain ⟨ha,hd⟩ := cdoDeployFrm_withCallsRd tok strat s c r hi
 exact ⟨⟨ha,Nat.le_refl _⟩,hd⟩

theorem cashFrm_withEvent (tok strat : Address) :
 ∀ s e, (cashFrm tok strat).I s → (cashFrm tok strat).R s (withEvent s e) ∧ (cashFrm tok strat).I (withEvent s e) := by
 intro s e hi
 obtain ⟨ha,hd⟩ := cdoDeployFrm_withEvent tok strat s e hi
 exact ⟨⟨ha,Nat.le_refl _⟩,hd⟩

theorem cashFrm_viewRet (tok strat : Address) :
 ∀ s t, (cashFrm tok strat).I s → (cashFrm tok strat).R s (viewRet s t) ∧ (cashFrm tok strat).I (viewRet s t) := by
 intro s t hi
 obtain ⟨ha,hd⟩ := cdoDeployFrm_viewRet tok strat s t hi
 exact ⟨⟨ha,Nat.le_refl _⟩,hd⟩

theorem cashFrm_safeTransfer (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
 (dst : Address) (amount : Uint256) : Hoare (cashFrm tok strat) (IdleCDOCreditVault._safeTransfer ctx tok dst amount) := by
 intro s v t hi h
 obtain ⟨ha,hd⟩ := cdoDeployFrm_safeTransfer tok strat ctx dst amount s v t hi h
 refine ⟨⟨ha,?_⟩,hd⟩
 rw [← hi.2.1] at h
 rw [← hi.2.1,← hi.2.2]
 exact cdo_safeTransfer_cash_nondec hi.1 h

theorem cashFrm_safeTransferFrom (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
 (src dst : Address) (amount : Uint256) : Hoare (cashFrm tok strat) (IdleCDOCreditVault._safeTransferFrom ctx tok src dst amount) := by
 intro s v t hi h
 obtain ⟨ha,hd⟩ := cdoDeployFrm_safeTransferFrom tok strat ctx src dst amount s v t hi h
 refine ⟨⟨ha,?_⟩,hd⟩
 rw [← hi.2.1] at h
 rw [← hi.2.1,← hi.2.2]
 exact cdo_safeTransferFrom_cash_nondec hi.1 h

theorem cashFrm_mulI (tok strat : Address) (a b : Core.Int256) :
    Hoare (cashFrm tok strat) (Stdlib.Math.mulPanic a b : Contract Core.Int256) :=
  Hoare.stateless (fun _ _ _ h => (mulI_success.mp h).2)


theorem cashFrm_divI (tok strat : Address) (a b : Core.Int256) :
    Hoare (cashFrm tok strat) (Stdlib.Math.divPanic a b : Contract Core.Int256) :=
  Hoare.stateless (fun _ _ _ h => (divI_success h).2.2.2)


theorem cashFrm_transferUnderlyingsFrom (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (src dst : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOCreditVault._transferUnderlyingsFrom ctx src dst amount) := by
  simp only [IdleCDOCreditVault._transferUnderlyingsFrom]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := ha
  have hat : a = tok := he.trans hi.2.1
  rw [hat]
  exact cashFrm_safeTransferFrom _ _ _ _ _ _


theorem cashFrm_transferUnderlyings (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOCreditVault._transferUnderlyings ctx dst amount) := by
  simp only [IdleCDOCreditVault._transferUnderlyings]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := ha
  have hat : a = tok := he.trans hi.2.1
  rw [hat]
  exact cashFrm_safeTransfer _ _ _ _ _


/-- Management accrual mutates only CDO accounting scalars. All token
worlds, approvals and recovery initialization remain deployed. -/

theorem cashFrm_epoch_accrueManagementFee (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._accrueManagementFee ctx) := by
  simp -zeta only [IdleCDOEpochVariant._accrueManagementFee,
    IdleCDOEpochVariant._managedContractValue, IdleCDOEpochVariant._contractTokenBalance,
    IdleCDOEpochVariant._calculateManagementFee, IdleCDOEpochVariant._strategyEpochNumber]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact cashFrm_writeSlot _ _ _ _ (by decide +kernel)
    | exact cashFrm_withCallsRd _ _
    | exact cashFrm_viewRet _ _


theorem cashFrm_epoch_getContractValue (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant.getContractValue ctx) := by
  simp only [IdleCDOEpochVariant.getContractValue, IdleCDOEpochVariant._erc20BalanceOf]
  repeat' hoare_step
  all_goals exact cashFrm_withCallsRd _ _


theorem cashFrm_epoch_virtualPriceAux (tok strat tr : Address)
    (nav lastNav lastTrancheNav split : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._virtualPriceAux tr nav lastNav lastTrancheNav split) := by
  simp -zeta only [IdleCDOEpochVariant._virtualPriceAux, IdleCDOEpochVariant._trancheSupply,
    IdleCDOEpochVariant._tranchePrice, IdleCDOEpochVariant._performanceFee]
  repeat' (first | exact cashFrm_mulI _ _ _ _ | exact cashFrm_divI _ _ _ _ | apply_assumption | hoare_jp | hoare_step)
  all_goals first | exact cashFrm_withCallsRd _ _ | exact cashFrm_viewRet _ _


private theorem cashFrm_epoch_updateSplitRatio (tok strat : Address) (ratio : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._updateSplitRatio ratio) := by
  simp -zeta only [IdleCDOEpochVariant._updateSplitRatio]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cashFrm_writeSlot _ _ _ _ (by decide +kernel)

theorem cashFrm_epoch_updateAccounting (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._updateAccounting ctx) := by
  simp -zeta only [IdleCDOEpochVariant._updateAccounting, IdleCDOEpochVariant._emergencyShutdown,
    IdleCDOEpochVariant.paused, IdleCDOEpochVariant._pause, IdleCDOEpochVariant._msgSender]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._accrueManagementFee => exact cashFrm_epoch_accrueManagementFee _ _ _)
    | (deploy_call IdleCDOEpochVariant.getContractValue => exact cashFrm_epoch_getContractValue _ _ _)
    | (deploy_call IdleCDOEpochVariant._virtualPriceAux => exact cashFrm_epoch_virtualPriceAux _ _ _ _ _ _ _)
    | (deploy_call IdleCDOEpochVariant._updateSplitRatio => exact cashFrm_epoch_updateSplitRatio _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals first
    | exact cashFrm_writeSlot _ _ _ _ (by decide +kernel)
    | exact cashFrm_withEvent _ _


theorem cashFrm_epoch_safeTransfer (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._safeTransfer ctx tok dst amount) := by
  intro s v t hi h
  have hb : IdleCDOCreditVault._safeTransfer ctx tok dst amount s = .success v t := by
    simpa only [IdleCDOEpochVariant._safeTransfer, IdleCDOCreditVault._safeTransfer] using h
  exact cashFrm_safeTransfer _ _ _ _ _ _ _ _ hi hb


theorem cashFrm_epoch_transferUnderlyings (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._transferUnderlyings ctx dst amount) := by
  simp only [IdleCDOEpochVariant._transferUnderlyings]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := ha
  have hat : a = tok := he.trans hi.2.1
  rw [hat]
  exact cashFrm_epoch_safeTransfer _ _ _ _ _


theorem cashFrm_epoch_skimDonatedAssets (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._skimDonatedAssets ctx) := by
  simp only [IdleCDOEpochVariant._skimDonatedAssets, IdleCDOEpochVariant._contractTokenBalance]
  repeat' (first | exact cashFrm_epoch_transferUnderlyings _ _ _ _ _ | hoare_step)
  all_goals exact cashFrm_withCallsRd _ _



theorem cashFrm_epoch_guarded (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) : Hoare (cashFrm tok strat) (IdleCDOEpochVariant._guarded ctx amount) := by
  simp -zeta only [IdleCDOEpochVariant._guarded]
  repeat' (first | with_reducible exact cashFrm_epoch_getContractValue _ _ _ | with_reducible hoare_step)


theorem cashFrm_epoch_transferUnderlyingsFrom (tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (src dst : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._transferUnderlyingsFrom ctx src dst amount) := by
  simpa only [IdleCDOEpochVariant._transferUnderlyingsFrom, IdleCDOCreditVault._transferUnderlyingsFrom,
    IdleCDOEpochVariant._safeTransferFrom, IdleCDOCreditVault._safeTransferFrom,
    IdleCDOEpochVariant.token, IdleCDOCreditVault.token] using
      cashFrm_transferUnderlyingsFrom tok strat ctx src dst amount


theorem cashFrm_epoch_keyringCheckCredential (tok strat key : Address) (policy : Uint256) (user : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._keyringCheckCredential key policy user) := by
  simp only [IdleCDOEpochVariant._keyringCheckCredential]
  repeat' (with_reducible hoare_step)
  all_goals exact cashFrm_withCallsRd _ _


theorem cashFrm_epoch_contractTokenBalance (tok strat target : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._contractTokenBalance ctx target) := by
  simp only [IdleCDOEpochVariant._contractTokenBalance]
  repeat' (with_reducible hoare_step)
  all_goals exact cashFrm_withCallsRd _ _


theorem cashFrm_epoch_calcInterest (tok strat : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._calcInterest amount) := by
  simp -zeta only [IdleCDOEpochVariant._calcInterest, IdleCDOEpochVariant._getStrategyApr,
    IdleCDOEpochVariant._strategyGetApr, IdleCDOEpochVariant._calcInterestWithApr]
  repeat' (with_reducible hoare_step)
  all_goals exact cashFrm_viewRet _ _


theorem cashFrm_epoch_calculateManagementFee (tok strat : Address) (nav duration : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._calculateManagementFee nav duration) := by
  simp -zeta only [IdleCDOEpochVariant._calculateManagementFee, IdleCDOEpochVariant._strategyEpochNumber]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cashFrm_viewRet _ _


theorem cashFrm_epoch_performanceFee (tok strat : Address) (interest mgmt : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._performanceFee interest mgmt) := by
  simp -zeta only [IdleCDOEpochVariant._performanceFee]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)


theorem cashFrm_epoch_calcTrancheInterestShare (tok strat : Address) (interest : Uint256) (tr : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._calcTrancheInterestShare interest tr) := by
  simp -zeta only [IdleCDOEpochVariant._calcTrancheInterestShare]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)


theorem cashFrm_epoch_lastSavedNAV (tok strat : Address) (tr : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._lastSavedNAV tr) := by
  simp -zeta only [IdleCDOEpochVariant._lastSavedNAV]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)


theorem cashFrm_epoch_projectedTrancheNAV (tok strat : Address) (interest amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._projectedTrancheNAV interest amount) := by
  simp -zeta only [IdleCDOEpochVariant._projectedTrancheNAV, IdleCDOEpochVariant._performanceFee]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._calculateManagementFee => exact cashFrm_epoch_calculateManagementFee _ _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)


theorem cashFrm_epoch_isSingleTrancheFixedRate (tok strat credit : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._isSingleTrancheFixedRate credit) := by
  simp -zeta only [IdleCDOEpochVariant._isSingleTrancheFixedRate, IdleCDOEpochVariant._getUnscaledApr,
    IdleCDOEpochVariant._strategyUnscaledApr, IdleCDOEpochVariant._trancheSupply]
  repeat' (first
    | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cashFrm_viewRet _ _


theorem cashFrm_epoch_borrower (tok strat : Address)  :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._borrower) := by
  simp -zeta only [IdleCDOEpochVariant._borrower, IdleCDOEpochVariant._strategyBorrower]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cashFrm_viewRet _ _


theorem cashFrm_epoch_trancheSupply (tok strat : Address) (tr : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._trancheSupply tr) := by
  simp -zeta only [IdleCDOEpochVariant._trancheSupply]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cashFrm_viewRet _ _


theorem cashFrm_epoch_isWalletAllowed (tok strat user : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant.isWalletAllowed user) := by
  simp -zeta only [IdleCDOEpochVariant.isWalletAllowed]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._keyringCheckCredential => exact cashFrm_epoch_keyringCheckCredential _ _ _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)


theorem erc20_mint_balance_nondec {s t : ContractState} {a target : Address} {amount : Uint256} {v : Unit}
 (hi : ActiveTokenConsistency s 0 2) (h : Tokens.ERC20._mint a amount s = .success v t) :
 (s.readMap 0 target).val ≤ (t.readMap 0 target).val := by
 have he := erc20_mint_success h
 have hp := erc20Mint_balances (a := a) hi (erc20_mint_checked h) (addressIndex target)
 simp only [address_of_index] at hp
 have ht : t.readMap 0 target = (Steps.erc20Mint s a amount).readMap 0 target := by rw [he]; rfl
 rw [ht,hp]
 by_cases ha : target = a
 · subst target
   simp only [Function.update_self]
   exact Nat.le_add_right _ _
 · have hn : addressIndex target ≠ addressIndex a := by
     intro hh
     have hh' := congrArg (fun u : Fin (2^160) => Core.Address.ofNat u.val) hh
     exact ha (by simpa only [address_of_index] using hh')
   simp [Function.update_of_ne hn,address_of_index]

def activeMintCashFrm (target : Address) : Frm where
 R := fun s t => (s.readMap 0 target).val ≤ (t.readMap 0 target).val
 I := fun s => ActiveTokenConsistency s 0 2
 refl := fun _ => Nat.le_refl _
 trans := Nat.le_trans

theorem activeMintCashFrm_mint_internal (target a : Address) (amount : Uint256) :
 Hoare (activeMintCashFrm target) (Tokens.IdleCDOTranche._mint a amount) := by
 intro s v t hi h
 have hb : Tokens.ERC20._mint a amount s = .success v t := by
   simpa only [Tokens.ERC20._mint,Tokens.IdleCDOTranche._mint,
    Tokens.ERC20._beforeTokenTransfer,Tokens.ERC20._afterTokenTransfer,
    Tokens.IdleCDOTranche._beforeTokenTransfer,Tokens.IdleCDOTranche._afterTokenTransfer,
    Tokens.ERC20._balances,Tokens.ERC20._totalSupply,
    Tokens.IdleCDOTranche._balances,Tokens.IdleCDOTranche._totalSupply] using h
 exact ⟨erc20_mint_balance_nondec (target := target) hi hb,erc20_mint_preserves_activeTokenConsistency hi hb⟩

theorem activeMintCashFrm_mint (target a : Address) (amount : Uint256) :
 Hoare (activeMintCashFrm target) (Tokens.IdleCDOTranche.mint a amount) := by
 simp only [Tokens.IdleCDOTranche.mint]
 repeat' (first | exact activeMintCashFrm_mint_internal target _ _ | apply_assumption | hoare_jp | hoare_step)

theorem tranche_mint_cash_nondec {s t : ContractState} {tr dst : Address} {amount : Uint256} {v : Unit}
 (hi : DeployState s) (hne : s.thisAddress ≠ tr)
 (h : Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount) s = .success v t) :
 cashOf s (tokenOf s) (strategyOf s) ≤ cashOf t (tokenOf s) (strategyOf s) := by
 by_cases he : tr = tokenOf s
 · subst tr
   obtain ⟨a,ha,rfl⟩ := (hopCall_success hne).mp h
   have hm := (activeMintCashFrm_mint (strategyOf s) dst amount _ _ _ (tokenConsistency_enterHop hi.underlying) ha).1
   change ((s.enterHop s.thisAddress (tokenOf s)).readMap 0 (strategyOf s)).val ≤ (a.readMap 0 (strategyOf s)).val at hm
   unfold cashOf ubal
   rw [ClaimCore.exitHop_scoped_callee s a _ _ (Steps.natne hne) (.map 0 (strategyOf s)) rfl]
   simpa only [ContractState.readMap,ContractState.storageMap,
    ClaimCore.enterHop_plainNonSlot s s.thisAddress (tokenOf s) (.map 0 (strategyOf s)) rfl] using hm
 · unfold cashOf ubal
   rw [tranche_mint_hop_map hne hi.deployment.cdo.ne_tok h 0 (strategyOf s) (Or.inr (Ne.symm he))]

-- Fixed CDO coordinates allow composition through tranche-address reads.
def cashFixedFrm (cdo tok strat : Address) : Frm where
 R := (cashFrm tok strat).R
 I := fun s => (cashFrm tok strat).I s ∧ s.thisAddress = cdo
 refl := (cashFrm tok strat).refl
 trans := (cashFrm tok strat).trans

theorem cashFixedFrm_lift {α : Type} (cdo tok strat : Address) (body : Contract α)
 (hb : Hoare (cashFrm tok strat) body) : Hoare (cashFixedFrm cdo tok strat) body := by
 intro s v t hi h
 obtain ⟨ha,hd⟩ := hb _ _ _ hi.1 h
 exact ⟨ha,hd,ha.1.this_eq.trans hi.2⟩

theorem cashFixedFrm_writeSlot (cdo tok strat : Address) (n : Nat) (v : Uint256)
 (hn : n ≠ IdleCDOEpochVariant.isProgrammableBorrower.slot) :
 ∀ s, (cashFixedFrm cdo tok strat).I s → (cashFixedFrm cdo tok strat).R s (s.writeSlot n v) ∧ (cashFixedFrm cdo tok strat).I (s.writeSlot n v) := by
 intro s hi
 obtain ⟨ha,hd⟩ := cashFrm_writeSlot tok strat n v hn s hi.1
 exact ⟨ha,hd,ha.1.this_eq.trans hi.2⟩

theorem cashFixedFrm_viewRet (cdo tok strat : Address) :
 ∀ s t, (cashFixedFrm cdo tok strat).I s → (cashFixedFrm cdo tok strat).R s (viewRet s t) ∧ (cashFixedFrm cdo tok strat).I (viewRet s t) := by
 intro s t hi
 obtain ⟨ha,hd⟩ := cashFrm_viewRet tok strat s t hi.1
 exact ⟨ha,hd,ha.1.this_eq.trans hi.2⟩

theorem cashFixedFrm_trancheMint (cdo tok strat tr dst : Address) (amount : Uint256)
 (hne : cdo ≠ tr) : Hoare (cashFixedFrm cdo tok strat) (Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount)) := by
 intro s v t hi h
 have hn : s.thisAddress ≠ tr := by rw [hi.2]; exact hne
 obtain ⟨ha,hd⟩ := cdoFixedDeployFrm_trancheMint cdo tok strat tr dst amount hne s v t hi h
 refine ⟨⟨ha,?_⟩,hd⟩
 rw [← hi.1.2.1,← hi.1.2.2]
 exact tranche_mint_cash_nondec hi.1.1 hn h
theorem cashFixedFrm_epoch_mintShares (cdo tok strat tr dst : Address)
    (ctx : Contracts.ExecutableCallContext) (shares underlyings : Uint256) (hne : cdo ≠ tr) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariant._mintShares ctx tr dst shares underlyings) := by
  simp -zeta only [IdleCDOEpochVariant._mintShares, IdleCDOEpochVariant._trancheMint]
  refine Hoare.bind' (cashFixedFrm_trancheMint cdo tok strat tr dst shares hne) (fun _ => ?_)
  repeat' (first | with_reducible hoare_step)
  all_goals exact cashFixedFrm_writeSlot _ _ _ _ _ (by decide +kernel)

set_option maxHeartbeats 9600000 in
theorem cashFixedFrm_epoch_mintSharesAtCurrPrice (cdo tok strat tr dst : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariant._mintSharesAtCurrPrice ctx amount dst tr) := by
  simp -zeta only [IdleCDOEpochVariant._mintSharesAtCurrPrice, IdleCDOEpochVariant._lastSavedNAV, IdleCDOEpochVariant._trancheSupply]
  repeat' (first | (deploy_call IdleCDOEpochVariant._mintShares => with_reducible exact cashFixedFrm_epoch_mintShares _ _ _ _ _ _ _ _ hne) | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cashFixedFrm_viewRet _ _ _


theorem cashFrm_epoch_strategyMint (tok strat : Address) (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
 Hoare (cashFrm tok strat) (IdleCDOEpochVariant._strategyMintStrategyTokens ctx strat amount) := by
 intro s v t hi h
 have hread : ∃ w, (cdoFixedDeployFrm s.thisAddress tok strat).I w ∧ strat = w.readAddrSlot 212 := by
   refine ⟨s,⟨hi,rfl⟩,?_⟩
   exact hi.2.2.symm
 obtain ⟨ha,hd⟩ := cdoFixedDeployFrm_epoch_strategyMint_read s.thisAddress tok strat strat ctx amount hread
   s v t ⟨hi,rfl⟩ h
 have hw : CdoWired strat tok (aaOf s) (bbOf s) s := by
   simpa only [hi.2.1,hi.2.2] using hi.1.deployment.cdo
 have hj := strategyMintTokens_hop hw h
 have hn : tok.toNat ≠ s.thisAddress.toNat := by
   rw [← hi.2.1]
   exact Steps.natne hi.1.deployment.cdo.ne_tok.symm
 have hts : tok.toNat ≠ strat.toNat := by
   rw [← hi.2.1,← hi.2.2]
   exact Steps.natne hi.1.deployment.cdo.strat_ne_tok.symm
 have hc : t.storageWords (.scoped tok.toNat (.map 0 strat)) = s.storageWords (.scoped tok.toNat (.map 0 strat)) := by
   rw [hj.sw]
   apply hopEffect_sw _ (by simp [OwnAlias,hn]) (by intro _; rfl)
   apply strategyMint_sw
   all_goals simp [Steps.toInner,hts]
 exact ⟨⟨ha,by unfold cashOf ubal; rw [hc]⟩,hd.1⟩

theorem cashFixedFrm_epoch_strategyMint_read (cdo tok strat target : Address)
 (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
 (hread : ∃ s, (cashFixedFrm cdo tok strat).I s ∧ target = s.readAddrSlot 212) :
 Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariant._strategyMintStrategyTokens ctx target amount) := by
 obtain ⟨s,hi,he⟩ := hread
 rw [he.trans (show s.readAddrSlot 212 = strat from hi.1.2.2)]
 apply cashFixedFrm_lift
 exact cashFrm_epoch_strategyMint tok strat ctx amount
theorem cashFixedFrm_depositDuringEpoch (cdo tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariant.depositDuringEpoch ctx amount tr) := by
  simp -zeta only [IdleCDOEpochVariant.depositDuringEpoch,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._mintStrategyTokens]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._mintShares => with_reducible exact cashFixedFrm_epoch_mintShares _ _ _ _ _ _ _ _ hne)
    | (deploy_call IdleCDOEpochVariant._skimDonatedAssets => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_skimDonatedAssets _ _ _))
    | (deploy_call IdleCDOEpochVariant._guarded => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_guarded _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._updateAccounting => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_updateAccounting _ _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyingsFrom => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_transferUnderlyingsFrom _ _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyings => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_transferUnderlyings _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._calcInterest => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_calcInterest _ _ _))
    | (deploy_call IdleCDOEpochVariant._projectedTrancheNAV => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_projectedTrancheNAV _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._isSingleTrancheFixedRate => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_isSingleTrancheFixedRate _ _ _))
    | (deploy_call IdleCDOEpochVariant._borrower => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_borrower _ _))
    | (deploy_call IdleCDOEpochVariant._trancheSupply => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_trancheSupply _ _ _))
    | (deploy_call IdleCDOEpochVariant.isWalletAllowed => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_isWalletAllowed _ _ _))
    | (deploy_call IdleCDOEpochVariant._strategyMintStrategyTokens => (with_reducible apply cashFixedFrm_epoch_strategyMint_read; simpa only [IdleCDOEpochVariant.strategy] using ha))
    | deploy_assumption
    | deploy_join
    | with_reducible hoare_step)
  all_goals exact cashFixedFrm_writeSlot _ _ _ _ _ (by decide +kernel)


theorem depositDuringEpoch_preserves_reserve {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) : ReserveBound t := by
 obtain ⟨htr,_,_,_,_⟩ := depositDuringEpoch_success href hi.1.deployment.cdo hkey h
 have hne : s.thisAddress ≠ tr := by
   rcases htr with he | he
   · rw [he]; exact hi.1.deployment.cdo.ne_aa
   · rw [he]; exact hi.1.deployment.cdo.ne_bb
 have hc := cashFixedFrm_depositDuringEpoch s.thisAddress (tokenOf s) (strategyOf s) tr ctx amount hne
   s v t ⟨⟨hi.1,rfl,rfl⟩,rfl⟩ h
 have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hc.1.1.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf t = tokenOf s := congrArg wordToAddress (hc.1.1.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have hf := depositDuringEpoch_frame href hi.1.deployment.cdo hkey h
 have hns := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have hr : t.storageWords (.contractSlot (strategyOf s).toNat 222) = s.storageWords (.contractSlot (strategyOf s).toNat 222) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey]) (by simp [DdW,DdW1,AccW,SkimW])
 change (t.storageWords (.contractSlot (strategyOf t).toNat 222)).val ≤
   (t.storageWords (.scoped (tokenOf t).toNat (.map 0 (strategyOf t)))).val
 rw [hst,htok,hr]
 exact hi.2.reserve.trans hc.1.2

theorem depositDuringEpoch_preserves_nonprice {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) :
 DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
 (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
 ReserveBound t ∧ CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t := by
 obtain ⟨hd,hf,ha,hn,he,hc,hs,hp⟩ := depositDuringEpoch_preserves_ledger href hkey hi h
 exact ⟨hd,hf,ha,hn,he,depositDuringEpoch_preserves_reserve href hkey hi h,hc,hs,hp⟩

theorem depositDuringEpoch_nonprice_nonvacuous : ∃ s t v, Phase4InvD s ∧
 RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
 s.readAddrSlot keyringSlot = 0 ∧
 IdleCDOEpochVariant.depositDuringEpoch Steps.Witness.ctx 1000000 Steps.Witness.aa s = .success v t ∧
 ReserveBound t := by
 obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB CE4Deployed.succeeds_true
 have hs : strategyOf CE4Deployed.before = Steps.Witness.strat := CE4Deployed.before_wired.strat_eq
 have ht : tokenOf CE4Deployed.before = Steps.Witness.tok := CE4Deployed.before_wired.tok_eq
 have hc : CE4Deployed.before.thisAddress = Steps.Witness.cdo := by decide +kernel
 have href : RefinesPareto Steps.Witness.ctx CE4Deployed.before.thisAddress (strategyOf CE4Deployed.before) (tokenOf CE4Deployed.before) := by
   rw [hc,hs,ht]
   exact pareto_refines _ _ _
 have hkey : CE4Deployed.before.readAddrSlot keyringSlot = 0 := by decide +kernel
 have hrun := run_success_iff.mp h
 exact ⟨CE4Deployed.before,t,v,CE4Deployed.before_Phase4InvD,href,hkey,hrun,
   depositDuringEpoch_preserves_reserve href hkey CE4Deployed.before_Phase4InvD hrun⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.DepositClosure
