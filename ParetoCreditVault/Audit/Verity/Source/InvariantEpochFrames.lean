import ParetoCreditVault.Audit.Verity.Source.InvariantStrategyFrames

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy
open ParetoCreditVault.Audit.Common.Exec
open scoped BigOperators
section DeploymentClosure
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem cdoDeployFrm_epoch_accrueManagementFee (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._accrueManagementFee ctx) := by
  simp -zeta only [IdleCDOEpochVariant._accrueManagementFee,
    IdleCDOEpochVariant._managedContractValue, IdleCDOEpochVariant._contractTokenBalance,
    IdleCDOEpochVariant._calculateManagementFee, IdleCDOEpochVariant._strategyEpochNumber]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact cdoDeployFrm_writeSlot _ _ _ _ (by decide +kernel)
    | exact cdoDeployFrm_withCallsRd _ _
    | exact cdoDeployFrm_viewRet _ _

theorem cdoDeployFrm_epoch_getContractValue (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant.getContractValue ctx) := by
  simp only [IdleCDOEpochVariant.getContractValue, IdleCDOEpochVariant._erc20BalanceOf]
  repeat' hoare_step
  all_goals exact cdoDeployFrm_withCallsRd _ _

theorem cdoDeployFrm_epoch_virtualPriceAux (tok strat tr : Address)
    (nav lastNav lastTrancheNav split : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._virtualPriceAux tr nav lastNav lastTrancheNav split) := by
  simp -zeta only [IdleCDOEpochVariant._virtualPriceAux, IdleCDOEpochVariant._trancheSupply,
    IdleCDOEpochVariant._tranchePrice]
  repeat' (first | exact cdoDeployFrm_mulI _ _ _ _ | exact cdoDeployFrm_divI _ _ _ _ | apply_assumption | hoare_jp | hoare_step)
  all_goals first | exact cdoDeployFrm_withCallsRd _ _ | exact cdoDeployFrm_viewRet _ _

private theorem cdoDeployFrm_epoch_updateSplitRatio' (tok strat : Address) (ratio : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._updateSplitRatio ratio) := by
  simp -zeta only [IdleCDOEpochVariant._updateSplitRatio]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals exact cdoDeployFrm_writeSlot _ _ _ _ (by decide +kernel)

theorem cdoDeployFrm_epoch_updateAccounting (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._updateAccounting ctx) := by
  simp -zeta only [IdleCDOEpochVariant._updateAccounting, IdleCDOEpochVariant._emergencyShutdown,
    IdleCDOEpochVariant.paused, IdleCDOEpochVariant._pause]
  repeat' (first
    | exact cdoDeployFrm_epoch_accrueManagementFee _ _ _
    | exact cdoDeployFrm_epoch_getContractValue _ _ _
    | exact cdoDeployFrm_epoch_virtualPriceAux _ _ _ _ _ _ _
    | exact cdoDeployFrm_epoch_updateSplitRatio' _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact cdoDeployFrm_writeSlot _ _ _ _ (by decide +kernel)
    | exact cdoDeployFrm_withEvent _ _

theorem cdoDeployFrm_epoch_forceUpdateAccounting (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._forceUpdateAccounting ctx) := by
  simp -zeta only [IdleCDOEpochVariant._forceUpdateAccounting]
  repeat' (first | exact cdoDeployFrm_epoch_updateAccounting _ _ _ | apply_assumption | hoare_jp | hoare_step)
  all_goals exact cdoDeployFrm_writeSlot _ _ _ _ (by decide +kernel)

theorem cdoDeployFrm_epoch_setScaledApr (tok strat : Address) (ctx : Contracts.ExecutableCallContext) (apr : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._setScaledApr ctx apr) := by
  simp only [IdleCDOEpochVariant._setScaledApr, IdleCDOEpochVariant._strategySetAprsWithBuffer]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := (by assumption : ∃ s,
    (cdoDeployFrm tok strat).I s ∧ _ = s.readAddrSlot 212)
  rw [he, show s.readAddrSlot 212 = strat from hi.2.2]
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_setAprsWithBuffer cdo strat tok ctx _ _ _)

theorem cdoDeployFrm_epoch_safeTransfer (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._safeTransfer ctx tok dst amount) := by
  intro s v t hi h
  have hb : IdleCDOCreditVault._safeTransfer ctx tok dst amount s = .success v t := by
    simpa only [IdleCDOEpochVariant._safeTransfer, IdleCDOCreditVault._safeTransfer] using h
  exact cdoDeployFrm_safeTransfer _ _ _ _ _ _ _ _ hi hb

theorem cdoDeployFrm_epoch_transferUnderlyings (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._transferUnderlyings ctx dst amount) := by
  simp only [IdleCDOEpochVariant._transferUnderlyings]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := ha
  have hat : a = tok := he.trans hi.2.1
  rw [hat]
  exact cdoDeployFrm_epoch_safeTransfer _ _ _ _ _

theorem cdoDeployFrm_epoch_skimDonatedAssets (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._skimDonatedAssets ctx) := by
  simp only [IdleCDOEpochVariant._skimDonatedAssets, IdleCDOEpochVariant._contractTokenBalance]
  repeat' (first | exact cdoDeployFrm_epoch_transferUnderlyings _ _ _ _ _ | hoare_step)
  all_goals exact cdoDeployFrm_withCallsRd _ _


theorem cdoDeployFrm_epoch_finalizeDefaultRecovery_read (tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (recovered : Uint256) (src : Address)
    (hread : ∃ s, (cdoDeployFrm tok strat).I s ∧ target = s.readAddrSlot 212) :
    Hoare (cdoDeployFrm tok strat)
      (Contract.hopCall target (IdleCreditVault.finalizeDefaultRecovery ctx recovered src)) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans (show s.readAddrSlot 212 = strat from hi.2.2)]
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_finalizeDefaultRecovery cdo strat tok ctx recovered src)

theorem cdoDeployFrm_finalizeDefault (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (recovered : Uint256) (src : Address) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant.finalizeDefault ctx recovered src) := by
  simp -zeta only [IdleCDOEpochVariant.finalizeDefault, IdleCDOEpochVariant._checkOnlyOwnerOrManager,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._strategyManager, IdleCDOEpochVariant.owner, IdleCDOEpochVariant._strategyFinalizeDefaultRecovery,
    IdleCDOEpochVariant._contractTokenBalance]
  repeat' (first
    | exact cdoDeployFrm_epoch_skimDonatedAssets _ _ _
    | exact cdoDeployFrm_epoch_forceUpdateAccounting _ _ _
    | exact cdoDeployFrm_epoch_setScaledApr _ _ _ _
    | (apply cdoDeployFrm_epoch_finalizeDefaultRecovery_read; assumption)
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact cdoDeployFrm_writeSlot _ _ _ _ (by decide +kernel)
    | exact cdoDeployFrm_withCallsRd _ _
    | exact cdoDeployFrm_viewRet _ _

theorem cdo_finalizeDefault_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {recovered : Uint256} {src : Address} {v : Unit}
    (hi : DeployState s)
    (h : IdleCDOEpochVariant.finalizeDefault ctx recovered src s = .success v t) : DeployState t := by
  exact (cdoDeployFrm_finalizeDefault (tokenOf s) (strategyOf s) ctx recovered src
    _ _ _ ⟨hi, rfl, rfl⟩ h).2.1


/-! Full deployment preservation through actual tranche mints and CDO deposits. -/
open scoped BigOperators

theorem safeAdd_value {a b v : Uint256} (h : Stdlib.Math.safeAdd a b = some v) :
    v = EVM.Uint256.add a b := by
  apply Core.Uint256.ext
  exact (safeAddU_some h).1.trans (Core.Uint256.addNoWrap (safeAdd_lt h)).symm

theorem erc20_mint_success {a : Address} {amount : Uint256} {s t : ContractState} {v : Unit}
    (h : Tokens.ERC20._mint a amount s = .success v t) :
    t = { Steps.erc20Mint s a amount with events := t.events, calls := t.calls, returndata := t.returndata } := by
  simp only [Tokens.ERC20._mint, Tokens.ERC20._beforeTokenTransfer, Tokens.ERC20._afterTokenTransfer,
    Contracts.emit, bind_assoc_c, pure_bind_c] at h
  request_run
  all_goals have hv := safeAdd_value (by assumption)
  all_goals simp_all [Steps.erc20Mint, Tokens.ERC20._totalSupply, Tokens.ERC20._balances, mapState, ContractState.writeSlot, ContractState.writeMap]
  all_goals simp [withEvent]

theorem erc20_mint_checked {a : Address} {amount : Uint256} {s t : ContractState} {v : Unit}
    (h : Tokens.ERC20._mint a amount s = .success v t) :
    (s.readSlot 2).val + amount.val < Core.Uint256.modulus := by
  simp only [Tokens.ERC20._mint, Tokens.ERC20._beforeTokenTransfer,
    Tokens.ERC20._afterTokenTransfer, Contracts.emit, bind_assoc_c, pure_bind_c] at h
  peel authorized s1 hAuth
  obtain ⟨_, rfl⟩ := require_inv hAuth
  peel supply s2 hSupply
  obtain ⟨rfl, rfl⟩ := getStorage_inv hSupply
  peel newSupply s3 hAdd
  obtain ⟨hAdd, rfl⟩ := addU_success.mp hAdd
  exact safeAdd_lt hAdd

theorem erc20Mint_balances {s : ContractState} {a : Address} {amount : Uint256}
    (hi : ActiveTokenConsistency s 0 2)
    (hm : (s.readSlot 2).val + amount.val < Core.Uint256.modulus)
    (u : Fin (2 ^ 160)) :
    ((Steps.erc20Mint s a amount).readMap 0 (Core.Address.ofNat u.val)).val =
      Function.update (fun v : Fin (2 ^ 160) => (s.readMap 0 (Core.Address.ofNat v.val)).val)
        (addressIndex a) ((s.readMap 0 a).val + amount.val) u := by
  have hn : (s.readMap 0 a).val + amount.val < Core.Uint256.modulus := by
    have hb := active_balance_le_supply hi a
    omega
  by_cases hu : u = addressIndex a
  · subst u
    simp [Steps.erc20Mint, mapState, ContractState.readMap, ContractState.storageMap,
      ContractState.writeSlot, ContractState.writeMap, address_of_index]
    exact Core.Uint256.addNoWrap hn
  · have haddr : Core.Address.ofNat u.val ≠ a := fun h => hu ((address_eq_index u a).mp h)
    simp [Steps.erc20Mint, mapState, ContractState.readMap, ContractState.storageMap,
      ContractState.writeSlot, ContractState.writeMap, Function.update_of_ne hu, haddr]

theorem erc20_mint_preserves_activeTokenConsistency {s t : ContractState}
    {a : Address} {amount : Uint256} {v : Unit}
    (hi : ActiveTokenConsistency s 0 2)
    (h : Tokens.ERC20._mint a amount s = .success v t) : ActiveTokenConsistency t 0 2 := by
  have hm := erc20_mint_checked h
  have hj := erc20_mint_success h
  rw [hj]
  constructor
  · change (∑ u : Fin (2 ^ 160),
      ((Steps.erc20Mint s a amount).readMap 0 (Core.Address.ofNat u.val)).val) ≤
      ((Steps.erc20Mint s a amount).readSlot 2).val
    have hSupply : ((Steps.erc20Mint s a amount).readSlot 2).val =
        (s.readSlot 2).val + amount.val := by
      simpa [Steps.erc20Mint, ContractState.readSlot_writeSlot_same] using Core.Uint256.addNoWrap hm
    rw [hSupply]
    simp_rw [erc20Mint_balances hi hm]
    have hs := balanceSum_update_delta
      (fun u : Fin (2 ^ 160) => (s.readMap 0 (Core.Address.ofNat u.val)).val)
      (addressIndex a) ((s.readMap 0 a).val + amount.val)
    simp only [address_of_index] at hs
    have hb := hi.balances_le_supply
    omega
  · exact ((Steps.erc20Mint s a amount).readSlot 2).isLt

def activeUnderlyingTokenFrm : Frm where
  R := fun _ _ => True
  I := fun s => ActiveTokenConsistency s 0 2
  refl := fun _ => trivial
  trans := fun _ _ => trivial

theorem activeUnderlyingTokenFrm_tranche_mint_internal (a : Address) (amount : Uint256) :
    Hoare activeUnderlyingTokenFrm (Tokens.IdleCDOTranche._mint a amount) := by
  intro s v t hi h
  have hb : Tokens.ERC20._mint a amount s = .success v t := by
    simpa only [Tokens.ERC20._mint, Tokens.IdleCDOTranche._mint,
      Tokens.ERC20._beforeTokenTransfer, Tokens.ERC20._afterTokenTransfer,
      Tokens.IdleCDOTranche._beforeTokenTransfer, Tokens.IdleCDOTranche._afterTokenTransfer,
      Tokens.ERC20._balances, Tokens.ERC20._totalSupply,
      Tokens.IdleCDOTranche._balances, Tokens.IdleCDOTranche._totalSupply] using h
  exact ⟨trivial, erc20_mint_preserves_activeTokenConsistency hi hb⟩

theorem activeUnderlyingTokenFrm_tranche_mint (a : Address) (amount : Uint256) :
    Hoare activeUnderlyingTokenFrm (Tokens.IdleCDOTranche.mint a amount) := by
  simp only [Tokens.IdleCDOTranche.mint]
  repeat' (first
    | exact activeUnderlyingTokenFrm_tranche_mint_internal _ _
    | apply_assumption | hoare_jp | hoare_step)

theorem tranche_mint_preserves_activeTokenConsistency {s t : ContractState}
    {a : Address} {amount : Uint256} {v : Unit} (hi : ActiveTokenConsistency s 0 2)
    (h : Tokens.IdleCDOTranche.mint a amount s = .success v t) : ActiveTokenConsistency t 0 2 :=
  (activeUnderlyingTokenFrm_tranche_mint a amount s v t hi h).2

theorem tranche_mint_hop_preserves_underlyingTokenConsistency {s t : ContractState}
    {tok a : Address} {amount : Uint256} {v : Unit}
    (hne : s.thisAddress.toNat ≠ tok.toNat) (hi : TokenConsistency s tok 0 2)
    (h : Contract.hopCall tok (Tokens.IdleCDOTranche.mint a amount) s = .success v t) :
    TokenConsistency t tok 0 2 := by
  exact hopCall_preserves_tokenConsistency hne hi
    (fun _ _ _ hp hb => tranche_mint_preserves_activeTokenConsistency hp hb) h

theorem tranche_mint_hop_protected {s t : ContractState} {tr dst : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount) s = .success v t)
    (k : StorageKey) (ha : ¬ Steps.OwnAlias s.thisAddress.toNat k)
    (hp : Steps.HopKey tr.toNat k)
    (hslot : Steps.toInner s.thisAddress.toNat tr.toNat k ≠ .slot 2)
    (huser : Steps.toInner s.thisAddress.toNat tr.toNat k ≠ .map 0 dst)
    (hsink : Steps.toInner s.thisAddress.toNat tr.toNat k ≠ .map 0 Tokens.IdleCDOTranche.LIQUIDITY_SINK) :
    t.storageWords k = s.storageWords k := by
  have hj := Steps.hopCall_effect' (f := fun w => Steps.trancheMintState w dst amount) hne (fun _ _ hb => Steps.tranche_mint_success hb) h
  rw [hj.sw]
  exact Steps.hopEffect_sw k ha hp (Steps.trancheMintState_sw _ _ _ _ hslot huser hsink)

theorem tranche_mint_hop_rootSlot {s t : ContractState} {tr dst : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount) s = .success v t) (n : Nat) :
    t.readSlot n = s.readSlot n := by
  apply tranche_mint_hop_protected hne h (.slot n)
  all_goals simp [Steps.OwnAlias, Steps.HopKey, Steps.toInner]

theorem tranche_mint_hop_contractSlot {s t : ContractState} {tr dst other : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (ho : s.thisAddress ≠ other)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount) s = .success v t)
    (n : Nat) (hn : n ≠ 2 ∨ other ≠ tr) :
    t.storageWords (.contractSlot other.toNat n) = s.storageWords (.contractSlot other.toNat n) := by
  have hnat : other.toNat ≠ s.thisAddress.toNat := Steps.natne ho.symm
  apply tranche_mint_hop_protected hne h (.contractSlot other.toNat n)
  · simpa [Steps.OwnAlias] using hnat
  · trivial
  all_goals by_cases hc : other.toNat = tr.toNat
  all_goals simp only [Steps.toInner, hc, if_true, if_false]
  all_goals first
    | (simp; done)
    | (rcases hn with hn | hn
       · simpa using hn
       · exact False.elim (hn (Core.Address.toNat_injective _ _ hc)))

theorem tranche_mint_hop_map {s t : ContractState} {tr dst other : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (ho : s.thisAddress ≠ other)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount) s = .success v t)
    (n : Nat) (u : Address) (hn : n ≠ 0 ∨ other ≠ tr) :
    t.storageWords (.scoped other.toNat (.map n u)) = s.storageWords (.scoped other.toNat (.map n u)) := by
  have hnat : other.toNat ≠ s.thisAddress.toNat := Steps.natne ho.symm
  apply tranche_mint_hop_protected hne h (.scoped other.toNat (.map n u))
  · simpa [Steps.OwnAlias] using hnat
  · intro _; rfl
  all_goals by_cases hc : other.toNat = tr.toNat
  all_goals simp only [Steps.toInner, hc, if_true, if_false]
  all_goals first
    | (simp; done)
    | (rcases hn with hn | hn
       · simp [hn]
       · exact False.elim (hn (Core.Address.toNat_injective _ _ hc)))

theorem tranche_mint_hop_map2 {s t : ContractState} {tr dst other : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (ho : s.thisAddress ≠ other)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount) s = .success v t)
    (n : Nat) (a b : Address) :
    t.storageWords (.scoped other.toNat (.map2 n a b)) = s.storageWords (.scoped other.toNat (.map2 n a b)) := by
  have hnat : other.toNat ≠ s.thisAddress.toNat := Steps.natne ho.symm
  apply tranche_mint_hop_protected hne h (.scoped other.toNat (.map2 n a b))
  · simpa [Steps.OwnAlias] using hnat
  · intro _; rfl
  all_goals by_cases hc : other.toNat = tr.toNat <;> simp [Steps.toInner, hc]

theorem tranche_mint_hop_addrKeep {s t : ContractState} {tr dst : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount) s = .success v t) :
    Steps.AddrKeep s t := by
  have hj := Steps.hopCall_effect' (f := fun w => Steps.trancheMintState w dst amount) hne (fun _ _ hb => Steps.tranche_mint_success hb) h
  exact Steps.AddrKeep.of_jrnl
    (Steps.AddrKeep.hop (Steps.natne hne) (Steps.keep_trancheMint _ _ _)) hj

/-- Every successful generated tranche mint preserves deployment obligations.
A tranche may coincide with the underlying or strategy token. -/
theorem tranche_mint_hop_preserves_DeployState {s t : ContractState} {tr dst : Address}
    {amount : Uint256} {v : Unit} (hi : DeployState s) (hne : s.thisAddress ≠ tr)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount) s = .success v t) :
    DeployState t := by
  have ha := tranche_mint_hop_addrKeep hne h
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (ha.keys (.addr 212) trivial)
  have ht : tokenOf t = tokenOf s := congrArg wordToAddress (ha.keys (.addr 207) trivial)
  have hsupply := tranche_mint_hop_contractSlot hne hi.deployment.cdo.ne_strat h 103 (Or.inl (by decide +kernel))
  have hbal (u : Fin (2 ^ 160)) := tranche_mint_hop_map hne hi.deployment.cdo.ne_strat h 101
    (Core.Address.ofNat u.val) (Or.inl (by decide +kernel))
  refine ⟨deployment_of_keep hi.deployment ha (tranche_mint_hop_rootSlot hne h _), ?_, ?_, ?_, ?_⟩
  · rw [ht]
    by_cases htr : tr = tokenOf s
    · subst tr
      exact tranche_mint_hop_preserves_underlyingTokenConsistency (Steps.natne hi.deployment.cdo.ne_tok) hi.underlying h
    · constructor
      · have hm (u : Fin (2 ^ 160)) := tranche_mint_hop_map hne hi.deployment.cdo.ne_tok h 0
          (Core.Address.ofNat u.val) (Or.inr (Ne.symm htr))
        change (∑ u : Fin (2 ^ 160), (t.storageWords (.scoped (tokenOf s).toNat
          (.map 0 (Core.Address.ofNat u.val)))).val) ≤ (t.storageWords (.contractSlot (tokenOf s).toNat 2)).val
        simp_rw [hm]
        rw [tranche_mint_hop_contractSlot hne hi.deployment.cdo.ne_tok h 2 (Or.inr (Ne.symm htr))]
        exact hi.underlying.balances_le_supply
      · exact (t.storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
  · rw [hst]
    constructor
    · change (∑ u : Fin (2 ^ 160), (t.storageWords (.scoped (strategyOf s).toNat
        (.map 101 (Core.Address.ofNat u.val)))).val) ≤ (t.storageWords (.contractSlot (strategyOf s).toNat 103)).val
      simp_rw [hbal]
      rw [hsupply]
      exact hi.strategy.balances_le_supply
    · exact (t.storageWords (.contractSlot (strategyOf s).toNat 103)).isLt
  · unfold RecoveryInitialized
    rw [hst]
    change t.storageWords (.contractSlot (strategyOf s).toNat 231) ≠ 0
    rw [tranche_mint_hop_contractSlot hne hi.deployment.cdo.ne_strat h 231 (Or.inl (by decide +kernel))]
    exact hi.initialized
  · constructor
    · rw [ht, hst, ha.this_eq, tranche_mint_hop_map2 hne hi.deployment.cdo.ne_tok h]
      exact hi.allowances.underlying_to_strategy
    · rw [hst, ha.this_eq, tranche_mint_hop_map2 hne hi.deployment.cdo.ne_strat h]
      exact hi.allowances.shares_to_strategy
    · rw [ht, hst, ha.this_eq, tranche_mint_hop_map2 hne hi.deployment.cdo.ne_tok h]
      exact hi.allowances.no_reverse_underlying

/-- Bind the caller address during Hoare composition. This is established
from each public call's input, rather than a deployment-domain restriction. -/
def cdoFixedDeployFrm (cdo tok strat : Address) : Frm where
  R := Steps.AddrKeep
  I := fun s => (cdoDeployFrm tok strat).I s ∧ s.thisAddress = cdo
  refl := Steps.AddrKeep.refl
  trans := Steps.AddrKeep.trans

theorem cdoFixedDeployFrm_of {cdo tok strat : Address} {s t : ContractState}
    (hi : (cdoFixedDeployFrm cdo tok strat).I s) (ha : Steps.AddrKeep s t)
    (hd : DeployState t) :
    (cdoFixedDeployFrm cdo tok strat).R s t ∧ (cdoFixedDeployFrm cdo tok strat).I t := by
  exact ⟨ha, (cdoDeployFrm_of hi.1 ha hd).2, ha.this_eq.trans hi.2⟩

theorem cdoFixedDeployFrm_lift {α : Type} (cdo tok strat : Address) (body : Contract α)
    (hb : Hoare (cdoDeployFrm tok strat) body) :
    Hoare (cdoFixedDeployFrm cdo tok strat) body := by
  intro s v t hi h
  obtain ⟨ha, hd⟩ := hb _ _ _ hi.1 h
  exact ⟨ha, hd, ha.this_eq.trans hi.2⟩

theorem cdoFixedDeployFrm_writeSlot (cdo tok strat : Address) (n : Nat) (v : Uint256)
    (hn : n ≠ IdleCDOEpochVariant.isProgrammableBorrower.slot) :
    ∀ s, (cdoFixedDeployFrm cdo tok strat).I s →
      (cdoFixedDeployFrm cdo tok strat).R s (s.writeSlot n v) ∧
      (cdoFixedDeployFrm cdo tok strat).I (s.writeSlot n v) := by
  intro s hi
  obtain ⟨ha, hd⟩ := cdoDeployFrm_writeSlot tok strat n v hn s hi.1
  exact ⟨ha, hd, ha.this_eq.trans hi.2⟩

theorem cdoFixedDeployFrm_withCallsRd (cdo tok strat : Address) :
    ∀ s c r, (cdoFixedDeployFrm cdo tok strat).I s →
      (cdoFixedDeployFrm cdo tok strat).R s (withCallsRd s c r) ∧
      (cdoFixedDeployFrm cdo tok strat).I (withCallsRd s c r) := by
  intro s c r hi
  obtain ⟨ha, hd⟩ := cdoDeployFrm_withCallsRd tok strat s c r hi.1
  exact ⟨ha, hd, ha.this_eq.trans hi.2⟩

theorem cdoFixedDeployFrm_viewRet (cdo tok strat : Address) :
    ∀ s t, (cdoFixedDeployFrm cdo tok strat).I s →
      (cdoFixedDeployFrm cdo tok strat).R s (viewRet s t) ∧
      (cdoFixedDeployFrm cdo tok strat).I (viewRet s t) := by
  intro s t hi
  obtain ⟨ha, hd⟩ := cdoDeployFrm_viewRet tok strat s t hi.1
  exact ⟨ha, hd, ha.this_eq.trans hi.2⟩

theorem cdoFixedDeployFrm_trancheMint (cdo tok strat tr dst : Address) (amount : Uint256)
    (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount)) := by
  intro s v t hi h
  have hst : s.thisAddress ≠ tr := by rw [hi.2]; exact hne
  exact cdoFixedDeployFrm_of hi (tranche_mint_hop_addrKeep hst h)
    (tranche_mint_hop_preserves_DeployState hi.1.1 hst h)

theorem cdoFixedDeployFrm_mintShares (cdo tok strat tr dst : Address)
    (ctx : Contracts.ExecutableCallContext) (shares underlyings : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOCreditVault._mintShares ctx tr dst shares underlyings) := by
  simp -zeta only [IdleCDOCreditVault._mintShares, IdleCDOCreditVault._trancheMint]
  refine Hoare.bind' (cdoFixedDeployFrm_trancheMint cdo tok strat tr dst shares hne) (fun _ => ?_)
  repeat' (first | with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_writeSlot _ _ _ _ _ (by decide +kernel)


end DeploymentClosure
end ParetoCreditVault.Audit.Verity.Source.Invariant
