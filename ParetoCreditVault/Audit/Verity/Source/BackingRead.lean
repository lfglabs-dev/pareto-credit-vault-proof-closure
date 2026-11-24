import ParetoCreditVault.Audit.Verity.Source.BackingDefs
import ParetoCreditVault.Audit.Verity.Source.G5Price
import ParetoCreditVault.Audit.Verity.Source.Steps.UpdateAccounting

/-!
`getContractValue` read identity after management-fee accrual, for an arbitrary
refining call context (not the fixed `Price1.ctx`): a successful
`_accrueManagementFee` followed by a successful `getContractValue` returns a NAV
`nav` with `nav + unclaimedFees(post-accrual) = stratBal + tokenBal` in `Nat`.
The checked `addPanic` rules out wrap of the gross balance and the checked
`subPanic` gives `unclaimedFees ≤ gross`; accrual frames both balances.

Status: source only, not kernel-checked.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingRead
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.BackingDefs

theorem accrue_read_sum {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {u s1 s2 : ContractState} {nav : Uint256}
    (hw : Steps.CdoWired strat tok aa bb u)
    (href : Steps.RefinesPareto ctx u.thisAddress strat tok)
    (hacc : IdleCDOCreditVault._accrueManagementFee ctx u = .success () s1)
    (hnav : IdleCDOCreditVault.getContractValue ctx s1 = .success nav s2) :
    nav.val + (s1.readSlot IdleCDOCreditVault.unclaimedFees.slot).val =
      stratBalOf u + tokenBalOf u := by
  have hne : u.thisAddress ≠ strat := hw.ne_strat
  have hnt : u.thisAddress ≠ tok := hw.ne_tok
  have hst : strat ≠ tok := hw.strat_ne_tok
  have hsT : u.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strat := hw.stratTok_eq
  have htk : u.readAddrSlot IdleCDOCreditVault.token.slot = tok := hw.tok_eq
  have hfs := Steps.accrueManagementFee_frame href hne hst hsT hacc
    (.scoped strat.toNat (.map 101 u.thisAddress))
    (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
  have hft := Steps.accrueManagementFee_frame href hne hst hsT hacc
    (.scoped tok.toNat (.map 0 u.thisAddress))
    (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
  obtain ⟨c, r, rfl⟩ := Steps.accrueManagementFee_value href hne hst hsT hacc
  have hS1 : (withCallsRd (Steps.managementAccruedState u strat) c r).readAddrSlot
      IdleCDOCreditVault.strategyToken.slot = strat := by
    simp only [withCallsRd_readAddrSlot, Steps.managementAccruedState_readAddrSlot]
    exact hsT
  have h := hnav
  unfold IdleCDOCreditVault.getContractValue at h
  rw [bindM_success] at h
  obtain ⟨me, q1, hme, h⟩ := h
  obtain ⟨rfl, rfl⟩ := contractAddress_inv hme
  rw [bindM_success] at h
  obtain ⟨sa, q2, hsa, h⟩ := h
  obtain ⟨hsa1, rfl⟩ := getStorageAddr_inv hsa
  rw [hsa1.trans hS1] at h
  rw [bindM_success] at h
  obtain ⟨sb, q3, hsb, h⟩ := h
  obtain ⟨hsb1, c1, r1, rfl⟩ :=
    Steps.erc20Balance_strategy_value href (by simpa using hne) hst hsb
  have hT2 : (withCallsRd (withCallsRd (Steps.managementAccruedState u strat) c r) c1 r1).readAddrSlot
      IdleCDOCreditVault.token.slot = tok := by
    simp only [withCallsRd_readAddrSlot, Steps.managementAccruedState_readAddrSlot]
    exact htk
  rw [bindM_success] at h
  obtain ⟨ta, q4, hta, h⟩ := h
  obtain ⟨hta1, rfl⟩ := getStorageAddr_inv hta
  rw [hta1.trans hT2] at h
  rw [bindM_success] at h
  obtain ⟨tb, q5, htb, h⟩ := h
  obtain ⟨htb1, c2, r2, rfl⟩ := Steps.erc20Balance_token_value href (by simpa using hnt) htb
  rw [bindM_success] at h
  obtain ⟨uf, q6, hufs, h⟩ := h
  obtain ⟨huf, rfl⟩ := getStorage_inv hufs
  rw [bindM_success] at h
  obtain ⟨gr, q7, hgr, h⟩ := h
  obtain ⟨hga, rfl⟩ := addU_success.mp hgr
  rw [bindM_success] at h
  obtain ⟨val, q8, hvl, h⟩ := h
  obtain ⟨hsv, rfl⟩ := subU_success.mp hvl
  obtain ⟨rfl, -⟩ := pure_success.mp h
  obtain ⟨hgv, -⟩ := safeAddU_some hga
  obtain ⟨hle, hvv⟩ := safeSubU_some hsv
  have e1 : sb = u.storageWords (.scoped strat.toNat (.map 101 u.thisAddress)) :=
    hsb1.trans hfs
  have e2 : tb = u.storageWords (.scoped tok.toNat (.map 0 u.thisAddress)) :=
    htb1.trans hft
  have e3 : uf = (withCallsRd (Steps.managementAccruedState u strat) c r).readSlot
      IdleCDOCreditVault.unclaimedFees.slot := by
    rw [huf]
    simp only [withCallsRd_readSlot]
  have hsl : stratBalOf u =
      (u.storageWords (.scoped strat.toNat (.map 101 u.thisAddress))).val := by
    simp only [stratBalOf, hsT]
  have htl : tokenBalOf u =
      (u.storageWords (.scoped tok.toNat (.map 0 u.thisAddress))).val := by
    simp only [tokenBalOf, htk]
  rw [hsl, htl, ← e1, ← e2, ← e3]
  omega

theorem accrue_read_sum_of_wiring {ctx : Contracts.ExecutableCallContext}
    {s s1 s2 : ContractState} {nav : Uint256}
    (hw : Invariant.DeploymentWiring s)
    (href : Steps.RefinesPareto ctx s.thisAddress (Invariant.strategyOf s) (Invariant.tokenOf s))
    (hacc : IdleCDOCreditVault._accrueManagementFee ctx s = .success () s1)
    (hnav : IdleCDOCreditVault.getContractValue ctx s1 = .success nav s2) :
    nav.val + (s1.readSlot IdleCDOCreditVault.unclaimedFees.slot).val =
      stratBalOf s + tokenBalOf s :=
  accrue_read_sum hw.cdo href hacc hnav

theorem lifecycle_accrue_read_sum {ctx : Contracts.ExecutableCallContext}
    {s u s1 s2 : ContractState} {nav : Uint256}
    (hw : Invariant.DeploymentWiring s)
    (href : Steps.RefinesPareto ctx s.thisAddress (Invariant.strategyOf s) (Invariant.tokenOf s))
    (hu : G5Price.lifecycleAccountingEntry s u)
    (hacc : IdleCDOCreditVault._accrueManagementFee ctx u = .success () s1)
    (hnav : IdleCDOCreditVault.getContractValue ctx s1 = .success nav s2) :
    nav.val + (s1.readSlot IdleCDOCreditVault.unclaimedFees.slot).val =
      stratBalOf u + tokenBalOf u := by
  obtain ⟨e, c, r, rfl⟩ := hu
  have hk : Steps.AddrKeep s (Steps.skimState s (Invariant.tokenOf s)) :=
    Steps.keep_underlyingsTo s _ _ (Steps.natne hw.cdo.ne_tok)
  exact accrue_read_sum ((hw.cdo.of_keep hk).withJ' (e := e) (c := c) (r := r))
    (Steps.href_of_keep href (hk.trans (Steps.keep_withJ _ e c r))) hacc hnav

end ParetoCreditVault.Audit.Verity.Source.BackingRead
