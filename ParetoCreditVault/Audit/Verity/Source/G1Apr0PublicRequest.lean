import ParetoCreditVault.Audit.Verity.Source.G1Apr0History

set_option autoImplicit false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Invariant Apr0Full Steps Cdo Strategy

/-- Complete generated public CDO request preserves all rates and the epoch.
The zero-keyring restriction is the merged request summary's scope. -/
theorem public_requestWithdraw_history_frame {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount result : Uint256} {tr : Address}
    (hi : InvInterface.InvFacts s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = (0 : Address))
    (hcall : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success result t) :
    (∀ e : Uint256, (strategyView t).readMapUint 220 e = (strategyView s).readMapUint 220 e) ∧
    epoch (strategyView t) = epoch (strategyView s) ∧
    t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot := by
  have hf := cdo_requestWithdraw_frame href hi.deployment.cdo hkey hcall
  have ha := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 212) (by trivial)
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hf _ ha.1 ha.2.1 ha.2.2)
  have hn : (strategyOf s).toNat ≠ s.thisAddress.toNat := natne hi.deployment.cdo.ne_strat.symm
  refine ⟨?_, ?_, ?_⟩
  · intro e
    simp only [strategyView, ContractState.enterHop_readMapUint]
    rw [hs]
    exact hf _ (by simp [OwnAlias, hn]) (by simp [WfKey, StorageKey.isPlainNonSlot])
      (by simp [RequestW, AccW, SkimW, BurnW, StratReqW])
  · simp only [epoch, strategyView, ContractState.enterHop_readSlot]
    rw [hs]
    exact hf _ (by simp [OwnAlias, hi.deployment.cdo.ne_strat.symm]) (by simp [WfKey])
      (by simp [RequestW, AccW, SkimW, BurnW, StratReqW])
  · exact hf _ (by simp [OwnAlias]) (by simp [WfKey])
      (by simp [RequestW, AccW, SkimW, BurnW, StratReqW, IdleCDOEpochVariant.defaulted, unclaimedFeesSlot, latestHarvestBlockSlot,
        lastNAVAASlot, lastNAVBBSlot, priceAASlot, priceBBSlot, allowBBWithdrawRequestSlot,
        skipDefaultCheckSlot, trancheAPRSplitRatioSlot, pendingWithdrawFeesSlot, adjustmentSlot,
        pendingManagementFeesSlot]; decide +kernel)

/-- A different user's public request preserves every tracked APR0 word,
including implicit settlement within the requester's generated strategy call. -/
theorem public_other_requestWithdraw_account_frame {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount result : Uint256} {tr u : Address}
    (hi : InvInterface.InvFacts s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = (0 : Address)) (hother : u ≠ s.sender)
    (hcall : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success result t) :
    ∀ offset : Nat, (strategyView t).readMapChain 219 [u.toNat] offset =
      (strategyView s).readMapChain 219 [u.toNat] offset := by
  have hf := cdo_requestWithdraw_frame href hi.deployment.cdo hkey hcall
  have ha := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 212) (by trivial)
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hf _ ha.1 ha.2.1 ha.2.2)
  have hn : (strategyOf s).toNat ≠ s.thisAddress.toNat := natne hi.deployment.cdo.ne_strat.symm
  have hu : u.toNat ≠ s.sender.toNat := natne hother
  intro offset
  simp only [strategyView, ContractState.enterHop_readMapChain]
  rw [hs]
  exact hf _ (by simp [OwnAlias, hn]) (by simp [WfKey, StorageKey.isPlainNonSlot])
    (by simp [RequestW, AccW, SkimW, BurnW, StratReqW, hu])

/-- Freshness preservation on the original successful generated CDO request. -/
theorem public_requestWithdraw_preserves_Apr0RateFresh {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount result : Uint256} {tr : Address}
    (hi : InvInterface.InvFacts s) (hf : Apr0RateFresh s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = (0 : Address))
    (hcall : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success result t) :
    Apr0RateFresh t := by
  have hr := public_requestWithdraw_history_frame hi href hkey hcall
  intro hn e he
  rw [hr.2.1] at he
  rw [hr.1 e]
  exact hf (hr.2.2.symm.trans hn) e he

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
