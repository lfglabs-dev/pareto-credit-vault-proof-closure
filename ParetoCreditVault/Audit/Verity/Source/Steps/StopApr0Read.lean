import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Commit
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

set_option maxHeartbeats 2000000 in
theorem contractValue_tokenCtx_eq (cdo strat tok : Address) :
    IdleCDOEpochVariant.getContractValue (Links.paretoTokenCtx strat tok) =
      IdleCDOEpochVariant.getContractValue (Links.paretoCtx cdo strat tok) := by
  rfl

def apr0Tvl (s : ContractState) (cdo strat tok : Address) : Uint256 :=
  contractValue (s.enterHop s.thisAddress cdo) strat tok

set_option maxHeartbeats 2000000 in
theorem apr0CdoTvl_value {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {s t : ContractState} {value : Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (hcs : cdo ≠ strat) (hct : cdo ≠ tok) (hst : strat ≠ tok)
    (hST : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hTok : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.token.slot = tok)
    (h : IdleCreditVault._cdoGetContractValue ctx cdo s = .success value t) :
    value = apr0Tvl s cdo strat tok ∧ Frame s t := by
  unfold IdleCreditVault._cdoGetContractValue at h
  peel v u hv
  obtain ⟨hr, ht⟩ := pure_success.mp h
  have hl := Links.paretoLinks_getContractValue cdo strat tok
  let site := Contracts.linkedCallSite "IIdleCDOEpochVariant.getContractValue" [].flatten 1 .staticcall cdo.toNat 0 [] 6
  have hs := (href site s (by simp [site, Contracts.linkedCallSite, StepsLinks.addr_ofNat_toNat, hl])).1
  have hsimp : ctx.adversary.result site s =
      (match IdleCDOEpochVariant.getContractValue (Links.paretoTokenCtx strat tok)
        (s.enterHop s.thisAddress cdo) with
       | .success v _ => .success [v.val]
       | .revert _ _ => .revert []) := by
    rw [hs]
    simp only [site, Links.paretoCtx, Contracts.ExecutableCallContext.withLinks_adversary,
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks,
      Contracts.linkedCallSite, StepsLinks.addr_ofNat_toNat, hl]
    rw [Contract.hopCallView_of_ne _ _ _ hne]
    simp only [Contracts.viewLinkWord, Verity.bind]
    cases hb : IdleCDOEpochVariant.getContractValue (Links.paretoTokenCtx strat tok)
      (s.enterHop s.thisAddress cdo) <;> simp [Verity.pure]
  cases hb : IdleCDOEpochVariant.getContractValue (Links.paretoTokenCtx strat tok)
      (s.enterHop s.thisAddress cdo) with
  | success w post =>
    simp only [hb] at hsimp
    have hval := staticCall_value _ _ _ _ _ _ _ _ _ _ hsimp hv
    rw [contractValue_tokenCtx_eq cdo] at hb
    obtain ⟨hw, -⟩ := contractValue_value (pareto_refines cdo strat tok) hcs hct hst hST hTok hb
    have hval' : v = w := by
      change v = Core.Uint256.ofNat w.val at hval
      rw [hval]
      apply Core.Uint256.ext
      exact Nat.mod_eq_of_lt w.isLt
    refine ⟨?_, ?_⟩
    · rw [← hr, hval', hw]
      rfl
    · rw [← ht]
      exact staticCall_frame _ _ _ _ _ _ _ _ _ hv
  | «revert» msg post =>
    simp only [hb] at hsimp
    unfold Contracts.externalStaticCallContractWordsTo at hv
    simp only [Contract.run, Contracts.commonExternalCall_apply] at hv
    rw [hsimp] at hv
    cases hv

end ParetoCreditVault.Audit.Verity.Source.Steps
