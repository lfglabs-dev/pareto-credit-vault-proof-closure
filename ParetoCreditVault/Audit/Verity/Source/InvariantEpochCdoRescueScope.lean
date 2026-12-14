import ParetoCreditVault.Audit.Verity.Source.InvariantEpochRescueScope

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Compiler.CompilationModel.DenoteExternalCalls
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem rescueScope_hop {α : Type} {body : Contract α} (a : Address)
    (hb : Hoare rescueScopeFrm body) : Hoare rescueScopeFrm (Contract.hopCall a body) := by
  apply rescueScope_lift
  · apply addressVersions_hop
    intro s v t _ h
    exact ⟨(hb _ _ _ trivial h).1.1,trivial⟩
  · apply rescueWords_hop
    intro s v t _ h
    exact ⟨(hb _ _ _ trivial h).1.2,trivial⟩

theorem token_transfer_rescueScope (dst : Address) (amount : Uint256) :
    Hoare rescueScopeFrm (Tokens.ERC20.transfer dst amount) :=
  rescueScope_lift (token_transfer_addressVersions dst amount) (token_transfer_rescueWords dst amount)

theorem token_transfer_link_rescueScope (args : List Uint256) :
    Hoare rescueScopeFrm (Links.addrWordBoolLink Tokens.ERC20.transfer args) := by
  cases args with
  | nil => intro s v t _ h; cases h
  | cons x xs =>
    cases xs with
    | nil => intro s v t _ h; cases h
    | cons y ys =>
      cases ys with
      | nil =>
        simp only [Links.addrWordBoolLink]
        exact Hoare.bind' (token_transfer_rescueScope _ _) (fun _ => Hoare.pure' _)
      | cons z zs => intro s v t _ h; cases h

theorem linked_rescueScope_transition {ctx : Contracts.ExecutableCallContext} {cdo strat tok : Address}
    (href : RefinesPareto ctx cdo strat tok) (site : CallSite) (hk : site.kind = .call)
    {body : List Uint256 → Contract (List Uint256)}
    (hl : Links.paretoLinks cdo strat tok site.name (Core.Address.ofNat site.target) = some body)
    (hb : ∀ args, Hoare rescueScopeFrm (body args)) (s : ContractState) :
    rescueScopeFrm.R s (ctx.adversary.stateTransition site s) := by
  rw [(href site s (by rw [hl]; simp)).2]
  simp only [Links.paretoCtx,Contracts.ExecutableCallContext.withLinks_adversary,
    AdversaryModel.withLinks,hk,hl]
  split
  · rename_i words q h
    exact (rescueScope_hop _ (hb _) _ _ _ trivial h).1
  · exact rescueScopeFrm.refl s

theorem external_call_rescueScope {α : Type} [Contracts.ExternalResult α]
    (name : String) (target : Address) (args : List Uint256) (adv : AdversaryModel) (arity sid : Nat)
    (hs : ∀ s, rescueScopeFrm.R s (adv.stateTransition (Contracts.linkedCallSite name args arity .call target.toNat 0 [] sid) s)) :
    Hoare rescueScopeFrm (Contracts.externalCallContractWordsTo name target args adv arity sid : Contract α) := by
  intro s v t _ h
  unfold Contracts.externalCallContractWordsTo at h
  simp only [Contract.run,Contracts.commonExternalCall_apply] at h
  split at h
  · rename_i words heq
    split at h
    · cases h
      refine ⟨?_,trivial⟩
      simp only [ContractResult.success.injEq] at heq
      obtain ⟨hres,ht⟩ := heq
      rw [← ht]
      simp only [denoteCallJournaled,denoteCall,hres]
      change rescueScopeFrm.R s (withCallsRd
        (adv.stateTransition (Contracts.linkedCallSite name args arity .call target.toNat 0 [] sid) s) _ _)
      exact rescueScopeFrm.trans (hs s) (rescueScope_calls _ _ _ trivial).1
    · cases h
  · cases h
  · cases h
  · cases h


theorem cdo_rescue_owner_frame : Hoare rescueScopeFrm IdleCDOEpochVariant._checkOnlyOwner := by
  repeat' (first
    | address_versions_cdo_helper
    | exact rescueScope_view
    | exact rescueScope_calls
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)

theorem cdo_transferToken_preserves_epoch_scope (ctx : Contracts.ExecutableCallContext)
    (token : Address) (amount : Uint256) {s t : ContractState} {v : Unit}
    (hw : DeploymentWiring s) (hi : RunningEndDate s) (hd : DefaultStopped s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (htok : token = tokenOf s)
    (h : IdleCDOEpochVariant.transferToken ctx token amount s = .success v t) :
    DeploymentWiring t ∧ RunningEndDate t ∧ DefaultStopped t ∧
    t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  subst token
  simp only [IdleCDOEpochVariant.transferToken, IdleCDOEpochVariant._protectedStrategyToken,
    bind_assoc_c, pure_bind_c] at h
  peel u a hA
  have hprefix := (cdo_rescue_owner_frame _ _ _ trivial hA).1
  peel prot a1 hprot
  obtain ⟨hprot', rfl⟩ := getStorageAddr_inv hprot
  by_cases hEq : (tokenOf s == prot) = true
  · rw [if_pos hEq] at h
    rw [bindM_success] at h
    obtain ⟨_, _, hrev, _⟩ := h
    exact absurd hrev revertCustomError_not_success
  · rw [if_neg hEq] at h
    peel recovery b hB
    obtain ⟨hRec,hState⟩ := getStorageAddr_inv hB
    rw [hState,hRec] at h
    peel ok q hQ
    obtain ⟨-,rfl⟩ := require_inv h
    have hf : Hoare rescueScopeFrm
        (Contracts.externalCallContractWordsTo "IERC20Upgradeable.transfer" (tokenOf s)
          [Contracts.ExternalArg.toWords (a1.readAddrSlot IdleCDOEpochVariant.governanceRecoveryFund.slot),
           Contracts.ExternalArg.toWords amount].flatten ctx.adversary 1 2 : Contract Bool) := by
      apply external_call_rescueScope
      intro z
      apply linked_rescueScope_transition href _ rfl
        (by simpa only [Contracts.linkedCallSite,StepsLinks.addr_ofNat_toNat] using
          Links.paretoLinks_transfer_token s.thisAddress (strategyOf s) (tokenOf s))
        token_transfer_link_rescueScope
    have hr := rescueScopeFrm.trans hprefix (hf _ _ _ trivial hQ).1
    have hs := addressVersions_preserves_scope hw hr.1 (hr.2.own pbSlot)
    exact ⟨hs.1,hi.transport (hr.2.own _) (hr.2.own _),hd.transport (hr.2.own _) (hr.2.own _),hs.2⟩

namespace CdoRescueScopeWitness
open Steps.Witness

theorem underlying_nonvacuous : ∃ s t,
    DeploymentWiring s ∧ RunningEndDate s ∧ DefaultStopped s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧ tok = tokenOf s ∧
    rescueScopeFrm.I s ∧ Hoare rescueScopeFrm IdleCDOEpochVariant._checkOnlyOwner ∧
    IdleCDOEpochVariant.transferToken ctx tok 1 s = .success () t ∧
    DeploymentWiring t ∧ RunningEndDate t ∧ DefaultStopped t ∧
    t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  let s := RescueScopeWitness.before
  have hw : DeploymentWiring s := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · constructor <;> decide +kernel
    all_goals decide +kernel
  have hi : RunningEndDate s := RunningEndDate.of_stopped (by decide +kernel)
  have hd : DefaultStopped s := DefaultStopped.of_stopped (by unfold EpochStopped; decide +kernel)
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := pareto_refines _ _ _
  have htok : tok = tokenOf s := by decide +kernel
  have hok : okB ((IdleCDOEpochVariant.transferToken ctx tok 1).run s) = true := by decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB hok
  cases v
  have h := run_success_iff.mp hr
  exact ⟨s,t,hw,hi,hd,href,htok,trivial,cdo_rescue_owner_frame,h,
    cdo_transferToken_preserves_epoch_scope ctx tok 1 hw hi hd href htok h⟩


theorem external_nonvacuous : ∃ s t,
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    Links.paretoLinks s.thisAddress (strategyOf s) (tokenOf s) "IERC20Upgradeable.transfer" tok =
      some (Links.addrWordBoolLink Tokens.ERC20.transfer) ∧
    (∀ args, Hoare rescueScopeFrm (Links.addrWordBoolLink Tokens.ERC20.transfer args)) ∧
    (∀ z, rescueScopeFrm.R z (ctx.adversary.stateTransition
      (Contracts.linkedCallSite "IERC20Upgradeable.transfer" [Contracts.ExternalArg.toWords user,Contracts.ExternalArg.toWords (1 : Uint256)].flatten 1 .call tok.toNat 0 [] 2) z)) ∧
    Hoare rescueScopeFrm (Contracts.externalCallContractWordsTo "IERC20Upgradeable.transfer" tok
      [Contracts.ExternalArg.toWords user,Contracts.ExternalArg.toWords (1 : Uint256)].flatten ctx.adversary 1 2 : Contract Bool) ∧
    rescueScopeFrm.I s ∧
    (Contracts.externalCallContractWordsTo "IERC20Upgradeable.transfer" tok
      [Contracts.ExternalArg.toWords user,Contracts.ExternalArg.toWords (1 : Uint256)].flatten ctx.adversary 1 2 : Contract Bool) s = .success true t ∧
    rescueScopeFrm.R s t := by
  let s := RescueScopeWitness.before
  let args := [Contracts.ExternalArg.toWords user,Contracts.ExternalArg.toWords (1 : Uint256)].flatten
  have href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) := pareto_refines _ _ _
  have htok : tok = tokenOf s := by decide +kernel
  have hl : Links.paretoLinks s.thisAddress (strategyOf s) (tokenOf s) "IERC20Upgradeable.transfer" tok =
      some (Links.addrWordBoolLink Tokens.ERC20.transfer) := by rw [htok]; exact Links.paretoLinks_transfer_token _ _ _
  have hs : ∀ z, rescueScopeFrm.R z (ctx.adversary.stateTransition
      (Contracts.linkedCallSite "IERC20Upgradeable.transfer" args 1 .call tok.toNat 0 [] 2) z) := by
    intro z
    exact linked_rescueScope_transition href _ rfl
      (by simpa only [Contracts.linkedCallSite,StepsLinks.addr_ofNat_toNat] using hl)
      token_transfer_link_rescueScope z
  have hf := external_call_rescueScope (α := Bool) "IERC20Upgradeable.transfer" tok args ctx.adversary 1 2 hs
  let body := (Contracts.externalCallContractWordsTo "IERC20Upgradeable.transfer" tok args ctx.adversary 1 2 : Contract Bool)
  have hok : okB (body.run s) = true := by decide +kernel
  obtain ⟨v,t,hr⟩ := ok_of_okB hok
  have h := run_success_iff.mp hr
  have hv : v = true := by
    have hg : (match body s with | .success b _ => b | .revert _ _ => false) = true := by decide +kernel
    rw [h] at hg
    exact hg
  subst v
  exact ⟨s,t,href,hl,token_transfer_link_rescueScope,hs,hf,trivial,h,(hf _ _ _ trivial h).1⟩

end CdoRescueScopeWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
