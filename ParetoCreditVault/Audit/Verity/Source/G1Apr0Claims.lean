import ParetoCreditVault.Audit.Verity.Source.G1Apr0History

set_option autoImplicit false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Apr0Full Steps Cdo Strategy Invariant ClaimCore

/-- The merged generated claim summary preserves keys outside all branch write
sets. This packages the existing postcondition frames without adding a state
transition or replacing a generated body. -/
theorem withdrawClaimPost_key_frame {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {u : Address} {amount : Uint256}
    (hp : WithdrawClaimPost ctx s t u amount)
    (k : StorageKey) (hplain : IsPlain k)
    (hfunded : ¬ FundedKey u k) (hpost : ¬ PostDefaultKey u k)
    (hdefault : ∀ e, ¬ DefaultedKey u e k)
    (hloss : ∀ e, ¬ LossAdjustedKey u e k) :
    t.storageWords k = s.storageWords k := by
  rcases hp.2 with ⟨_,_,hp⟩ | ⟨d,l,aD,aL,aF,hd,hl,hf,_⟩
  · exact postDefaultClaimPost_frame hp k hplain hpost
  · have heD : d.storageWords k = s.storageWords k := by
      rcases hd with ⟨_,rfl,_⟩ | ⟨_,_,hd⟩
      · rfl
      · exact defaultedClaimPost_frame hd k hplain (hdefault _)
    exact (fundedPost_frame hf k hplain hfunded).trans
      ((lossAdjustedClaimPost_frame hl k hplain (hloss _)).trans heD)

/-- Real public CDO claim: every APR0 rate key, strategy epoch and default flag
are preserved. This includes default/recovery/loss/funded branches; it does not
claim their current-rate interest realizes the request-epoch allocation. -/
theorem public_claimWithdraw_history_frame {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext}
    (hi : InvInterface.InvFacts s)
    (hcall : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t) :
    (∀ e : Uint256, (strategyView t).readMapUint 220 e = (strategyView s).readMapUint 220 e) ∧
    epoch (strategyView t) = epoch (strategyView s) ∧
    t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot := by
  have hI := deployment_cdoFrm hi.deployment (fun _ => True)
  have hSU : (strategyOf s).toNat ≠ (StepsCdo.stratTok s (strategyOf s) 204).toNat := by
    change (strategyOf s).toNat ≠
      (wordToAddress (s.storageWords (.scoped (strategyOf s).toNat (.addr 204)))).toNat
    rw [hi.deployment.cdo.strat_tok]
    exact natne hi.deployment.cdo.strat_ne_tok
  have hc := (cdo_claimWithdrawRequest_frame (strategyOf s) (tokenOf s) ctx s () t hI hcall).1
  have hs : strategyOf t = strategyOf s := hc.addr_eq _
  obtain ⟨amount,q,hp,ht⟩ := cdo_claimWithdrawRequest_success hI hSU hcall
  refine ⟨?_, ?_, hc.keep_eq _ (Or.inl trivial)⟩
  · intro e
    simp only [strategyView, ContractState.enterHop_readMapUint]
    rw [hs,ht,ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
    exact withdrawClaimPost_key_frame hp (.mapUint 220 e)
      (Or.inr rfl) (by simp [FundedKey]) (by simp [PostDefaultKey])
      (by intro e; simp [DefaultedKey]) (by intro e; simp [LossAdjustedKey])
  · simp only [epoch, strategyView, ContractState.enterHop_readSlot]
    rw [hs,ht,ContractState.exitHop_contractSlot_callee _ _ _ _ _]
    exact withdrawClaimPost_key_frame hp (.slot 216)
      (Or.inl rfl) (by simp [FundedKey]) (by simp [PostDefaultKey])
      (by intro e; simp [DefaultedKey]) (by intro e; simp [LossAdjustedKey])

/-- Freshness preservation for the full generated public CDO withdraw claim.
Pre InvFacts supplies wiring; post InvFacts is not assumed. -/
theorem public_claimWithdraw_preserves_Apr0RateFresh {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext}
    (hi : InvInterface.InvFacts s) (hf : Apr0RateFresh s)
    (hcall : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t) :
    Apr0RateFresh t := by
  have hr := public_claimWithdraw_history_frame hi hcall
  intro hn e he
  rw [hr.2.1] at he
  rw [hr.1 e]
  exact hf (hr.2.2.symm.trans hn) e he

/-- A different user's generated public CDO claim cannot change any of the
tracked user's APR0 receipt words, in any claim branch. -/
theorem public_other_claimWithdraw_account_frame {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {other : Address}
    (hi : InvInterface.InvFacts s) (hne : other ≠ s.sender)
    (hcall : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t) :
    ∀ offset, (strategyView t).readMapChain 219 [other.toNat] offset =
      (strategyView s).readMapChain 219 [other.toNat] offset := by
  have hI := deployment_cdoFrm hi.deployment (fun _ => True)
  have hSU : (strategyOf s).toNat ≠ (StepsCdo.stratTok s (strategyOf s) 204).toNat := by
    change (strategyOf s).toNat ≠
      (wordToAddress (s.storageWords (.scoped (strategyOf s).toNat (.addr 204)))).toNat
    rw [hi.deployment.cdo.strat_tok]
    exact natne hi.deployment.cdo.strat_ne_tok
  have hc := (cdo_claimWithdrawRequest_frame (strategyOf s) (tokenOf s) ctx s () t hI hcall).1
  have hs : strategyOf t = strategyOf s := hc.addr_eq _
  obtain ⟨amount,q,hp,ht⟩ := cdo_claimWithdrawRequest_success hI hSU hcall
  have hn : other.toNat ≠ s.sender.toNat := fun he => hne (Core.Address.toNat_injective _ _ he)
  intro offset
  simp only [strategyView, ContractState.enterHop_readMapChain]
  rw [hs,ht,ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
  exact withdrawClaimPost_key_frame hp (.mapChain 219 [other.toNat] offset)
    (Or.inr rfl) (by simp [FundedKey,hn]) (by simp [PostDefaultKey])
    (by intro e; simp [DefaultedKey,hn]) (by intro e; simp [LossAdjustedKey,hn])

/-- Generated instant-claim summary frames every key outside its explicit
instant receipt, reserve, burn and funding footprint. -/
theorem instantClaimPost_key_frame {s t : ContractState} {u : Address}
    (hp : InstantClaimPost s t u) (k : StorageKey) (hplain : IsPlain k)
    (hkeep : ∀ e, ¬ DefaultInstantKey u e k) :
    t.storageWords k = s.storageWords k := by
  obtain ⟨_,d,hd,hf⟩ := hp
  have he : t.storageWords k = d.storageWords k := by
    rw [instantFundedPost_local hf k hplain]
    have hk := hkeep 0
    simp only [DefaultInstantKey,not_or] at hk
    simp [instantFundedWords,hk.1,hk.2.1,hk.2.2.2.2.1]
  apply he.trans
  rcases hd with ⟨_,_,basis,hd⟩ | ⟨_,rfl⟩
  · exact defaultInstantClaimPost_frame hd k hplain (hkeep _)
  · rfl

/-- Full generated public CDO instant claim preserves all APR0 rates, strategy
current epoch and default flag, including its recovery branch. -/
theorem public_claimInstant_history_frame {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext}
    (hi : InvInterface.InvFacts s)
    (hcall : IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success () t) :
    (∀ e : Uint256, (strategyView t).readMapUint 220 e = (strategyView s).readMapUint 220 e) ∧
    epoch (strategyView t) = epoch (strategyView s) ∧
    t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot := by
  have hI := deployment_cdoFrm hi.deployment (fun _ => True)
  have hSU : (strategyOf s).toNat ≠ (StepsCdo.stratTok s (strategyOf s) 204).toNat := by
    change (strategyOf s).toNat ≠
      (wordToAddress (s.storageWords (.scoped (strategyOf s).toNat (.addr 204)))).toNat
    rw [hi.deployment.cdo.strat_tok]
    exact natne hi.deployment.cdo.strat_ne_tok
  have hc := (cdo_claimInstantWithdrawRequest_frame (strategyOf s) (tokenOf s) ctx s () t hI hcall).1
  have hs : strategyOf t = strategyOf s := hc.addr_eq _
  obtain ⟨_,q,hp,ht⟩ := cdo_claimInstantWithdrawRequest_success hI hSU hcall
  refine ⟨?_, ?_, hc.keep_eq _ (Or.inl trivial)⟩
  · intro e
    simp only [strategyView, ContractState.enterHop_readMapUint]
    rw [hs,ht,ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
    exact instantClaimPost_key_frame hp (.mapUint 220 e) (Or.inr rfl)
      (by intro e; simp [DefaultInstantKey])
  · simp only [epoch, strategyView, ContractState.enterHop_readSlot]
    rw [hs,ht,ContractState.exitHop_contractSlot_callee _ _ _ _ _]
    exact instantClaimPost_key_frame hp (.slot 216) (Or.inl rfl)
      (by intro e; simp [DefaultInstantKey])

/-- Public CDO instant-claim preservation without a post-state interface premise. -/
theorem public_claimInstant_preserves_Apr0RateFresh {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext}
    (hi : InvInterface.InvFacts s) (hf : Apr0RateFresh s)
    (hcall : IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success () t) :
    Apr0RateFresh t := by
  have hr := public_claimInstant_history_frame hi hcall
  intro hn e he
  rw [hr.2.1] at he
  rw [hr.1 e]
  exact hf (hr.2.2.symm.trans hn) e he

/-- Instant claims do not settle or clear APR0 principal: all APR0 receipt
words of every user are framed by the real generated public CDO call. -/
theorem public_claimInstant_apr0_account_frame {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext}
    (hi : InvInterface.InvFacts s)
    (hcall : IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success () t) :
    ∀ (u : Address) (offset : Nat), (strategyView t).readMapChain 219 [u.toNat] offset =
      (strategyView s).readMapChain 219 [u.toNat] offset := by
  have hI := deployment_cdoFrm hi.deployment (fun _ => True)
  have hSU : (strategyOf s).toNat ≠ (StepsCdo.stratTok s (strategyOf s) 204).toNat := by
    change (strategyOf s).toNat ≠
      (wordToAddress (s.storageWords (.scoped (strategyOf s).toNat (.addr 204)))).toNat
    rw [hi.deployment.cdo.strat_tok]
    exact natne hi.deployment.cdo.strat_ne_tok
  have hc := (cdo_claimInstantWithdrawRequest_frame (strategyOf s) (tokenOf s) ctx s () t hI hcall).1
  have hs : strategyOf t = strategyOf s := hc.addr_eq _
  obtain ⟨_,q,hp,ht⟩ := cdo_claimInstantWithdrawRequest_success hI hSU hcall
  intro u offset
  simp only [strategyView, ContractState.enterHop_readMapChain]
  rw [hs,ht,ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
  exact instantClaimPost_key_frame hp (.mapChain 219 [u.toNat] offset) (Or.inr rfl)
    (by intro e; simp [DefaultInstantKey])

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
