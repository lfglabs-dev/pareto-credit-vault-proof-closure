import ParetoCreditVault.Audit.Verity.Source.InvariantEpochCdoAuxiliary

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem scalar_defaultWords_setAddr (f : StorageSlot Address) (v : Address) : Hoare defaultWordsFrm (setStorageAddr f v) := by
  intro s u t _ h
  obtain rfl := setStorageAddr_inv h
  exact ⟨⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,trivial⟩

theorem scalar_defaultWords_run_frame (entry : EpochScalarEntry) :
    Hoare defaultWordsFrm entry.run := by
  cases entry <;> simp -zeta only [EpochScalarEntry.run]
  all_goals simp -zeta only [
    IdleCDOEpochVariant.maxWithdrawable, IdleCDOEpochVariant._userTrancheBal,
    IdleCDOEpochVariant._trancheToUnderlyings,IdleCDOEpochVariant._calcInterestWithdrawRequest,
    IdleCDOEpochVariant._availableInterest,IdleCDOEpochVariant._getUnscaledApr,IdleCDOEpochVariant._strategyUnscaledApr,
    IdleCDOEpochVariant._totalWithdrawFees,IdleCDOEpochVariant._performanceFee,
    IdleCDOEpochVariant._calcTrancheInterestShare,IdleCDOEpochVariant._calcInterest, IdleCDOEpochVariant._calcInterestWithApr,
    IdleCDOEpochVariant._withdrawRequestManagementFeeDuration,
    IdleCDOEpochVariant.tranchePrice, IdleCDOEpochVariant._tranchePrice,
    IdleCDOEpochVariant._trancheSupply, IdleCDOEpochVariant.getContractValue,
    IdleCDOEpochVariant._erc20BalanceOf, IdleCDOEpochVariant.isWalletAllowed,
    IdleCDOEpochVariant._keyringCheckCredential, IdleCDOEpochVariant.setFeeParams,
    IdleCDOEpochVariant._accrueManagementFee, IdleCDOEpochVariant._managedContractValue,
    IdleCDOEpochVariant._contractTokenBalance, IdleCDOEpochVariant._calculateManagementFee,
    IdleCDOEpochVariant._strategyEpochNumber,
    IdleCDOEpochVariant.getCurrentAARatio, IdleCDOEpochVariant.getApr,
    IdleCDOEpochVariant._virtualBalance,
    IdleCDOEpochVariant.virtualPrice, IdleCDOEpochVariant._virtualPriceAux,
    IdleCDOEpochVariant._lastSavedNAV, IdleCDOEpochVariant._strategyGetApr,
    IdleCDOEpochVariant._getAARatio, IdleCDOEpochVariant._getStrategyApr,
    IdleCDOEpochVariant._setLimit,
    IdleCDOEpochVariant.setEpochParams,
    IdleCDOEpochVariant.setInstantWithdrawParams,
    IdleCDOEpochVariant.setKeyringParams,
    IdleCDOEpochVariant.setIsDepositDuringEpochDisabled,
    IdleCDOEpochVariant.setIsInterestMinted,
    IdleCDOEpochVariant.setIsProgrammableBorrower,
    IdleCDOEpochVariant.setBBDepositEnabled,
    IdleCDOEpochVariant.setIsAYSActive,
    IdleCDOEpochVariant.setGuardian,
    IdleCDOEpochVariant.setMinAprSplitAYS,
    IdleCDOEpochVariant.transferOwnership,
    IdleCDOEpochVariant.renounceOwnership,
    IdleCDOEpochVariant.owner,
    IdleCDOEpochVariant.paused,
    IdleCDOEpochVariant._checkOnlyOwner, IdleCDOEpochVariant._checkOnlyOwnerOrManager,
    IdleCDOEpochVariant._strategyManager, IdleCDOEpochVariant._checkOwner,
    IdleCDOEpochVariant._transferOwnership, IdleCDOEpochVariant.owner,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._checkNotAuthorized, IdleCDOEpochVariant._checkIs0,
    IdleCDOEpochVariant._checkAmountTooHigh, IdleCDOEpochVariant.paused,
    IdleCDOEpochVariant._msgSender, Contracts.emit]
  all_goals repeat' (first
    | (apply defaultWords_write; unfold DefaultWord; decide)
    | exact scalar_defaultWords_setAddr _ _
    | exact defaultWords_event
    | exact defaultWords_calls
    | exact defaultWords_view
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | apply_assumption
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | hoare_step)


theorem scalar_defaultWords_body_frame (e : EpochScalarEntry) : Hoare defaultWordsFrm e.body := by
  intro s v t hi h
  have hr : e.run s = .success () t := by
    rw [EpochScalarEntry.run_eq_forget]
    exact bindM_success.mpr ⟨v,t,h,by rfl⟩
  exact scalar_defaultWords_run_frame e _ _ _ hi hr

theorem scalar_preserves_DefaultStopped (e : EpochScalarEntry) {s t : ContractState} {v : e.resultType}
    (hi : DefaultStopped s) (h : e.body s = .success v t) : DefaultStopped t :=
  hi.transport ((scalar_defaultWords_body_frame e _ _ _ trivial h).1.own _ rfl)
    ((scalarEpochEntries_body_frame e _ _ _ trivial h).1 _ (Or.inl rfl))

theorem scalar_aux_nonvacuous : ∀ e ∈ ScalarEpochWitness.entries, ∃ (s t : ContractState) (v : e.resultType),
    DefaultStopped s ∧ defaultWordsFrm.I s ∧ epochWordsFrm.I s ∧
    Hoare defaultWordsFrm e.body ∧ Hoare epochWordsFrm e.body ∧
    Hoare defaultWordsFrm e.run ∧ e.run s = .success () t ∧
    e.body s = .success v t ∧ DefaultStopped t := by
  intro e he
  obtain ⟨t,ht⟩ := ScalarEpochWitness.entries_success e he
  have hr := ht
  rw [EpochScalarEntry.run_eq_forget] at ht
  obtain ⟨v,u,hbody,hpure⟩ := bindM_success.mp ht
  obtain ⟨-,rfl⟩ := pure_success.mp hpure
  have hi : DefaultStopped ScalarEpochWitness.before := DefaultStopped.of_stopped (by unfold EpochStopped; decide +kernel)
  exact ⟨ScalarEpochWitness.before,u,v,hi,trivial,trivial,scalar_defaultWords_body_frame e,scalarEpochEntries_body_frame e,
    scalar_defaultWords_run_frame e,hr,hbody,scalar_preserves_DefaultStopped e hi hbody⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
