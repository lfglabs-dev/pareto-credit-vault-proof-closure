import ParetoCreditVault.Audit.Verity.Source.InvariantEpochTrancheScope

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def RootDeploymentAddrKeep (n : Nat) : Prop :=
  n = IdleCDOEpochVariant.token.slot ∨ n = IdleCDOEpochVariant.strategy.slot ∨
  n = IdleCDOEpochVariant.strategyToken.slot ∨ n = IdleCDOEpochVariant.AATranche.slot ∨
  n = IdleCDOEpochVariant.BBTranche.slot

def cdoScalarWiringFrm : Frm where
  R := fun s t => PlainOnly s t ∧ (∀ n, RootDeploymentAddrKeep n → t.readAddrSlot n = s.readAddrSlot n) ∧
    t.thisAddress = s.thisAddress ∧
    t.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot ∧
    t.readSlot 0 = s.readSlot 0
  I := fun s => s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0
  refl := fun _ => ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ => rfl,rfl,rfl,rfl⟩
  trans := fun h1 h2 => ⟨plainFrm.trans h1.1 h2.1,fun n hn => (h2.2.1 n hn).trans (h1.2.1 n hn),
    h2.2.2.1.trans h1.2.2.1,h2.2.2.2.1.trans h1.2.2.2.1,h2.2.2.2.2.trans h1.2.2.2.2⟩

theorem cdoScalarWiring_step {s t : ContractState} (hi : cdoScalarWiringFrm.I s)
    (hr : cdoScalarWiringFrm.R s t) : cdoScalarWiringFrm.R s t ∧ cdoScalarWiringFrm.I t :=
  ⟨hr,hr.2.2.2.1.trans hi⟩

theorem cdoScalarWiring_writeSlot (n : Nat) (v : Uint256) (h0 : n ≠ 0)
    (hp : n ≠ IdleCDOEpochVariant.isProgrammableBorrower.slot ∨ v = 0) :
    ∀ s, cdoScalarWiringFrm.I s → cdoScalarWiringFrm.R s (s.writeSlot n v) ∧ cdoScalarWiringFrm.I (s.writeSlot n v) := by
  intro s hi
  apply cdoScalarWiring_step hi
  refine ⟨(plain_writeSlot n v s trivial).1,fun _ _ => rfl,rfl,?_,?_⟩
  · rcases hp with hp | rfl
    · simp [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,Ne.symm hp]
    · by_cases hp : n = IdleCDOEpochVariant.isProgrammableBorrower.slot
      · subst n
        simpa [ContractState.readSlot,ContractState.storage,ContractState.writeSlot] using hi.symm
      · simp [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,Ne.symm hp]
  · simp [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,Ne.symm h0]

theorem cdoScalarWiring_setAddr (f : StorageSlot Address) (v : Address)
    (hf : ¬ RootDeploymentAddrKeep f.slot) : Hoare cdoScalarWiringFrm (setStorageAddr f v) := by
  intro s u t hi h
  obtain rfl := setStorageAddr_inv h
  apply cdoScalarWiring_step hi
  refine ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,?_,rfl,rfl,rfl⟩
  intro n hn
  have hne : n ≠ f.slot := by intro he; subst n; exact hf hn
  simp [ContractState.readAddrSlot,ContractState.storageAddr,ContractState.writeAddrSlot,hne]

theorem cdoScalarWiring_event : ∀ s e, cdoScalarWiringFrm.I s →
    cdoScalarWiringFrm.R s (withEvent s e) ∧ cdoScalarWiringFrm.I (withEvent s e) :=
  fun s _ hi => cdoScalarWiring_step hi (cdoScalarWiringFrm.refl s)

theorem cdoScalarWiring_view : ∀ s t, cdoScalarWiringFrm.I s →
    cdoScalarWiringFrm.R s (viewRet s t) ∧ cdoScalarWiringFrm.I (viewRet s t) :=
  fun s _ hi => cdoScalarWiring_step hi (cdoScalarWiringFrm.refl s)

theorem cdoScalarWiring_withCallsRd : ∀ s c rd, cdoScalarWiringFrm.I s →
    cdoScalarWiringFrm.R s (withCallsRd s c rd) ∧ cdoScalarWiringFrm.I (withCallsRd s c rd) :=
  fun s _ _ hi => cdoScalarWiring_step hi (cdoScalarWiringFrm.refl s)

def EpochScalarEntry.WiringScope (e : EpochScalarEntry) : Prop :=
  match e with | .programmable b => b = false | _ => True

instance (e : EpochScalarEntry) : Decidable e.WiringScope := by
  cases e <;> unfold EpochScalarEntry.WiringScope <;> infer_instance

theorem scalarEpochWiring_frame (entry : EpochScalarEntry) (hs : entry.WiringScope) :
    Hoare cdoScalarWiringFrm entry.run := by
  cases entry <;> simp -zeta only [EpochScalarEntry.run]
  all_goals simp only [EpochScalarEntry.WiringScope] at hs
  all_goals try subst hs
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
    IdleCDOEpochVariant._msgSender, Contracts.emit,Bool.false_eq_true,if_false,if_true]
  all_goals repeat' (first
    | (apply cdoScalarWiring_writeSlot; (on_goal 1 => decide); (first | exact Or.inl (by decide) | exact Or.inr (by rfl)))
    | exact cdoScalarWiring_setAddr _ _ (by unfold RootDeploymentAddrKeep; decide)
    | exact cdoScalarWiring_event
    | exact cdoScalarWiring_withCallsRd
    | exact cdoScalarWiring_view
    | exact hoare_mulI _ _ _
    | exact hoare_divI _ _ _
    | apply_assumption
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | hoare_step)

theorem scalarEpochWiring_body_frame (e : EpochScalarEntry) (hs : e.WiringScope) :
    Hoare cdoScalarWiringFrm e.body := by
  intro s v t hi h
  have hr : e.run s = .success () t := by
    rw [EpochScalarEntry.run_eq_forget]
    exact bindM_success.mpr ⟨v,t,h,by rfl⟩
  exact scalarEpochWiring_frame e hs s () t hi hr

theorem cdoScalarWiring_deployment {s t : ContractState} (hr : cdoScalarWiringFrm.R s t)
    (hw : DeploymentWiring s) : DeploymentWiring t := by
  have ha := hr.2.1
  have hthis := hr.2.2.1
  have hs : strategyOf t = strategyOf s := ha _ (Or.inr (Or.inl rfl))
  have ht : tokenOf t = tokenOf s := ha _ (Or.inl rfl)
  have hst : t.readAddrSlot IdleCDOEpochVariant.strategyToken.slot =
      s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot := ha _ (Or.inr (Or.inr (Or.inl rfl)))
  have haa : aaOf t = aaOf s := ha _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hbb : bbOf t = bbOf s := ha _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hm (x : Address) (n : Nat) : parkedAddr t x n = parkedAddr s x n :=
    congrArg wordToAddress (hr.1.2 x.toNat (.addr n))
  have hw' : CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) t := by
    refine ⟨hs.trans hw.cdo.strat_eq,hst.trans hw.cdo.stratTok_eq,
      ht.trans hw.cdo.tok_eq,haa.trans hw.cdo.aa_eq,hbb.trans hw.cdo.bb_eq,?_,?_,?_,?_,
      hw.cdo.strat_ne_tok,?_,(hm _ _).trans hw.cdo.strat_tok,hw.cdo.aa_ne_bb⟩
    · simpa only [hthis] using hw.cdo.ne_strat
    · simpa only [hthis] using hw.cdo.ne_tok
    · simpa only [hthis] using hw.cdo.ne_aa
    · simpa only [hthis] using hw.cdo.ne_bb
    · change parkedAddr t (strategyOf s) IdleCreditVault.idleCDO.slot = t.thisAddress
      rw [hthis]
      exact (hm _ _).trans hw.cdo.strat_cdo
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [hs,ht,haa,hbb] using hw'
  · simpa only [hs,ht] using (hm _ _).trans hw.strategy_token
  · simpa only [haa,hthis] using (hm _ _).trans hw.aa_minter
  · simpa only [hbb,hthis] using (hm _ _).trans hw.bb_minter
  · exact hr.2.2.2.1.trans hw.programmable_zero
  · simpa only [hs,ht,haa,hbb] using hw.tranche_fresh

theorem scalarEpoch_preserves_epoch_scope (e : EpochScalarEntry)
    {s t : ContractState} {v : e.resultType} (hs : e.WiringScope)
    (hw : DeploymentWiring s) (hi : RunningEndDate s) (h : e.body s = .success v t) :
    DeploymentWiring t ∧ RunningEndDate t ∧ t.readSlot 0 = s.readSlot 0 := by
  have hf := (scalarEpochWiring_body_frame e hs s v t hw.programmable_zero h).1
  exact ⟨cdoScalarWiring_deployment hf hw,
    scalarEpochEntries_body_preserves_RunningEndDate e hi h,hf.2.2.2.2⟩

theorem scalarEpoch_scope_nonvacuous : ∀ e ∈ ScalarEpochWitness.entries,
    ∃ (s t : ContractState) (v : e.resultType),
    e.WiringScope ∧ DeploymentWiring s ∧ RunningEndDate s ∧ cdoScalarWiringFrm.I s ∧
    Hoare cdoScalarWiringFrm e.body ∧ e.body s = .success v t ∧
    DeploymentWiring t ∧ RunningEndDate t ∧ t.readSlot 0 = s.readSlot 0 := by
  have hok : ScalarEpochWitness.entries.all (fun e =>
      okB (e.body.run ScalarEpochWitness.before)) = true := by decide +kernel
  have hscope : ScalarEpochWitness.entries.all (fun e => decide e.WiringScope) = true := by decide +kernel
  intro e he
  obtain ⟨v,t,hr⟩ := ok_of_okB (List.all_eq_true.mp hok e he)
  have h := run_success_iff.mp hr
  have hs : e.WiringScope := of_decide_eq_true (List.all_eq_true.mp hscope e he)
  have hw : DeploymentWiring ScalarEpochWitness.before := EpochEndWitness.before_wiring
  have hi := ScalarEpochWitness.before_RunningEndDate
  exact ⟨ScalarEpochWitness.before,t,v,hs,hw,hi,hw.programmable_zero,
    scalarEpochWiring_body_frame e hs,h,scalarEpoch_preserves_epoch_scope e hs hw hi h⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
