import ParetoCreditVault.Audit.Verity.Source.InvariantEpochLegacyDeposit
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochLegacyDuring
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochLegacyRequest
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochKeyringAuxiliary
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.LegacyFinancial
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
theorem epochDepositAA_preserves_deployment {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256}
    (hi : DeploymentWiring s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) : DeploymentWiring t := by
  have hj := (LegacyKeyring.epochDepositAA_success ctx href hi.cdo h).2.2
  apply deployment_of_keep hi ((epochDepositState_keep amount hi.cdo hi.cdo.ne_aa).of_jrnl hj)
  exact LegacyKeyring.epochDepositAA_frame ctx href hi.cdo h
    (.slot IdleCDOEpochVariant.isProgrammableBorrower.slot)
    (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.EpochDepositW, Steps.DepositW, Steps.AccW, Steps.SkimW]; decide)

theorem epochDepositBB_preserves_deployment {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256}
    (hi : DeploymentWiring s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) : DeploymentWiring t := by
  have hj := (LegacyKeyring.epochDepositBB_success ctx href hi.cdo h).2.2.2
  apply deployment_of_keep hi ((epochDepositState_keep amount hi.cdo hi.cdo.ne_bb).of_jrnl hj)
  exact LegacyKeyring.epochDepositBB_frame ctx href hi.cdo h
    (.slot IdleCDOEpochVariant.isProgrammableBorrower.slot)
    (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.EpochDepositW, Steps.DepositW, Steps.AccW, Steps.SkimW]; decide)

theorem depositDuringEpoch_preserves_deployment {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256} {tr : Address}
    (hi : DeploymentWiring s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) :
    DeploymentWiring t := by
  obtain ⟨htr, -, -, -, hj⟩ := LegacyKeyring.depositDuringEpoch_success ctx href hi.cdo h
  have hne : s.thisAddress ≠ tr := by
    rcases htr with e | e
    · rw [e]; exact hi.cdo.ne_aa
    · rw [e]; exact hi.cdo.ne_bb
  have hk := (ddState_keep amount hi.cdo hne).of_jrnl hj
  apply deployment_of_keep hi hk
  exact LegacyKeyring.depositDuringEpoch_frame ctx href hi.cdo h
    (.slot IdleCDOEpochVariant.isProgrammableBorrower.slot)
    (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.DdW, Steps.DdW1, Steps.AccW, Steps.SkimW]; decide)

theorem cdo_requestWithdraw_preserves_deployment {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256} {tr : Address}
    (hi : DeploymentWiring s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : DeploymentWiring t := by
  have hj := (LegacyKeyring.cdo_requestWithdraw_success ctx href hi.cdo h).2.2.2.1
  have hframe := LegacyKeyring.cdo_requestWithdraw_frame ctx href hi.cdo h
  have hc := requestWithdrawState_this_sender (tr := tr) hi.cdo amount
  have hk : Steps.AddrKeep s t := by
    constructor
    · rw [hj]; exact hc.1
    · rw [hj]; exact hc.2
    · intro k hka
      obtain ⟨ha, hf, hn⟩ := addrKey_request_frame s (strategyOf s) (tokenOf s) tr k hka
      exact hframe k ha hf hn
  apply deployment_of_keep hi hk
  exact hframe (.slot IdleCDOEpochVariant.isProgrammableBorrower.slot)
    (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.RequestW, Steps.AccW, Steps.SkimW, Steps.BurnW, Steps.StratReqW]; decide)


theorem depositAA_protected_word (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (n : Nat)
    {s t : ContractState} {v : Uint256}
    (hn : n = 0 ∨ n = pbSlot ∨ n = IdleCDOEpochVariant.defaulted.slot ∨
      n = IdleCDOEpochVariant.isEpochRunning.slot ∨ n = IdleCDOEpochVariant.epochEndDate.slot)
    (hw : DeploymentWiring s) (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) : t.readSlot n = s.readSlot n := by
  apply LegacyKeyring.epochDepositAA_frame ctx href hw.cdo h (.slot n) (by simp [OwnAlias]) (by trivial)
  rcases hn with rfl | rfl | rfl | rfl | rfl
  all_goals simp [EpochDepositW,DepositW,AccW,SkimW,IdleCDOEpochVariant.defaulted,IdleCDOEpochVariant.isEpochRunning,IdleCDOEpochVariant.epochEndDate,
      pbSlot,pausedSlot,trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot,allowBBWithdrawRequestSlot,
      latestHarvestBlockSlot,expectedEpochInterestSlot,pendingWithdrawFeesSlot,adjustmentSlot] <;> decide +kernel

theorem depositAA_strategy_version (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    {s t : ContractState} {v : Uint256} (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) : strategyInitializedWord t = strategyInitializedWord s := by
  have hf := LegacyKeyring.epochDepositAA_frame ctx href hw.cdo h
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hf (.addr IdleCDOEpochVariant.strategy.slot)
    (by simp [OwnAlias]) (by trivial) (by simp [EpochDepositW,DepositW,AccW,SkimW]))
  unfold strategyInitializedWord
  rw [hs]
  exact hf (.contractSlot (strategyOf s).toNat 0)
    (by simp [OwnAlias,natne hw.cdo.ne_strat.symm]) (by simp [WfKey])
    (by simp [EpochDepositW,DepositW,AccW,SkimW])

theorem depositBB_protected_word (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (n : Nat)
    {s t : ContractState} {v : Uint256}
    (hn : n = 0 ∨ n = pbSlot ∨ n = IdleCDOEpochVariant.defaulted.slot ∨
      n = IdleCDOEpochVariant.isEpochRunning.slot ∨ n = IdleCDOEpochVariant.epochEndDate.slot)
    (hw : DeploymentWiring s) (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) : t.readSlot n = s.readSlot n := by
  apply LegacyKeyring.epochDepositBB_frame ctx href hw.cdo h (.slot n) (by simp [OwnAlias]) (by trivial)
  rcases hn with rfl | rfl | rfl | rfl | rfl
  all_goals simp [EpochDepositW,DepositW,AccW,SkimW,IdleCDOEpochVariant.defaulted,IdleCDOEpochVariant.isEpochRunning,IdleCDOEpochVariant.epochEndDate,
      pbSlot,pausedSlot,trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot,allowBBWithdrawRequestSlot,
      latestHarvestBlockSlot,expectedEpochInterestSlot,pendingWithdrawFeesSlot,adjustmentSlot] <;> decide +kernel

theorem depositBB_strategy_version (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    {s t : ContractState} {v : Uint256} (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) : strategyInitializedWord t = strategyInitializedWord s := by
  have hf := LegacyKeyring.epochDepositBB_frame ctx href hw.cdo h
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hf (.addr IdleCDOEpochVariant.strategy.slot)
    (by simp [OwnAlias]) (by trivial) (by simp [EpochDepositW,DepositW,AccW,SkimW]))
  unfold strategyInitializedWord
  rw [hs]
  exact hf (.contractSlot (strategyOf s).toNat 0)
    (by simp [OwnAlias,natne hw.cdo.ne_strat.symm]) (by simp [WfKey])
    (by simp [EpochDepositW,DepositW,AccW,SkimW])

theorem depositDuringEpoch_protected_word (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (tr : Address) (n : Nat)
    {s t : ContractState} {v : Uint256}
    (hn : n = 0 ∨ n = pbSlot ∨ n = IdleCDOEpochVariant.defaulted.slot ∨
      n = IdleCDOEpochVariant.isEpochRunning.slot ∨ n = IdleCDOEpochVariant.epochEndDate.slot)
    (hw : DeploymentWiring s) (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) : t.readSlot n = s.readSlot n := by
  apply LegacyKeyring.depositDuringEpoch_frame ctx href hw.cdo h (.slot n) (by simp [OwnAlias]) (by trivial)
  rcases hn with rfl | rfl | rfl | rfl | rfl
  all_goals simp [DdW,DdW1,AccW,SkimW,IdleCDOEpochVariant.defaulted,IdleCDOEpochVariant.isEpochRunning,IdleCDOEpochVariant.epochEndDate,
      pbSlot,pausedSlot,trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot,allowBBWithdrawRequestSlot,
      latestHarvestBlockSlot,expectedEpochInterestSlot,pendingWithdrawFeesSlot,adjustmentSlot] <;> decide +kernel

theorem depositDuringEpoch_strategy_version (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (tr : Address)
    {s t : ContractState} {v : Uint256} (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) : strategyInitializedWord t = strategyInitializedWord s := by
  have hf := LegacyKeyring.depositDuringEpoch_frame ctx href hw.cdo h
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hf (.addr IdleCDOEpochVariant.strategy.slot)
    (by simp [OwnAlias]) (by trivial) (by simp [DdW,DdW1,AccW,SkimW]))
  unfold strategyInitializedWord
  rw [hs]
  exact hf (.contractSlot (strategyOf s).toNat 0)
    (by simp [OwnAlias,natne hw.cdo.ne_strat.symm]) (by simp [WfKey])
    (by simp [DdW,DdW1,AccW,SkimW])

theorem requestWithdraw_protected_word (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (tr : Address) (n : Nat)
    {s t : ContractState} {v : Uint256}
    (hn : n = 0 ∨ n = pbSlot ∨ n = IdleCDOEpochVariant.defaulted.slot ∨
      n = IdleCDOEpochVariant.isEpochRunning.slot ∨ n = IdleCDOEpochVariant.epochEndDate.slot)
    (hw : DeploymentWiring s) (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : t.readSlot n = s.readSlot n := by
  apply LegacyKeyring.cdo_requestWithdraw_frame ctx href hw.cdo h (.slot n) (by simp [OwnAlias]) (by trivial)
  rcases hn with rfl | rfl | rfl | rfl | rfl
  all_goals simp [RequestW,AccW,SkimW,BurnW,StratReqW,IdleCDOEpochVariant.defaulted,IdleCDOEpochVariant.isEpochRunning,IdleCDOEpochVariant.epochEndDate,
      pbSlot,pausedSlot,trancheAPRSplitRatioSlot,priceAASlot,priceBBSlot,lastNAVAASlot,lastNAVBBSlot,
      unclaimedFeesSlot,skipDefaultCheckSlot,allowBBWithdrawRequestSlot,
      latestHarvestBlockSlot,expectedEpochInterestSlot,pendingWithdrawFeesSlot,adjustmentSlot] <;> decide +kernel

theorem requestWithdraw_strategy_version (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (tr : Address)
    {s t : ContractState} {v : Uint256} (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : strategyInitializedWord t = strategyInitializedWord s := by
  have hf := LegacyKeyring.cdo_requestWithdraw_frame ctx href hw.cdo h
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hf (.addr IdleCDOEpochVariant.strategy.slot)
    (by simp [OwnAlias]) (by trivial) (by simp [RequestW,AccW,SkimW,BurnW,StratReqW]))
  unfold strategyInitializedWord
  rw [hs]
  exact hf (.contractSlot (strategyOf s).toNat 0)
    (by simp [OwnAlias,natne hw.cdo.ne_strat.symm]) (by simp [WfKey])
    (by simp [RequestW,AccW,SkimW,BurnW,StratReqW])


theorem depositAA_scope_aux (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    {s t : ContractState} {v : Uint256} (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : RunningEndDate s) (hd : DefaultStopped s)
    (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) :
    DeploymentWiring t ∧ RunningEndDate t ∧ DefaultStopped t ∧
    t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  have hf := depositAA_protected_word ctx amount (s := s) (t := t) (v := v)
  have hr := hf _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hw href h
  have he := hf _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hw href h
  have hdf := hf _ (Or.inr (Or.inr (Or.inl rfl))) hw href h
  exact ⟨epochDepositAA_preserves_deployment hw href h,hi.transport hr he,hd.transport hdf hr,
    hf _ (Or.inl rfl) hw href h,depositAA_strategy_version ctx amount hw href h⟩

theorem depositBB_scope_aux (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    {s t : ContractState} {v : Uint256} (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : RunningEndDate s) (hd : DefaultStopped s)
    (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) :
    DeploymentWiring t ∧ RunningEndDate t ∧ DefaultStopped t ∧
    t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  have hf := depositBB_protected_word ctx amount (s := s) (t := t) (v := v)
  have hr := hf _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hw href h
  have he := hf _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hw href h
  have hdf := hf _ (Or.inr (Or.inr (Or.inl rfl))) hw href h
  exact ⟨epochDepositBB_preserves_deployment hw href h,hi.transport hr he,hd.transport hdf hr,
    hf _ (Or.inl rfl) hw href h,depositBB_strategy_version ctx amount hw href h⟩

theorem depositDuringEpoch_scope_aux (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (tr : Address)
    {s t : ContractState} {v : Uint256} (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : RunningEndDate s) (hd : DefaultStopped s)
    (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) :
    DeploymentWiring t ∧ RunningEndDate t ∧ DefaultStopped t ∧
    t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  have hf := depositDuringEpoch_protected_word ctx amount tr (s := s) (t := t) (v := v)
  have hr := hf _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hw href h
  have he := hf _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hw href h
  have hdf := hf _ (Or.inr (Or.inr (Or.inl rfl))) hw href h
  exact ⟨depositDuringEpoch_preserves_deployment hw href h,hi.transport hr he,hd.transport hdf hr,
    hf _ (Or.inl rfl) hw href h,depositDuringEpoch_strategy_version ctx amount tr hw href h⟩

theorem requestWithdraw_scope_aux (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (tr : Address)
    {s t : ContractState} {v : Uint256} (hw : DeploymentWiring s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : RunningEndDate s) (hd : DefaultStopped s)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    DeploymentWiring t ∧ RunningEndDate t ∧ DefaultStopped t ∧
    t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  have hf := requestWithdraw_protected_word ctx amount tr (s := s) (t := t) (v := v)
  have hr := hf _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hw href h
  have he := hf _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hw href h
  have hdf := hf _ (Or.inr (Or.inr (Or.inl rfl))) hw href h
  exact ⟨cdo_requestWithdraw_preserves_deployment hw href h,hi.transport hr he,hd.transport hdf hr,
    hf _ (Or.inl rfl) hw href h,requestWithdraw_strategy_version ctx amount tr hw href h⟩

def body (e : EpochKeyring.Entry) : Contract Uint256 :=
  match e with
  | .aa => IdleCDOEpochVariant.depositAA Steps.Witness.ctx 1000000
  | .bb => IdleCDOEpochVariant.depositBB Steps.Witness.ctx 1000000
  | .during => IdleCDOEpochVariant.depositDuringEpoch Steps.Witness.ctx 1000000 Steps.Witness.aa
  | .request => IdleCDOEpochVariant.requestWithdraw Steps.Witness.ctx 1000000000000000000 Steps.Witness.aa

theorem entry_scope_aux (e : EpochKeyring.Entry) {s t : ContractState} {v : Uint256}
    (hw : DeploymentWiring s)
    (href : RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : RunningEndDate s) (hd : DefaultStopped s) (h : body e s = .success v t) :
    DeploymentWiring t ∧ RunningEndDate t ∧ DefaultStopped t ∧
    t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  cases e
  · exact depositAA_scope_aux _ _ hw href hi hd h
  · exact depositBB_scope_aux _ _ hw href hi hd h
  · exact depositDuringEpoch_scope_aux _ _ _ hw href hi hd h
  · exact requestWithdraw_scope_aux _ _ _ hw href hi hd h

theorem source_entries_nonvacuous (e : EpochKeyring.Entry) : ∃ s t v,
    DeploymentWiring s ∧ RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    RunningEndDate s ∧ DefaultStopped s ∧ s.readAddrSlot keyringSlot ≠ 0 ∧
    body e s = .success v t ∧ DeploymentWiring t ∧ RunningEndDate t ∧ DefaultStopped t ∧
    t.readSlot 0 = s.readSlot 0 ∧ strategyInitializedWord t = strategyInitializedWord s := by
  have hok : Steps.Witness.okB ((body e).run e.before) = true := by cases e <;> decide +kernel
  obtain ⟨v,t,hr⟩ := Steps.Witness.ok_of_okB hok
  have h := run_success_iff.mp hr
  have hk : e.before.readAddrSlot keyringSlot ≠ 0 := by cases e <;> decide +kernel
  exact ⟨e.before,t,v,EpochKeyring.entry_wiring e,EpochKeyring.entry_refines e,
    EpochKeyring.entry_clause e,EpochKeyring.entry_aux e,hk,h,
    entry_scope_aux e (EpochKeyring.entry_wiring e) (EpochKeyring.entry_refines e)
      (EpochKeyring.entry_clause e) (EpochKeyring.entry_aux e) h⟩

theorem static_source_nonvacuous : ∃ s q t v u,
    s.readAddrSlot keyringSlot ≠ 0 ∧
    IdleCDOEpochVariant._keyringCheckCredential Keyring.Witness.key 18 Steps.Witness.user s = .success v q ∧
    IdleCDOEpochVariant.isWalletAllowed Steps.Witness.user s = .success u t ∧ Frame s q ∧ Frame s t := by
  let s := EpochKeyring.Entry.aa.before
  have hc : Steps.Witness.okB ((IdleCDOEpochVariant._keyringCheckCredential Keyring.Witness.key 18 Steps.Witness.user).run s) = true := by decide +kernel
  have hw : Steps.Witness.okB ((IdleCDOEpochVariant.isWalletAllowed Steps.Witness.user).run s) = true := by decide +kernel
  obtain ⟨v,q,hrc⟩ := Steps.Witness.ok_of_okB hc
  obtain ⟨u,t,hrw⟩ := Steps.Witness.ok_of_okB hw
  have h0 := run_success_iff.mp hrc
  have h1 := run_success_iff.mp hrw
  exact ⟨s,q,t,v,u,by decide +kernel,h0,h1,LegacyKeyring.credential_frame _ _ _ h0,LegacyKeyring.wallet_frame _ h1⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant.LegacyFinancial
