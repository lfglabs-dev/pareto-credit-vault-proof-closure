import ParetoCreditVault.Audit.Verity.Source.InvRequestBBBranchWitness
import ParetoCreditVault.Audit.Verity.Source.KeyringBridgeInvariant
import ParetoCreditVault.Audit.Verity.Source.KeyringBridgeConfig
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvRequestKeyring
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem cdo_requestWithdraw_preserves_phaseLoss {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts) (hi : ClosureInvD s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    DefaultPhaseFrame s t ∧ DefaultPhase t ∧ LossPriceEpochs t := by
  have hf := Keyring.cdo_requestWithdraw_frame ctx allowed fails href hi.1.1.1.1.deployment.cdo h
  have hst : strategyOf t = strategyOf s := by
    have ha := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 212) (by trivial)
    exact congrArg wordToAddress (hf _ ha.1 ha.2.1 ha.2.2)
  have hns := natne hi.1.1.1.1.deployment.cdo.ne_strat.symm
  have hs (n : Nat) (hp : n = 216 ∨ n = 224 ∨ n = 225) :
      t.storageWords (.contractSlot (strategyOf t).toNat n) =
        s.storageWords (.contractSlot (strategyOf s).toNat n) := by
    rw [hst]
    apply hf _ (by simp [OwnAlias,hns]) (by simp [WfKey])
    rcases hp with rfl | rfl | rfl <;> simp [RequestW,AccW,SkimW,BurnW,StratReqW]
  have hm (e : Uint256) : t.storageWords (.scoped (strategyOf t).toNat (.mapUint 230 e)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapUint 230 e)) := by
    rw [hst]
    exact hf _ (by simp [OwnAlias,hns]) (by simp [WfKey,StorageKey.isPlainNonSlot])
      (by simp [RequestW,AccW,SkimW,BurnW,StratReqW])
  have hc (n : Nat) (hp : n = IdleCDOEpochVariant.defaulted.slot ∨
      n = IdleCDOEpochVariant.isEpochRunning.slot ∨ n = IdleCDOEpochVariant.epochEndDate.slot) :
      t.readSlot n = s.readSlot n := by
    apply hf _ (by simp [OwnAlias]) (by simp [WfKey])
    rcases hp with rfl | rfl | rfl <;>
      simp [RequestW,AccW,SkimW,BurnW,StratReqW,IdleCDOEpochVariant.defaulted,
        IdleCDOEpochVariant.isEpochRunning,IdleCDOEpochVariant.epochEndDate] <;> decide +kernel
  have hp : DefaultPhaseFrame s t :=
    ⟨by simp only [recoveryFinalized,hs 225 (Or.inr (Or.inr rfl))],
      hs 216 (Or.inl rfl),hs 224 (Or.inr (Or.inl rfl)),hc _ (Or.inl rfl),
      hc _ (Or.inr (Or.inl rfl)),hc _ (Or.inr (Or.inr rfl))⟩
  exact ⟨hp,hi.1.2.transport hp,lossPriceEpochs_transport hi.2 hm
    (by rw [hs 216 (Or.inl rfl)])⟩

theorem cdo_requestWithdraw_preserves_RunningPaused {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts) (hi : ClosureInvD s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) : RunningPaused t := by
  have hp := (cdo_requestWithdraw_preserves_phaseLoss href allowed fails hi h).1
  have hj := (KeyringBridge.cdo_requestWithdraw_success ctx allowed fails href hi.1.1.1.1.deployment.cdo h).2.2.2.1
  intro hr
  have hs := hi.1.1.1.2.running_paused (by rw [← hp.running]; exact hr)
  have ht := requestWithdrawState_preserves_paused_nonzero tr amount hi.1.1.1.1.deployment.cdo hs
  have he := congrFun hj.sw (.slot pausedSlot)
  change t.storageWords (.slot pausedSlot) ≠ 0
  rw [he]
  exact ht

theorem cdo_requestWithdraw_preserves_tranches_distinct {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts) (hi : ClosureInvD s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) : aaOf t ≠ bbOf t := by
  have hf := Keyring.cdo_requestWithdraw_frame ctx allowed fails href hi.1.1.1.1.deployment.cdo h
  have ha : aaOf t = aaOf s := by
    have hk := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 214) (by trivial)
    exact congrArg wordToAddress (hf _ hk.1 hk.2.1 hk.2.2)
  have hb : bbOf t = bbOf s := by
    have hk := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 215) (by trivial)
    exact congrArg wordToAddress (hf _ hk.1 hk.2.1 hk.2.2)
  rw [ha,hb]
  exact hi.1.1.1.2.tranches_distinct

/-- Configuring a live keyring changes no observation of the exact candidate. -/
theorem config_ClosureInvD {s : ContractState} (hi : ClosureInvD s) :
    ClosureInvD (Keyring.Witness.withKeyring s) := by
  have ho := KeyringBridge.config_InvD hi.1.1.1
  have ht : TrancheConsistency (Keyring.Witness.withKeyring s) := by
    constructor
    · constructor
      · simpa using hi.1.1.2.aa.balances_le_supply
      · exact ((Keyring.Witness.withKeyring s).storageWords (.contractSlot (aaOf (Keyring.Witness.withKeyring s)).toNat 2)).isLt
    · constructor
      · simpa using hi.1.1.2.bb.balances_le_supply
      · exact ((Keyring.Witness.withKeyring s).storageWords (.contractSlot (bbOf (Keyring.Witness.withKeyring s)).toNat 2)).isLt
  have hp : DefaultPhaseFrame s (Keyring.Witness.withKeyring s) := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simp [recoveryFinalized]
    · simp
    · simp
    · exact KeyringBridge.config_readSlot s _ (by decide +kernel)
    · exact KeyringBridge.config_readSlot s _ (by decide +kernel)
    · exact KeyringBridge.config_readSlot s _ (by decide +kernel)
  refine ⟨⟨⟨ho,ht⟩,hi.1.2.transport hp⟩,?_⟩
  simpa [LossPriceEpochs] using hi.2

/-- A live-keyring, nonzero public request exercises all phase theorem premises. -/
theorem phase_nonvacuous : ∃ s t v, ClosureInvD s ∧
    RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoDoesNotRequestItself s ∧ s.readAddrSlot keyringSlot ≠ 0 ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧ v ≠ 0 ∧
    IdleCDOEpochVariantKeyring.requestWithdraw
      (Keyring.context Steps.Witness.ctx (fun _ _ => true) (fun _ _ => false))
      1000000000000000000 (aaOf s) s = .success v t ∧
    DefaultPhaseFrame s t ∧ DefaultPhase t ∧ LossPriceEpochs t ∧
    RunningPaused t ∧ aaOf t ≠ bbOf t := by
  let s := Keyring.Witness.withKeyring InvRequestWitness.before
  have hi : ClosureInvD s := config_ClosureInvD InvRequestWitness.before_ClosureInvD
  have href : RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) := by
    have hc : s.thisAddress = Steps.Witness.cdo := by decide +kernel
    have hs : strategyOf s = Steps.Witness.strat := by decide +kernel
    have ht : tokenOf s = Steps.Witness.tok := by decide +kernel
    rw [hc,hs,ht]; exact Steps.pareto_refines _ _ _
  have hok : Steps.Witness.okB ((IdleCDOEpochVariantKeyring.requestWithdraw
      (Keyring.context Steps.Witness.ctx (fun _ _ => true) (fun _ _ => false))
      1000000000000000000 (aaOf s)).run s) = true := by decide +kernel
  obtain ⟨v,t,hr⟩ := Steps.Witness.ok_of_okB hok
  have h := run_success_iff.mp hr
  have hv : (match (IdleCDOEpochVariantKeyring.requestWithdraw
      (Keyring.context Steps.Witness.ctx (fun _ _ => true) (fun _ _ => false))
      1000000000000000000 (aaOf s)).run s with
      | .success a _ => a | .revert _ _ => 0) ≠ 0 := by decide +kernel
  rw [hr] at hv
  dsimp only at hv
  obtain ⟨hp,hd,hl⟩ := cdo_requestWithdraw_preserves_phaseLoss href
    (fun _ _ => true) (fun _ _ => false) hi h
  refine ⟨s,t,v,hi,href,?_,?_,by decide +kernel,hv,h,hp,hd,hl,
    cdo_requestWithdraw_preserves_RunningPaused href (fun _ _ => true) (fun _ _ => false) hi h,
    cdo_requestWithdraw_preserves_tranches_distinct href (fun _ _ => true) (fun _ _ => false) hi h⟩
  · unfold CdoDoesNotRequestItself; decide +kernel
  · decide +kernel
end ParetoCreditVault.Audit.Verity.Source.Invariant.InvRequestKeyring
