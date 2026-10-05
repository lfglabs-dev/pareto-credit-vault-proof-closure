import ParetoCreditVault.Audit.Verity.Source.InvRequestExclusions

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem cdo_requestWithdraw_preserves_phaseLoss {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0) (hi : ClosureInvD s)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
    DefaultPhaseFrame s t ∧ DefaultPhase t ∧ LossPriceEpochs t := by
  have hf := cdo_requestWithdraw_frame href hi.1.1.1.1.deployment.cdo hkey h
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

end ParetoCreditVault.Audit.Verity.Source.Invariant
