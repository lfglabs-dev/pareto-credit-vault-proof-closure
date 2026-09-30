import ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossNormal
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.Steps
set_option maxHeartbeats 1000000 in
theorem stopS0_interest0_factor (ctx : Contracts.ExecutableCallContext) (apr loss : Uint256) :
    stopS0 ctx apr 0 loss = (stopNormalEntry >>= fun strat => stopS1 ctx apr 0 loss false strat) := by
  have hz : ((0 : Uint256) == 1) = false := by decide
  have hg : ¬ (0 : Uint256) > 1 := by decide
  simp only [stopS0, stopNormalEntry, hz, hg, Bool.false_eq_true, if_false, pure_bind_c,
    bind_assoc_c, ite_bind_c]

set_option maxHeartbeats 1000000 in
theorem stopS1_interest0_factor (ctx : Contracts.ExecutableCallContext) (apr loss : Uint256) (strat : Address) :
    stopS1 ctx apr 0 loss false strat =
      (stopNormalPreparation ctx strat >>= fun p =>
        stopS2 ctx apr loss false strat p.interest p.pendingFees p.expected 0 p.expected p.minted
          (if p.minted = true then 0 else p.expected) p.pending PUnit.unit) := by
  simp only [stopS1, stopNormalPreparation, IdleCDOEpochVariant._beforeStopEpoch,
    Bool.false_eq_true, if_false, pure_bind_c, bind_assoc_c, beq_self_eq_true, Bool.and_true]
  congr 1
  funext skimmed
  congr 1
  funext interest
  congr 1
  funext prepared
  rcases prepared with ⟨expected, fees⟩
  congr 1
  funext pending
  congr 1
  funext minted
  by_cases hm : (minted != 0) = true
  · simp [hm]
  · simp [hm]


def interest0Accrual (ctx : Contracts.ExecutableCallContext) (strat : Address)
    (loss gross pendingFees : Uint256) : Contract (Uint256 × Uint256) := do
  IdleCDOEpochVariant._accrueManagementFee ctx
  setStorage IdleCDOEpochVariant.expectedEpochInterest gross
  setStorage IdleCDOEpochVariant.pendingWithdrawFees pendingFees
  IdleCDOEpochVariant._strategyPreviewLossAdjustedWithdrawFunds ctx strat loss

theorem stopS2_interest0_factor (ctx : Contracts.ExecutableCallContext) (apr loss : Uint256)
    (strat : Address) (pendingFees expected borrowed gross amount pending : Uint256) (mint : Bool) :
    stopS2 ctx apr loss false strat 0 pendingFees expected borrowed gross mint amount pending PUnit.unit =
      (interest0Accrual ctx strat loss gross pendingFees >>= fun p =>
        stopS3 ctx apr false strat pendingFees expected borrowed gross mint amount p.1 p.2) := by
  have hz : decide ((0 : Uint256) > 1) = false := by decide
  simp only [stopS2, interest0Accrual, hz, Bool.and_false, Bool.false_eq_true, if_false,
    pure_bind_c, bind_assoc_c]
set_option maxHeartbeats 1000000 in
theorem stopS3_interest0_of_pull {ctx : Contracts.ExecutableCallContext}
    {apr pendingFees expected borrowed gross amount pending loss : Uint256} {strat : Address} {mint : Bool}
    {s u t : ContractState}
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (hp : stopNormalPull ctx amount pending s = .success () u)
    (h5 : stopS5 ctx apr false strat pendingFees expected borrowed gross mint pending loss 0 u = .success () t) :
    stopS3 ctx apr false strat pendingFees expected borrowed gross mint amount pending loss s = .success () t := by
  unfold stopNormalPull at hp
  obtain ⟨toPull, s1, hadd, hcall⟩ := bindM_success.mp hp
  have hs1 := (addU_success.mp hadd).2
  subst s1
  unfold stopS3
  apply bindM_success.mpr
  refine ⟨0, s, ?_, ?_⟩
  · change ContractResult.success (s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot) s = _
    rw [hpb]
  · simp only [bne_self_eq_false, Bool.false_eq_true, if_false, pure_bind_c]
    apply bindM_success.mpr
    refine ⟨toPull, s, hadd, ?_⟩
    unfold stopS4
    exact tryWith_success.mpr (Or.inl ⟨(), u, hcall, h5⟩)

end ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
