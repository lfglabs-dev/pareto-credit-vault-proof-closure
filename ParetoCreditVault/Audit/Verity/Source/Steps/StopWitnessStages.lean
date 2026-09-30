import ParetoCreditVault.Audit.Verity.Source.Steps.StopNormal
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def stopNormalEntry : Contract Address := do
  IdleCDOEpochVariant._checkOnlyOwnerOrManager
  IdleCDOEpochVariant._checkProgrammableBorrowerMode
  let strat ← getStorageAddr IdleCDOEpochVariant.strategy
  let _ ← getStorage IdleCDOEpochVariant.pendingWithdrawFees
  let running ← getStorage IdleCDOEpochVariant.isEpochRunning
  let now ← blockTimestamp
  let endDate ← getStorage IdleCDOEpochVariant.epochEndDate
  if (running == 0 || decide (now < endDate)) = true then
    Contracts.revertCustomError "NotAllowed" []
  else
    let pending ← IdleCDOEpochVariant._pendingInstant
    IdleCDOEpochVariant._checkNotAllowed (pending != 0)
  Pure.pure strat

set_option maxHeartbeats 1000000 in
theorem stopS0_normal_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256) :
    stopS0 ctx apr 0 0 = (stopNormalEntry >>= fun strat => stopS1 ctx apr 0 0 false strat) := by
  have hz : ((0 : Uint256) == 1) = false := by decide
  have hg : ¬ (0 : Uint256) > 1 := by decide
  simp only [stopS0, stopNormalEntry, hz, hg, Bool.false_eq_true, if_false, pure_bind_c,
    bind_assoc_c, ite_bind_c]

structure StopPreparationPacket where
  interest : Uint256
  expected : Uint256
  pendingFees : Uint256
  pending : Uint256
  minted : Bool
  deriving DecidableEq

def stopNormalPreparation (ctx : Contracts.ExecutableCallContext) (strat : Address) :
    Contract StopPreparationPacket := do
  IdleCDOEpochVariant._skimDonatedAssets ctx
  let interest ← IdleCDOEpochVariant._resolveStopEpochInterest 0
  let prepared ← IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat interest
  let pending ← IdleCDOEpochVariant._strategyPendingWithdraws strat
  let minted ← getStorage IdleCDOEpochVariant.isInterestMinted
  Pure.pure ⟨interest, prepared.1, prepared.2, pending, minted != 0⟩

set_option maxHeartbeats 1000000 in
theorem stopS1_normal_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256) (strat : Address) :
    stopS1 ctx apr 0 0 false strat =
      (stopNormalPreparation ctx strat >>= fun p =>
        stopS2 ctx apr 0 false strat p.interest p.pendingFees p.expected 0 p.expected p.minted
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

def stopNormalAccrual (ctx : Contracts.ExecutableCallContext) (strat : Address)
    (gross pendingFees : Uint256) : Contract (Uint256 × Uint256) := do
  IdleCDOEpochVariant._accrueManagementFee ctx
  setStorage IdleCDOEpochVariant.expectedEpochInterest gross
  setStorage IdleCDOEpochVariant.pendingWithdrawFees pendingFees
  IdleCDOEpochVariant._strategyPreviewLossAdjustedWithdrawFunds ctx strat 0

set_option maxHeartbeats 1000000 in
theorem stopS2_cash_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256)
    (strat : Address) (interest pendingFees expected borrowed gross amount pending : Uint256) :
    stopS2 ctx apr 0 false strat interest pendingFees expected borrowed gross false amount pending PUnit.unit =
      (stopNormalAccrual ctx strat gross pendingFees >>= fun p =>
        stopS3 ctx apr false strat pendingFees expected borrowed gross false amount p.1 p.2) := by
  simp only [stopS2, stopNormalAccrual, Bool.false_and, Bool.false_eq_true, if_false,
    pure_bind_c, bind_assoc_c]

def stopNormalPull (ctx : Contracts.ExecutableCallContext) (amount pending : Uint256) : Contract Unit := do
  let toPull ← Verity.Stdlib.Math.AddPanic.addPanic amount pending
  Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower ctx toPull)

set_option maxHeartbeats 1000000 in
theorem stopS3_pb0_of_pull {ctx : Contracts.ExecutableCallContext}
    {apr pendingFees expected borrowed gross amount pending : Uint256} {strat : Address}
    {s u t : ContractState}
    (hpb : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0)
    (hp : stopNormalPull ctx amount pending s = .success () u)
    (h5 : stopS5 ctx apr false strat pendingFees expected borrowed gross false pending 0 0 u = .success () t) :
    stopS3 ctx apr false strat pendingFees expected borrowed gross false amount pending 0 s = .success () t := by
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

end ParetoCreditVault.Audit.Verity.Source.Steps

