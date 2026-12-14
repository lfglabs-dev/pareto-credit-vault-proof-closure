import ParetoCreditVault.Audit.Verity.Source.Steps.StopNormal
namespace ParetoCreditVault.Audit.Verity.Source.Steps
attribute [local irreducible] stopS1 stopS2 stopS3 stopS4 stopS5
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

private def normalEntryBody (tail : Address → Uint256 → Contract Unit) : Contract Unit := do
  IdleCDOEpochVariant._checkOnlyOwnerOrManager
  IdleCDOEpochVariant._checkProgrammableBorrowerMode
  let strat ← getStorageAddr IdleCDOEpochVariant.strategy
  let fees ← getStorage IdleCDOEpochVariant.pendingWithdrawFees
  let running ← getStorage IdleCDOEpochVariant.isEpochRunning
  let now ← blockTimestamp
  let endDate ← getStorage IdleCDOEpochVariant.epochEndDate
  if (running == 0 || decide (now < endDate)) = true then
    Contracts.revertCustomError "NotAllowed" []
  else
    let pending ← IdleCDOEpochVariant._pendingInstant
    IdleCDOEpochVariant._checkNotAllowed (pending != 0)
  tail strat fees

private theorem normalEntryBody_factor (tail : Address → Uint256 → Contract Unit) :
    normalEntryBody tail = (stopNormalEntry >>= fun strat =>
      getStorage IdleCDOEpochVariant.pendingWithdrawFees >>= tail strat) := by
  simp only [normalEntryBody, stopNormalEntry, pure_bind_c, bind_assoc_c, ite_bind_c]
  congr 1; funext _
  congr 1; funext _
  congr 1; funext strat
  funext s
  simp only [getStorage, blockTimestamp, Verity.bind, Bind.bind, Verity.pure, Pure.pure]
  by_cases hcond : ((s.readSlot IdleCDOEpochVariant.isEpochRunning.slot == 0 ||
      decide (s.blockTimestamp < s.readSlot IdleCDOEpochVariant.epochEndDate.slot)) = true)
  · simp only [hcond, if_true, Contracts.revertCustomError, Verity.require,
      Verity.bind, Bind.bind, Verity.pure, Pure.pure, Bool.false_eq_true, if_false]
  · simp only [hcond, Bool.false_eq_true, if_false]
    simp only [Verity.bind, Bind.bind]
    cases hp : IdleCDOEpochVariant._pendingInstant s with
    | «revert» msg s1 => rfl
    | success pending s1 =>
      have hp' := hp
      simp only [IdleCDOEpochVariant._pendingInstant,
        IdleCDOEpochVariant._strategyPendingInstantWithdraws,
        Contract.hopCallView, getStorageAddr, getStorage,
        Verity.bind, Bind.bind, Verity.pure, Pure.pure] at hp'
      by_cases heq : s.thisAddress = s.readAddrSlot IdleCDOEpochVariant.strategy.slot <;>
        simp [heq] at hp' <;>
        rcases hp' with ⟨rfl, rfl⟩ <;>
        simp [IdleCDOEpochVariant._checkNotAllowed, Contracts.revertCustomError, Verity.require,
          Verity.bind, Bind.bind, Verity.pure, Pure.pure, getStorage,
          ContractState.enterHop, ContractState.exitHop, ContractState.readSlot, ContractState.storage]
      all_goals split_ifs <;> simp [Verity.pure, Verity.require]

set_option maxHeartbeats 1000000 in
theorem stopS0_normal_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256) :
    stopS0 ctx apr 0 0 =
      (stopNormalEntry >>= fun strat =>
        getStorage IdleCDOEpochVariant.pendingWithdrawFees >>= fun pendingFees =>
          stopS1 ctx apr 0 0 false strat pendingFees) := by
  have hz : ((0 : Uint256) == 1) = false := by decide
  have hg : ¬ (0 : Uint256) > 1 := by decide
  calc
    stopS0 ctx apr 0 0 = normalEntryBody (stopS1 ctx apr 0 0 false) := by
      simp only [stopS0, normalEntryBody, hz, hg, if_false, pure_bind_c]
    _ = _ := normalEntryBody_factor _

structure StopPreparationPacket where
  interest : Uint256
  expected : Uint256
  pendingFees : Uint256
  pending : Uint256
  minted : Bool
  deriving DecidableEq

def stopNormalPreparation (ctx : Contracts.ExecutableCallContext) (strat : Address) :
    Contract StopPreparationPacket := do
  let pendingFees ← getStorage IdleCDOEpochVariant.pendingWithdrawFees
  IdleCDOEpochVariant._skimDonatedAssets ctx
  let interest ← IdleCDOEpochVariant._resolveStopEpochInterest 0
  if (false == false && decide (interest > 1)) = true then do
    let _maxApr ← IdleCDOEpochVariant._strategyMaxApr strat
    if (_maxApr != 0) = true then do
      let contractValue ← IdleCDOEpochVariant.getContractValue ctx
      let apr0Principal ← IdleCDOEpochVariant._strategyApr0TotalPrincipal strat
      let capBase ← Verity.Stdlib.Math.AddPanic.addPanic contractValue apr0Principal
      let cap ← IdleCDOEpochVariant._calcInterestWithApr capBase _maxApr
      let capWithFees ← Verity.Stdlib.Math.AddPanic.addPanic cap pendingFees
      IdleCDOEpochVariant._checkNotAllowed (decide (interest > capWithFees))
    else Pure.pure ()
  else Pure.pure ()
  let _isProg2 ← getStorage IdleCDOEpochVariant.isProgrammableBorrower
  let prepared ← IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved ctx strat interest (_isProg2 != 0)
  let pending ← IdleCDOEpochVariant._strategyPendingWithdraws strat
  let minted ← getStorage IdleCDOEpochVariant.isInterestMinted
  Pure.pure ⟨interest, prepared.1, prepared.2, pending, minted != 0⟩

set_option maxHeartbeats 1500000 in
theorem stopS1_normal_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256) (strat : Address) :
    (getStorage IdleCDOEpochVariant.pendingWithdrawFees >>= fun pendingFees =>
      stopS1 ctx apr 0 0 false strat pendingFees) =
      (stopNormalPreparation ctx strat >>= fun p =>
        stopS2 ctx apr 0 false strat p.interest p.pendingFees p.expected 0 p.expected p.minted
          (if p.minted = true then 0 else p.expected) p.pending PUnit.unit) := by
  have hne : ((0 : Uint256) != 0) = false := by decide
  simp only [stopS1, stopNormalPreparation, IdleCDOEpochVariant._beforeStopEpoch,
    hne, Bool.false_eq_true, if_false, pure_bind_c, bind_assoc_c, beq_self_eq_true,
    Bool.true_and, Bool.and_true]
  congr 1; funext pendingFees
  congr 1; funext skimmed
  congr 1; funext interest
  by_cases hgt : decide (interest > 1) = true
  · simp only [hgt, if_true, pure_bind_c, bind_assoc_c, ite_bind_c]
    congr 1; funext maxApr
    by_cases hm : (maxApr != 0) = true
    · simp only [hm, if_true, pure_bind_c, bind_assoc_c]
      congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _
      congr 1; funext isProg2; congr 1; funext ⟨expected, fees⟩; congr 1; funext pending; congr 1; funext minted
      by_cases hmi : (minted != 0) = true <;> simp [hmi]
    · simp only [hm, Bool.false_eq_true, if_false, pure_bind_c, bind_assoc_c]
      congr 1; funext isProg2; congr 1; funext ⟨expected, fees⟩; congr 1; funext pending; congr 1; funext minted
      by_cases hmi : (minted != 0) = true <;> simp [hmi]
  · simp only [hgt, Bool.false_eq_true, if_false, pure_bind_c, bind_assoc_c]
    congr 1; funext isProg2; congr 1; funext ⟨expected, fees⟩; congr 1; funext pending; congr 1; funext minted
    by_cases hmi : (minted != 0) = true <;> simp [hmi]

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
  simp only [stopS2, stopNormalAccrual, pure_bind_c, bind_assoc_c]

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
