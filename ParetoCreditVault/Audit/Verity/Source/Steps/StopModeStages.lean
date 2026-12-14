import ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossNormal
namespace ParetoCreditVault.Audit.Verity.Source.Steps.StopValuesSupport
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.Steps
private theorem interest0Entry_factor (tail : Address → Uint256 → Contract Unit) :
    (do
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
      tail strat fees) =
    (stopNormalEntry >>= fun strat =>
      getStorage IdleCDOEpochVariant.pendingWithdrawFees >>= tail strat) := by
  simp only [stopNormalEntry, pure_bind_c, bind_assoc_c, ite_bind_c]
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
theorem stopS0_interest0_factor (ctx : Contracts.ExecutableCallContext) (apr loss : Uint256) :
    stopS0 ctx apr 0 loss =
      (stopNormalEntry >>= fun strat =>
        getStorage IdleCDOEpochVariant.pendingWithdrawFees >>= fun pendingFees =>
          stopS1 ctx apr 0 loss false strat pendingFees) := by
  have hz : ((0 : Uint256) == 1) = false := by decide
  have hg : ¬ (0 : Uint256) > 1 := by decide
  simpa only [stopS0, hz, hg, if_false, pure_bind_c] using
    interest0Entry_factor (stopS1 ctx apr 0 loss false)

def stopInterest0Preparation (ctx : Contracts.ExecutableCallContext) (strat : Address)
    (loss : Uint256) : Contract StopPreparationPacket := do
  let pendingFees ← getStorage IdleCDOEpochVariant.pendingWithdrawFees
  IdleCDOEpochVariant._skimDonatedAssets ctx
  if (loss != 0) = true then do
    IdleCDOEpochVariant._checkNotAllowed ((0 : Uint256) != 0)
    let singleFixedLoss ← IdleCDOEpochVariant._isSingleTrancheFixedRate strat
    if singleFixedLoss = true then Pure.pure ()
    else setStorage IdleCDOEpochVariant.expectedEpochInterest pendingFees
  else Pure.pure ()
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

private theorem bind_eq_of_fun {α β : Type} (m : Contract α) {f g : α → Contract β}
    (h : ∀ x, f x = g x) : (m >>= f) = (m >>= g) := by
  rw [funext h]

set_option maxHeartbeats 1500000 in
theorem stopS1_interest0_factor (ctx : Contracts.ExecutableCallContext) (apr loss : Uint256)
    (strat : Address) :
    (getStorage IdleCDOEpochVariant.pendingWithdrawFees >>= fun pendingFees =>
      stopS1 ctx apr 0 loss false strat pendingFees) =
      (stopInterest0Preparation ctx strat loss >>= fun p =>
        stopS2 ctx apr loss false strat p.interest p.pendingFees p.expected 0 p.expected p.minted
          (if p.minted = true then 0 else p.expected) p.pending PUnit.unit) := by
  simp only [stopS1, stopInterest0Preparation, IdleCDOEpochVariant._beforeStopEpoch,
    Bool.false_eq_true, if_false, pure_bind_c, bind_assoc_c, beq_self_eq_true,
    Bool.true_and, Bool.and_true]
  generalize stopS2 ctx apr loss false strat = K
  apply bind_eq_of_fun; intro pendingFees
  apply bind_eq_of_fun; intro skimmed
  suffices htail : ∀ (m : Contract Unit),
      (m >>= fun _ =>
        do
          let resolved ← IdleCDOEpochVariant._resolveStopEpochInterest 0
          if decide (resolved > 1) = true then do
            let _maxApr ← IdleCDOEpochVariant._strategyMaxApr strat
            if (_maxApr != 0) = true then do
              let contractValue ← IdleCDOEpochVariant.getContractValue ctx
              let apr0Principal ← IdleCDOEpochVariant._strategyApr0TotalPrincipal strat
              let capBase ← Verity.Stdlib.Math.AddPanic.addPanic contractValue apr0Principal
              let cap ← IdleCDOEpochVariant._calcInterestWithApr capBase _maxApr
              let capWithFees ← Verity.Stdlib.Math.AddPanic.addPanic cap pendingFees
              IdleCDOEpochVariant._checkNotAllowed (decide (resolved > capWithFees))
              let _isProg2 ← getStorage IdleCDOEpochVariant.isProgrammableBorrower
              let __discr ← IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved ctx strat resolved (_isProg2 != 0)
              let _pendingWithdraws0 ← IdleCDOEpochVariant._strategyPendingWithdraws strat
              let _isInterestMinted ← getStorage IdleCDOEpochVariant.isInterestMinted
              if (_isInterestMinted != 0) = true then
                K resolved __discr.2 __discr.1 0 __discr.1 (_isInterestMinted != 0) 0 _pendingWithdraws0 PUnit.unit
              else
                K resolved __discr.2 __discr.1 0 __discr.1 (_isInterestMinted != 0) __discr.1 _pendingWithdraws0 PUnit.unit
            else do
              let _isProg2 ← getStorage IdleCDOEpochVariant.isProgrammableBorrower
              let __discr ← IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved ctx strat resolved (_isProg2 != 0)
              let _pendingWithdraws0 ← IdleCDOEpochVariant._strategyPendingWithdraws strat
              let _isInterestMinted ← getStorage IdleCDOEpochVariant.isInterestMinted
              if (_isInterestMinted != 0) = true then
                K resolved __discr.2 __discr.1 0 __discr.1 (_isInterestMinted != 0) 0 _pendingWithdraws0 PUnit.unit
              else
                K resolved __discr.2 __discr.1 0 __discr.1 (_isInterestMinted != 0) __discr.1 _pendingWithdraws0 PUnit.unit
          else do
            let _isProg2 ← getStorage IdleCDOEpochVariant.isProgrammableBorrower
            let __discr ← IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved ctx strat resolved (_isProg2 != 0)
            let _pendingWithdraws0 ← IdleCDOEpochVariant._strategyPendingWithdraws strat
            let _isInterestMinted ← getStorage IdleCDOEpochVariant.isInterestMinted
            if (_isInterestMinted != 0) = true then
              K resolved __discr.2 __discr.1 0 __discr.1 (_isInterestMinted != 0) 0 _pendingWithdraws0 PUnit.unit
            else
              K resolved __discr.2 __discr.1 0 __discr.1 (_isInterestMinted != 0) __discr.1 _pendingWithdraws0 PUnit.unit) =
      (m >>= fun _ =>
        IdleCDOEpochVariant._resolveStopEpochInterest 0 >>= fun a =>
          (if decide (a > 1) = true then do
            let _maxApr ← IdleCDOEpochVariant._strategyMaxApr strat
            if (_maxApr != 0) = true then do
              let contractValue ← IdleCDOEpochVariant.getContractValue ctx
              let apr0Principal ← IdleCDOEpochVariant._strategyApr0TotalPrincipal strat
              let capBase ← Verity.Stdlib.Math.AddPanic.addPanic contractValue apr0Principal
              let cap ← IdleCDOEpochVariant._calcInterestWithApr capBase _maxApr
              let capWithFees ← Verity.Stdlib.Math.AddPanic.addPanic cap pendingFees
              IdleCDOEpochVariant._checkNotAllowed (decide (a > capWithFees))
              let _isProg2 ← getStorage IdleCDOEpochVariant.isProgrammableBorrower
              let prepared ← IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved ctx strat a (_isProg2 != 0)
              let pending ← IdleCDOEpochVariant._strategyPendingWithdraws strat
              let minted ← getStorage IdleCDOEpochVariant.isInterestMinted
              Pure.pure { interest := a, expected := prepared.1, pendingFees := prepared.2, pending := pending, minted := minted != 0 : StopPreparationPacket }
            else do
              let _isProg2 ← getStorage IdleCDOEpochVariant.isProgrammableBorrower
              let prepared ← IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved ctx strat a (_isProg2 != 0)
              let pending ← IdleCDOEpochVariant._strategyPendingWithdraws strat
              let minted ← getStorage IdleCDOEpochVariant.isInterestMinted
              Pure.pure { interest := a, expected := prepared.1, pendingFees := prepared.2, pending := pending, minted := minted != 0 : StopPreparationPacket }
          else do
            let _isProg2 ← getStorage IdleCDOEpochVariant.isProgrammableBorrower
            let prepared ← IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved ctx strat a (_isProg2 != 0)
            let pending ← IdleCDOEpochVariant._strategyPendingWithdraws strat
            let minted ← getStorage IdleCDOEpochVariant.isInterestMinted
            Pure.pure { interest := a, expected := prepared.1, pendingFees := prepared.2, pending := pending, minted := minted != 0 : StopPreparationPacket }) >>= fun p =>
          K p.interest p.pendingFees p.expected 0 p.expected p.minted
            (if p.minted = true then 0 else p.expected) p.pending PUnit.unit) by
    by_cases hl : (loss != 0) = true
    · simp only [hl, if_true, pure_bind_c, bind_assoc_c]
      apply bind_eq_of_fun; intro _
      apply bind_eq_of_fun; intro singleFixed
      by_cases hsf : singleFixed = true
      · simp only [hsf, if_true, pure_bind_c, bind_assoc_c]
        simpa only [pure_bind_c] using htail (Pure.pure ())
      · simp only [hsf, Bool.false_eq_true, if_false, pure_bind_c, bind_assoc_c]
        exact htail (setStorage IdleCDOEpochVariant.expectedEpochInterest pendingFees)
    · simp only [hl, Bool.false_eq_true, if_false, pure_bind_c, bind_assoc_c]
      simpa only [pure_bind_c] using htail (Pure.pure ())
  intro m
  apply bind_eq_of_fun; intro _
  apply bind_eq_of_fun; intro interest
  by_cases hgt : decide (interest > 1) = true
  · simp only [hgt, if_true, pure_bind_c, bind_assoc_c]
    apply bind_eq_of_fun; intro maxApr
    by_cases hm : (maxApr != 0) = true
    · simp only [hm, if_true, pure_bind_c, bind_assoc_c]
      apply bind_eq_of_fun; intro _; apply bind_eq_of_fun; intro _; apply bind_eq_of_fun; intro _
      apply bind_eq_of_fun; intro _; apply bind_eq_of_fun; intro _; apply bind_eq_of_fun; intro _
      apply bind_eq_of_fun; intro isProg2; apply bind_eq_of_fun; intro ⟨expected, fees⟩
      apply bind_eq_of_fun; intro pending; apply bind_eq_of_fun; intro minted
      by_cases hmi : (minted != 0) = true <;> simp [hmi]
    · simp only [hm, Bool.false_eq_true, if_false, pure_bind_c, bind_assoc_c]
      apply bind_eq_of_fun; intro isProg2; apply bind_eq_of_fun; intro ⟨expected, fees⟩
      apply bind_eq_of_fun; intro pending; apply bind_eq_of_fun; intro minted
      by_cases hmi : (minted != 0) = true <;> simp [hmi]
  · simp only [hgt, Bool.false_eq_true, if_false, pure_bind_c, bind_assoc_c]
    apply bind_eq_of_fun; intro isProg2; apply bind_eq_of_fun; intro ⟨expected, fees⟩
    apply bind_eq_of_fun; intro pending; apply bind_eq_of_fun; intro minted
    by_cases hmi : (minted != 0) = true <;> simp [hmi]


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
  simp only [stopS2, interest0Accrual, pure_bind_c, bind_assoc_c]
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
