import ParetoCreditVault.Audit.Verity.Source.InvariantLossEpochAdvance
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem lossCollectState_running (s : ContractState) (amount : Uint256) (cdo : Address)
    (hne : s.thisAddress ≠ cdo) :
    (lossCollectState s amount).storageWords (.contractSlot cdo.toNat 286) =
      s.storageWords (.contractSlot cdo.toNat 286) := by
  have hk := keep_lossCollectBasisState s amount
  unfold lossCollectState lossTransferState
  split
  · apply Eq.trans
    · apply hopEffect_sw (.contractSlot cdo.toNat 286)
        (by simpa [OwnAlias,hk.this_eq] using (natne hne).symm) trivial
      apply erc20TransferFromState_sw <;> (simp only [toInner]; split <;> simp)
    · unfold lossCollectBasisState
      dsimp only
      split <;> rfl
  · unfold lossCollectBasisState
    dsimp only
    split <;> rfl

/-- Composition of the two complete generated strategy calls. Collection's
address/running frames derive the deposit hypotheses from the initial state. -/
theorem lossCollect_deposit_restores_strict {ctx : Contracts.ExecutableCallContext} {cdo strat tok : Address}
    (href : RefinesPareto ctx cdo strat tok) {collectedAmount depositAmount : Uint256}
    {s u t : ContractState} {v : Uint256}
    (hcdo : s.readAddrSlot 205 = cdo) (hne : s.thisAddress ≠ cdo)
    (hUT : s.thisAddress ≠ s.readAddrSlot 204)
    (hrun : s.storageWords (.contractSlot cdo.toNat 286) ≠ 0)
    (hi : ActiveLossPriceEpochs s)
    (hc : IdleCreditVault.collectWithdrawFunds ctx collectedAmount s = .success () u)
    (hd : IdleCreditVault.deposit ctx depositAmount u = .success v t) : ActiveLossPriceEpochs t := by
  have hj := lossCollect_success hUT hc
  have ha := (keep_lossCollectState s collectedAmount (natne hUT)).of_jrnl hj
  have hcd : u.readAddrSlot 205 = cdo := by
    change wordToAddress (u.storageWords (.addr 205)) = cdo
    rw [ha.keys (.addr 205) trivial]
    exact hcdo
  have hut : u.thisAddress ≠ u.readAddrSlot 204 := by
    rw [ha.this_eq]
    change s.thisAddress ≠ wordToAddress (u.storageWords (.addr 204))
    rw [ha.keys (.addr 204) trivial]
    exact hUT
  have hr : u.storageWords (.contractSlot cdo.toNat 286) ≠ 0 := by
    rw [hj.sw,lossCollectState_running s collectedAmount cdo hne]
    exact hrun
  exact deposit_running_restores_strict href hcd (by simpa only [ha.this_eq] using hne) hut hr
    (lossCollect_preserves_relaxed ctx collectedAmount hUT hi.relaxed hc) hd

namespace LossEpochCycleWitness
open Steps.Witness LossEpochAdvanceWitness

theorem simultaneous_nonvacuous : ∃ s u t v,
    RefinesPareto ctx cdo strat tok ∧ s.readAddrSlot 205 = cdo ∧ s.thisAddress ≠ cdo ∧
    s.thisAddress ≠ s.readAddrSlot 204 ∧ s.storageWords (.contractSlot cdo.toNat 286) ≠ 0 ∧
    ActiveLossPriceEpochs s ∧
    IdleCreditVault.collectWithdrawFunds ctx 19 s = .success () u ∧
    u.readMapUint 230 (u.readSlot 216) ≠ 0 ∧
    IdleCreditVault.deposit ctx 0 u = .success v t ∧ ActiveLossPriceEpochs t := by
  have hc : okB ((IdleCreditVault.collectWithdrawFunds ctx 19).run collectingBefore) = true := by decide +kernel
  have hd : okB ((IdleCreditVault.deposit ctx 0).run collected) = true := by decide +kernel
  obtain ⟨x,hc⟩ := Interest1Stop.Episode.runPost_success _ _ hc
  cases x
  obtain ⟨v,hd⟩ := Interest1Stop.Episode.runPost_success _ _ hd
  have href : RefinesPareto ctx cdo strat tok := pareto_refines _ _ _
  have hcd : collectingBefore.readAddrSlot 205 = cdo := by decide +kernel
  have hne : collectingBefore.thisAddress ≠ cdo := by decide +kernel
  have hut : collectingBefore.thisAddress ≠ collectingBefore.readAddrSlot 204 := by decide +kernel
  have hr : collectingBefore.storageWords (.contractSlot cdo.toNat 286) ≠ 0 := by decide +kernel
  have hi : ActiveLossPriceEpochs collectingBefore := by intro e hn; exact False.elim (hn rfl)
  exact ⟨collectingBefore,collected,deposited,v,href,hcd,hne,hut,hr,hi,hc,
    by decide +kernel,hd,lossCollect_deposit_restores_strict href hcd hne hut hr hi hc hd⟩
end LossEpochCycleWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
