import ParetoCreditVault.Audit.Verity.Source.Steps.StopCloseFinish
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def stopCloseFunding (ctx : Contracts.ExecutableCallContext) (strat : Address)
    (pending pendingFees borrowed gross : Uint256) : Contract Unit := do
  stopCashPay ctx strat pending pendingFees
  IdleCDOEpochVariant._transferUnderlyings ctx strat borrowed
  stopPerfCharge gross pendingFees

def stopCloseFundingState (s : ContractState) (strat : Address)
    (pendingFees borrowed gross : Uint256) : ContractState :=
  stopPerfChargeState (underlyingsToState (stopCashPayState s strat pendingFees) strat borrowed)
    gross pendingFees

set_option maxHeartbeats 1500000 in
theorem stopS5_close_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256)
    (strat : Address) (pendingFees expected borrowed gross pending : Uint256) :
    stopS5 ctx apr true strat pendingFees expected borrowed gross false pending 0 0 =
      (stopCloseFunding ctx strat pending pendingFees borrowed gross >>= fun _ =>
        stopS6 ctx apr true strat pendingFees expected borrowed gross false 0) := by
  simp only [stopS5, stopCloseFunding, stopCashPay, stopPerfCharge, Bool.false_and, Bool.false_eq_true,
    if_false, if_true, pure_bind_c, bind_assoc_c]

theorem stopCloseFunding_frame {strat tok aa : Address} (ctx : Contracts.ExecutableCallContext)
    (strategy : Address) (pending pendingFees borrowed gross : Uint256)
    (ha : ∃ s, (stopFrm strat tok aa stopKeep).I s ∧ strategy = s.readAddrSlot strategySlot) :
    Hoare (stopFrm strat tok aa stopKeep) (stopCloseFunding ctx strategy pending pendingFees borrowed gross) := by
  unfold stopCloseFunding
  exact Hoare.bind' (stopCashPay_frame ctx strategy pending pendingFees ha)
    (fun _ => Hoare.bind' (stop_transferUnderlyings_frame ctx strategy borrowed)
      (fun _ => stopPerfCharge_frame gross pendingFees))

theorem stopCloseFunding_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {s t : ContractState} {pendingFees borrowed gross : Uint256}
    (hI : StopInv strat tok aa s)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (h : stopCloseFunding ctx strat
      (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) pendingFees borrowed gross s =
      .success () t) : Jrnl (stopCloseFundingState s strat pendingFees borrowed gross) t := by
  unfold stopCloseFunding at h
  peel ignored u hfunding
  cases ignored
  have hj := stopCashPay_success hI hUT hfunding
  have hf := stopCashPay_frame ctx strat
    (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) pendingFees
    ⟨s, hI, hI.base.strat_eq.symm⟩ s () u hI hfunding
  peel moved w hmove
  cases moved
  unfold stopCloseFundingState
  apply stopPerfCharge_jrnl _ h
  have hne : u.thisAddress ≠ u.readAddrSlot tokenAddrSlot := by
    rw [hf.1.this_eq, hf.1.addr_eq]
    rw [show s.readAddrSlot tokenAddrSlot = tok from hI.base.tok_eq]
    exact hI.base.this_ne_tok
  have hx := transferUnderlyings_success (ctx := ctx) hne hmove
  obtain ⟨e, c, r, hu⟩ := hj.exists'
  rw [hu, underlyingsToState_withJ] at hx
  exact hx.of_withJ

theorem stopS6_close_factor (ctx : Contracts.ExecutableCallContext) (apr : Uint256)
    (strat : Address) (pendingFees expected borrowed gross : Uint256) :
    stopS6 ctx apr true strat pendingFees expected borrowed gross false 0 =
      (stopCashAccounting ctx gross pendingFees >>= fun fees =>
        stopS7 ctx apr true strat pendingFees expected borrowed gross false 0 fees) := by
  simp only [stopS6, stopCashAccounting, stopCashAvailability, Bool.false_eq_true, if_false,
    pure_bind_c, bind_assoc_c, ite_bind_c]
  congr 1
  funext accounting
  congr 1
  funext initialFees
  by_cases hgt : gross > pendingFees
  · simp only [if_pos hgt]
    congr 1
    funext available
    by_cases hcap : initialFees > available
    · simp only [if_pos hcap]
    · simp only [if_neg hcap]
  · simp only [if_neg hgt]
    by_cases hcap : initialFees > 0
    · simp only [if_pos hcap]
    · simp only [if_neg hcap]

end ParetoCreditVault.Audit.Verity.Source.Steps
