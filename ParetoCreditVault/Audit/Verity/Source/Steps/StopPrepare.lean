import ParetoCreditVault.Audit.Verity.Source.Steps.StopAccrual
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

set_option maxHeartbeats 2000000 in
theorem stopPrepare_principal0_success {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {interest : Uint256} {s t : ContractState} {result : Uint256 × Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (hC : s.readAddrSlot IdleCreditVault.idleCDO.slot = cdo)
    (hP : s.readSlot IdleCreditVault.apr0TotalPrincipal.slot = 0)
    (h : IdleCreditVault.prepareStopEpochWithApr0 ctx interest s = .success result t) :
    result = (if interest > 1 then interest else
      s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.expectedEpochInterest.slot),
      s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.pendingWithdrawFees.slot)) ∧ Jrnl s t := by
  simp only [IdleCreditVault.prepareStopEpochWithApr0,
    IdleCreditVault.prepareStopEpochWithApr0Resolved, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._cdoPendingWithdrawFees, IdleCreditVault._cdoGetContractValue,
    IdleCreditVault._cdoExpectedEpochInterest, bind_assoc_c, pure_bind_c,
    Bool.false_or, decide_eq_true_eq] at h
  peel sender s1 hsender
  obtain ⟨-, hs1⟩ := msgSender_inv hsender
  subst s1
  peel cd s2 hcd
  obtain ⟨hcdv, hs2⟩ := getStorageAddr_inv hcd
  subst s2
  subst cd
  peel ignored s3 hauth
  split at hauth
  · exact absurd hauth revertCustomError_not_success
  obtain ⟨-, hs3⟩ := pure_success.mp hauth
  subst s3
  gaddrK cd hcd
  rw [hC] at hcd
  subst cd
  peel pendingFees s4 hfees
  have hfv := request_linkedWord_read href (fld := IdleCDOEpochVariant.pendingWithdrawFees)
    (fun w => rfl) (by simp [Links.paretoLinks, Links.cdoLinks]) hne hfees
  obtain ⟨c4, r4, hs4⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hfees
  subst s4
  subst pendingFees
  peel tvl s5 htvl
  obtain ⟨c5, r5, hs5⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ htvl
  subst s5
  by_cases hi : interest > 1
  · rw [if_pos hi] at h ⊢
    simp only [bind_assoc_c, pure_bind_c] at h
    peel principal s6 hprincipal
    obtain ⟨hv, hs6⟩ := getStorage_inv hprincipal
    subst s6
    have hv0 : principal = 0 := hv.trans hP
    rw [hv0] at h
    simp only [beq_self_eq_true, if_true] at h
    obtain ⟨hr, ht⟩ := pure_success.mp h
    subst result
    subst t
    exact ⟨rfl, by rfl⟩
  · rw [if_neg hi] at h ⊢
    simp only [bind_assoc_c, pure_bind_c] at h
    peel expected s6 hexpected
    have hev := request_linkedWord_read (e := withCallsRd (withCallsRd s c4 r4) c5 r5)
      href (fld := IdleCDOEpochVariant.expectedEpochInterest)
      (fun w => rfl) (Links.paretoLinks_expectedEpochInterest cdo strat tok) hne hexpected
    obtain ⟨c6, r6, hs6⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hexpected
    subst s6
    subst expected
    peel principal s7 hprincipal
    obtain ⟨hv, hs7⟩ := getStorage_inv hprincipal
    subst s7
    have hv0 : principal = 0 := hv.trans hP
    rw [hv0] at h
    simp only [beq_self_eq_true, if_true] at h
    obtain ⟨hr, ht⟩ := pure_success.mp h
    subst result
    subst t
    exact ⟨rfl, by rfl⟩

/-- Even read-only strategy preparation performs a mutable CALL world switch. -/
def stopPrepareEmptyState (s : ContractState) (strat : Address) : ContractState :=
  hopEffect s strat id

set_option maxHeartbeats 2000000 in
theorem stopPrepareEmptyHop_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest : Uint256} {s t : ContractState} {result : Uint256 × Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (h : IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat interest s = .success result t) :
    result = (if interest > 1 then interest else s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot,
      s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) ∧ Jrnl (stopPrepareEmptyState s strat) t := by
  unfold IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0
    IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved at h
  peel value u hhop
  obtain ⟨hv, ht⟩ := pure_success.mp h
  subst result
  subst t
  have hc : (s.enterHop s.thisAddress strat).readAddrSlot IdleCreditVault.idleCDO.slot = s.thisAddress := by
    change stratTok s strat 205 = s.thisAddress
    exact hC
  have hp : (s.enterHop s.thisAddress strat).readSlot IdleCreditVault.apr0TotalPrincipal.slot = 0 := by
    exact hP
  obtain ⟨v, hvbody, hu⟩ := (hopCall_success hI.base.this_ne_strat).mp hhop
  have hwrap : IdleCreditVault.prepareStopEpochWithApr0 ctx interest
      (s.enterHop s.thisAddress strat) = .success value v := by
    simp only [IdleCreditVault.prepareStopEpochWithApr0, Verity.bind, Bind.bind,
      hvbody, Verity.pure, Pure.pure]
  obtain ⟨hval, -⟩ := stopPrepare_principal0_success href hI.base.this_ne_strat.symm hc hp hwrap
  have hj : Jrnl (stopPrepareEmptyState s strat) u := by
    apply hopCall_effect' hI.base.this_ne_strat ?_ hhop
    intro post returned hb
    have hwrap : IdleCreditVault.prepareStopEpochWithApr0 ctx interest
        (s.enterHop s.thisAddress strat) = .success returned post := by
      simp only [IdleCreditVault.prepareStopEpochWithApr0, Verity.bind, Bind.bind,
        hb, Verity.pure, Pure.pure]
    exact (stopPrepare_principal0_success href hI.base.this_ne_strat.symm hc hp hwrap).2
  refine ⟨?_, hj⟩
  simpa [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
    ContractState.readSlot, ContractState.storage] using hval

theorem stopPrepareEmptyState_withJ (s : ContractState) e c r (strat : Address) :
    stopPrepareEmptyState (withJ s e c r) strat = withJ (stopPrepareEmptyState s strat) e c r := by
  exact hopEffect_withJ (fun _ _ _ _ => rfl) s e c r strat

theorem keep_stopPrepareEmpty {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) : AddrKeep s (stopPrepareEmptyState s strat) := by
  exact AddrKeep.hop (natne hI.base.this_ne_strat) (AddrKeep.refl _)

end ParetoCreditVault.Audit.Verity.Source.Steps
