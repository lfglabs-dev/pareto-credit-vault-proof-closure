import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Read
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Allocate
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def apr0Ready (x : Contracts.ExecutableCallContext) (cdo : Address)
    (_tvl _pendingFees _expInterest : Uint256) : Contract (Uint256 × Uint256) :=
    have _adjPendingWithdrawFees := _pendingFees;
    do
    let _principal ← getStorage IdleCreditVault.apr0TotalPrincipal
    have __do_jp : Uint256 → Uint256 → Unit → Contract (Uint256 × Uint256) :=
      fun _adjPendingWithdrawFees _expInterest _y => do
      let _unscaledApr ← getStorage IdleCreditVault.unscaledApr
      have __do_jp : Uint256 → Uint256 → Unit → Contract (Uint256 × Uint256) :=
        fun _adjPendingWithdrawFees _expInterest _y =>
        apr0Allocate x cdo _principal _tvl _pendingFees _adjPendingWithdrawFees _expInterest
      if (_unscaledApr != 0) = true then do
          let y ← Contracts.revertCustomError "NotAllowed" []
          __do_jp _adjPendingWithdrawFees _expInterest y
        else do
          let y ← Pure.pure ()
          __do_jp _adjPendingWithdrawFees _expInterest y
    if (_principal == 0) = true then Pure.pure (_expInterest, _adjPendingWithdrawFees)
      else do
        let y ← Pure.pure ()
        __do_jp _adjPendingWithdrawFees _expInterest y

def apr0EntryReady : Contracts.ExecutableCallContext → Uint256 → Contract (Uint256 × Uint256) :=
fun x _interest => do
  IdleCreditVault._onlyIdleCDO
  let cdo ← getStorageAddr IdleCreditVault.idleCDO
  let _pendingFees ← IdleCreditVault._cdoPendingWithdrawFees x cdo
  let _tvl ← IdleCreditVault._cdoGetContractValue x cdo
  have _expInterest : Uint256 := _interest
  have __do_jp : Uint256 → PUnit.{1} → Contract (Uint256 × Uint256) := fun _expInterest _y =>
    apr0Ready x cdo _tvl _pendingFees _expInterest
  if _interest > 1 then
      have _expInterest := _interest;
      do
      let y ← Pure.pure PUnit.unit
      __do_jp _expInterest y
    else do
      let expected ← IdleCreditVault._cdoExpectedEpochInterest x cdo
      have _expInterest : Uint256 := expected
      let y ← Pure.pure PUnit.unit
      __do_jp _expInterest y


theorem apr0Entry_ready (ctx : Contracts.ExecutableCallContext) (interest : Uint256) :
    apr0Entry ctx interest = apr0EntryReady ctx interest := by rfl

theorem apr0AllocationState_withJ (s : ContractState) e c r (cdo : Address)
    (principal tvl pendingFees adjusted expected : Uint256) :
    apr0AllocationState (withJ s e c r) cdo principal tvl pendingFees adjusted expected =
      withJ (apr0AllocationState s cdo principal tvl pendingFees adjusted expected) e c r := by
  unfold apr0AllocationState
  rw [withJ_storageWords, apr0CommitState_withJ]

theorem apr0Ready_success {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {tvl pendingFees expected : Uint256}
    {s t : ContractState} {result : Uint256 × Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (hP : s.readSlot IdleCreditVault.apr0TotalPrincipal.slot ≠ 0)
    (h : apr0Ready ctx cdo tvl pendingFees expected s = .success result t) :
    let principal := s.readSlot IdleCreditVault.apr0TotalPrincipal.slot
    let out := apr0Allocation principal tvl pendingFees pendingFees expected
      (s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.fee.slot))
    result = (out.2.2, out.2.1) ∧ Jrnl
      (apr0AllocationState s cdo principal tvl pendingFees pendingFees expected) t := by
  simp only [apr0Ready] at h
  peel principal s1 hp
  obtain ⟨hpv, hs1⟩ := getStorage_inv hp
  subst s1
  rw [hpv] at h
  have hpne : (s.readSlot IdleCreditVault.apr0TotalPrincipal.slot == 0) = false :=
    beq_eq_false_iff_ne.mpr hP
  simp only [hpne, Bool.false_eq_true, if_false, pure_bind_c] at h
  peel apr s2 hapr
  obtain ⟨-, hs2⟩ := getStorage_inv hapr
  subst s2
  split at h
  · peel ignored u hrevert
    exact absurd hrevert revertCustomError_not_success
  · exact apr0Allocate_success href hne h


def apr0Expected (s : ContractState) (cdo : Address) (interest : Uint256) : Uint256 :=
  if interest > 1 then interest else
    s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.expectedEpochInterest.slot)

def apr0PreparationValues (s : ContractState) (cdo strat tok : Address) (interest : Uint256) : Uint256 × Uint256 × Uint256 :=
  let principal := s.readSlot IdleCreditVault.apr0TotalPrincipal.slot
  let pending := s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.pendingWithdrawFees.slot)
  apr0Allocation principal (apr0Tvl s cdo strat tok) pending pending (apr0Expected s cdo interest)
    (s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.fee.slot))

def apr0PreparationState (s : ContractState) (cdo strat tok : Address) (interest : Uint256) : ContractState :=
  let principal := s.readSlot IdleCreditVault.apr0TotalPrincipal.slot
  let pending := s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.pendingWithdrawFees.slot)
  apr0AllocationState s cdo principal (apr0Tvl s cdo strat tok) pending pending (apr0Expected s cdo interest)

set_option maxHeartbeats 2000000 in
theorem apr0Prepare_principal_success {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {interest : Uint256} {s t : ContractState} {result : Uint256 × Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (hC : s.readAddrSlot IdleCreditVault.idleCDO.slot = cdo)
    (hP : s.readSlot IdleCreditVault.apr0TotalPrincipal.slot ≠ 0)
    (hcs : cdo ≠ strat) (hct : cdo ≠ tok) (hst : strat ≠ tok)
    (hST : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hTok : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.token.slot = tok)
    (h : IdleCreditVault.prepareStopEpochWithApr0 ctx interest s = .success result t) :
    result = ((apr0PreparationValues s cdo strat tok interest).2.2,
      (apr0PreparationValues s cdo strat tok interest).2.1) ∧
      Jrnl (apr0PreparationState s cdo strat tok interest) t := by
  rw [apr0Prepare_segments, apr0Entry_ready] at h
  simp only [apr0EntryReady, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._cdoPendingWithdrawFees, IdleCreditVault._cdoExpectedEpochInterest,
    bind_assoc_c, pure_bind_c] at h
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
  rw [hfv] at h
  peel tvl s5 htvl
  obtain ⟨hval, c5, r5, hs5⟩  := apr0CdoTvl_value (s := withCallsRd s c4 r4) href hne hcs hct hst hST hTok htvl
  subst s5
  change tvl = apr0Tvl s cdo strat tok at hval
  rw [hval] at h
  have finish (e c r)
      (hready : apr0Ready ctx cdo (apr0Tvl s cdo strat tok)
        (s.storageWords (.contractSlot cdo.toNat IdleCDOEpochVariant.pendingWithdrawFees.slot))
        (apr0Expected s cdo interest) (withJ s e c r) = .success result t) :
      result = ((apr0PreparationValues s cdo strat tok interest).2.2,
        (apr0PreparationValues s cdo strat tok interest).2.1) ∧
        Jrnl (apr0PreparationState s cdo strat tok interest) t := by
    obtain ⟨hr, hj⟩ := apr0Ready_success (s := withJ s e c r) href hne hP hready
    rw [apr0AllocationState_withJ] at hj
    exact ⟨hr, hj.of_withJ⟩
  by_cases hi : interest > 1
  · rw [if_pos hi] at h
    apply finish s.events c5 r5
    simpa only [apr0Expected, if_pos hi, withCallsRd, withJ] using h
  · rw [if_neg hi] at h
    peel expected s6 hexpected
    have hev := request_linkedWord_read (e := withCallsRd (withCallsRd s c4 r4) c5 r5) href (fld := IdleCDOEpochVariant.expectedEpochInterest)
      (fun w => rfl) (Links.paretoLinks_expectedEpochInterest cdo strat tok) hne hexpected
    obtain ⟨c6, r6, hs6⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hexpected
    subst s6
    rw [hev] at h
    apply finish s.events c6 r6
    simpa only [apr0Expected, if_neg hi, withCallsRd, withJ] using h


end ParetoCreditVault.Audit.Verity.Source.Steps
