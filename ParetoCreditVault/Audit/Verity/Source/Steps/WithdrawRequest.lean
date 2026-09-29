import ParetoCreditVault.Audit.Verity.Source.Steps.Apr0Request

namespace ParetoCreditVault.Audit.Verity.Source.Steps

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source.Strategy

/-- Net strategy-token storage effect of burning the CDO's principal and
minting the requested amount to the recipient. Sequential balance updates
also cover a recipient equal to the sender. -/
def strategyMoveState (s : ContractState) (burn mint : Uint256) (user : Address) : ContractState :=
  let debited := mapState s 101 s.sender (EVM.Uint256.sub (s.readMap 101 s.sender) burn)
  let supplied := debited.writeSlot 103 (EVM.Uint256.add (EVM.Uint256.sub (s.readSlot 103) burn) mint)
  mapState supplied 101 user (EVM.Uint256.add (debited.readMap 101 user) mint)

/-- Non-finalized request storage, parameterized by the observed epoch end. -/
def normalWithdrawState (s : ContractState) (amount : Uint256) (user : Address)
    (principal endDate : Uint256) : ContractState :=
  let moved := strategyMoveState s principal amount user
  let pending := if endDate == 0 then moved else
    moved.writeSlot 211 (EVM.Uint256.add (s.readSlot 211) amount)
  let epoch := s.readSlot 216
  let stamped := mapState pending 215 user epoch
  if s.readSlot 217 == 0 && !(endDate == 0) then apr0RequestState stamped amount user
  else
    let aggregate := mapState stamped 209 user (EVM.Uint256.add (s.readMap 209 user) amount)
    aggregate.writeMapChain 226 [user.toNat, epoch.val] 0
      (EVM.Uint256.add (s.readMapChain 226 [user.toNat, epoch.val] 0) amount)

/-- Complete request post-storage, including initialization and the
finalized-recovery branch. The observation argument is used only by the
nonzero, non-finalized branch. -/
def strategyWithdrawState (s : ContractState) (amount : Uint256) (user : Address)
    (principal endDate : Uint256) : ContractState :=
  let initialized := requestInitializedState s
  if amount == 0 then initialized
  else if initialized.readSlot 225 != 0 then
    mapState (strategyMoveState initialized amount amount user) 227 user amount
  else normalWithdrawState initialized amount user principal endDate

/-- The generated authorization helper also establishes the CDO target. -/
theorem request_onlyCDO_state {s t : ContractState} {u : Unit}
    (h : IdleCreditVault._onlyIdleCDO s = .success u t) :
    t = s ∧ s.sender = s.readAddrSlot 205 := by
  simp only [IdleCreditVault._onlyIdleCDO] at h
  request_run
  all_goals simp_all [IdleCreditVault.idleCDO]

/-- The generated request-presence query does not change state. -/
theorem request_hasRequest_state (user : Address) {s t : ContractState} {v : Bool}
    (h : IdleCreditVault._hasWithdrawRequest user s = .success v t) : t = s := by
  simp [IdleCreditVault._hasWithdrawRequest, IdleCreditVault.structMember, pure_bind_c] at h
  request_run
  rfl

/-- The generated CDO observation only updates the call journal and return buffer. -/
theorem request_endDate_frame (ctx : Contracts.ExecutableCallContext) (cdo : Address)
    {s t : ContractState} {v : Uint256}
    (h : IdleCreditVault._cdoEpochEndDate ctx cdo s = .success v t) : Frame s t := by
  simp only [IdleCreditVault._cdoEpochEndDate] at h
  request_run
  exact staticCall_frame (α := Uint256) _ _ _ _ _ _ _ _ _ (by assumption)

/-- An actual generated CDO observation at a state with precisely the
initialized storage. This will be discharged through the linked context. -/
def RequestEndRead (ctx : Contracts.ExecutableCallContext) (s : ContractState)
    (endDate : Uint256) : Prop :=
  ∃ before after, Frame (requestInitializedState s) before ∧
    IdleCreditVault._cdoEpochEndDate ctx (before.readAddrSlot 205) before =
      ContractResult.success endDate after

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
/-- Success inversion retaining the actual CDO observation. This intermediate
summary has no oracle assumption; the public summary will resolve the
observation using context refinement. -/
theorem strategy_requestWithdraw_execution (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) (user : Address) (principal : Uint256)
    {s t : ContractState} {v : Unit}
    (h : (IdleCreditVault.requestWithdraw ctx amount user principal).run s = .success v t) :
    s.sender = s.readAddrSlot 205 ∧ ∃ endDate,
      (amount = 0 ∨ (requestInitializedState s).readSlot 225 ≠ 0 ∨ RequestEndRead ctx s endDate) ∧
      t = { strategyWithdrawState s amount user principal endDate with
        events := t.events, calls := t.calls, returndata := t.returndata } := by
  rw [run_success_iff] at h
  simp only [IdleCreditVault.requestWithdraw, bind_assoc_c, pure_bind_c] at h
  peel u0 s0 hcaller
  obtain ⟨heq0, hcallerAddr⟩ := request_onlyCDO_state hcaller
  subst s0
  refine ⟨hcallerAddr, ?_⟩
  peel u1 s1 hinit
  obtain ⟨ci, ri, heq1⟩ := requestInitialized_success ctx hinit
  subst s1
  by_cases hz : amount = 0
  · simp [hz] at h
    request_run
    refine ⟨0, Or.inl hz, ?_⟩
    simp [strategyWithdrawState, hz, withCallsRd]
  · simp [hz] at h
    peel snd s2 hsender
    obtain ⟨hvs, hss⟩ := msgSender_inv hsender
    subst s2
    subst snd
    peel finalized s3 hfinal
    obtain ⟨hvf, hsf⟩ := getStorage_inv hfinal
    subst s3
    subst finalized
    by_cases hf : (requestInitializedState s).readSlot 225 = 0
    · simp [IdleCreditVault.defaultRecoveryFinalized, hf] at h
      peel cdo s4 hcdo
      obtain ⟨hvc, hsc⟩ := getStorageAddr_inv hcdo
      subst s4
      subst cdo
      peel endDate s5 hread
      have hevidence : RequestEndRead ctx s endDate := ⟨_, _, ⟨ci, ri, rfl⟩, hread⟩
      obtain ⟨ce, re, hse⟩ := request_endDate_frame ctx _ hread
      subst s5
      simp [IdleCreditVault._burn, IdleCreditVault._mint,
        IdleCreditVault._beforeTokenTransfer, IdleCreditVault._afterTokenTransfer,
        IdleCreditVault.structMember, Contracts.emit, bind_assoc_c, pure_bind_c, ite_bind_c] at h
      request_run
      all_goals try obtain rfl := requestWithdrawApr0_success amount user (by assumption)
      all_goals refine ⟨endDate, Or.inr (Or.inr hevidence), ?_⟩
      all_goals clear hcaller hinit hsender hfinal hcdo hread hevidence
      all_goals simp_all [strategyWithdrawState, normalWithdrawState, strategyMoveState,
        IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.epochNumber,
        IdleCreditVault.pendingWithdraws, IdleCreditVault.lastWithdrawRequest,
        IdleCreditVault.unscaledApr, IdleCreditVault.withdrawsRequests,
        IdleCreditVault.withdrawsRequestsByEpoch, Contracts.MappingKeyWord.words,
        ContractState.readSlot_writeSlot_same, ContractState.readSlot_writeSlot_other]
      all_goals simp [withEvent, withCallsRd, hcallerAddr]
    · have hfraw : s.readSlot 225 ≠ 0 := by simpa using hf
      simp [IdleCreditVault.defaultRecoveryFinalized, hfraw] at h
      peel hasRequest shas hhas
      obtain rfl := request_hasRequest_state user hhas
      clear hhas
      simp only [IdleCreditVault._burn, IdleCreditVault._mint,
        IdleCreditVault._beforeTokenTransfer, IdleCreditVault._afterTokenTransfer,
        Contracts.emit, bind_assoc_c, pure_bind_c, ite_bind_c] at h
      request_run
      all_goals refine ⟨0, Or.inr (Or.inl hf), ?_⟩
      all_goals clear hcaller hinit hsender hfinal
      all_goals simp_all [strategyWithdrawState, strategyMoveState,
        IdleCreditVault._balances, IdleCreditVault._totalSupply,
        IdleCreditVault.postDefaultRequests, ContractState.readSlot_writeSlot_same]
      all_goals simp [withEvent, withCallsRd, hcallerAddr]

end ParetoCreditVault.Audit.Verity.Source.Steps
