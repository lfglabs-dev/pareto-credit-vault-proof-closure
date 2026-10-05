import ParetoCreditVault.Audit.Verity.Source.InvClaimsStampCE
import ParetoCreditVault.Audit.Verity.Source.InvRequestWitness

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps APR0Closure
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Both markers written by the actual APR0 request arm's checked summary.
This is a branch observation, not a replacement public execution body. -/
theorem normalAPR0_request_stamps (s : ContractState) (amount principal endDate : Uint256)
    (user : Address) (hr : (s.readMapChain 219 [user.toNat] 1).val ≤ (s.readSlot 216).val)
    (ha : s.readSlot 217 = 0) (hd : endDate ≠ 0) :
    (normalWithdrawState s amount user principal endDate).readMap 215 user = s.readSlot 216 ∧
    (normalWithdrawState s amount user principal endDate).readMapChain 219 [user.toNat] 1 = s.readSlot 216 := by
  rw [normalAPR0_state s amount user principal endDate ha hd]
  let b := normalAPR0Basis s amount user principal endDate
  have he : b.readSlot 216 = s.readSlot 216 := normalBasis_slot _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  constructor
  · change (apr0RequestState b amount user).readMap 215 user = _
    have hf := apr0RequestState_frame b amount user (.map 215 user)
      (by simp) (by simp) (by simp) (by simp) (by simp)
    change (apr0RequestState b amount user).storageWords (.map 215 user) = _
    rw [hf]
    simp [b,normalAPR0Basis,strategyMoveState,mapState,ContractState.readSlot,
      ContractState.storage,ContractState.readMap,ContractState.storageMap,
      ContractState.writeMap,ContractState.writeSlot]
  · change (apr0RequestState b amount user).readMapChain 219 [user.toNat] 1 = _
    rw [request_stamp_current b amount user (by
      rw [normalBasis_words,he]; exact hr),he]

namespace InvRequestStampWitness
open Steps.Witness

theorem request_repairs_obstruction_stamps : ∃ q, ClosureInvD InvClaimsStampCE.before ∧
    RefinesPareto ctx InvClaimsStampCE.before.thisAddress (strategyOf InvClaimsStampCE.before)
      (tokenOf InvClaimsStampCE.before) ∧
    user ≠ InvClaimsStampCE.before.thisAddress ∧
    IdleCreditVault.requestWithdraw ctx 1 user 1
      (InvClaimsStampCE.before.enterHop InvClaimsStampCE.before.thisAddress (strategyOf InvClaimsStampCE.before)) =
      .success () q ∧
    q.readMap 215 user = 1 ∧ q.readMapChain 219 [user.toNat] 1 = 1 ∧
    q.readMapChain 219 [user.toNat] 0 = 201 ∧
    ClosureInvD (InvClaimsStampCE.before.exitHop q InvClaimsStampCE.before.thisAddress (strategyOf InvClaimsStampCE.before)) := by
  have hc : InvClaimsStampCE.before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf InvClaimsStampCE.before = strat := by decide +kernel
  have ht : tokenOf InvClaimsStampCE.before = tok := by decide +kernel
  have href : RefinesPareto ctx InvClaimsStampCE.before.thisAddress
      (strategyOf InvClaimsStampCE.before) (tokenOf InvClaimsStampCE.before) := by
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  have hu : user ≠ InvClaimsStampCE.before.thisAddress := by decide +kernel
  have hok : okB ((IdleCreditVault.requestWithdraw ctx 1 user 1).run
      (InvClaimsStampCE.before.enterHop InvClaimsStampCE.before.thisAddress (strategyOf InvClaimsStampCE.before))) = true := by decide +kernel
  obtain ⟨v,q,h⟩ := ok_of_okB hok
  cases v
  have hr := run_success_iff.mp h
  have hw : (match (IdleCreditVault.requestWithdraw ctx 1 user 1).run
      (InvClaimsStampCE.before.enterHop InvClaimsStampCE.before.thisAddress (strategyOf InvClaimsStampCE.before)) with
      | .success _ t => (t.readMap 215 user == 1) && (t.readMapChain 219 [user.toNat] 1 == 1) &&
          (t.readMapChain 219 [user.toNat] 0 == 201)
      | .revert _ _ => false) = true := by decide +kernel
  rw [h] at hw
  simp only [Bool.and_eq_true,beq_iff_eq] at hw
  exact ⟨q,InvClaimsStampCE.before_ClosureInvD,href,hu,hr,hw.1.1,hw.1.2,hw.2,
    strategy_requestWithdraw_preserves_ClosureInvD href InvClaimsStampCE.before_ClosureInvD hu hr⟩

theorem stamp_summary_nonvacuous : ∃ s q, (1 : Uint256) ≠ 0 ∧
    (s.readMapChain 219 [user.toNat] 1).val ≤ (s.readSlot 216).val ∧
    s.readSlot 217 = 0 ∧ (1000 : Uint256) ≠ 0 ∧
    IdleCreditVault.requestWithdraw ctx 1 user 1 s = .success () q ∧
    (normalWithdrawState s 1 user 1 1000).readMap 215 user = s.readSlot 216 ∧
    (normalWithdrawState s 1 user 1 1000).readMapChain 219 [user.toNat] 1 = s.readSlot 216 := by
  obtain ⟨q,_,_,_,h,_,_,_,_⟩ := request_repairs_obstruction_stamps
  let s := InvClaimsStampCE.before.enterHop InvClaimsStampCE.before.thisAddress
    (strategyOf InvClaimsStampCE.before)
  have hr : (s.readMapChain 219 [user.toNat] 1).val ≤ (s.readSlot 216).val := by decide +kernel
  have ha : s.readSlot 217 = 0 := by decide +kernel
  have hd : (1000 : Uint256) ≠ 0 := by decide +kernel
  have hp := normalAPR0_request_stamps s 1 1 1000 user hr ha hd
  exact ⟨s,q,by decide +kernel,hr,ha,hd,h,hp.1,hp.2⟩

end InvRequestStampWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
