import ParetoCreditVault.Audit.Verity.Source.InvClaimsReceiptsDispatch
import ParetoCreditVault.Audit.Verity.Source.InvClaimsStampClosure
import ParetoCreditVault.Audit.Verity.Source.InvClaimsLossWitness
import ParetoCreditVault.Audit.Verity.Source.InvClaimsDefaultWitness

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsJointWitness
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps Steps.Witness InvClaimsStamp InvClaimsComponents
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Every public claim hypothesis is witnessed together on the same generated
transaction. These support states do not assert deployment reachability. -/
def JointBranch (s : ContractState) (amount : Uint256) : Prop := ∃ q t,
  ClosureInvD s ∧ StampCurrent s ∧
  RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧ amount ≠ 0 ∧
  IdleCreditVault.claimWithdrawRequest ctx user
    (s.enterHop s.thisAddress (strategyOf s)) = .success amount q ∧
  IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t ∧
  t = s.exitHop q s.thisAddress (strategyOf s) ∧ StampCurrent t ∧ FramedClauses t ∧ NoOrphanReceipts t ∧ CdoNoReceipts t

theorem joint_of_execution {s : ContractState} {amount : Uint256}
    (hi : ClosureInvD s) (hs : StampCurrent s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hu : s.sender = user) (hn : amount ≠ 0)
    (hok : okB ((IdleCDOEpochVariant.claimWithdrawRequest ctx).run s) = true)
    (hv : (match (IdleCreditVault.claimWithdrawRequest ctx s.sender).run
        (s.enterHop s.thisAddress (strategyOf s)) with
      | .success a _ => a | .revert _ _ => 0) = amount) : JointBranch s amount := by
  obtain ⟨v,t,hr⟩ := ok_of_okB hok
  have h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t := by
    cases v; exact run_success_iff.mp hr
  obtain ⟨a,q,hq,he⟩ := cdo_claimWithdrawRequest_hop hi h
  rw [run_success_iff.mpr hq] at hv
  dsimp only at hv
  refine ⟨q,t,hi,hs,href,hn,?_,h,he,?_,?_,?_
    ⟩
  · simpa only [hu,hv] using hq
  · exact cdo_claim_preserves_StampCurrent hi hs h
  · exact cdo_framedClauses hi h
  · exact InvClaimsReceipts.cdo_claim_preserves_receipts hi h

theorem loss_joint : JointBranch InvClaimsLossWitness.before 100 := by
  apply joint_of_execution InvClaimsLossWitness.before_ClosureInvD
    (stampCurrent_of_zero_principal InvClaimsLossWitness.principal_zero)
  · have hc : InvClaimsLossWitness.before.thisAddress = cdo := by decide +kernel
    have hs : strategyOf InvClaimsLossWitness.before = strat := by decide +kernel
    have ht : tokenOf InvClaimsLossWitness.before = tok := by decide +kernel
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem default_joint (post : Bool) : JointBranch (InvClaimsDefaultWitness.before post) 200 := by
  apply joint_of_execution (InvClaimsDefaultWitness.before_ClosureInvD post)
    (stampCurrent_of_zero_principal (InvClaimsDefaultWitness.principal_zero post))
  · have hc : (InvClaimsDefaultWitness.before post).thisAddress = cdo := rfl
    have hs : strategyOf (InvClaimsDefaultWitness.before post) = strat := by cases post <;> decide +kernel
    have ht : tokenOf (InvClaimsDefaultWitness.before post) = tok := by cases post <;> decide +kernel
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  · rfl
  · decide +kernel
  · cases post <;> decide +kernel
  · cases post <;> decide +kernel

theorem funded_principal_zero (u : Address) :
    InvClaimsWitness.before.storageWords (.scoped (strategyOf InvClaimsWitness.before).toNat
      (.mapChain 219 [u.toNat] 0)) = 0 := by
  have hs : strategyOf InvClaimsWitness.before = strat := by decide +kernel
  rw [hs]
  simp [InvClaimsWitness.before,ClaimNonvacuity.before,CE4Deployed.before,
    CE4.before,epochDD,epochBase,cdoBase,Links.writeKey,Links.writeScopedAddr,
    ContractState.writeContractSlot,ContractState.writeSlot,ContractState.writeAddrSlot,
    ContractState.withStorageWords,Verity.defaultState,
    show strat.toNat = 3 from by decide +kernel,show tok.toNat = 4 from by decide +kernel,
    show cdo.toNat = 7 from by decide +kernel,
    show aa.toNat = 1 from by decide +kernel,show bb.toNat = 2 from by decide +kernel]

theorem funded_joint : JointBranch InvClaimsWitness.before 200 := by
  apply joint_of_execution InvClaimsWitness.before_ClosureInvD
    (stampCurrent_of_zero_principal funded_principal_zero)
  · have hc : InvClaimsWitness.before.thisAddress = cdo := by decide +kernel
    have hs : strategyOf InvClaimsWitness.before = strat := by decide +kernel
    have ht : tokenOf InvClaimsWitness.before = tok := by decide +kernel
    rw [hc,hs,ht]; exact pareto_refines _ _ _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsJointWitness
