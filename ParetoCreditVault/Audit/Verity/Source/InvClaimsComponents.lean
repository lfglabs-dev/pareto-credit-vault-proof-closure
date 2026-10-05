import ParetoCreditVault.Audit.Verity.Source.InvClaimsStamp

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsComponents
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo NormalClaimClosure
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The claim clauses already covered by generated execution summaries.
The remaining accounting/receipt/price composition is separate. -/
def FramedClauses (s : ContractState) : Prop :=
  DeployState s ∧ APR0StampRange s ∧ ClosedPoolAPR0 s ∧ ReserveBound s ∧
  (∀ e : Uint256, (s.storageWords (.scoped (strategyOf s).toNat (.mapUint 229 e))).val =
    instantEpochBucket s e) ∧
  TrancheConsistency s ∧ RunningPaused s ∧ DefaultPhase s ∧ LossPriceEpochs s

theorem strategy_framedClauses {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {user : Address} {amount : Uint256}
    (hi : ClosureInvD s)
    (h : IdleCreditVault.claimWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success amount t) :
    FramedClauses (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hp := hi.1.1.1.phase4
  exact ⟨strategy_claimWithdrawRequest_preserves_DeployState hi.1.1.1.1 h,
    strategy_claimWithdrawRequest_preserves_stamp hp h,
    strategy_claimWithdrawRequest_preserves_closedPool hp h,
    strategy_claimWithdrawRequest_preserves_reserve hp h,
    strategy_claimWithdrawRequest_preserves_instant_epochs hp h,
    strategy_claimWithdrawRequest_preserves_TrancheConsistency hi h,
    strategy_claimWithdrawRequest_preserves_RunningPaused hi h,
    strategy_claimWithdrawRequest_preserves_DefaultPhase hi h,
    strategy_claimWithdrawRequest_preserves_lossPriceEpochs ⟨hi.1.1.1,hi.2⟩ h⟩

theorem cdo_framedClauses {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {v : Unit}
    (hi : ClosureInvD s)
    (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) : FramedClauses t := by
  obtain ⟨amount,q,hq,rfl⟩ := cdo_claimWithdrawRequest_hop hi h
  exact strategy_framedClauses hi hq

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsComponents
