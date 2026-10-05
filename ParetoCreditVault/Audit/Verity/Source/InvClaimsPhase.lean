import ParetoCreditVault.Audit.Verity.Source.InvClaimsExclusions
import ParetoCreditVault.Audit.Verity.Source.InvariantClosureInstantClaims

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem strategy_claimWithdrawRequest_defaultPhaseFrame {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {user : Address} {amount : Uint256}
    (hi : InvD s)
    (h : IdleCreditVault.claimWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success amount t) :
    DefaultPhaseFrame s (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf,_⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
    _ amount t (strategyTokenState_enter hi.1) h
  have wi := strategyTokenState_enter hi.1
  have hSU : (s.enterHop s.thisAddress (strategyOf s)).thisAddress.toNat ≠
      ((s.enterHop s.thisAddress (strategyOf s)).readAddrSlot 204).toNat := by
    rw [wi.this_eq,wi.underlying_eq]; exact wi.ne_token
  apply defaultPhaseFrame_of_strategyTokenFrame hi hf
  intro n hp
  apply claimWithdrawRequest_frame hSU h (.slot n) (Or.inl rfl)
  all_goals rcases hp with rfl | rfl | rfl <;>
    simp [FundedKey,PostDefaultKey,DefaultedKey,LossAdjustedKey]

theorem strategy_claimWithdrawRequest_preserves_DefaultPhase {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {user : Address} {amount : Uint256}
    (hi : ClosureInvD s)
    (h : IdleCreditVault.claimWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success amount t) :
    DefaultPhase (s.exitHop t s.thisAddress (strategyOf s)) :=
  hi.1.2.transport (strategy_claimWithdrawRequest_defaultPhaseFrame hi.1.1.1 h)

theorem cdo_claimWithdrawRequest_preserves_DefaultPhase {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : ClosureInvD s)
    (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) : DefaultPhase t := by
  simp only [IdleCDOEpochVariant.claimWithdrawRequest,IdleCDOEpochVariant._strategyClaimWithdrawRequest,
    bind_assoc_c,pure_bind_c] at h
  peel strat q1 hStrat
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hStrat
  peel sender q2 hSender
  obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
  peel claimed q3 hClaim
  obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.1.1.1.1.deployment.cdo.ne_strat).mp hClaim
  obtain ⟨rfl,rfl⟩ := pure_success.mp h
  exact strategy_claimWithdrawRequest_preserves_DefaultPhase hi hq

end ParetoCreditVault.Audit.Verity.Source.Invariant
