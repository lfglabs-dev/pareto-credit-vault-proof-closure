import ParetoCreditVault.Audit.Verity.Source.InvClaimsPhase

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem trancheConsistency_of_claimTokenFrame {s t : ContractState}
    (hi : TrancheInvD s)
    (ho : DeployState (s.exitHop t s.thisAddress (strategyOf s)))
    (hf : StrategyTokenFrame (strategyOf s) (tokenOf s)
      (s.enterHop s.thisAddress (strategyOf s)) t)
    (hs : t.readSlot 2 = (s.enterHop s.thisAddress (strategyOf s)).readSlot 2)
    (hm : ∀ u, t.storageWords (.map 0 u) =
      (s.enterHop s.thisAddress (strategyOf s)).storageWords (.map 0 u)) :
    TrancheConsistency (s.exitHop t s.thisAddress (strategyOf s)) := by
  let out := s.exitHop t s.thisAddress (strategyOf s)
  have hn := natne hi.1.1.deployment.cdo.ne_strat
  have ha : AddrKeep s out := by
    have hh := AddrKeep.hop (f := fun _ => t) hn hf.addr
    exact ⟨rfl,rfl,hh.keys⟩
  have haa : aaOf out = aaOf s := congrArg wordToAddress (ha.keys (.addr 214) trivial)
  have hbb : bbOf out = bbOf s := congrArg wordToAddress (ha.keys (.addr 215) trivial)
  have ht : tokenOf out = tokenOf s := congrArg wordToAddress
    (ha.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
  have hc (tr : Address) (hct : s.thisAddress ≠ tr) (hp : TokenConsistency s tr 0 2) :
      TokenConsistency out tr 0 2 := by
    by_cases he : tr = tokenOf s
    · rw [he,← ht]; exact ho.underlying
    have hslots : out.storageWords (.contractSlot tr.toNat 2) = s.storageWords (.contractSlot tr.toNat 2) := by
      by_cases hst : tr = strategyOf s
      · subst tr
        rw [ClaimCore.exitHop_contractSlot_callee s t _ _ hn]
        change t.readSlot 2 = _
        rw [hs]; exact ClaimCore.enterHop_slot s _ _ 2
      · rw [exitHop_contractSlot_other_word s t _ _ _ _ (natne hct.symm) (natne hst),
          hf.parked _ (by simp [Fixed, natne hst, natne he]),
          enterHop_contractSlot_other s _ _ _ _ (natne hct.symm) (natne hst)]
    have hmaps (u : Address) : out.storageWords (.scoped tr.toNat (.map 0 u)) =
        s.storageWords (.scoped tr.toNat (.map 0 u)) := by
      by_cases hst : tr = strategyOf s
      · subst tr
        rw [ClaimCore.exitHop_scoped_callee s t _ _ hn _ rfl,hm,
          ClaimCore.enterHop_plainNonSlot s _ _ _ rfl]
      · rw [exitHop_scoped_other_word s t _ _ _ _ (natne hct.symm) (natne hst),
          hf.parked _ (by simp [Fixed, natne hst, natne he]),
          enterHop_scoped_other s _ _ _ _ (natne hct.symm) (natne hst)]
    constructor
    · simpa only [hslots,hmaps] using hp.balances_le_supply
    · exact (out.storageWords (.contractSlot tr.toNat 2)).isLt
  constructor
  · rw [haa]; exact hc _ hi.1.1.deployment.cdo.ne_aa hi.2.aa
  · rw [hbb]; exact hc _ hi.1.1.deployment.cdo.ne_bb hi.2.bb

theorem strategy_claimWithdrawRequest_preserves_TrancheConsistency {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {user : Address} {amount : Uint256}
    (hi : ClosureInvD s)
    (h : IdleCreditVault.claimWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success amount t) :
    TrancheConsistency (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf,_⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
    _ amount t (strategyTokenState_enter hi.1.1.1.1) h
  have wi := strategyTokenState_enter hi.1.1.1.1
  have hSU : (s.enterHop s.thisAddress (strategyOf s)).thisAddress.toNat ≠
      ((s.enterHop s.thisAddress (strategyOf s)).readAddrSlot 204).toNat := by
    rw [wi.this_eq,wi.underlying_eq]; exact wi.ne_token
  apply trancheConsistency_of_claimTokenFrame hi.1.1
    (strategy_claimWithdrawRequest_preserves_DeployState hi.1.1.1.1 h) hf
  · apply claimWithdrawRequest_frame hSU h (.slot 2) (Or.inl rfl)
    all_goals simp [FundedKey,PostDefaultKey,DefaultedKey,LossAdjustedKey]
  · intro u
    apply claimWithdrawRequest_frame hSU h (.map 0 u) (Or.inr rfl)
    all_goals simp [FundedKey,PostDefaultKey,DefaultedKey,LossAdjustedKey]

theorem strategy_claimWithdrawRequest_preserves_RunningPaused {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {user : Address} {amount : Uint256}
    (hi : ClosureInvD s)
    (h : IdleCreditVault.claimWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success amount t) :
    RunningPaused (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf,_⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
    _ amount t (strategyTokenState_enter hi.1.1.1.1) h
  exact hi.1.1.1.2.running_paused.transport
    (strategyToken_exit_callerSlot hi.1.1.1.1 hf _)
    (strategyToken_exit_callerSlot hi.1.1.1.1 hf _)

theorem cdo_claimWithdrawRequest_hop {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : ClosureInvD s)
    (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) :
    ∃ amount q, IdleCreditVault.claimWithdrawRequest ctx s.sender
      (s.enterHop s.thisAddress (strategyOf s)) = .success amount q ∧
      t = s.exitHop q s.thisAddress (strategyOf s) := by
  simp only [IdleCDOEpochVariant.claimWithdrawRequest,IdleCDOEpochVariant._strategyClaimWithdrawRequest,
    bind_assoc_c,pure_bind_c] at h
  peel strat q1 hStrat
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hStrat
  peel sender q2 hSender
  obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
  peel claimed q3 hClaim
  obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.1.1.1.1.deployment.cdo.ne_strat).mp hClaim
  obtain ⟨rfl,rfl⟩ := pure_success.mp h
  exact ⟨claimed,q,hq,rfl⟩

theorem cdo_claimWithdrawRequest_preserves_TrancheConsistency {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : ClosureInvD s)
    (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) : TrancheConsistency t := by
  obtain ⟨amount,q,hq,rfl⟩ := cdo_claimWithdrawRequest_hop hi h
  exact strategy_claimWithdrawRequest_preserves_TrancheConsistency hi hq

theorem cdo_claimWithdrawRequest_preserves_RunningPaused {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : ClosureInvD s)
    (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) : RunningPaused t := by
  obtain ⟨amount,q,hq,rfl⟩ := cdo_claimWithdrawRequest_hop hi h
  exact strategy_claimWithdrawRequest_preserves_RunningPaused hi hq

end ParetoCreditVault.Audit.Verity.Source.Invariant
