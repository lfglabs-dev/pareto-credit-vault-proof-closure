import ParetoCreditVault.Audit.Verity.Source.InvClaimsStampSteps
import ParetoCreditVault.Audit.Verity.Source.InvClaimsComponents

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsStamp
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem current_enter {s : ContractState} (hi : StampCurrent s) :
    ActiveStampCurrent (s.enterHop s.thisAddress (strategyOf s)) := by
  intro u hp hs
  change (s.enterHop s.thisAddress (strategyOf s)).storageWords
    (.mapChain 219 [u.toNat] 0) ≠ 0 at hp
  rw [ClaimCore.enterHop_plainNonSlot s _ _ _ rfl] at hp
  change (s.enterHop s.thisAddress (strategyOf s)).storageWords
    (.mapChain 219 [u.toNat] 1) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.slot 216) at hs
  rw [ClaimCore.enterHop_plainNonSlot s _ _ _ rfl,ClaimCore.enterHop_slot] at hs
  change (s.enterHop s.thisAddress (strategyOf s)).storageWords (.map 215 u) =
    (s.enterHop s.thisAddress (strategyOf s)).storageWords (.slot 216)
  rw [ClaimCore.enterHop_plainNonSlot s _ _ _ rfl,ClaimCore.enterHop_slot]
  exact hi u hp hs

theorem current_exit {s t : ContractState}
    (hne : s.thisAddress.toNat ≠ (strategyOf s).toNat)
    (hs : strategyOf (s.exitHop t s.thisAddress (strategyOf s)) = strategyOf s)
    (hi : ActiveStampCurrent t) : StampCurrent (s.exitHop t s.thisAddress (strategyOf s)) := by
  intro u hp hc
  rw [hs,ClaimCore.exitHop_scoped_callee s t _ _ hne _ rfl] at hp
  rw [hs,ClaimCore.exitHop_scoped_callee s t _ _ hne _ rfl,
    ClaimCore.exitHop_contractSlot_callee s t _ _ hne] at hc
  rw [hs,ClaimCore.exitHop_scoped_callee s t _ _ hne _ rfl,
    ClaimCore.exitHop_contractSlot_callee s t _ _ hne]
  exact hi u hp hc

/-- Full generated strategy normal claims, including all four helper arms. -/
theorem strategy_claim_preserves_StampCurrent {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256}
    (hi : ClosureInvD s) (hstamp : StampCurrent s)
    (h : IdleCreditVault.claimWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success amount t) :
    StampCurrent (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf,_⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s)
    ctx user _ amount t (strategyTokenState_enter hi.1.1.1.1) h
  have wi := strategyTokenState_enter hi.1.1.1.1
  have hSU : (s.enterHop s.thisAddress (strategyOf s)).thisAddress.toNat ≠
      ((s.enterHop s.thisAddress (strategyOf s)).readAddrSlot 204).toNat := by
    rw [wi.this_eq,wi.underlying_eq]
    exact wi.ne_token
  have hn := natne hi.1.1.1.1.deployment.cdo.ne_strat
  have ha : AddrKeep s (s.exitHop t s.thisAddress (strategyOf s)) := by
    have hh := AddrKeep.hop (f := fun _ => t) hn hf.addr
    exact ⟨rfl,rfl,hh.keys⟩
  apply current_exit hn
    (congrArg wordToAddress (ha.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial))
  exact claimWithdrawRequest_preserves_current hSU (current_enter hstamp) h

theorem cdo_claim_preserves_StampCurrent {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {v : Unit} (hi : ClosureInvD s) (hstamp : StampCurrent s)
    (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) : StampCurrent t := by
  obtain ⟨amount,q,hq,rfl⟩ := cdo_claimWithdrawRequest_hop hi h
  exact strategy_claim_preserves_StampCurrent hi hstamp hq

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsStamp
