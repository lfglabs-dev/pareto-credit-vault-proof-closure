import ParetoCreditVault.Audit.Verity.Source.G1Apr0StopBucket
import ParetoCreditVault.Audit.Verity.Source.G1Apr0Deltas

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option Elab.async false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Steps StepsCdo Cdo Strategy Invariant Apr0Full Steps.StopValuesSupport

/-- Stronger explicit-transport fallback: the actual public stop supplies
its original bucket and actual intermediate preparation net. Transport is
needed only from the final public stop boundary to the later settlement.
This is not the requested arbitrary public trace theorem. -/
theorem public_stop_settlement_under_transport
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256}
    {s t q settled : ContractState} {u : Address}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0) (hf : Apr0RateFresh s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hpos : 0 < ((strategyView s).readSlot 218).val)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hstop : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t)
    (hsettle : IdleCreditVault._settleApr0 u q = .success () settled)
    (hp : principal q u ≠ 0) (he : ¬ requestEpoch q u ≥ epoch q)
    (hrate : q.readMapUint 220 (requestEpoch q u) =
      strategyRate t (strategyOf s) (epoch (strategyView s)))
    (hprincipal : principal q u = principal (strategyView s) u) :
    ∃ (v z : ContractState),
      Jrnl (skimState s (tokenOf s)) v ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx (strategyOf s) interest v =
        .success ((stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.2,
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.1) z ∧
      ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
        (principal (strategyView s) u).val
        ((settledPrincipal settled u).val - (settledPrincipal q u).val)
        ((settledInterest settled u).val - (settledInterest q u).val)
        ((principal (strategyView s) u).val *
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).1.val /
          epochPrincipalSum (strategyView s) (epoch (strategyView s))) ∧
      principal settled u = 0 ∧ requestEpoch settled u = 0 := by
  have hP : s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 := by
    intro hz
    change ((strategyView s).readSlot 218) = 0 at hz
    rw [hz] at hpos
    exact Nat.not_lt_zero _ hpos
  obtain ⟨v,z,hv,hprepare,hbucket,hfinal⟩ :=
    public_override_actual_net_rate_under_facts_fresh hi hInterest hn hf href hP hM hnd hstop
  have hd := generated_settlement_realized_deltas ((strategyView s).readSlot 218)
    (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).1
    hpos hsettle hp he (hrate.trans hfinal)
  have hb := bucket_under_facts hi hn
  refine ⟨v,z,hv,hprepare,?_,hd.2⟩
  simpa only [hprincipal,hb] using hd.1

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
