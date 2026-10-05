import ParetoCreditVault.Audit.Verity.Source.G1Apr0StopAccounts

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option Elab.async false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Steps StepsCdo Cdo Strategy Invariant Apr0Full Steps.StopValuesSupport

/-- The generated public cash override stop followed immediately by the user's
original settlement satisfies the independent predicate with its actual net
and original stop bucket. No rate, principal or past-stamp transport premise
is supplied. This covers the two-call episode, not arbitrary later public calls. -/
theorem public_stop_immediate_settlement_under_facts_fresh
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256}
    {s t settled : ContractState} {u : Address}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0) (hf : Apr0RateFresh s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hpos : 0 < ((strategyView s).readSlot 218).val)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hp : principal (strategyView s) u ≠ 0)
    (hstamp : requestEpoch (strategyView s) u = epoch (strategyView s))
    (hstop : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t)
    (hsettle : IdleCreditVault._settleApr0 u (strategyView t) = .success () settled) :
    ∃ (v z : ContractState),
      Jrnl (skimState s (tokenOf s)) v ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx (strategyOf s) interest v =
        .success ((stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.2,
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.1) z ∧
      ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
        (principal (strategyView s) u).val
        ((settledPrincipal settled u).val - (settledPrincipal (strategyView t) u).val)
        ((settledInterest settled u).val - (settledInterest (strategyView t) u).val)
        ((principal (strategyView s) u).val *
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).1.val /
          epochPrincipalSum (strategyView s) (epoch (strategyView s))) ∧
      principal settled u = 0 ∧ requestEpoch settled u = 0 := by
  have hP : s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 := by
    intro hz
    change ((strategyView s).readSlot 218) = 0 at hz
    rw [hz] at hpos
    exact Nat.not_lt_zero _ hpos
  have hI : StopInv (strategyOf s) (tokenOf s) (aaOf s) s :=
    ⟨deployment_cdoFrm hi.deployment (fun _ => True), hi.deployment.cdo.aa_eq,
      hi.deployment.cdo.ne_aa, hi.deployment.tranche_fresh.2.1⟩
  have hstop' : IdleCDOEpochVariant._stopEpoch ctx 0 interest 0 s = .success () t := by
    simpa only [IdleCDOEpochVariant.stopEpoch] using hstop
  have hrel := (stopEpoch_frame ctx (strategyOf s) (tokenOf s) (aaOf s) 0 interest 0)
    s () t hI hstop'
  have hstrategy : strategyOf t = strategyOf s := hrel.2.base.strat_eq
  have haccount := public_override_nonempty_cash_account_frame hi hInterest href hP hM hnd hstop
  have hwords (offset : Nat) :
      (strategyView t).readMapChain 219 [u.toNat] offset =
        (strategyView s).readMapChain 219 [u.toNat] offset := by
    simpa [strategyView, hstrategy, strategyAccountWord,
      ContractState.readMapChain, ContractState.storageMapChain,
      ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot] using haccount u offset
  have hprincipal : principal (strategyView t) u = principal (strategyView s) u := hwords 0
  have hrequest : requestEpoch (strategyView t) u = epoch (strategyView s) :=
    (hwords 1).trans hstamp
  have hep := public_override_nonempty_cash_epoch_nat hi hInterest href hP hM hnd hstop
  have htEpoch : epoch (strategyView t) = strategySlot t (strategyOf s) 216 := by
    simp [epoch, strategyView, hstrategy, ContractState.readSlot, ContractState.storage,
      ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StopValuesSupport.strategySlot]
  have hsEpoch : epoch (strategyView s) = strategySlot s (strategyOf s) 216 := rfl
  have he : ¬ requestEpoch (strategyView t) u ≥ epoch (strategyView t) := by
    intro hge
    have hgeval := hge
    change (epoch (strategyView t)).val ≤ (requestEpoch (strategyView t) u).val at hgeval
    rw [hrequest, htEpoch, hep, ← hsEpoch] at hgeval
    omega
  have hrate : (strategyView t).readMapUint 220 (requestEpoch (strategyView t) u) =
      strategyRate t (strategyOf s) (epoch (strategyView s)) := by
    rw [hrequest]
    simp [strategyView, hstrategy, ContractState.readMapUint, ContractState.storageMapUint,
      ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      strategyRate, StorageKey.isPlainNonSlot, IdleCreditVault.apr0RateByEpoch]
  exact public_stop_settlement_under_transport hi hInterest hn hf href hpos hM hnd
    hstop hsettle (by rw [hprincipal]; exact hp) he hrate hprincipal

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
