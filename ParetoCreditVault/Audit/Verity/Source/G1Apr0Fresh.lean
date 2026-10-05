import ParetoCreditVault.Audit.Verity.Source.InvariantEpochControlScope
import ParetoCreditVault.Audit.Verity.Source.G1Apr0
import ParetoCreditVault.Audit.Verity.Source.Deployment

set_option autoImplicit false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Apr0Full Invariant InitializationFrame

/-- Transaction-boundary freshness requested from INV-1. A stop may write the
current rate before its deposit advances the epoch; this is not a mid-call invariant. -/
def Apr0RateFresh (s : ContractState) : Prop :=
  s.readSlot Cdo.IdleCDOEpochVariant.defaulted.slot = 0 →
    ∀ e : Uint256, (epoch (strategyView s)).val ≤ e.val →
      (strategyView s).readMapUint 220 e = 0

/-- All zero mapping worlds imply freshness, independently of scalar epochs. -/
theorem Apr0RateFresh_of_maps {s : ContractState} (h : MapsZero s) :
    Apr0RateFresh s := by
  intro _ e _
  have hz := maps_enter s s.thisAddress (strategyOf s) h
  exact hz.1 (.mapUint 220 e) rfl

/-- Fresh generated initialization establishes the requested freshness clause. -/
theorem run_Apr0RateFresh
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Deployment.Fresh s)
    (h : Deployment.run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Apr0RateFresh (t.enterHop owner cdo) := by
  have hi : MapsZero s := ⟨fun _ _ => hfresh _, fun _ _ _ => hfresh _⟩
  have hz := (Deployment.run_maps cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name s v t hi h).2
  exact Apr0RateFresh_of_maps (maps_enter t owner cdo hz)

/-- Joint generated fresh-deployment fixture, without a storage patch. -/
theorem deployment_after_Apr0RateFresh : Apr0RateFresh Deployment.Witness.after :=
  Apr0RateFresh_of_maps Deployment.Witness.after_maps_zero

/-- The default guard makes freshness unconditional on a default boundary. -/
theorem Apr0RateFresh_of_default {s : ContractState}
    (h : s.readSlot Cdo.IdleCDOEpochVariant.defaulted.slot ≠ 0) :
    Apr0RateFresh s := by
  intro hn
  exact False.elim (h hn)

/-- A generated public CDO parameter update preserves freshness; it changes
only the duration/buffer scalar slots and authorization returndata. -/
theorem setEpochParams_preserves_Apr0RateFresh {s t : ContractState}
    {duration buffer : Uint256} (hf : Apr0RateFresh s)
    (hcall : Cdo.IdleCDOEpochVariant.setEpochParams duration buffer s = .success () t) :
    Apr0RateFresh t := by
  obtain ⟨rd, rfl⟩ := Steps.stopEpoch_setEpochParams_success _ _ _ _ hcall
  simp only [Apr0RateFresh, strategyView, epoch,
    ContractState.enterHop_readSlot, ContractState.enterHop_readMapUint] at hf ⊢
  simpa [strategyOf,
    ContractState.enterHop_readSlot, ContractState.enterHop_readMapUint,
    ContractState.readAddrSlot, ContractState.storageAddr, ContractState.readSlot,
    ContractState.storage, ContractState.writeSlot,
    Cdo.IdleCDOEpochVariant.epochDuration, Cdo.IdleCDOEpochVariant.bufferPeriod,
    Cdo.IdleCDOEpochVariant.defaulted, Cdo.IdleCDOEpochVariant.strategyToken] using hf

/-- Merged generated control frames keep all strategy rate keys and epochs. -/
theorem controlFrame_strategy_history {s t : ContractState}
    (hf : ControlFrame s t) :
    (∀ e : Uint256, (strategyView t).readMapUint 220 e = (strategyView s).readMapUint 220 e) ∧
      epoch (strategyView t) = epoch (strategyView s) := by
  have hs : strategyOf t = strategyOf s :=
    congrArg wordToAddress (hf.addr.keys (.addr 212) trivial)
  constructor
  · intro e
    simp only [strategyView, ContractState.enterHop_readMapUint]
    rw [hs]
    exact hf.maps _ _
  · simp only [epoch, strategyView, ContractState.enterHop_readSlot]
    rw [hs]
    exact hf.slots _ _

/-- Pause, unpause, emergency shutdown and restore preserve the requested
freshness clause on their real generated public CDO bodies. -/
theorem public_control_preserves_Apr0RateFresh (entry : EpochControlEntry)
    {s t : ContractState} {v : Unit} (hf : Apr0RateFresh s)
    (hcall : entry.body s = .success v t) : Apr0RateFresh t := by
  have hc := (epoch_control_body_frame entry s v t trivial hcall).1
  have hr := controlFrame_strategy_history hc
  have hd : t.readSlot Cdo.IdleCDOEpochVariant.defaulted.slot =
      s.readSlot Cdo.IdleCDOEpochVariant.defaulted.slot :=
    hc.scalar _ (by decide +kernel)
  intro hn e he
  rw [hr.2] at he
  rw [hr.1 e]
  exact hf (hd.symm.trans hn) e he

/-- Actual generated preparation rate in both positive and zero-net branches.
The denominator is the stop's actual principal word; InvFacts identifies its
value with the full epochPrincipalSum, rather than a free supplied bucket. -/
theorem preparation_rate_under_facts_fresh {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {interestArg : Uint256}
    {result : Uint256 × Uint256}
    (hi : InvInterface.InvFacts s)
    (hn : s.readSlot Cdo.IdleCDOEpochVariant.defaulted.slot = 0)
    (hf : Apr0RateFresh s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hP : (strategyView s).readSlot 218 ≠ 0)
    (hcall : Strategy.IdleCreditVault.prepareStopEpochWithApr0 ctx interestArg
      (strategyView s) = .success result t) :
    ((strategyView s).readSlot 218).val =
      epochPrincipalSum (strategyView s) (epoch (strategyView s)) ∧
    t.readMapUint 220 (epoch (strategyView s)) =
      EVM.Uint256.div (EVM.Uint256.mul
        (Steps.apr0PreparationValues (strategyView s) s.thisAddress
          (strategyOf s) (tokenOf s) interestArg).1 1000000000000000000)
        ((strategyView s).readSlot 218) := by
  have hw := hi.deployment.cdo
  have hj := (Steps.apr0Prepare_principal_success (s := strategyView s) href hw.ne_strat.symm hw.strat_cdo hP
    hw.ne_strat hw.ne_tok hw.strat_ne_tok
    ((Steps.stopHop_back_readAddrSlot s (strategyOf s) _).trans hw.stratTok_eq)
    ((Steps.stopHop_back_readAddrSlot s (strategyOf s) _).trans hw.tok_eq) hcall).2
  obtain ⟨e,c,r,rfl⟩ := hj.exists'
  refine ⟨bucket_under_facts hi hn, ?_⟩
  change (Steps.apr0CommitState (strategyView s) ((strategyView s).readSlot 218)
    (Steps.apr0PreparationValues (strategyView s) s.thisAddress
      (strategyOf s) (tokenOf s) interestArg).1).readMapUint 220 _ = _
  have hr := Steps.apr0CommitState_rate (strategyView s) ((strategyView s).readSlot 218)
    (Steps.apr0PreparationValues (strategyView s) s.thisAddress
      (strategyOf s) (tokenOf s) interestArg).1
  change (Steps.apr0CommitState (strategyView s) ((strategyView s).readSlot 218)
    (Steps.apr0PreparationValues (strategyView s) s.thisAddress
      (strategyOf s) (tokenOf s) interestArg).1).readMapUint 220 (epoch (strategyView s)) =
    (if (Steps.apr0PreparationValues (strategyView s) s.thisAddress
      (strategyOf s) (tokenOf s) interestArg).1 != 0 then
      EVM.Uint256.div (EVM.Uint256.mul
        (Steps.apr0PreparationValues (strategyView s) s.thisAddress
          (strategyOf s) (tokenOf s) interestArg).1 1000000000000000000)
        ((strategyView s).readSlot 218)
    else (strategyView s).readMapUint 220 (epoch (strategyView s))) at hr
  rw [hr]
  split
  · rfl
  · rename_i hz
    have hz0 : (Steps.apr0PreparationValues (strategyView s) s.thisAddress
      (strategyOf s) (tokenOf s) interestArg).1 = 0 := by simpa using hz
    rw [hf hn _ (Nat.le_refl _), hz0]
    exact (Core.Uint256.zero_div _).symm

/-- Generated preparation writes slot 220 only at its current epoch key.
In particular every key below the current epoch is framed. -/
theorem preparation_other_rate_frame {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {interestArg e : Uint256}
    {result : Uint256 × Uint256}
    (hi : InvInterface.InvFacts s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hP : (strategyView s).readSlot 218 ≠ 0)
    (he : e ≠ epoch (strategyView s))
    (hcall : Strategy.IdleCreditVault.prepareStopEpochWithApr0 ctx interestArg
      (strategyView s) = .success result t) :
    t.readMapUint 220 e = (strategyView s).readMapUint 220 e := by
  have hw := hi.deployment.cdo
  have hj := (Steps.apr0Prepare_principal_success (s := strategyView s) href hw.ne_strat.symm hw.strat_cdo hP
    hw.ne_strat hw.ne_tok hw.strat_ne_tok
    ((Steps.stopHop_back_readAddrSlot s (strategyOf s) _).trans hw.stratTok_eq)
    ((Steps.stopHop_back_readAddrSlot s (strategyOf s) _).trans hw.tok_eq) hcall).2
  obtain ⟨logs,c,r,rfl⟩ := hj.exists'
  change (Steps.apr0CommitState (strategyView s) ((strategyView s).readSlot 218)
    (Steps.apr0PreparationValues (strategyView s) s.thisAddress
      (strategyOf s) (tokenOf s) interestArg).1).readMapUint 220 e = _
  unfold Steps.apr0CommitState
  split <;> simp [ContractState.readMapUint, ContractState.writeSlot,
    ContractState.writeMapUint, ContractState.storageMapUint,
    Strategy.IdleCreditVault.apr0TotalPrincipal, Strategy.IdleCreditVault.pendingWithdraws,
    Strategy.IdleCreditVault.epochNumber, Strategy.IdleCreditVault.apr0RateByEpoch, epoch] at he ⊢
  all_goals aesop

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
