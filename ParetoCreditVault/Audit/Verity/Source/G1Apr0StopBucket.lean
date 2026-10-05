import ParetoCreditVault.Audit.Verity.Source.G1Apr0StopSuffix

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option Elab.async false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Steps StepsCdo Cdo Strategy Invariant Apr0Full Steps.StopValuesSupport

/-- Generated token skimming preserves every APR0 receipt word. -/
theorem stopSkim_apr0_account_frame {s : ContractState} {strat tok aa : Address}
    (hI : StopInv strat tok aa s) (user : Address) (offset : Nat) :
    (skimState s tok).storageWords (.scoped strat.toNat (.mapChain 219 [user.toNat] offset)) =
      s.storageWords (.scoped strat.toNat (.mapChain 219 [user.toNat] offset)) := by
  unfold skimState underlyingsToState
  split
  · rfl
  · apply hopEffect_sw (.scoped strat.toNat (.mapChain 219 [user.toNat] offset))
      (by simp [OwnAlias,natne hI.base.this_ne_strat.symm])
      (by simp [HopKey,StorageKey.isPlainNonSlot])
    by_cases hc : strat.toNat = (s.readAddrSlot tokenAddrSlot).toNat
    all_goals simp only [toInner,hc,if_true,if_false]
    all_goals apply erc20TransferState_sw <;> simp

/-- All-address epoch sums are preserved by the real skim effect. No finite
participant list or post-state accounting invariant is supplied. -/
theorem stopSkim_epochPrincipalSum_frame {s : ContractState} {strat tok aa : Address}
    (hI : StopInv strat tok aa s) (e : Uint256) :
    epochPrincipalSum ((skimState s tok).enterHop (skimState s tok).thisAddress strat) e =
      epochPrincipalSum (s.enterHop s.thisAddress strat) e := by
  have hw (user : Address) (offset : Nat) :
      ((skimState s tok).enterHop (skimState s tok).thisAddress strat).readMapChain 219 [user.toNat] offset =
        (s.enterHop s.thisAddress strat).readMapChain 219 [user.toNat] offset := by
    exact stopSkim_apr0_account_frame hI user offset
  unfold epochPrincipalSum
  apply Finset.sum_congr rfl
  intro user huser
  simp only [requestEpoch,principal]
  rw [hw _ 1,hw _ 0]

/-- The actual preparation's principal bucket equals the original stop
boundary's independently defined epoch principal sum. Only initial InvFacts
is used; no mid-transaction InvFacts or free bucket is assumed. -/
theorem skim_preparation_bucket_under_facts {s v : ContractState}
    (hi : InvInterface.InvFacts s)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hj : Jrnl (skimState s (tokenOf s)) v) :
    (v.enterHop v.thisAddress (strategyOf s)).readSlot 218 =
      (strategyView s).readSlot 218 ∧
    ((v.enterHop v.thisAddress (strategyOf s)).readSlot 218).val =
      epochPrincipalSum (strategyView s) (epoch (strategyView s)) := by
  have hI : StopInv (strategyOf s) (tokenOf s) (aaOf s) s :=
    ⟨deployment_cdoFrm hi.deployment (fun _ => True),hi.deployment.cdo.aa_eq,
      hi.deployment.cdo.ne_aa,hi.deployment.tranche_fresh.2.1⟩
  have hb : (v.enterHop v.thisAddress (strategyOf s)).readSlot 218 =
      (strategyView s).readSlot 218 := by
    change v.storageWords (.contractSlot (strategyOf s).toNat 218) = s.storageWords _
    rw [hj]
    exact stopSkim_stratSlot hI 218
  exact ⟨hb, (congrArg Core.Uint256.val hb).trans (bucket_under_facts hi hn)⟩

/-- The same public stop's actual preparation bucket and epoch are anchored
to the original boundary, and its resulting rates survive to the final
boundary. Neither mid-call InvFacts nor free bucket/net parameters are used. -/
theorem public_override_preparation_bucket_and_final_rate
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256} {s t : ContractState}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hP : s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hcall : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t) :
    ∃ (v z : ContractState),
      Jrnl (skimState s (tokenOf s)) v ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx (strategyOf s) interest v =
        .success ((stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.2,
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.1) z ∧
      ((v.enterHop v.thisAddress (strategyOf s)).readSlot 218).val =
        epochPrincipalSum (strategyView s) (epoch (strategyView s)) ∧
      epoch (v.enterHop v.thisAddress (strategyOf s)) = epoch (strategyView s) ∧
      (∀ e, strategyRate t (strategyOf s) e = strategyRate z (strategyOf s) e) := by
  obtain ⟨x,v,z,hjx,hjv,hprepare,hfinal⟩ :=
    public_override_nonempty_cash_preparation_final_rate hi hInterest href hP hM hnd hcall
  have hI : StopInv (strategyOf s) (tokenOf s) (aaOf s) s :=
    ⟨deployment_cdoFrm hi.deployment (fun _ => True),hi.deployment.cdo.aa_eq,
      hi.deployment.cdo.ne_aa,hi.deployment.tranche_fresh.2.1⟩
  obtain ⟨e,c,r,hx⟩ := hjx.exists'
  rw [hx,skimState_withJ] at hjv
  have hv := hjv.of_withJ
  have hb := skim_preparation_bucket_under_facts hi hn hv
  refine ⟨v,z,hv,hprepare,hb.2,?_,hfinal⟩
  change v.storageWords (.contractSlot (strategyOf s).toNat 216) = s.storageWords _
  rw [hv]
  exact stopSkim_stratSlot hI 216

/-- Rate at the original preparation epoch, including zero-net retention,
from the actual generated hop effect and a fresh pre-preparation rate. -/
theorem preparation_hop_rate_equation {v z : ContractState} {strat tok : Address}
    (interest : Uint256)
    (hz : Jrnl (stopPrepareApr0HopState v strat tok interest) z)
    (hf : strategyRate v strat (epoch (v.enterHop v.thisAddress strat)) = 0) :
    strategyRate z strat (epoch (v.enterHop v.thisAddress strat)) =
      EVM.Uint256.div (EVM.Uint256.mul
        (stopPrepareApr0HopValues v strat tok interest).1 1000000000000000000)
        ((v.enterHop v.thisAddress strat).readSlot 218) := by
  change z.storageWords _ = _
  rw [hz]
  change strategyRate (stopPrepareApr0HopState v strat tok interest) strat _ = _
  unfold stopPrepareApr0HopState
  rw [hop_strategyRate]
  change (apr0CommitState (v.enterHop v.thisAddress strat)
    ((v.enterHop v.thisAddress strat).readSlot 218)
    (stopPrepareApr0HopValues v strat tok interest).1).readMapUint 220
    (epoch (v.enterHop v.thisAddress strat)) = _
  have hr := apr0CommitState_rate (v.enterHop v.thisAddress strat)
    ((v.enterHop v.thisAddress strat).readSlot 218)
    (stopPrepareApr0HopValues v strat tok interest).1
  change (apr0CommitState (v.enterHop v.thisAddress strat)
    ((v.enterHop v.thisAddress strat).readSlot 218)
    (stopPrepareApr0HopValues v strat tok interest).1).readMapUint 220
    (epoch (v.enterHop v.thisAddress strat)) =
    (if (stopPrepareApr0HopValues v strat tok interest).1 != 0 then
      EVM.Uint256.div (EVM.Uint256.mul (stopPrepareApr0HopValues v strat tok interest).1
        1000000000000000000) ((v.enterHop v.thisAddress strat).readSlot 218)
    else strategyRate v strat (epoch (v.enterHop v.thisAddress strat))) at hr
  rw [hr]
  split
  · rfl
  · rename_i hzero
    have hn : (stopPrepareApr0HopValues v strat tok interest).1 = 0 := by simpa using hzero
    rw [hf,hn]
    exact (Core.Uint256.zero_div _).symm

/-- Final public-stop rate is determined by the actual preparation net and
original stop bucket, for positive and zero net. Original-boundary freshness
supplies the zero-rate base; all intermediate frames are generated-code results. -/
theorem public_override_actual_net_rate_under_facts_fresh
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256} {s t : ContractState}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0) (hf : Apr0RateFresh s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hP : s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hcall : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t) :
    ∃ (v z : ContractState),
      Jrnl (skimState s (tokenOf s)) v ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx (strategyOf s) interest v =
        .success ((stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.2,
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.1) z ∧
      ((v.enterHop v.thisAddress (strategyOf s)).readSlot 218).val =
        epochPrincipalSum (strategyView s) (epoch (strategyView s)) ∧
      strategyRate t (strategyOf s) (epoch (strategyView s)) =
        EVM.Uint256.div (EVM.Uint256.mul
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).1 1000000000000000000)
          ((strategyView s).readSlot 218) := by
  obtain ⟨v,z,hv,hprepare,hbucket,hepoch,hfinal⟩ :=
    public_override_preparation_bucket_and_final_rate hi hInterest hn href hP hM hnd hcall
  have hI : StopInv (strategyOf s) (tokenOf s) (aaOf s) s :=
    ⟨deployment_cdoFrm hi.deployment (fun _ => True),hi.deployment.cdo.aa_eq,
      hi.deployment.cdo.ne_aa,hi.deployment.tranche_fresh.2.1⟩
  have hk := (keep_stopSkim hI).of_jrnl hv
  have hiv : StopInv (strategyOf s) (tokenOf s) (aaOf s) v := by
    apply stopInv_of_keep hI hk
    rw [stopJrnl_readSlot hv,stopSkim_readSlot hI]
    exact hI.base.pb0
  have hcv : stratTok v (strategyOf s) IdleCreditVault.idleCDO.slot = v.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped (strategyOf s).toNat (.addr IdleCreditVault.idleCDO.slot))
      (natne hI.base.this_ne_strat.symm),hk.this_eq]
    exact hi.deployment.cdo.strat_cdo
  have hstv : v.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strategyOf s := by
    change wordToAddress _ = strategyOf s
    rw [hk.keys (.addr IdleCDOEpochVariant.strategyToken.slot) trivial]
    exact hi.deployment.cdo.stratTok_eq
  have hb := (skim_preparation_bucket_under_facts hi hn hv).1
  have hpv : v.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 := by
    change (v.enterHop v.thisAddress (strategyOf s)).readSlot 218 ≠ 0
    rw [hb]
    exact hP
  have hz := (stopPrepareApr0Hop_success (href_of_keep href hk) hiv hcv hstv hpv hprepare).2
  have hzero : strategyRate v (strategyOf s) (epoch (v.enterHop v.thisAddress (strategyOf s))) = 0 := by
    rw [hepoch]
    have hw : strategyRate v (strategyOf s) (epoch (strategyView s)) =
        strategyRate s (strategyOf s) (epoch (strategyView s)) := by
      change v.storageWords _ = s.storageWords _
      rw [hv]
      exact underlying_strategyRate s (strategyOf s) _ _ _ hI.base.this_ne_strat
    rw [hw]
    exact hf hn _ (Nat.le_refl _)
  have hr := preparation_hop_rate_equation interest hz hzero
  rw [hepoch,hb] at hr
  exact ⟨v,z,hv,hprepare,hbucket,(hfinal _).trans hr⟩

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
