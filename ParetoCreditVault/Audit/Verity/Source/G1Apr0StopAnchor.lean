import ParetoCreditVault.Audit.Verity.Source.G1Apr0History
import ParetoCreditVault.Audit.Verity.Source.Steps.StopOverrideEntry
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Hop

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option Elab.async false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Steps StepsCdo Cdo Strategy Invariant
open ParetoCreditVault.Audit.Common.Exec

/-- Extract the real preparation prefix of the generated non-closing stop
segment. No empty-APR0 premise, substitute transition or historical frame is
assumed. The intermediate states are connected by actual generated calls. -/
theorem stopS1_preparation_prefix {ctx : Contracts.ExecutableCallContext}
    {newApr interest pendingFees : Uint256} {strat : Address} {s t : ContractState}
    (hcall : stopS1 ctx newApr interest 0 false strat pendingFees s = .success () t) :
    ∃ (v w z : ContractState) (resolved : Uint256) (prepared : Uint256 × Uint256),
      IdleCDOEpochVariant._skimDonatedAssets ctx s = .success () v ∧
      IdleCDOEpochVariant._resolveStopEpochInterest interest v = .success resolved w ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved ctx strat resolved
        (w.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot != 0) w =
        .success prepared z := by
  have hne0 : ((0 : Uint256) != 0) = false := by decide
  simp only [stopS1, IdleCDOEpochVariant._beforeStopEpoch, hne0, Bool.false_eq_true, if_false, pure_bind_c] at hcall
  have h := hcall
  peel ignored v hskim
  cases ignored
  peel resolved w hresolve
  peel isProg2 w2 hprog2
  obtain ⟨rfl, hw2⟩ := getStorage_inv hprog2; subst w2
  peel prepared z hprepare
  exact ⟨v,w,z,resolved,prepared,hskim,hresolve,hprepare⟩

/-- A successful real public override stop contains a connected preparation
prefix, including the nonempty APR0 case. InvFacts supplies only deployment
wiring here; allocation and suffix transport are separate obligations. -/
theorem public_override_stop_preparation_prefix {ctx : Contracts.ExecutableCallContext}
    {interest : Uint256} {s t : ContractState}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (hcall : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t) :
    ∃ (u v w z : ContractState) (resolved : Uint256) (prepared : Uint256 × Uint256),
      Jrnl s u ∧
      IdleCDOEpochVariant._skimDonatedAssets ctx u = .success () v ∧
      IdleCDOEpochVariant._resolveStopEpochInterest interest v = .success resolved w ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx (strategyOf s) resolved w =
        .success prepared z := by
  have hI : StopInv (strategyOf s) (tokenOf s) (aaOf s) s :=
    ⟨deployment_cdoFrm hi.deployment (fun _ => True), hi.deployment.cdo.aa_eq,
      hi.deployment.cdo.ne_aa, hi.deployment.tranche_fresh.2.1⟩
  have h : IdleCDOEpochVariant._stopEpoch ctx 0 interest 0 s = .success () t := by
    simpa only [IdleCDOEpochVariant.stopEpoch] using hcall
  rw [stopEpoch_segments] at h
  obtain ⟨u,hju,h1⟩ := stopS0_override_success hInterest hI h
  obtain ⟨v,w,z,resolved,prepared,hskim,hresolve,hprepare⟩ := stopS1_preparation_prefix h1
  obtain ⟨e, c, r, huJ⟩ := hju.exists'
  have hIu : StopInv (strategyOf s) (tokenOf s) (aaOf s) u := by
    rw [huJ]
    exact stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  have hf := stop_skim_frame (strat := strategyOf s) (tok := tokenOf s) (aa := aaOf s) ctx u () v hIu hskim
  have hw_eq : w = v := by
    rw [stopEpoch_resolveInterest_success interest v hf.2.base.pb0] at hresolve
    cases hresolve
    rfl
  subst w
  rw [hf.2.base.pb0, bne_self_eq_false] at hprepare
  exact ⟨u,v,v,z,resolved,prepared,hju,hskim,hresolve,hprepare⟩

/-- Nonempty APR0 preparation in the actual cash-stop segment, connected to
its remaining generated suffix. The returned values are calculated by the
original preparation, rather than independent allocation parameters. -/
theorem stopS1_nonempty_cash_preparation_suffix {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest pendingFees : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (h : stopS1 ctx 0 interest 0 false strat pendingFees s = .success () t) :
    ∃ (v z u : ContractState) (pending : Uint256),
      Jrnl (skimState s tok) v ∧
      Jrnl (stopPrepareApr0HopState v strat tok interest) z ∧
      IdleCDOEpochVariant._strategyPendingWithdraws strat z = .success pending u ∧
      stopS2 ctx 0 0 false strat interest
        (stopPrepareApr0HopValues v strat tok interest).2.1
        (stopPrepareApr0HopValues v strat tok interest).2.2 0
        (stopPrepareApr0HopValues v strat tok interest).2.2 false
        (stopPrepareApr0HopValues v strat tok interest).2.2 pending PUnit.unit u =
        .success () t := by
  have hne0 : ((0 : Uint256) != 0) = false := by decide
  simp only [stopS1, IdleCDOEpochVariant._beforeStopEpoch, hne0, Bool.false_eq_true, if_false, pure_bind_c] at h
  peel ignored v hskim
  have hj := stopSkim_success href hI hskim
  have hf := stop_skim_frame (strat := strat) (tok := tok) (aa := aa) ctx s ignored v hI hskim
  have hk := (keep_stopSkim hI).of_jrnl hj
  have hc : stratTok v strat IdleCreditVault.idleCDO.slot = v.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hp : v.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 := by
    obtain ⟨e,c,r,hv⟩ := hj.exists'
    rw [hv, withJ_storageWords, stopSkim_stratSlot hI]
    exact hP
  have hst : v.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat := by
    unfold ContractState.readAddrSlot ContractState.storageAddr
    rw [hk.keys (.addr IdleCDOEpochVariant.strategyToken.slot) trivial]
    exact hST
  have hvread (n : Nat) : v.readSlot n = s.readSlot n :=
    (stopJrnl_readSlot hj n).trans (stopSkim_readSlot hI n)
  peel resolved w hresolve
  rw [stopEpoch_resolveInterest_success interest v hf.2.base.pb0] at hresolve
  cases hresolve
  peel isProg2 w2 hprog2
  obtain ⟨rfl, hw2⟩ := getStorage_inv hprog2; subst w2
  rw [hf.2.base.pb0] at h
  simp only [bne_self_eq_false] at h
  change (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat interest >>= _) v = .success () t at h
  peel result z hprepare
  obtain ⟨hr,hjp⟩ := stopPrepareApr0Hop_success (href_of_keep href hk) hf.2 hc hst hp hprepare
  have hfp := stop_prepare_frame ctx interest strat ⟨v,hf.2,hf.2.base.strat_eq.symm⟩ v result z hf.2 hprepare
  rw [hr] at h
  peel pending u hpending
  obtain ⟨hvpend,hju⟩ := stopPendingWithdraws_value hfp.2.base.this_ne_strat hpending
  simp only [Bool.false_eq_true, if_false] at h
  peel minted u1 hminted
  obtain ⟨hmv,hu1⟩ := getStorage_inv hminted
  subst u1
  have hzread (n : Nat) : z.readSlot n = s.readSlot n :=
    ((stopJrnl_readSlot hjp n).trans (stopPrepareApr0Hop_readSlot interest hf.2.base.this_ne_strat n)).trans (hvread n)
  have hm0 : minted = 0 :=
    hmv.trans ((stopJrnl_readSlot hju _).trans ((hzread _).trans hM))
  rw [hm0] at h
  simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false] at h
  exact ⟨v,z,u,pending,hj,hjp,hpending,h⟩

/-- Public non-closing override entry with nonempty APR0: the actual prepared
state and values feed the remaining stop suffix in the same transaction. -/
theorem public_override_nonempty_cash_preparation_suffix
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256} {s t : ContractState}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hP : s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hcall : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t) :
    ∃ (x v z u : ContractState) (pending : Uint256),
      Jrnl s x ∧ Jrnl (skimState x (tokenOf s)) v ∧
      Jrnl (stopPrepareApr0HopState v (strategyOf s) (tokenOf s) interest) z ∧
      IdleCDOEpochVariant._strategyPendingWithdraws (strategyOf s) z = .success pending u ∧
      stopS2 ctx 0 0 false (strategyOf s) interest
        (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.1
        (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.2 0
        (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.2 false
        (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.2
        pending PUnit.unit u = .success () t := by
  have hI : StopInv (strategyOf s) (tokenOf s) (aaOf s) s :=
    ⟨deployment_cdoFrm hi.deployment (fun _ => True), hi.deployment.cdo.aa_eq,
      hi.deployment.cdo.ne_aa, hi.deployment.tranche_fresh.2.1⟩
  have h : IdleCDOEpochVariant._stopEpoch ctx 0 interest 0 s = .success () t := by
    simpa only [IdleCDOEpochVariant.stopEpoch] using hcall
  rw [stopEpoch_segments] at h
  obtain ⟨x,hjx,h1⟩ := stopS0_override_success hInterest hI h
  obtain ⟨e,c,r,hx⟩ := hjx.exists'
  subst x
  have hix := stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  have hC : stratTok s (strategyOf s) IdleCreditVault.idleCDO.slot = s.thisAddress :=
    hi.deployment.cdo.strat_cdo
  have hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strategyOf s :=
    hi.deployment.cdo.stratTok_eq
  obtain ⟨v,z,u,pending,hjv,hjz,hpending,hsuffix⟩ :=
    stopS1_nonempty_cash_preparation_suffix
      (href_of_keep href (keep_withJ s e c r)) hix hC hST hP hM h1
  exact ⟨withJ s e c r,v,z,u,pending,hjx,hjv,hjz,hpending,hsuffix⟩

set_option maxHeartbeats 2000000 in
/-- Successful generated override stop establishes the running entry guard
and retains the connected S1 suffix; no running hypothesis is supplied. -/
theorem stopS0_override_running_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest : Uint256} {s t : ContractState}
    (hi : interest > 1)
    (hI : StopInv strat tok aa s)
    (h : stopS0 ctx 0 interest 0 s = .success () t) :
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 ∧
    ∃ u, Jrnl s u ∧
      stopS1 ctx 0 interest 0 false strat (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) u = .success () t := by
  unfold stopS0 at h
  peel auth s1 hauth
  obtain ⟨rd, hs1⟩ := stopEpoch_authorize_state _ _ hauth
  subst s1
  peel mode s2 hmode
  rw [stopEpoch_mode_success {s with returndata := rd} hI.base.pb0] at hmode
  cases hmode
  gaddrK strategy hstrat
  have hst : strategy = strat := hstrat.trans hI.base.strat_eq
  subst strategy
  peel pendingFees s3 hfees
  obtain ⟨hpf, hs3⟩ := getStorage_inv hfees
  subst s3
  subst pendingFees
  peel running s4 hrunning
  obtain ⟨hrun, hs4⟩ := getStorage_inv hrunning
  subst s4
  peel now s5 hnow
  obtain ⟨-, hs5⟩ := blockTimestamp_inv hnow
  subst s5
  peel endDate s6 hendDate
  obtain ⟨-, hs6⟩ := getStorage_inv hendDate
  subst s6
  split at h
  · exact absurd h revertCustomError_not_success
  · have hrs : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by
      intro hz
      have hzrun : running = 0 := hrun.trans hz
      simp [hzrun] at *
    refine ⟨hrs, ?_⟩
    peel pending u hpending
    have hne : {s with returndata := rd}.thisAddress ≠
        {s with returndata := rd}.readAddrSlot IdleCDOEpochVariant.strategy.slot := by
      change s.thisAddress ≠ s.readAddrSlot strategySlot
      rw [hI.base.strat_eq]
      exact hI.base.this_ne_strat
    obtain ⟨-, hu⟩ := stopEpoch_pendingInstant_success _ _ _ hne hpending
    peel checked v hchecked
    cases checked
    obtain ⟨-, hv⟩ := stopEpoch_checkNotAllowed_success _ _ _ hchecked
    subst v
    have hne : interest ≠ 1 := by
      intro he
      rw [he] at hi
      exact (by decide : ¬ (1 : Uint256) > 1) hi
    have hz : (interest == 1) = false := beq_eq_false_iff_ne.mpr hne
    simp only [hz, hi, if_true, Bool.false_eq_true, pure_bind_c] at h
    peel checkedOverride w hoverride
    obtain ⟨-, hw⟩ := stopEpoch_checkNotAllowed_success _ _ _ hoverride
    subst w
    refine ⟨u, ?_, ?_⟩
    · rw [hu]
      rfl
    · change stopS1 ctx 0 interest 0 false (s.readAddrSlot strategySlot)
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) u = .success () t at h
      rw [hI.base.strat_eq] at h
      exact h


/-- Public generated override success establishes the running boundary guard. -/
theorem public_override_stop_running
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256} {s t : ContractState}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (hcall : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t) :
    s.readSlot IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 := by
  have hI : StopInv (strategyOf s) (tokenOf s) (aaOf s) s :=
    ⟨deployment_cdoFrm hi.deployment (fun _ => True), hi.deployment.cdo.aa_eq,
      hi.deployment.cdo.ne_aa, hi.deployment.tranche_fresh.2.1⟩
  have h : IdleCDOEpochVariant._stopEpoch ctx 0 interest 0 s = .success () t := by
    simpa only [IdleCDOEpochVariant.stopEpoch] using hcall
  rw [stopEpoch_segments] at h
  exact (stopS0_override_running_success hInterest hI h).1

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
