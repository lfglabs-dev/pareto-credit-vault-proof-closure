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

private def jrnlFrm : Frm where
  R := Jrnl
  I := fun _ => True
  refl := Jrnl.refl
  trans := fun h1 h2 => by obtain ⟨e, c, r, rfl⟩ := h1.exists'; exact h2.of_withJ

private theorem hopCallView_jrnl {α : Type} {callee : Address} {body : Contract α}
    {s s' : ContractState} {v : α}
    (h : Contract.hopCallView callee body s = ContractResult.success v s') : Jrnl s s' := by
  unfold Contract.hopCallView at h
  split at h
  · split at h
    · simp only [ContractResult.success.injEq] at h
      rw [← h.2]
      rfl
    · cases h
  · split at h
    · simp only [ContractResult.success.injEq] at h
      rw [← h.2]
      rfl
    · cases h

private theorem stopUnifiedCap_jrnl (ctx : Contracts.ExecutableCallContext) (strat : Address)
    (pendingFees interest : Uint256) :
    Hoare jrnlFrm (stopUnifiedCap ctx strat pendingFees interest) := by
  simp -zeta only [stopUnifiedCap, IdleCDOEpochVariant._strategyMaxApr,
    IdleCDOEpochVariant._strategyApr0TotalPrincipal, IdleCDOEpochVariant._calcInterestWithApr,
    IdleCDOEpochVariant.getContractValue, IdleCDOEpochVariant._erc20BalanceOf]
  repeat' (first
    | exact fun _ _ _ _ h => ⟨hopCallView_jrnl h, trivial⟩
    | exact Hoare.stateless (fun _ _ _ h => (stopEpoch_checkNotAllowed_success _ _ _ h).2)
    | hoare_step)
  all_goals exact fun _ _ _ _ => ⟨rfl, trivial⟩

/-- Strip the optional `maxApr` cap check from a non-closing `stopS1` execution,
recording that the cap check modifies only external-call/event/returndata journal state. -/
theorem stopS1_cap_skip {ctx : Contracts.ExecutableCallContext}
    {strat : Address} {interest pendingFees : Uint256} {s t : ContractState}
    {k : Contract Unit}
    (h : (if (false == Bool.false && Decidable.decide (interest > 1)) = Bool.true then do
        let _maxApr ← IdleCDOEpochVariant._strategyMaxApr strat
        if (_maxApr != 0) = Bool.true then do
            let contractValue ← IdleCDOEpochVariant.getContractValue ctx
            let apr0Principal ← IdleCDOEpochVariant._strategyApr0TotalPrincipal strat
            let capBase ← Verity.Stdlib.Math.AddPanic.addPanic contractValue apr0Principal
            let cap ← IdleCDOEpochVariant._calcInterestWithApr capBase _maxApr
            let capWithFees ← Verity.Stdlib.Math.AddPanic.addPanic cap pendingFees
            IdleCDOEpochVariant._checkNotAllowed (Decidable.decide (interest > capWithFees))
            k
          else k
      else k) s = .success () t) :
    ∃ v, Jrnl s v ∧ k v = .success () t := by
  by_cases hgt : interest > 1
  · simp only [beq_self_eq_true, hgt, decide_true, Bool.and_true, if_true] at h
    rw [stopUnifiedCap_bind] at h
    peel capOk v hcap
    cases capOk
    exact ⟨v, (stopUnifiedCap_jrnl ctx strat pendingFees interest s () v trivial hcap).1, h⟩
  · simp only [beq_self_eq_true, hgt, decide_false, Bool.and_false, Bool.false_eq_true, if_false] at h
    exact ⟨s, Jrnl.refl s, h⟩

/-- Extract the real preparation prefix of the generated non-closing stop
segment. No empty-APR0 premise, substitute transition or historical frame is
assumed. The intermediate states are connected by actual generated calls,
modulo the read-only `maxApr` cap check (`Jrnl w wCap`). -/
theorem stopS1_preparation_prefix {ctx : Contracts.ExecutableCallContext}
    {newApr interest pendingFees : Uint256} {strat : Address} {s t : ContractState}
    (hcall : stopS1 ctx newApr interest 0 false strat pendingFees s = .success () t) :
    ∃ (v w wCap z : ContractState) (resolved : Uint256) (prepared : Uint256 × Uint256),
      IdleCDOEpochVariant._skimDonatedAssets ctx s = .success () v ∧
      IdleCDOEpochVariant._resolveStopEpochInterest interest v = .success resolved w ∧
      Jrnl w wCap ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved ctx strat resolved
        (wCap.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot != 0) wCap =
        .success prepared z := by
  have hne0 : ((0 : Uint256) != 0) = false := by decide
  simp only [stopS1, IdleCDOEpochVariant._beforeStopEpoch, hne0, Bool.false_eq_true, if_false, pure_bind_c] at hcall
  have h := hcall
  peel ignored v hskim
  cases ignored
  peel resolved w hresolve
  obtain ⟨wCap, hjcap, h⟩ := stopS1_cap_skip h
  peel isProg2 w2 hprog2
  obtain ⟨rfl, hw2⟩ := getStorage_inv hprog2; subst w2
  peel prepared z hprepare
  exact ⟨v,w,wCap,z,resolved,prepared,hskim,hresolve,hjcap,hprepare⟩

/-- A successful real public override stop contains a connected preparation
prefix, including the nonempty APR0 case. InvFacts supplies only deployment
wiring here; allocation and suffix transport are separate obligations. -/
theorem public_override_stop_preparation_prefix {ctx : Contracts.ExecutableCallContext}
    {interest : Uint256} {s t : ContractState}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (hcall : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t) :
    ∃ (u v w wCap z : ContractState) (resolved : Uint256) (prepared : Uint256 × Uint256),
      Jrnl s u ∧
      IdleCDOEpochVariant._skimDonatedAssets ctx u = .success () v ∧
      IdleCDOEpochVariant._resolveStopEpochInterest interest v = .success resolved w ∧
      Jrnl w wCap ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx (strategyOf s) resolved wCap =
        .success prepared z := by
  have hI : StopInv (strategyOf s) (tokenOf s) (aaOf s) s :=
    ⟨deployment_cdoFrm hi.deployment (fun _ => True), hi.deployment.cdo.aa_eq,
      hi.deployment.cdo.ne_aa, hi.deployment.tranche_fresh.2.1⟩
  have h : IdleCDOEpochVariant._stopEpoch ctx 0 interest 0 s = .success () t := by
    simpa only [IdleCDOEpochVariant.stopEpoch] using hcall
  rw [stopEpoch_segments] at h
  obtain ⟨u,hju,h1⟩ := stopS0_override_success hInterest hI h
  obtain ⟨v,w,wCap,z,resolved,prepared,hskim,hresolve,hjcap,hprepare⟩ := stopS1_preparation_prefix h1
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
  have hwcap_pb0 : wCap.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by
    rw [stopJrnl_readSlot hjcap]
    exact hf.2.base.pb0
  rw [hwcap_pb0, bne_self_eq_false] at hprepare
  exact ⟨u,v,v,wCap,z,resolved,prepared,hju,hskim,hresolve,hjcap,hprepare⟩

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
  peel ignored v0 hskim
  have hj0 := stopSkim_success href hI hskim
  have hf0 := stop_skim_frame (strat := strat) (tok := tok) (aa := aa) ctx s ignored v0 hI hskim
  peel resolved w hresolve
  rw [stopEpoch_resolveInterest_success interest v0 hf0.2.base.pb0] at hresolve
  cases hresolve
  obtain ⟨v, hjcap, h⟩ := stopS1_cap_skip h
  obtain ⟨ec, cc, rc, rfl⟩ := hjcap.exists'
  have hj : Jrnl (skimState s tok) (withJ v0 ec cc rc) := by
    obtain ⟨e, c, r, hvJ⟩ := hj0.exists'
    rw [hvJ]; rfl
  have hiv : StopInv strat tok aa (withJ v0 ec cc rc) :=
    stopInv_of_keep hf0.2 (keep_withJ v0 ec cc rc) hf0.2.base.pb0
  have hk := (keep_stopSkim hI).of_jrnl hj
  have hc : stratTok (withJ v0 ec cc rc) strat IdleCreditVault.idleCDO.slot =
      (withJ v0 ec cc rc).thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hp : (withJ v0 ec cc rc).storageWords
      (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 := by
    obtain ⟨e,c,r,hv⟩ := hj.exists'
    rw [hv, withJ_storageWords, stopSkim_stratSlot hI]
    exact hP
  have hst : (withJ v0 ec cc rc).readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat := by
    unfold ContractState.readAddrSlot ContractState.storageAddr
    rw [hk.keys (.addr IdleCDOEpochVariant.strategyToken.slot) trivial]
    exact hST
  have hvread (n : Nat) : (withJ v0 ec cc rc).readSlot n = s.readSlot n :=
    (stopJrnl_readSlot hj n).trans (stopSkim_readSlot hI n)
  peel isProg2 w2 hprog2
  obtain ⟨rfl, hw2⟩ := getStorage_inv hprog2; subst w2
  rw [hiv.base.pb0] at h
  simp only [bne_self_eq_false] at h
  change (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat interest >>= _)
    (withJ v0 ec cc rc) = .success () t at h
  peel result z hprepare
  obtain ⟨hr,hjp⟩ := stopPrepareApr0Hop_success (href_of_keep href hk) hiv hc hst hp hprepare
  have hfp := stop_prepare_frame ctx interest strat ⟨_, hiv, hiv.base.strat_eq.symm⟩ _ result z hiv hprepare
  rw [hr] at h
  peel pending u hpending
  obtain ⟨hvpend,hju⟩ := stopPendingWithdraws_value hfp.2.base.this_ne_strat hpending
  simp only [Bool.false_eq_true, if_false] at h
  peel minted u1 hminted
  obtain ⟨hmv,hu1⟩ := getStorage_inv hminted
  subst u1
  have hzread (n : Nat) : z.readSlot n = s.readSlot n :=
    ((stopJrnl_readSlot hjp n).trans (stopPrepareApr0Hop_readSlot interest hiv.base.this_ne_strat n)).trans (hvread n)
  have hm0 : minted = 0 :=
    hmv.trans ((stopJrnl_readSlot hju _).trans ((hzread _).trans hM))
  rw [hm0] at h
  simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false] at h
  exact ⟨withJ v0 ec cc rc,z,u,pending,hj,hjp,hpending,h⟩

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
      stopS1 ctx 0 interest 0 false strat (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) u = .success () t :=
  ⟨(stopEpoch_entry_success ctx 0 interest 0 s t hI.base.pb0
      (by rw [stopEpoch_segments]; exact h)).1,
    stopS0_override_success hi hI h⟩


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
