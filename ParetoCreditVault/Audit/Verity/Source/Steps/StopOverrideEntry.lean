import ParetoCreditVault.Audit.Verity.Source.Steps.StopCloseNormal
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

set_option maxHeartbeats 2000000 in
theorem stopS0_override_success_apr {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr interest : Uint256} {s t : ContractState}
    (hi : interest > 1)
    (hI : StopInv strat tok aa s)
    (h : stopS0 ctx apr interest 0 s = .success () t) :
    ∃ u, Jrnl s u ∧
      stopS1 ctx apr interest 0 false strat (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) u = .success () t := by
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
  obtain ⟨-, hs4⟩ := getStorage_inv hrunning
  subst s4
  peel now s5 hnow
  obtain ⟨-, hs5⟩ := blockTimestamp_inv hnow
  subst s5
  peel endDate s6 hendDate
  obtain ⟨-, hs6⟩ := getStorage_inv hendDate
  subst s6
  split at h
  · exact absurd h revertCustomError_not_success
  · peel pending u hpending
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
    have hne1 : interest ≠ 1 := by
      intro he
      rw [he] at hi
      exact (by decide : ¬ (1 : Uint256) > 1) hi
    have hz : (interest == 1) = false := beq_eq_false_iff_ne.mpr hne1
    simp only [hz, hi, if_true, Bool.false_eq_true, pure_bind_c] at h
    peel sf u1 hsf
    obtain ⟨-, c1, r1, hu1⟩ := stopEpoch_isSingleTrancheFixedRate_success _ u u1 sf (by rw [hu]; exact hne) hsf
    subst u1
    split at h
    · peel exp u2 hexp
      obtain ⟨-, hu2⟩ := getStorage_inv hexp
      subst u2
      split at h
      · peel rev u3 hrev
        exact absurd hrev revertCustomError_not_success
      · peel cur u3 hcur
        obtain ⟨-, hu3⟩ := stopEpoch_getUnscaledApr_success _ _ u3 cur (by rw [hu]; exact hne) hcur
        subst u3
        peel checkedOverride w hoverride
        obtain ⟨-, hw⟩ := stopEpoch_checkNotAllowed_success _ _ _ hoverride
        subst w
        refine ⟨{ withCallsRd u c1 r1 with returndata := [] }, ?_, ?_⟩
        · rw [hu]; rfl
        · change stopS1 ctx apr interest 0 false (s.readAddrSlot strategySlot)
            (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
            { withCallsRd u c1 r1 with returndata := [] } = .success () t at h
          rw [hI.base.strat_eq] at h
          exact h
    · split at h
      · peel rev u2 hrev
        exact absurd hrev revertCustomError_not_success
      · peel cur u2 hcur
        obtain ⟨-, hu2⟩ := stopEpoch_getUnscaledApr_success _ _ u2 cur (by rw [hu]; exact hne) hcur
        subst u2
        peel checkedOverride w hoverride
        obtain ⟨-, hw⟩ := stopEpoch_checkNotAllowed_success _ _ _ hoverride
        subst w
        refine ⟨{ withCallsRd u c1 r1 with returndata := [] }, ?_, ?_⟩
        · rw [hu]; rfl
        · change stopS1 ctx apr interest 0 false (s.readAddrSlot strategySlot)
            (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
            { withCallsRd u c1 r1 with returndata := [] } = .success () t at h
          rw [hI.base.strat_eq] at h
          exact h

theorem stopS0_override_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest : Uint256} {s t : ContractState}
    (hi : interest > 1)
    (hI : StopInv strat tok aa s)
    (h : stopS0 ctx 0 interest 0 s = .success () t) :
    ∃ u, Jrnl s u ∧
      stopS1 ctx 0 interest 0 false strat (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) u = .success () t :=
  stopS0_override_success_apr hi hI h

def stopUnifiedCap (ctx : Contracts.ExecutableCallContext) (strat : Address)
    (pendingFees interest : Uint256) : Contract Unit := do
  let maxApr ← IdleCDOEpochVariant._strategyMaxApr strat
  if maxApr != 0 then
    let value ← IdleCDOEpochVariant.getContractValue ctx
    let apr0Principal ← IdleCDOEpochVariant._strategyApr0TotalPrincipal strat
    let capBase ← Verity.Stdlib.Math.AddPanic.addPanic value apr0Principal
    let cap ← IdleCDOEpochVariant._calcInterestWithApr capBase maxApr
    let bound ← Verity.Stdlib.Math.AddPanic.addPanic cap pendingFees
    IdleCDOEpochVariant._checkNotAllowed (decide (interest > bound))
  else Pure.pure ()

theorem stopUnifiedCap_bind (ctx : Contracts.ExecutableCallContext) (strat : Address)
    (pendingFees interest : Uint256) (k : Contract Unit) :
    (do
      let _maxApr ← IdleCDOEpochVariant._strategyMaxApr strat
      if (_maxApr != 0) = Bool.true then do
        let contractValue ← IdleCDOEpochVariant.getContractValue ctx
        let apr0Principal ← IdleCDOEpochVariant._strategyApr0TotalPrincipal strat
        let capBase ← Verity.Stdlib.Math.AddPanic.addPanic contractValue apr0Principal
        let cap ← IdleCDOEpochVariant._calcInterestWithApr capBase _maxApr
        let capWithFees ← Verity.Stdlib.Math.AddPanic.addPanic cap pendingFees
        IdleCDOEpochVariant._checkNotAllowed (Decidable.decide (interest > capWithFees))
        k
      else k) = (stopUnifiedCap ctx strat pendingFees interest >>= fun _ => k) := by
  simp only [stopUnifiedCap, bind_assoc_c, ite_bind_c, pure_bind_c]

theorem stopUnifiedCap_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {pendingFees interest : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (h : stopUnifiedCap ctx strat pendingFees interest s = .success () t) : Jrnl s t := by
  unfold stopUnifiedCap at h
  peel maxApr u hmax
  unfold IdleCDOEpochVariant._strategyMaxApr at hmax
  obtain ⟨m, v, hm, hret⟩ := bind_success.mp hmax
  obtain ⟨-, hj⟩ := viewHop_read (f := fun v => v.readSlot IdleCreditVault.maxApr.slot)
    (fun v => rfl) hI.base.this_ne_strat hm
  obtain ⟨-, hu⟩ := pure_success.mp hret
  subst u
  obtain ⟨e, c, r, hv⟩ := hj.exists'
  subst v
  split at h
  · peel value w hvalue
    obtain ⟨-, c1, r1, hw⟩ := contractValue_value (ctx := ctx) (s := withJ s e c r) (cdo := s.thisAddress)
      href hI.base.this_ne_strat hI.base.this_ne_tok hI.base.tok_ne_strat.symm hST hI.base.tok_eq hvalue
    subst w
    peel apr0p w0 hapr0p
    unfold IdleCDOEpochVariant._strategyApr0TotalPrincipal at hapr0p
    obtain ⟨a0, v0, ha0, hret0⟩ := bind_success.mp hapr0p
    obtain ⟨-, hj0⟩ := viewHop_read (s := withCallsRd (withJ s e c r) c1 r1)
      (f := fun v => v.readSlot IdleCreditVault.apr0TotalPrincipal.slot)
      (fun v => rfl) (by exact hI.base.this_ne_strat) ha0
    obtain ⟨-, hw0⟩ := pure_success.mp hret0
    subst w0
    obtain ⟨e0, c0, r0, hv0⟩ := hj0.exists'
    subst v0
    peel capBase w1 hbase
    obtain ⟨-, hw1⟩ := addU_success.mp hbase
    subst w1
    peel cap w2 hcap
    obtain ⟨-, hw2⟩ := calcInterestWithApr_value hcap
    subst w2
    peel bound w3 hbound
    obtain ⟨-, hw3⟩ := addU_success.mp hbound
    subst w3
    obtain ⟨-, ht⟩ := stopEpoch_checkNotAllowed_success _ _ _ h
    subst t
    rfl
  · obtain ⟨-, ht⟩ := pure_success.mp h
    subst t
    rfl

set_option maxHeartbeats 3000000 in
theorem stopS1_override_cash_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest pendingFees : Uint256} {s t : ContractState}
    (hi : interest > 1)
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (h : stopS1 ctx 0 interest 0 false strat pendingFees s = .success () t) :
    ∃ u, Jrnl (stopPreparationState s strat tok) u ∧
      stopS2 ctx 0 0 false strat interest (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
        interest 0 interest false interest
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) PUnit.unit u = .success () t := by
  unfold stopPreparationState
  generalize hX : skimState s tok = X
  generalize hY : stopPrepareEmptyState X strat = Y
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
  have hp : v.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 := by
    obtain ⟨e, c, r, hvJ⟩ := hj.exists'
    rw [hvJ, withJ_storageWords, stopSkim_stratSlot hI]
    exact hP
  have hvread (n : Nat) : v.readSlot n = s.readSlot n :=
    (stopJrnl_readSlot hj n).trans (stopSkim_readSlot hI n)
  peel resolved w hresolve
  rw [stopEpoch_resolveInterest_success interest v hf.2.base.pb0] at hresolve
  obtain ⟨hresolved, hw⟩ := ContractResult.success.inj hresolve
  subst resolved
  subst w
  simp only [beq_self_eq_true, hi, decide_true, Bool.and_true, if_true] at h
  rw [stopUnifiedCap_bind] at h
  peel capOk vcap hcap
  cases capOk
  have hjcap := stopUnifiedCap_success (href_of_keep href hk) hf.2
    ((hf.1.addr_eq _).trans hST) hcap
  obtain ⟨ec, cc, rc, rfl⟩ := hjcap.exists'
  have hj' : Jrnl (skimState s tok) (withJ v ec cc rc) := by
    obtain ⟨e, c, r, hvJ⟩ := hj.exists'
    rw [hvJ]; rfl
  have hk' := (keep_stopSkim hI).of_jrnl hj'
  have hiv' : StopInv strat tok aa (withJ v ec cc rc) :=
    stopInv_of_keep hf.2 (keep_withJ v ec cc rc) hf.2.base.pb0
  peel isProg2 w2 hprog2
  obtain ⟨hisProg2, hw2⟩ := getStorage_inv hprog2
  subst isProg2
  subst w2
  rw [hiv'.base.pb0] at h
  simp only [bne_self_eq_false] at h
  change (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat interest >>= _) (withJ v ec cc rc) = .success () t at h
  peel result z hprepare
  obtain ⟨hr, hjp⟩ := stopPrepareEmptyHop_success (href_of_keep href hk') hiv' hc hp hprepare
  have hfp := stop_prepare_frame ctx interest strat ⟨_, hiv', hiv'.base.strat_eq.symm⟩ _ result z hiv' hprepare
  have hzread (n : Nat) : z.readSlot n = s.readSlot n :=
    ((stopJrnl_readSlot hjp n).trans (stopPrepareEmpty_readSlot hiv'.base.this_ne_strat n)).trans (hvread n)
  have hresult : result = (interest, s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) := by
    simpa only [if_pos hi, withJ_readSlot, hvread] using hr
  rw [hresult] at h
  peel pending u hpending
  obtain ⟨hvpend, hju⟩ := stopPendingWithdraws_value hfp.2.base.this_ne_strat hpending
  have hzu : Jrnl (stopPrepareEmptyState (withJ v ec cc rc) strat) u := by
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ] at hju
    exact hju.of_withJ
  have hpend : pending = s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    rw [hvpend]
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ, withJ_storageWords, stopPrepareEmpty_stratSlot hiv'.base.this_ne_strat]
    obtain ⟨e1, c1, r1, hvJ⟩ := hj'.exists'
    rw [hvJ, withJ_storageWords, stopSkim_stratSlot hI]
  simp only [Bool.false_eq_true, if_false] at h
  peel minted u1 hminted
  obtain ⟨hmv, hu1⟩ := getStorage_inv hminted
  subst u1
  have hm0 : minted = 0 := by
    have hur := (stopJrnl_readSlot hju IdleCDOEpochVariant.isInterestMinted.slot).trans
      (hzread IdleCDOEpochVariant.isInterestMinted.slot)
    exact hmv.trans (hur.trans hM)
  rw [hm0, hpend] at h
  simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false] at h
  rw [hX] at hj'
  obtain ⟨e, c, r, hvJ⟩ := hj'.exists'
  rw [hvJ, stopPrepareEmptyState_withJ, hY] at hzu
  exact ⟨u, hzu.of_withJ, h⟩


def stopOverridePrefixState (s : ContractState) (strat tok : Address) (interest : Uint256) : ContractState :=
  stopAccrualState (stopPreparationState s strat tok) strat interest
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)

set_option maxHeartbeats 2500000 in
theorem stopEpoch_override_cash_prefix_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {interest : Uint256} {s t : ContractState}
    (hi : interest > 1)
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx 0 interest 0 s = .success () t) :
    ∃ u, Jrnl (stopOverridePrefixState s strat tok interest) u ∧
      stopS3 ctx 0 false strat (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
        interest 0
        interest false
        interest
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 u = .success () t := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := stopS0_override_success hi hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  obtain ⟨v, hjv, h2⟩ := stopS1_override_cash_success
    hi (href_of_keep href (keep_withJ s e c r)) hiu hST hC hP hM h1
  rw [stopPreparationState_withJ] at hjv
  have hjv' := hjv.of_withJ
  have hk := (keep_stopPreparation hI).of_jrnl hjv'
  have hiv : StopInv strat tok aa v := by
    apply stopInv_of_keep hI hk
    rw [stopJrnl_readSlot hjv', stopPreparationState_readSlot hI]
    exact hI.base.pb0
  have hstv : v.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat := by
    change wordToAddress _ = strat
    rw [hk.keys (.addr IdleCDOEpochVariant.strategyToken.slot) trivial]
    exact hST
  obtain ⟨w, hjw, h3⟩ := stopS2_cash_noLoss_success (href_of_keep href hk) hiv hstv h2
  have hread (n : Nat) : v.readSlot n = s.readSlot n :=
    (stopJrnl_readSlot hjv' n).trans (stopPreparationState_readSlot hI n)
  have hpend : v.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
      s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    obtain ⟨e1, c1, r1, hv⟩ := hjv'.exists'
    rw [hv, withJ_storageWords]
    exact stopPreparationState_stratSlot hI _
  rw [hpend] at h3
  obtain ⟨e1, c1, r1, hv⟩ := hjv'.exists'
  rw [hv, stopAccrualState_withJ] at hjw
  unfold stopOverridePrefixState
  exact ⟨w, hjw.of_withJ, h3⟩

end ParetoCreditVault.Audit.Verity.Source.Steps
