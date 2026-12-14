import ParetoCreditVault.Audit.Verity.Source.Steps.StopPrepare
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

set_option maxHeartbeats 2000000 in
theorem stopS0_normal_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (hI : StopInv strat tok aa s)
    (h : stopS0 ctx apr 0 0 s = .success () t) :
    ∃ u, Jrnl s u ∧
      stopS1 ctx apr 0 0 false strat (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) u = .success () t := by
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
    have hz : ((0 : Uint256) == 1) = false := by decide
    have hg : ¬ (0 : Uint256) > 1 := by decide
    simp only [hz, hg, Bool.false_eq_true, if_false, pure_bind_c] at h
    refine ⟨u, ?_, ?_⟩
    · rw [hu]
      rfl
    · change stopS1 ctx apr 0 0 false (s.readAddrSlot strategySlot)
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) u = .success () t at h
      rw [hI.base.strat_eq] at h
      exact h

set_option maxHeartbeats 1000000 in
theorem stopSkim_success {ctx : Contracts.ExecutableCallContext} {strat tok aa : Address}
    {s t : ContractState} {x : Unit}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (h : IdleCDOEpochVariant._skimDonatedAssets ctx s = .success x t) : Jrnl (skimState s tok) t := by
  unfold IdleCDOEpochVariant._skimDonatedAssets at h
  gaddrK fr hfr
  gaddrK tk htk
  have htv : tk = tok := htk.trans hI.base.tok_eq
  rw [htv] at h
  peel balance u hbalance
  obtain ⟨hbv, c, r, hu⟩ := accounting_tokenBalance_value href hI.base.this_ne_tok hbalance
  subst u
  have ht := transferUnderlyings_success (ctx := ctx)
    (s := withCallsRd s c r) (dst := fr) (amount := balance)
    (by change s.thisAddress ≠ s.readAddrSlot tokenSlot; rw [hI.base.tok_eq]; exact hI.base.this_ne_tok) h
  have he : withCallsRd s c r = withJ s s.events c r := rfl
  rw [he, underlyingsToState_withJ, hfr, hbv] at ht
  exact ht.of_withJ

theorem keep_stopSkim {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) : AddrKeep s (skimState s tok) := by
  apply keep_underlyingsTo
  change s.thisAddress.toNat ≠ (s.readAddrSlot tokenSlot).toNat
  rw [hI.base.tok_eq]
  exact natne hI.base.this_ne_tok

theorem stopSkim_readSlot {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) (n : Nat) : (skimState s tok).readSlot n = s.readSlot n := by
  apply stopUnderlyingsTo_readSlot
  change s.thisAddress ≠ s.readAddrSlot tokenSlot
  rw [hI.base.tok_eq]
  exact hI.base.this_ne_tok

theorem stopSkim_stratSlot {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) (n : Nat) :
    (skimState s tok).storageWords (.contractSlot strat.toNat n) =
      s.storageWords (.contractSlot strat.toNat n) := by
  unfold skimState underlyingsToState
  split
  · rfl
  · have hn : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat := by
      change s.thisAddress.toNat ≠ (s.readAddrSlot tokenSlot).toNat
      rw [hI.base.tok_eq]
      exact natne hI.base.this_ne_tok
    exact ClaimCore.exitHop_contractSlot_other s _ s.thisAddress _ hn (erc20Move_ownWorld _ _ _ _)
      strat.toNat (natne hI.base.this_ne_strat.symm)
      (by change strat.toNat ≠ (s.readAddrSlot tokenSlot).toNat; rw [hI.base.tok_eq]; exact natne hI.base.tok_ne_strat.symm) n

theorem stopPrepareEmpty_readSlot {s : ContractState} {strat : Address}
    (hne : s.thisAddress ≠ strat) (n : Nat) :
    (stopPrepareEmptyState s strat).readSlot n = s.readSlot n := by
  exact hopEffect_readSlot (natne hne) (ClaimCore.ownWorld_refl _) n

theorem stopPrepareEmpty_stratSlot {s : ContractState} {strat : Address}
    (hne : s.thisAddress ≠ strat) (n : Nat) :
    (stopPrepareEmptyState s strat).storageWords (.contractSlot strat.toNat n) =
      s.storageWords (.contractSlot strat.toNat n) := by
  unfold stopPrepareEmptyState hopEffect
  rw [withJ_storageWords]
  rw [ClaimCore.exitHop_contractSlot_callee s _ s.thisAddress strat (natne hne)]
  rfl

theorem stopPendingWithdraws_value {strat : Address} {s t : ContractState} {v : Uint256}
    (hne : s.thisAddress ≠ strat)
    (h : IdleCDOEpochVariant._strategyPendingWithdraws strat s = .success v t) :
    v = s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) ∧ Jrnl s t := by
  unfold IdleCDOEpochVariant._strategyPendingWithdraws at h
  peel pending u hpending
  obtain ⟨hv, hj⟩ := viewHop_read (f := fun u => u.readSlot IdleCreditVault.pendingWithdraws.slot)
    (fun u => rfl) hne hpending
  obtain ⟨hr, ht⟩ := pure_success.mp h
  subst t
  subst v
  exact ⟨hv, hj⟩

def stopPreparationState (s : ContractState) (strat tok : Address) : ContractState :=
  stopPrepareEmptyState (skimState s tok) strat

set_option maxHeartbeats 3000000 in
theorem stopS1_normal_cash_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (h : stopS1 ctx apr 0 0 false strat pendingFees s = .success () t) :
    ∃ u, Jrnl (stopPreparationState s strat tok) u ∧
      stopS2 ctx apr 0 false strat 0 (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
        (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot) 0
        (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot) false
        (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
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
  rw [stopEpoch_resolveInterest_success 0 v hf.2.base.pb0] at hresolve
  cases hresolve
  have h0gt : decide ((0 : Uint256) > 1) = false := by decide
  simp only [h0gt, Bool.and_false, Bool.false_eq_true, if_false, pure_bind_c] at h
  peel isProg2 w2 hprog2
  obtain ⟨hprogv, hprogs⟩ := getStorage_inv hprog2
  subst w2
  subst isProg2
  rw [hf.2.base.pb0] at h
  simp only [bne_self_eq_false] at h
  change (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat 0 >>= _) v = .success () t at h
  peel result z hprepare
  obtain ⟨hr, hjp⟩ := stopPrepareEmptyHop_success (href_of_keep href hk) hf.2 hc hp hprepare
  have hfp := stop_prepare_frame ctx 0 strat ⟨v, hf.2, hf.2.base.strat_eq.symm⟩ v result z hf.2 hprepare
  have hzread (n : Nat) : z.readSlot n = s.readSlot n :=
    ((stopJrnl_readSlot hjp n).trans (stopPrepareEmpty_readSlot hf.2.base.this_ne_strat n)).trans (hvread n)
  have hresult : result = (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot,
      s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) := by
    have hgt : ¬ (0 : Uint256) > 1 := by decide
    simpa only [if_neg hgt, hvread] using hr
  rw [hresult] at h
  peel pending u hpending
  obtain ⟨hvpend, hju⟩ := stopPendingWithdraws_value hfp.2.base.this_ne_strat hpending
  have hzu : Jrnl (stopPrepareEmptyState v strat) u := by
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ] at hju
    exact hju.of_withJ
  have hpend : pending = s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    rw [hvpend]
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ, withJ_storageWords, stopPrepareEmpty_stratSlot hf.2.base.this_ne_strat]
    obtain ⟨e1, c1, r1, hvJ⟩ := hj.exists'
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
  rw [hX] at hj
  obtain ⟨e, c, r, hvJ⟩ := hj.exists'
  rw [hvJ, stopPrepareEmptyState_withJ, hY] at hzu
  exact ⟨u, hzu.of_withJ, h⟩

end ParetoCreditVault.Audit.Verity.Source.Steps
