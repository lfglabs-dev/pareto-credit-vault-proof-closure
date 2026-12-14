import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0Hop
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

def stopApr0PreparationState (s : ContractState) (strat tok : Address) : ContractState :=
  stopPrepareApr0HopState (skimState s tok) strat tok 0

def stopApr0PreparedValues (s : ContractState) (strat tok : Address) : Uint256 × Uint256 × Uint256 :=
  stopPrepareApr0HopValues (skimState s tok) strat tok 0

set_option maxHeartbeats 3000000 in
theorem stopS1_apr0_cash_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (h : stopS1 ctx apr 0 0 false strat pendingFees s = .success () t) :
    ∃ u, Jrnl (stopApr0PreparationState s strat tok) u ∧
      stopS2 ctx apr 0 false strat 0
        (stopApr0PreparedValues s strat tok).2.1 (stopApr0PreparedValues s strat tok).2.2 0
        (stopApr0PreparedValues s strat tok).2.2 false (stopApr0PreparedValues s strat tok).2.2
        ((stopApr0PreparationState s strat tok).storageWords
          (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) PUnit.unit u = .success () t := by
  unfold stopApr0PreparationState
  generalize hX : skimState s tok = X
  generalize hY : stopPrepareApr0HopState X strat tok 0 = Y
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
    obtain ⟨e, c, r, hvJ⟩ := hj.exists'
    rw [hvJ, withJ_storageWords, stopSkim_stratSlot hI]
    exact hP
  have hvread (n : Nat) : v.readSlot n = s.readSlot n :=
    (stopJrnl_readSlot hj n).trans (stopSkim_readSlot hI n)
  peel resolved w hresolve
  rw [stopEpoch_resolveInterest_success 0 v hf.2.base.pb0] at hresolve
  obtain ⟨hresolved, hw⟩ := ContractResult.success.inj hresolve
  subst resolved
  subst w
  have h0gt : decide ((0 : Uint256) > 1) = false := by decide
  simp only [h0gt, Bool.and_false, Bool.false_eq_true, if_false, pure_bind_c] at h
  peel isProg2 w2 hprog2
  obtain ⟨hisProg2, hw2⟩ := getStorage_inv hprog2
  subst isProg2
  subst w2
  rw [hf.2.base.pb0] at h
  simp only [bne_self_eq_false] at h
  change (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat 0 >>= _) v = .success () t at h
  peel result z hprepare
  obtain ⟨hr, hjp⟩ := stopPrepareApr0Hop_success (href_of_keep href hk) hf.2 hc
    ((hf.1.addr_eq _).trans hST) hp hprepare
  have hfp := stop_prepare_frame ctx 0 strat ⟨v, hf.2, hf.2.base.strat_eq.symm⟩ v result z hf.2 hprepare
  have hzread (n : Nat) : z.readSlot n = s.readSlot n :=
    ((stopJrnl_readSlot hjp n).trans (stopPrepareApr0Hop_readSlot 0 hf.2.base.this_ne_strat n)).trans (hvread n)
  have hresult : result = ((stopApr0PreparedValues s strat tok).2.2,
      (stopApr0PreparedValues s strat tok).2.1) := by
    obtain ⟨e, c, r, hvJ⟩ := hj.exists'
    rw [hvJ, stopPrepareApr0HopValues_withJ] at hr
    exact hr
  rw [hresult] at h
  peel pending u hpending
  obtain ⟨hvpend, hju⟩ := stopPendingWithdraws_value hfp.2.base.this_ne_strat hpending
  have hzu : Jrnl (stopPrepareApr0HopState v strat tok 0) u := by
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ] at hju
    exact hju.of_withJ
  have hpend : pending = (stopApr0PreparationState s strat tok).storageWords
      (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    rw [hvpend]
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ, withJ_storageWords]
    obtain ⟨e1, c1, r1, hvJ⟩ := hj.exists'
    rw [hvJ, stopPrepareApr0HopState_withJ, withJ_storageWords]
    rfl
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
  rw [hvJ, stopPrepareApr0HopState_withJ, hY] at hzu
  exact ⟨u, hzu.of_withJ, h⟩

end ParetoCreditVault.Audit.Verity.Source.Steps
