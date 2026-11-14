import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossAccrual
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo
set_option maxHeartbeats 2000000 in
theorem stopS0_loss_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (hI : StopInv strat tok aa s)
    (h : stopS0 ctx apr 0 loss s = .success () t) :
    ∃ u, Jrnl s u ∧
      stopS1 ctx apr 0 loss false strat (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) u = .success () t := by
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
    · change stopS1 ctx apr 0 loss false (s.readAddrSlot strategySlot)
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) u = .success () t at h
      rw [hI.base.strat_eq] at h
      exact h

def lossSkimState (s : ContractState) (tok : Address) : ContractState :=
  (skimState s tok).writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)

theorem lossSkimState_withJ (s : ContractState) e c r (tok : Address) :
    lossSkimState (withJ s e c r) tok = withJ (lossSkimState s tok) e c r := by
  unfold lossSkimState
  simp only [skimState_withJ, withJ_readSlot, writeSlot_withJ]

def stopLossPreparationState (s : ContractState) (strat tok : Address) : ContractState :=
  stopPrepareEmptyState (lossSkimState s tok) strat

theorem stopLossPreparationState_withJ (s : ContractState) e c r (strat tok : Address) :
    stopLossPreparationState (withJ s e c r) strat tok =
      withJ (stopLossPreparationState s strat tok) e c r := by
  unfold stopLossPreparationState
  rw [lossSkimState_withJ, stopPrepareEmptyState_withJ]

theorem keep_stopLossPreparation {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) : AddrKeep s (stopLossPreparationState s strat tok) := by
  have hk := (keep_stopSkim hI).trans
    (AddrKeep.writeSlot _ IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot))
  unfold stopLossPreparationState lossSkimState
  apply hk.trans
  apply AddrKeep.hop
  · rw [hk.this_eq]
    exact natne hI.base.this_ne_strat
  · exact AddrKeep.refl _

theorem stopLossPreparationState_pb0 {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) :
    (stopLossPreparationState s strat tok).readSlot pbSlot = 0 := by
  unfold stopLossPreparationState lossSkimState
  have hthis : ((skimState s tok).writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)).thisAddress = s.thisAddress :=
    (keep_stopSkim hI).this_eq
  rw [stopPrepareEmpty_readSlot (by rw [hthis]; exact hI.base.this_ne_strat)]
  rw [ContractState.readSlot_writeSlot_other _ (by decide)]
  rw [stopSkim_readSlot hI]
  exact hI.base.pb0

theorem stopLossPreparationState_stratSlot {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) (n : Nat) :
    (stopLossPreparationState s strat tok).storageWords (.contractSlot strat.toNat n) =
      s.storageWords (.contractSlot strat.toNat n) := by
  unfold stopLossPreparationState lossSkimState
  have hthis : ((skimState s tok).writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)).thisAddress = s.thisAddress :=
    (keep_stopSkim hI).this_eq
  rw [stopPrepareEmpty_stratSlot (by rw [hthis]; exact hI.base.this_ne_strat)]
  exact stopSkim_stratSlot hI n

theorem stopLossPreparationState_inv {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) : StopInv strat tok aa (stopLossPreparationState s strat tok) :=
  stopInv_of_keep hI (keep_stopLossPreparation hI) (stopLossPreparationState_pb0 hI)

def stopLossCashPrefixState (s : ContractState) (strat tok : Address) : ContractState :=
  stopAccrualState (stopLossPreparationState s strat tok) strat
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)

theorem keep_stopLossCashPrefix {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) : AddrKeep s (stopLossCashPrefixState s strat tok) := by
  unfold stopLossCashPrefixState stopAccrualState
  exact (keep_stopLossPreparation hI).trans ((keep_accrue _ _).trans
    ((AddrKeep.writeSlot _ _ _).trans (AddrKeep.writeSlot _ _ _)))

theorem stopLossCashPrefix_pb0 {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) : (stopLossCashPrefixState s strat tok).readSlot pbSlot = 0 := by
  unfold stopLossCashPrefixState stopAccrualState managementAccruedState
  rw [ContractState.readSlot_writeSlot_other _ (by decide)]
  rw [ContractState.readSlot_writeSlot_other _ (by decide)]
  rw [ContractState.readSlot_writeSlot_other _ (by decide)]
  rw [ContractState.readSlot_writeSlot_other _ (by decide)]
  exact stopLossPreparationState_pb0 hI

set_option maxHeartbeats 3000000 in
theorem stopS1_loss_cash_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hL : loss ≠ 0)
    (h : stopS1 ctx apr 0 loss false strat
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) s = .success () t) :
    ∃ u, Jrnl (stopLossPreparationState s strat tok) u ∧
      stopS2 ctx apr loss false strat 0 (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) 0
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) false
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) PUnit.unit u = .success () t := by
  unfold stopLossPreparationState lossSkimState
  generalize hX : (skimState s tok).writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) = X
  generalize hY : stopPrepareEmptyState X strat = Y
  have hlb : (loss != 0) = true := bne_iff_ne.mpr hL
  simp only [stopS1, IdleCDOEpochVariant._beforeStopEpoch, hlb, if_true, pure_bind_c] at h
  peel ignored v hskim
  have hj := stopSkim_success href hI hskim
  have hf := stop_skim_frame (strat := strat) (tok := tok) (aa := aa) ctx s ignored v hI hskim
  have hk := (keep_stopSkim hI).of_jrnl hj
  have hvread (n : Nat) : v.readSlot n = s.readSlot n :=
    (stopJrnl_readSlot hj n).trans (stopSkim_readSlot hI n)
  peel resolved w hresolve
  rw [stopEpoch_resolveInterest_success 0 v hf.2.base.pb0] at hresolve
  obtain ⟨hresolved, hw⟩ := ContractResult.success.inj hresolve
  subst resolved
  subst w
  peel isProg w0 hprog
  obtain ⟨hisProg, hw0⟩ := getStorage_inv hprog
  subst isProg
  subst w0
  rw [hf.2.base.pb0] at h
  simp only [bne_self_eq_false, Bool.false_eq_true, if_false, Bool.false_or, pure_bind_c] at h
  peel checked w1 hchecked
  cases checked
  obtain ⟨-, hw1⟩ := stopEpoch_checkNotAllowed_success _ _ _ hchecked
  subst w1
  peel wroteExp v1 hwrote
  have hv1 := setStorage_inv hwrote
  subst v1
  have hj1 : Jrnl X (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) := by
    rw [← hX]
    exact hj.write _ _
  have hf1 := stop_writeSlot (strat := strat) (tok := tok) (aa := aa) (keep := stopKeep)
    IdleCDOEpochVariant.expectedEpochInterest.slot
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
    (by simp [stopKeep]) (by decide) v hf.2
  have hk1 : AddrKeep s (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) :=
    hk.trans (AddrKeep.writeSlot _ _ _)
  have hc1 : stratTok (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) strat IdleCreditVault.idleCDO.slot =
      (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)).thisAddress := by
    unfold stratTok
    rw [hk1.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk1.this_eq]
    exact hC
  have hp1 : (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)).storageWords
      (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 := by
    change v.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0
    obtain ⟨e, c, r, hvJ⟩ := hj.exists'
    rw [hvJ, withJ_storageWords, stopSkim_stratSlot hI]
    exact hP
  peel isProg2 w2 hprog2
  obtain ⟨rfl, rfl⟩ := getStorage_inv hprog2
  rw [hf1.2.base.pb0] at h
  simp only [bne_self_eq_false] at h
  change (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat 0 >>= _)
    (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) = .success () t at h
  peel result z hprepare
  obtain ⟨hr, hjp⟩ := stopPrepareEmptyHop_success (href_of_keep href hk1) hf1.2 hc1 hp1 hprepare
  have hfp := stop_prepare_frame ctx 0 strat
    ⟨v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot), hf1.2, hf1.2.base.strat_eq.symm⟩
    _ result z hf1.2 hprepare
  have hzmint : z.readSlot IdleCDOEpochVariant.isInterestMinted.slot =
      s.readSlot IdleCDOEpochVariant.isInterestMinted.slot := by
    rw [stopJrnl_readSlot hjp, stopPrepareEmpty_readSlot hf1.2.base.this_ne_strat,
      ContractState.readSlot_writeSlot_other _ (by decide), hvread]
  have hresult : result = (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot,
      s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) := by
    have hgt : ¬ (0 : Uint256) > 1 := by decide
    rw [if_neg hgt] at hr
    rw [ContractState.readSlot_writeSlot_same,
      ContractState.readSlot_writeSlot_other _ (by decide), hvread] at hr
    exact hr
  rw [hresult] at h
  peel pending u hpending
  obtain ⟨hvpend, hju⟩ := stopPendingWithdraws_value hfp.2.base.this_ne_strat hpending
  have hzu : Jrnl (stopPrepareEmptyState (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) strat) u := by
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ] at hju
    exact hju.of_withJ
  have hpend : pending = s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    rw [hvpend]
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ, withJ_storageWords, stopPrepareEmpty_stratSlot hf1.2.base.this_ne_strat]
    change v.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) = _
    obtain ⟨e1, c1, r1, hvJ⟩ := hj.exists'
    rw [hvJ, withJ_storageWords, stopSkim_stratSlot hI]
  simp only [Bool.false_eq_true, if_false] at h
  peel minted u1 hminted
  obtain ⟨hmv, hu1⟩ := getStorage_inv hminted
  subst u1
  have hm0 : minted = 0 := by
    have hur := (stopJrnl_readSlot hju IdleCDOEpochVariant.isInterestMinted.slot).trans hzmint
    exact hmv.trans (hur.trans hM)
  rw [hm0, hpend] at h
  simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false] at h
  obtain ⟨e, c, r, hvJ⟩ := hj1.exists'
  rw [hvJ, stopPrepareEmptyState_withJ, hY] at hzu
  exact ⟨u, hzu.of_withJ, h⟩

set_option maxHeartbeats 3000000 in
theorem stopS1_loss_minted_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hL : loss ≠ 0)
    (h : stopS1 ctx apr 0 loss false strat
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) s = .success () t) :
    ∃ u, Jrnl (stopLossPreparationState s strat tok) u ∧
      stopS2 ctx apr loss false strat 0 (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) 0
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) true
        0
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) PUnit.unit u = .success () t := by
  unfold stopLossPreparationState lossSkimState
  generalize hX : (skimState s tok).writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) = X
  generalize hY : stopPrepareEmptyState X strat = Y
  have hlb : (loss != 0) = true := bne_iff_ne.mpr hL
  simp only [stopS1, IdleCDOEpochVariant._beforeStopEpoch, hlb, if_true, pure_bind_c] at h
  peel ignored v hskim
  have hj := stopSkim_success href hI hskim
  have hf := stop_skim_frame (strat := strat) (tok := tok) (aa := aa) ctx s ignored v hI hskim
  have hk := (keep_stopSkim hI).of_jrnl hj
  have hvread (n : Nat) : v.readSlot n = s.readSlot n :=
    (stopJrnl_readSlot hj n).trans (stopSkim_readSlot hI n)
  peel resolved w hresolve
  rw [stopEpoch_resolveInterest_success 0 v hf.2.base.pb0] at hresolve
  obtain ⟨hresolved, hw⟩ := ContractResult.success.inj hresolve
  subst resolved
  subst w
  peel isProg w0 hprog
  obtain ⟨hisProg, hw0⟩ := getStorage_inv hprog
  subst isProg
  subst w0
  rw [hf.2.base.pb0] at h
  simp only [bne_self_eq_false, Bool.false_eq_true, if_false, Bool.false_or, pure_bind_c] at h
  peel checked w1 hchecked
  cases checked
  obtain ⟨-, hw1⟩ := stopEpoch_checkNotAllowed_success _ _ _ hchecked
  subst w1
  peel wroteExp v1 hwrote
  have hv1 := setStorage_inv hwrote
  subst v1
  have hj1 : Jrnl X (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) := by
    rw [← hX]
    exact hj.write _ _
  have hf1 := stop_writeSlot (strat := strat) (tok := tok) (aa := aa) (keep := stopKeep)
    IdleCDOEpochVariant.expectedEpochInterest.slot
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
    (by simp [stopKeep]) (by decide) v hf.2
  have hk1 : AddrKeep s (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) :=
    hk.trans (AddrKeep.writeSlot _ _ _)
  have hc1 : stratTok (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) strat IdleCreditVault.idleCDO.slot =
      (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)).thisAddress := by
    unfold stratTok
    rw [hk1.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk1.this_eq]
    exact hC
  have hp1 : (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)).storageWords
      (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 := by
    change v.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0
    obtain ⟨e, c, r, hvJ⟩ := hj.exists'
    rw [hvJ, withJ_storageWords, stopSkim_stratSlot hI]
    exact hP
  peel isProg2 w2 hprog2
  obtain ⟨rfl, rfl⟩ := getStorage_inv hprog2
  rw [hf1.2.base.pb0] at h
  simp only [bne_self_eq_false] at h
  change (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat 0 >>= _)
    (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) = .success () t at h
  peel result z hprepare
  obtain ⟨hr, hjp⟩ := stopPrepareEmptyHop_success (href_of_keep href hk1) hf1.2 hc1 hp1 hprepare
  have hfp := stop_prepare_frame ctx 0 strat
    ⟨v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot), hf1.2, hf1.2.base.strat_eq.symm⟩
    _ result z hf1.2 hprepare
  have hzmint : z.readSlot IdleCDOEpochVariant.isInterestMinted.slot =
      s.readSlot IdleCDOEpochVariant.isInterestMinted.slot := by
    rw [stopJrnl_readSlot hjp, stopPrepareEmpty_readSlot hf1.2.base.this_ne_strat,
      ContractState.readSlot_writeSlot_other _ (by decide), hvread]
  have hresult : result = (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot,
      s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) := by
    have hgt : ¬ (0 : Uint256) > 1 := by decide
    rw [if_neg hgt] at hr
    rw [ContractState.readSlot_writeSlot_same,
      ContractState.readSlot_writeSlot_other _ (by decide), hvread] at hr
    exact hr
  rw [hresult] at h
  peel pending u hpending
  obtain ⟨hvpend, hju⟩ := stopPendingWithdraws_value hfp.2.base.this_ne_strat hpending
  have hzu : Jrnl (stopPrepareEmptyState (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) strat) u := by
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ] at hju
    exact hju.of_withJ
  have hpend : pending = s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    rw [hvpend]
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ, withJ_storageWords, stopPrepareEmpty_stratSlot hf1.2.base.this_ne_strat]
    change v.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) = _
    obtain ⟨e1, c1, r1, hvJ⟩ := hj.exists'
    rw [hvJ, withJ_storageWords, stopSkim_stratSlot hI]
  simp only [Bool.false_eq_true, if_false] at h
  peel minted u1 hminted
  obtain ⟨hmv, hu1⟩ := getStorage_inv hminted
  subst u1
  have hur := (stopJrnl_readSlot hju IdleCDOEpochVariant.isInterestMinted.slot).trans hzmint
  have hmv' : minted = s.readSlot IdleCDOEpochVariant.isInterestMinted.slot := hmv.trans hur
  have hmtrue : (minted != 0) = true := by
    simp only [bne_iff_ne]
    rw [hmv']
    exact hM
  rw [hmtrue, hpend] at h
  simp only [beq_self_eq_true, Bool.and_true, if_true] at h
  obtain ⟨e, c, r, hvJ⟩ := hj1.exists'
  rw [hvJ, stopPrepareEmptyState_withJ, hY] at hzu
  exact ⟨u, hzu.of_withJ, h⟩

end ParetoCreditVault.Audit.Verity.Source.Steps
