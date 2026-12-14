import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossAccrual
import ParetoCreditVault.Audit.Verity.Source.Steps.HopFrame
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

theorem stopSkim_contractSlot {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) (a : Address) (hne : s.thisAddress ≠ a) (n : Nat) :
    (skimState s tok).storageWords (.contractSlot a.toNat n) =
      s.storageWords (.contractSlot a.toNat n) := by
  unfold skimState underlyingsToState
  split
  · rfl
  · apply hopEffect_sw (.contractSlot a.toNat n)
      (by simp [OwnAlias, natne hne.symm]) trivial
    by_cases hc : a.toNat = (s.readAddrSlot tokenAddrSlot).toNat
    all_goals simp only [toInner, hc, if_true, if_false]
    all_goals apply erc20TransferState_sw <;> simp

theorem stopSkim_supplyAt {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) (a : Address) :
    supplyAt (skimState s tok) a = supplyAt s a := by
  unfold supplyAt
  have hthis : (skimState s tok).thisAddress = s.thisAddress := (keep_stopSkim hI).this_eq
  rw [hthis]
  by_cases ha : s.thisAddress = a
  · rw [if_pos ha, if_pos ha]
    exact stopSkim_readSlot hI 2
  · rw [if_neg ha, if_neg ha]
    exact stopSkim_contractSlot hI a ha 2

theorem stopSkim_isSingleTrancheFixedRate {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) :
    isSingleTrancheFixedRateValue (skimState s tok) strat =
      isSingleTrancheFixedRateValue s strat := by
  unfold isSingleTrancheFixedRateValue
  have hk := keep_stopSkim hI
  have hbb : (skimState s tok).readAddrSlot IdleCDOEpochVariant.BBTranche.slot =
      s.readAddrSlot IdleCDOEpochVariant.BBTranche.slot := by
    change wordToAddress _ = wordToAddress _
    rw [hk.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial]
  rw [stopSkim_readSlot hI, stopSkim_readSlot hI, stopSkim_readSlot hI,
    hbb, stopSkim_supplyAt hI, stopSkim_stratSlot hI]

/-- The expected epoch interest carried into loss settlement: preserved for
single-tranche fixed-rate vaults (settled before loss), and reduced to
`pendingWithdrawFees` (waived active interest) for all other vaults. -/
def lossExpectedInterestValue (s : ContractState) : Uint256 :=
  if isSingleTrancheFixedRateValue s (s.readAddrSlot strategySlot) then
    s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot
  else
    s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot

theorem lossExpectedInterestValue_withJ (s : ContractState) e c r :
    lossExpectedInterestValue (withJ s e c r) = lossExpectedInterestValue s := rfl

def lossSkimState (s : ContractState) (tok : Address) : ContractState :=
  if isSingleTrancheFixedRateValue s (s.readAddrSlot strategySlot) then
    skimState s tok
  else
    (skimState s tok).writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)

theorem lossSkimState_withJ (s : ContractState) e c r (tok : Address) :
    lossSkimState (withJ s e c r) tok = withJ (lossSkimState s tok) e c r := by
  unfold lossSkimState
  change (if isSingleTrancheFixedRateValue s (s.readAddrSlot strategySlot) then _ else _) = _
  split <;> simp only [skimState_withJ, withJ_readSlot, writeSlot_withJ]

theorem keep_lossSkim {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) : AddrKeep s (lossSkimState s tok) := by
  unfold lossSkimState
  split
  · exact keep_stopSkim hI
  · exact (keep_stopSkim hI).trans
      (AddrKeep.writeSlot _ IdleCDOEpochVariant.expectedEpochInterest.slot
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot))

theorem lossSkimState_pb0 {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) : (lossSkimState s tok).readSlot pbSlot = 0 := by
  unfold lossSkimState
  split
  · rw [stopSkim_readSlot hI]; exact hI.base.pb0
  · rw [ContractState.readSlot_writeSlot_other _ (by decide), stopSkim_readSlot hI]; exact hI.base.pb0

theorem lossSkimState_stratSlot {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) (n : Nat) :
    (lossSkimState s tok).storageWords (.contractSlot strat.toNat n) =
      s.storageWords (.contractSlot strat.toNat n) := by
  unfold lossSkimState
  split
  · exact stopSkim_stratSlot hI n
  · exact stopSkim_stratSlot hI n

def stopLossPreparationState (s : ContractState) (strat tok : Address) : ContractState :=
  stopPrepareEmptyState (lossSkimState s tok) strat

theorem stopLossPreparationState_withJ (s : ContractState) e c r (strat tok : Address) :
    stopLossPreparationState (withJ s e c r) strat tok =
      withJ (stopLossPreparationState s strat tok) e c r := by
  unfold stopLossPreparationState
  rw [lossSkimState_withJ, stopPrepareEmptyState_withJ]

theorem keep_stopLossPreparation {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) : AddrKeep s (stopLossPreparationState s strat tok) := by
  have hk := keep_lossSkim hI
  unfold stopLossPreparationState
  apply hk.trans
  apply AddrKeep.hop
  · rw [hk.this_eq]
    exact natne hI.base.this_ne_strat
  · exact AddrKeep.refl _

theorem stopLossPreparationState_pb0 {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) :
    (stopLossPreparationState s strat tok).readSlot pbSlot = 0 := by
  unfold stopLossPreparationState
  have hthis : (lossSkimState s tok).thisAddress = s.thisAddress := (keep_lossSkim hI).this_eq
  rw [stopPrepareEmpty_readSlot (by rw [hthis]; exact hI.base.this_ne_strat)]
  exact lossSkimState_pb0 hI

theorem stopLossPreparationState_stratSlot {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) (n : Nat) :
    (stopLossPreparationState s strat tok).storageWords (.contractSlot strat.toNat n) =
      s.storageWords (.contractSlot strat.toNat n) := by
  unfold stopLossPreparationState
  have hthis : (lossSkimState s tok).thisAddress = s.thisAddress := (keep_lossSkim hI).this_eq
  rw [stopPrepareEmpty_stratSlot (by rw [hthis]; exact hI.base.this_ne_strat)]
  exact lossSkimState_stratSlot hI n

theorem stopLossPreparationState_inv {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) : StopInv strat tok aa (stopLossPreparationState s strat tok) :=
  stopInv_of_keep hI (keep_stopLossPreparation hI) (stopLossPreparationState_pb0 hI)

def stopLossCashPrefixState (s : ContractState) (strat tok : Address) : ContractState :=
  stopAccrualState (stopLossPreparationState s strat tok) strat
    (lossExpectedInterestValue s)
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

set_option maxHeartbeats 2000000 in
theorem stopLossGuard_success {strat tok aa : Address} {s v : ContractState}
    {k : Contract Unit} {t : ContractState}
    (hI : StopInv strat tok aa s)
    (hj : Jrnl (skimState s tok) v)
    (hvI : StopInv strat tok aa v)
    (h : (do
      IdleCDOEpochVariant._checkNotAllowed ((0 : Uint256) != 0)
      let singleFixedLoss ← IdleCDOEpochVariant._isSingleTrancheFixedRate strat
      if singleFixedLoss = Bool.true then k
      else do
        Verity.setStorage IdleCDOEpochVariant.expectedEpochInterest
          (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
        k) v = .success () t) :
    ∃ v1, Jrnl (lossSkimState s tok) v1 ∧ StopInv strat tok aa v1 ∧
      v1.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot = lossExpectedInterestValue s ∧
      v1.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot = s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot ∧
      v1.readSlot IdleCDOEpochVariant.isInterestMinted.slot = s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ∧
      (∀ n, v1.storageWords (.contractSlot strat.toNat n) = s.storageWords (.contractSlot strat.toNat n)) ∧
      k v1 = .success () t := by
  have hvread (n : Nat) : v.readSlot n = s.readSlot n :=
    (stopJrnl_readSlot hj n).trans (stopSkim_readSlot hI n)
  peel checked w0 hchecked
  cases checked
  obtain ⟨-, hw0⟩ := stopEpoch_checkNotAllowed_success _ _ _ hchecked
  subst w0
  peel singleFixed w1 hsf
  obtain ⟨hsfv, c1, r1, hw1⟩ := stopEpoch_isSingleTrancheFixedRate_success strat v w1 singleFixed
    hvI.base.this_ne_strat hsf
  subst w1
  have hsf_eq : singleFixed = isSingleTrancheFixedRateValue s (s.readAddrSlot strategySlot) := by
    rw [hsfv, hI.base.strat_eq]
    obtain ⟨e, c, r, hvJ⟩ := hj.exists'
    rw [hvJ]
    exact stopSkim_isSingleTrancheFixedRate hI
  rw [hsf_eq] at h
  have hj' : Jrnl (skimState s tok) (withCallsRd v c1 r1) := by
    obtain ⟨e, c, r, hvJ⟩ := hj.exists'
    rw [hvJ]; rfl
  have hvI' : StopInv strat tok aa (withCallsRd v c1 r1) :=
    (stop_withCallsRd (strat := strat) (tok := tok) (aa := aa) (keep := stopKeep) v c1 r1 hvI).2
  unfold lossSkimState lossExpectedInterestValue
  by_cases hfix : isSingleTrancheFixedRateValue s (s.readAddrSlot strategySlot) = true
  · rw [if_pos hfix, if_pos hfix]
    simp only [hfix, if_true] at h
    refine ⟨withCallsRd v c1 r1, hj', hvI', hvread _, hvread _, hvread _, ?_, h⟩
    intro n
    obtain ⟨e, c, r, hvJ⟩ := hj'.exists'
    rw [hvJ, withJ_storageWords, stopSkim_stratSlot hI]
  · rw [if_neg hfix, if_neg hfix]
    simp only [hfix, Bool.false_eq_true, if_false] at h
    peel u2 w2 hu2
    have hw2 := setStorage_inv hu2
    subst w2
    cases u2
    have hvI1 := (stop_writeSlot (strat := strat) (tok := tok) (aa := aa) (keep := stopKeep)
      IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
      (by simp [stopKeep]) (by decide) (withCallsRd v c1 r1) hvI').2
    refine ⟨(withCallsRd v c1 r1).writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot),
      hj'.write _ _, hvI1, ContractState.readSlot_writeSlot_same _ _ _,
      by rw [ContractState.readSlot_writeSlot_other _ (by decide)]; exact hvread _,
      by rw [ContractState.readSlot_writeSlot_other _ (by decide)]; exact hvread _, ?_, h⟩
    intro n
    change v.storageWords (.contractSlot strat.toNat n) = _
    obtain ⟨e, c, r, hvJ⟩ := hj.exists'
    rw [hvJ, withJ_storageWords, stopSkim_stratSlot hI]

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
        (lossExpectedInterestValue s) 0
        (lossExpectedInterestValue s) false
        (lossExpectedInterestValue s)
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) PUnit.unit u = .success () t := by
  unfold stopLossPreparationState
  generalize hX : lossSkimState s tok = X
  generalize hY : stopPrepareEmptyState X strat = Y
  have hlb : (loss != 0) = true := bne_iff_ne.mpr hL
  simp only [stopS1, IdleCDOEpochVariant._beforeStopEpoch, hlb, if_true, pure_bind_c] at h
  peel ignored v hskim
  have hj := stopSkim_success href hI hskim
  have hf := stop_skim_frame (strat := strat) (tok := tok) (aa := aa) ctx s ignored v hI hskim
  obtain ⟨v1, hj1, hi1, hexp1, hpf1, hmint1, hstrat1, h⟩ := stopLossGuard_success hI hj hf.2 h
  rw [hX] at hj1
  have hk1 : AddrKeep s v1 := (keep_lossSkim hI).of_jrnl (by rw [← hX] at hj1; exact hj1)
  have hc1 : stratTok v1 strat IdleCreditVault.idleCDO.slot = v1.thisAddress := by
    unfold stratTok
    rw [hk1.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk1.this_eq]
    exact hC
  have hp1 : v1.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 :=
    (hstrat1 _).trans hP
  peel resolved w hresolve
  rw [stopEpoch_resolveInterest_success 0 v1 hi1.base.pb0] at hresolve
  obtain ⟨hresolved, hw⟩ := ContractResult.success.inj hresolve
  subst resolved
  subst w
  have h0gt : decide ((0 : Uint256) > 1) = false := by decide
  simp only [h0gt, Bool.and_false, Bool.false_eq_true, if_false, pure_bind_c] at h
  peel isProg2 w2 hprog2
  obtain ⟨hprog2v, hw2⟩ := getStorage_inv hprog2
  subst w2
  subst isProg2
  rw [hi1.base.pb0] at h
  simp only [bne_self_eq_false] at h
  change (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat 0 >>= _) v1 = .success () t at h
  peel result z hprepare
  obtain ⟨hr, hjp⟩ := stopPrepareEmptyHop_success (href_of_keep href hk1) hi1 hc1 hp1 hprepare
  have hfp := stop_prepare_frame ctx 0 strat ⟨v1, hi1, hi1.base.strat_eq.symm⟩ v1 result z hi1 hprepare
  have hzmint : z.readSlot IdleCDOEpochVariant.isInterestMinted.slot =
      s.readSlot IdleCDOEpochVariant.isInterestMinted.slot := by
    rw [stopJrnl_readSlot hjp, stopPrepareEmpty_readSlot hi1.base.this_ne_strat, hmint1]
  have hresult : result = (lossExpectedInterestValue s,
      s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) := by
    have hgt : ¬ (0 : Uint256) > 1 := by decide
    rw [if_neg hgt, hexp1, hpf1] at hr
    exact hr
  rw [hresult] at h
  peel pending u hpending
  obtain ⟨hvpend, hju⟩ := stopPendingWithdraws_value hfp.2.base.this_ne_strat hpending
  have hzu : Jrnl (stopPrepareEmptyState v1 strat) u := by
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ] at hju
    exact hju.of_withJ
  have hpend : pending = s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    rw [hvpend]
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ, withJ_storageWords, stopPrepareEmpty_stratSlot hi1.base.this_ne_strat]
    exact hstrat1 _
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
        (lossExpectedInterestValue s) 0
        (lossExpectedInterestValue s) true
        0
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) PUnit.unit u = .success () t := by
  unfold stopLossPreparationState
  generalize hX : lossSkimState s tok = X
  generalize hY : stopPrepareEmptyState X strat = Y
  have hlb : (loss != 0) = true := bne_iff_ne.mpr hL
  simp only [stopS1, IdleCDOEpochVariant._beforeStopEpoch, hlb, if_true, pure_bind_c] at h
  peel ignored v hskim
  have hj := stopSkim_success href hI hskim
  have hf := stop_skim_frame (strat := strat) (tok := tok) (aa := aa) ctx s ignored v hI hskim
  obtain ⟨v1, hj1, hi1, hexp1, hpf1, hmint1, hstrat1, h⟩ := stopLossGuard_success hI hj hf.2 h
  rw [hX] at hj1
  have hk1 : AddrKeep s v1 := (keep_lossSkim hI).of_jrnl (by rw [← hX] at hj1; exact hj1)
  have hc1 : stratTok v1 strat IdleCreditVault.idleCDO.slot = v1.thisAddress := by
    unfold stratTok
    rw [hk1.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk1.this_eq]
    exact hC
  have hp1 : v1.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 :=
    (hstrat1 _).trans hP
  peel resolved w hresolve
  rw [stopEpoch_resolveInterest_success 0 v1 hi1.base.pb0] at hresolve
  obtain ⟨hresolved, hw⟩ := ContractResult.success.inj hresolve
  subst resolved
  subst w
  have h0gt : decide ((0 : Uint256) > 1) = false := by decide
  simp only [h0gt, Bool.and_false, Bool.false_eq_true, if_false, pure_bind_c] at h
  peel isProg2 w2 hprog2
  obtain ⟨hprog2v, hw2⟩ := getStorage_inv hprog2
  subst w2
  subst isProg2
  rw [hi1.base.pb0] at h
  simp only [bne_self_eq_false] at h
  change (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat 0 >>= _) v1 = .success () t at h
  peel result z hprepare
  obtain ⟨hr, hjp⟩ := stopPrepareEmptyHop_success (href_of_keep href hk1) hi1 hc1 hp1 hprepare
  have hfp := stop_prepare_frame ctx 0 strat ⟨v1, hi1, hi1.base.strat_eq.symm⟩ v1 result z hi1 hprepare
  have hzmint : z.readSlot IdleCDOEpochVariant.isInterestMinted.slot =
      s.readSlot IdleCDOEpochVariant.isInterestMinted.slot := by
    rw [stopJrnl_readSlot hjp, stopPrepareEmpty_readSlot hi1.base.this_ne_strat, hmint1]
  have hresult : result = (lossExpectedInterestValue s,
      s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) := by
    have hgt : ¬ (0 : Uint256) > 1 := by decide
    rw [if_neg hgt, hexp1, hpf1] at hr
    exact hr
  rw [hresult] at h
  peel pending u hpending
  obtain ⟨hvpend, hju⟩ := stopPendingWithdraws_value hfp.2.base.this_ne_strat hpending
  have hzu : Jrnl (stopPrepareEmptyState v1 strat) u := by
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ] at hju
    exact hju.of_withJ
  have hpend : pending = s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    rw [hvpend]
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ, withJ_storageWords, stopPrepareEmpty_stratSlot hi1.base.this_ne_strat]
    exact hstrat1 _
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
