import ParetoCreditVault.Audit.Verity.Source.G2Loss
import ParetoCreditVault.Audit.Verity.Source.Steps.StopApr0MintPrefix

/-! Nonzero APR0 principal: extend the actual generated loss-preview
composition, without changing the zero-loss summaries or generated bodies. -/
namespace ParetoCreditVault.Audit.Verity.Source.G2LossAPR0
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.InvInterface
open ParetoCreditVault.Audit.Verity.Source.Invariant
open ParetoCreditVault.Audit.Verity.Source.Loss1Full
open Cdo Strategy Steps StepsCdo
def stopLossApr0PreparationState (s : ContractState) (strat tok : Address) : ContractState :=
  stopPrepareApr0HopState (lossSkimState s tok) strat tok 0

def stopLossApr0PreparedValues (s : ContractState) (strat tok : Address) : Uint256 × Uint256 × Uint256 :=
  stopPrepareApr0HopValues (lossSkimState s tok) strat tok 0

theorem stopLossApr0PreparationState_withJ (s : ContractState) e c r (strat tok : Address) :
    stopLossApr0PreparationState (withJ s e c r) strat tok =
      withJ (stopLossApr0PreparationState s strat tok) e c r := by
  unfold stopLossApr0PreparationState
  rw [lossSkimState_withJ, stopPrepareApr0HopState_withJ]

theorem stopLossApr0PreparedValues_withJ (s : ContractState) e c r (strat tok : Address) :
    stopLossApr0PreparedValues (withJ s e c r) strat tok = stopLossApr0PreparedValues s strat tok := by
  unfold stopLossApr0PreparedValues
  rw [lossSkimState_withJ, stopPrepareApr0HopValues_withJ]

theorem keep_stopLossApr0Preparation {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) : AddrKeep s (stopLossApr0PreparationState s strat tok) := by
  have hs := (keep_stopSkim hI).trans
    (AddrKeep.writeSlot _ IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot))
  have hpb : (lossSkimState s tok).readSlot pbSlot = 0 := by
    unfold lossSkimState
    rw [ContractState.readSlot_writeSlot_other _ (by decide), stopSkim_readSlot hI]
    exact hI.base.pb0
  have his : StopInv strat tok aa (lossSkimState s tok) :=
    stopInv_of_keep hI hs hpb
  unfold stopLossApr0PreparationState
  exact hs.trans (keep_stopPrepareApr0Hop 0 his)

theorem stopLossApr0PreparationState_pb0 {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) :
    (stopLossApr0PreparationState s strat tok).readSlot pbSlot = 0 := by
  unfold stopLossApr0PreparationState lossSkimState
  have hthis : ((skimState s tok).writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)).thisAddress = s.thisAddress :=
    (keep_stopSkim hI).this_eq
  rw [stopPrepareApr0Hop_readSlot 0 (by rw [hthis]; exact hI.base.this_ne_strat)]
  rw [ContractState.readSlot_writeSlot_other _ (by decide), stopSkim_readSlot hI]
  exact hI.base.pb0

def stopLossApr0PrefixState (s : ContractState) (strat tok : Address) : ContractState :=
  stopAccrualState (stopLossApr0PreparationState s strat tok) strat
    (stopLossApr0PreparedValues s strat tok).2.2 (stopLossApr0PreparedValues s strat tok).2.1

set_option maxHeartbeats 3000000 in
theorem stopS1_apr0_cash_loss_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hL : loss ≠ 0)
    (h : stopS1 ctx apr 0 loss false strat
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) s = .success () t) :
    ∃ u, Jrnl (stopLossApr0PreparationState s strat tok) u ∧
      stopS2 ctx apr loss false strat 0
        (stopLossApr0PreparedValues s strat tok).2.1 (stopLossApr0PreparedValues s strat tok).2.2 0
        (stopLossApr0PreparedValues s strat tok).2.2 false (stopLossApr0PreparedValues s strat tok).2.2
        ((stopLossApr0PreparationState s strat tok).storageWords
          (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) PUnit.unit u = .success () t := by
  unfold stopLossApr0PreparationState lossSkimState
  generalize hX : (skimState s tok).writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) = X
  generalize hY : stopPrepareApr0HopState X strat tok 0 = Y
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
      (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 := by
    change v.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0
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
  obtain ⟨hr, hjp⟩ := stopPrepareApr0Hop_success (href_of_keep href hk1) hf1.2 hc1
    ((hf1.1.addr_eq _).trans ((hf.1.addr_eq _).trans hST)) hp1 hprepare
  have hfp := stop_prepare_frame ctx 0 strat
    ⟨v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot), hf1.2, hf1.2.base.strat_eq.symm⟩
    _ result z hf1.2 hprepare
  have hzmint : z.readSlot IdleCDOEpochVariant.isInterestMinted.slot =
      s.readSlot IdleCDOEpochVariant.isInterestMinted.slot := by
    rw [stopJrnl_readSlot hjp, stopPrepareApr0Hop_readSlot 0 hf1.2.base.this_ne_strat,
      ContractState.readSlot_writeSlot_other _ (by decide), hvread]
  have hresult : result = ((stopLossApr0PreparedValues s strat tok).2.2,
      (stopLossApr0PreparedValues s strat tok).2.1) := by
    obtain ⟨e, c, r, hv1J⟩ := hj1.exists'
    rw [hv1J, stopPrepareApr0HopValues_withJ, ← hX] at hr
    exact hr
  rw [hresult] at h
  peel pending u hpending
  obtain ⟨hvpend, hju⟩ := stopPendingWithdraws_value hfp.2.base.this_ne_strat hpending
  have hzu : Jrnl (stopPrepareApr0HopState (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) strat tok 0) u := by
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ] at hju
    exact hju.of_withJ
  have hpend : pending = (stopLossApr0PreparationState s strat tok).storageWords
      (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    rw [hvpend]
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ, withJ_storageWords]
    obtain ⟨e1, c1, r1, hv1J⟩ := hj1.exists'
    rw [hv1J, stopPrepareApr0HopState_withJ, withJ_storageWords, ← hX]
    rfl
  simp only [Bool.false_eq_true, if_false] at h
  peel minted u1 hminted
  obtain ⟨hmv, hu1⟩ := getStorage_inv hminted
  subst u1
  have hm0 : minted = 0 := by
    have hur := (stopJrnl_readSlot hju IdleCDOEpochVariant.isInterestMinted.slot).trans hzmint
    exact hmv.trans (hur.trans hM)
  rw [hm0, hpend] at h
  simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false] at h
  obtain ⟨e, c, r, hv1J⟩ := hj1.exists'
  rw [hv1J, stopPrepareApr0HopState_withJ, hY] at hzu
  exact ⟨u, hzu.of_withJ, h⟩

set_option maxHeartbeats 3000000 in
theorem stopS1_apr0_minted_loss_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hL : loss ≠ 0)
    (h : stopS1 ctx apr 0 loss false strat
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) s = .success () t) :
    ∃ u, Jrnl (stopLossApr0PreparationState s strat tok) u ∧
      stopS2 ctx apr loss false strat 0
        (stopLossApr0PreparedValues s strat tok).2.1 (stopLossApr0PreparedValues s strat tok).2.2 0
        (stopLossApr0PreparedValues s strat tok).2.2 true 0
        ((stopLossApr0PreparationState s strat tok).storageWords
          (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) PUnit.unit u = .success () t := by
  unfold stopLossApr0PreparationState lossSkimState
  generalize hX : (skimState s tok).writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) = X
  generalize hY : stopPrepareApr0HopState X strat tok 0 = Y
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
      (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 := by
    change v.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0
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
  obtain ⟨hr, hjp⟩ := stopPrepareApr0Hop_success (href_of_keep href hk1) hf1.2 hc1
    ((hf1.1.addr_eq _).trans ((hf.1.addr_eq _).trans hST)) hp1 hprepare
  have hfp := stop_prepare_frame ctx 0 strat
    ⟨v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot), hf1.2, hf1.2.base.strat_eq.symm⟩
    _ result z hf1.2 hprepare
  have hzmint : z.readSlot IdleCDOEpochVariant.isInterestMinted.slot =
      s.readSlot IdleCDOEpochVariant.isInterestMinted.slot := by
    rw [stopJrnl_readSlot hjp, stopPrepareApr0Hop_readSlot 0 hf1.2.base.this_ne_strat,
      ContractState.readSlot_writeSlot_other _ (by decide), hvread]
  have hresult : result = ((stopLossApr0PreparedValues s strat tok).2.2,
      (stopLossApr0PreparedValues s strat tok).2.1) := by
    obtain ⟨e, c, r, hv1J⟩ := hj1.exists'
    rw [hv1J, stopPrepareApr0HopValues_withJ, ← hX] at hr
    exact hr
  rw [hresult] at h
  peel pending u hpending
  obtain ⟨hvpend, hju⟩ := stopPendingWithdraws_value hfp.2.base.this_ne_strat hpending
  have hzu : Jrnl (stopPrepareApr0HopState (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot
      (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)) strat tok 0) u := by
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ] at hju
    exact hju.of_withJ
  have hpend : pending = (stopLossApr0PreparationState s strat tok).storageWords
      (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    rw [hvpend]
    obtain ⟨e, c, r, hzJ⟩ := hjp.exists'
    rw [hzJ, withJ_storageWords]
    obtain ⟨e1, c1, r1, hv1J⟩ := hj1.exists'
    rw [hv1J, stopPrepareApr0HopState_withJ, withJ_storageWords, ← hX]
    rfl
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
  obtain ⟨e, c, r, hv1J⟩ := hj1.exists'
  rw [hv1J, stopPrepareApr0HopState_withJ, hY] at hzu
  exact ⟨u, hzu.of_withJ, h⟩
set_option maxHeartbeats 2500000 in
theorem cash_allocation {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hL : loss ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    PrefixAllocation (stopLossApr0PrefixState s strat tok) strat tok loss := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := stopS0_loss_success hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  have h1' : stopS1 ctx apr 0 loss false strat
      ((withJ s e c r).readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
      (withJ s e c r) = .success () t := h1
  obtain ⟨v, hjv, h2⟩ := stopS1_apr0_cash_loss_success
    (href_of_keep href (keep_withJ s e c r)) hiu hST hC hP hM hL h1'
  rw [stopLossApr0PreparationState_withJ] at hjv
  have hjv' := hjv.of_withJ
  have hk := (keep_stopLossApr0Preparation hI).of_jrnl hjv'
  have hiv : StopInv strat tok aa v := by
    apply stopInv_of_keep hI hk
    rw [stopJrnl_readSlot hjv']
    exact stopLossApr0PreparationState_pb0 hI
  have hstv : v.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat := by
    change wordToAddress _ = strat
    rw [hk.keys (.addr IdleCDOEpochVariant.strategyToken.slot) trivial]
    exact hST
  have hcv : stratTok v strat IdleCreditVault.idleCDO.slot = v.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hp := stopS2_explicitAllocation (href_of_keep href hk) hiv hcv hstv hL h2
  obtain ⟨e1, c1, r1, hv⟩ := hjv'.exists'
  rw [hv, stopAccrualState_withJ, prefixAllocation_withJ] at hp
  simpa only [stopLossApr0PrefixState, stopLossApr0PreparedValues_withJ, withJ_storageWords] using hp

set_option maxHeartbeats 2500000 in
theorem minted_allocation {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hL : loss ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    PrefixAllocation (stopLossApr0PrefixState s strat tok) strat tok loss := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := stopS0_loss_success hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  have h1' : stopS1 ctx apr 0 loss false strat
      ((withJ s e c r).readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
      (withJ s e c r) = .success () t := h1
  obtain ⟨v, hjv, h2⟩ := stopS1_apr0_minted_loss_success
    (href_of_keep href (keep_withJ s e c r)) hiu hST hC hP hM hL h1'
  rw [stopLossApr0PreparationState_withJ] at hjv
  have hjv' := hjv.of_withJ
  have hk := (keep_stopLossApr0Preparation hI).of_jrnl hjv'
  have hiv : StopInv strat tok aa v := by
    apply stopInv_of_keep hI hk
    rw [stopJrnl_readSlot hjv']
    exact stopLossApr0PreparationState_pb0 hI
  have hstv : v.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat := by
    change wordToAddress _ = strat
    rw [hk.keys (.addr IdleCDOEpochVariant.strategyToken.slot) trivial]
    exact hST
  have hcv : stratTok v strat IdleCreditVault.idleCDO.slot = v.thisAddress := by
    unfold stratTok
    rw [hk.keys (.scoped strat.toNat (.addr IdleCreditVault.idleCDO.slot))
      (show strat.toNat ≠ s.thisAddress.toNat from natne hI.base.this_ne_strat.symm), hk.this_eq]
    exact hC
  have hp := stopS2_explicitAllocation (href_of_keep href hk) hiv hcv hstv hL h2
  obtain ⟨e1, c1, r1, hv⟩ := hjv'.exists'
  rw [hv, stopAccrualState_withJ, prefixAllocation_withJ] at hp
  simpa only [stopLossApr0PrefixState, stopLossApr0PreparedValues_withJ, withJ_storageWords] using hp

/-- LOSS-1 (under A-INV-FACTS; zero override), with nonzero APR0
principal. Q and A are read at the actual post-preparation prefix. Under
`440fe500bf`, `loss ≠ 0` sets `expectedEpochInterest := pendingWithdrawFees`
prior to APR0 preparation, so net APR0 interest on loss epochs is `0`. -/
theorem stopEpochWithDuration_allocation (s : ContractState) (hi : InvFacts s)
    {ctx : Contracts.ExecutableCallContext} {apr duration loss : Uint256} {t : ContractState}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hprincipal : s.storageWords (.contractSlot (strategyOf s).toNat
      IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hloss : loss ≠ 0)
    (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr 0 duration loss s = .success () t) :
    (Loss1Full.pendingBasis s (strategyOf s) (tokenOf s)).val =
      G2Loss.normalQ s + openAPR0Sum s ∧
    PrefixAllocation (stopLossApr0PrefixState s (strategyOf s) (tokenOf s))
      (strategyOf s) (tokenOf s) loss := by
  obtain ⟨u, hu, _⟩ := stopEpoch_duration_success ctx apr 0 duration loss s t h
  refine ⟨G2Loss.successful_stop_entry_ledger s hi hu, ?_⟩
  have hI := deployment_stopInv hi.deployment
  by_cases hm : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0
  · exact cash_allocation href hI hi.deployment.cdo.stratTok_eq
      hi.deployment.cdo.strat_cdo hprincipal hm hloss hu
  · exact minted_allocation href hI hi.deployment.cdo.stratTok_eq
      hi.deployment.cdo.strat_cdo hprincipal hm hloss hu

end ParetoCreditVault.Audit.Verity.Source.G2LossAPR0
