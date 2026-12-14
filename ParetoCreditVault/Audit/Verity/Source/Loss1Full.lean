import ParetoCreditVault.Audit.Verity.Source.Steps.StopMintedWitness
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossFinalValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopRegisteredLossWitness
import ParetoCreditVault.Audit.Spec.Predicates
import ParetoCreditVault.Audit.Verity.Source.Recovery1Full

/-! M6 registered-loss composition. All bases below are the merged generated
step summary values, at the actual normal preparation prefix. -/
namespace ParetoCreditVault.Audit.Verity.Source.Loss1Full
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.StepsCdo

/-- Eligible active basis at the exact prefix passed to the loss preview. -/
def activeBasis (s : ContractState) (strat tok : Address) : Uint256 :=
  let pref := stopLossCashPrefixState s strat tok
  lossActiveBasisValue (pref.enterHop pref.thisAddress strat) pref.thisAddress strat tok

/-- Pending basis at that same prefix, rather than an independent helper input. -/
def pendingBasis (s : ContractState) (strat tok : Address) : Uint256 :=
  let pref := stopLossCashPrefixState s strat tok
  (pref.enterHop pref.thisAddress strat).readSlot IdleCreditVault.pendingWithdraws.slot

/-- Normal registered-loss Q is exactly the real strategy pendingWithdraws
slot at entry; preparation and management-fee accrual do not replace it with
the distinct pendingInstantWithdraws channel. -/
theorem pendingBasis_entry {strat tok aa : Address} {s : ContractState}
    (hI : StopInv strat tok aa s) :
    pendingBasis s strat tok = s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
  change (stopLossCashPrefixState s strat tok).storageWords
    (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) = _
  simpa [stopLossCashPrefixState, stopAccrualState, managementAccruedState, ContractState.writeSlot]
    using stopLossPreparationState_stratSlot hI IdleCreditVault.pendingWithdraws.slot


/-- Checked addition exposes the exact natural-number basis, including overflow rejection. -/
theorem checkedAdd_nat {a b v : Uint256}
    (h : Stdlib.Math.safeAdd a b = some v) : v.val = a.val + b.val := by
  dsimp only [Stdlib.Math.safeAdd] at h
  split at h
  · cases h
  · rename_i hn
    have hb : a.val + b.val < Core.Uint256.modulus := by
      have hm : Stdlib.Math.MAX_UINT256 + 1 = Core.Uint256.modulus := rfl
      omega
    obtain rfl := Option.some.inj h
    exact Core.Uint256.addNoWrap hb

/-- Checked multiplication exposes the exact product used by the proportional floor. -/
theorem checkedMul_nat {a b v : Uint256}
    (h : Stdlib.Math.safeMul a b = some v) : v.val = a.val * b.val := by
  dsimp only [Stdlib.Math.safeMul] at h
  split at h
  · cases h
  · rename_i hn
    have hb : a.val * b.val < Core.Uint256.modulus := by
      have hm : Stdlib.Math.MAX_UINT256 + 1 = Core.Uint256.modulus := rfl
      omega
    obtain rfl := Option.some.inj h
    exact Nat.mod_eq_of_lt hb

/-- Checked subtraction exposes both the bound and the exact natural difference. -/
theorem checkedSub_nat {a b v : Uint256}
    (h : Stdlib.Math.safeSub a b = some v) :
    b.val ≤ a.val ∧ v.val = a.val - b.val := by
  unfold Stdlib.Math.safeSub at h
  split at h
  · cases h
  · rename_i hn
    have hb : b.val ≤ a.val := by omega
    obtain rfl := Option.some.inj h
    exact ⟨hb, Core.Uint256.subNoWrap hb⟩

/-- Checked division exposes the natural floor and its nonzero denominator. -/
theorem checkedDiv_nat {a b v : Uint256}
    (h : Stdlib.Math.safeDiv a b = some v) :
    b.val ≠ 0 ∧ v.val = a.val / b.val := by
  unfold Stdlib.Math.safeDiv at h
  split at h
  · cases h
  · rename_i hn
    obtain rfl := Option.some.inj h
    refine ⟨hn, ?_⟩
    simp only [HDiv.hDiv, Div.div, Core.Uint256.div, if_neg hn, Core.Uint256.val_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)

set_option maxHeartbeats 1500000 in
theorem preview_explicitAllocation {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {loss : Uint256} {s t : ContractState} {result : Uint256 × Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (hC : s.readAddrSlot IdleCreditVault.idleCDO.slot = cdo)
    (hcs : cdo ≠ strat) (hct : cdo ≠ tok) (hst : strat ≠ tok)
    (hST : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hTok : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.token.slot = tok)
    (hL : loss ≠ 0)
    (h : IdleCreditVault.previewLossAdjustedWithdrawFunds ctx loss s = .success result t) :
    Spec.ExplicitLossAllocation loss.val
      (s.readSlot IdleCreditVault.pendingWithdraws.slot).val
      (lossActiveBasisValue s cdo strat tok).val
      ((s.readSlot IdleCreditVault.pendingWithdraws.slot).val - result.1.val)
      result.2.val := by
  simp only [IdleCreditVault.previewLossAdjustedWithdrawFunds, pure_bind_c] at h
  peel pending s1 hpending
  obtain ⟨hpv, hs1⟩ := getStorage_inv hpending
  subst s1
  rw [hpv] at h
  split at h
  · rename_i hl
    exact False.elim (hL (beq_iff_eq.mp hl))
  · rename_i hl
    gaddrK cd hcd
    rw [hC] at hcd
    subst cd
    peel active u hactive
    obtain ⟨hav, c, r, hu⟩ := lossActiveBasis_value href hne hC hcs hct hst hST hTok hactive
    subst u
    rw [hav] at h
    split at h
    · rename_i hp
      split at h
      · obtain ⟨x, u, hx, _⟩ := bind_success.mp h
        exact absurd hx revertCustomError_not_success
      · rename_i hle
        obtain ⟨hr, ht⟩ := pure_success.mp h
        subst result
        have hq : s.readSlot IdleCreditVault.pendingWithdraws.slot = 0 := beq_iff_eq.mp hp
        have hlpos : 0 < loss.val := by
          have hz : loss.val ≠ 0 := by
            intro hz
            apply hL
            apply Core.Uint256.ext
            simpa using hz
          omega
        have hle' : loss.val ≤ (lossActiveBasisValue s cdo strat tok).val := by
          change ¬ loss.val > (lossActiveBasisValue s cdo strat tok).val at hle
          omega
        simp only [Spec.ExplicitLossAllocation, hq, Core.Uint256.val_zero,
          Nat.sub_self, Nat.mul_zero, Nat.zero_div, Nat.add_zero, Nat.zero_add]
        exact ⟨by omega, by trivial, by trivial⟩
    · rename_i hp
      peel initialized u1 hinit
      obtain ⟨-, hu1⟩ := getStorage_inv hinit
      subst u1
      split at h
      · obtain ⟨x, u, hx, _⟩ := bind_success.mp h
        exact absurd hx revertCustomError_not_success
      · peel total u2 htotal
        obtain ⟨ha, hu2⟩ := addU_success.mp htotal
        subst u2
        have hav := request_add_value ha
        have han := checkedAdd_nat ha
        rw [hav] at h
        split at h
        · obtain ⟨x, u, hx, _⟩ := bind_success.mp h
          exact absurd hx revertCustomError_not_success
        · peel prod u3 hprod
          obtain ⟨hm, hu3⟩ := mulU_success.mp hprod
          subst u3
          have hmv := request_mul_value hm
          have hmn := checkedMul_nat hm
          rw [hmv] at h
          peel pendingLoss u4 hpl
          obtain ⟨hd, hu4⟩ := divU_success.mp hpl
          subst u4
          have hdv := request_div_value hd
          have hdn := checkedDiv_nat hd
          rw [hdv] at h
          peel pendingToFund u5 hpf
          obtain ⟨hs, hu5⟩ := subU_success.mp hpf
          subst u5
          have hsv := request_sub_value hs
          have hsn := checkedSub_nat hs
          rw [hsv] at h
          peel activeLoss u6 hal
          obtain ⟨halSafe, hu6⟩ := subU_success.mp hal
          subst u6
          have halv := request_sub_value halSafe
          have haln := checkedSub_nat halSafe
          rw [halv] at h
          obtain ⟨hr, ht⟩ := pure_success.mp h
          subst result
          have htot : (lossActiveBasisValue s cdo strat tok).val +
              (s.readSlot IdleCreditVault.pendingWithdraws.slot).val > 0 := by
            have hn := hdn.1
            rw [← hav, han] at hn
            omega
          have hfloor : (EVM.Uint256.div
              (EVM.Uint256.mul loss (s.readSlot IdleCreditVault.pendingWithdraws.slot))
              (EVM.Uint256.add (lossActiveBasisValue s cdo strat tok)
                (s.readSlot IdleCreditVault.pendingWithdraws.slot))).val =
              loss.val * (s.readSlot IdleCreditVault.pendingWithdraws.slot).val /
                ((lossActiveBasisValue s cdo strat tok).val +
                  (s.readSlot IdleCreditVault.pendingWithdraws.slot).val) := by
            rw [← hdv, hdn.2, ← hmv, hmn, ← hav, han]
          rw [hsv] at hsn
          rw [halv] at haln
          refine ⟨htot, ?_, ?_⟩
          · change _ - (EVM.Uint256.sub _ _).val = _
            rw [hsn.2]
            omega
          · change _ - (EVM.Uint256.sub _ _).val + (EVM.Uint256.sub _ _).val = _
            rw [hsn.2, haln.2]
            omega


set_option maxHeartbeats 1500000 in
theorem preview_lossBound {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {loss : Uint256} {s t : ContractState} {result : Uint256 × Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (hC : s.readAddrSlot IdleCreditVault.idleCDO.slot = cdo)
    (hcs : cdo ≠ strat) (hct : cdo ≠ tok) (hst : strat ≠ tok)
    (hST : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hTok : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.token.slot = tok)
    (hL : loss ≠ 0)
    (h : IdleCreditVault.previewLossAdjustedWithdrawFunds ctx loss s = .success result t) :
    if s.readSlot IdleCreditVault.pendingWithdraws.slot == 0 then
      loss.val ≤ (lossActiveBasisValue s cdo strat tok).val
    else loss.val < (lossActiveBasisValue s cdo strat tok).val +
      (s.readSlot IdleCreditVault.pendingWithdraws.slot).val := by
  simp only [IdleCreditVault.previewLossAdjustedWithdrawFunds, pure_bind_c] at h
  peel pending s1 hpending
  obtain ⟨hpv, hs1⟩ := getStorage_inv hpending
  subst s1
  rw [hpv] at h
  split at h
  · rename_i hl
    exact False.elim (hL (beq_iff_eq.mp hl))
  · rename_i hl
    gaddrK cd hcd
    rw [hC] at hcd
    subst cd
    peel active u hactive
    obtain ⟨hav, c, r, hu⟩ := lossActiveBasis_value href hne hC hcs hct hst hST hTok hactive
    subst u
    rw [hav] at h
    split at h
    · rename_i hp
      rw [if_pos hp]
      split at h
      · obtain ⟨x, u, hx, _⟩ := bind_success.mp h
        exact absurd hx revertCustomError_not_success
      · rename_i hle
        change ¬ loss.val > (lossActiveBasisValue s cdo strat tok).val at hle
        omega
    · rename_i hp
      rw [if_neg hp]
      peel initialized u1 hinit
      obtain ⟨-, hu1⟩ := getStorage_inv hinit
      subst u1
      split at h
      · obtain ⟨x, u, hx, _⟩ := bind_success.mp h
        exact absurd hx revertCustomError_not_success
      · peel total u2 htotal
        obtain ⟨ha, hu2⟩ := addU_success.mp htotal
        subst u2
        have hav := request_add_value ha
        have han := checkedAdd_nat ha
        rw [hav] at h
        split at h
        · obtain ⟨x, u, hx, _⟩ := bind_success.mp h
          exact absurd hx revertCustomError_not_success
        · rename_i hlt
          change ¬ loss.val ≥ (EVM.Uint256.add
            (lossActiveBasisValue s cdo strat tok)
            (s.readSlot IdleCreditVault.pendingWithdraws.slot)).val at hlt
          rw [← hav, han] at hlt
          omega

theorem preview_excessLoss_rejected {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {loss : Uint256} {s : ContractState}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (hC : s.readAddrSlot IdleCreditVault.idleCDO.slot = cdo)
    (hcs : cdo ≠ strat) (hct : cdo ≠ tok) (hst : strat ≠ tok)
    (hST : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hTok : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.token.slot = tok)
    (hL : loss ≠ 0)
    (hBad :
      (s.readSlot IdleCreditVault.pendingWithdraws.slot = 0 ∧
        loss.val > (lossActiveBasisValue s cdo strat tok).val) ∨
      (s.readSlot IdleCreditVault.pendingWithdraws.slot ≠ 0 ∧
        loss.val ≥ (lossActiveBasisValue s cdo strat tok).val +
          (s.readSlot IdleCreditVault.pendingWithdraws.slot).val)) :
    ¬ ∃ result t, IdleCreditVault.previewLossAdjustedWithdrawFunds ctx loss s = .success result t := by
  rintro ⟨result, t, h⟩
  have hb := preview_lossBound href hne hC hcs hct hst hST hTok hL h
  rcases hBad with ⟨hq, hl⟩ | ⟨hq, hl⟩
  · rw [if_pos (beq_iff_eq.mpr hq)] at hb
    omega
  · rw [if_neg (fun he => hq (beq_iff_eq.mp he))] at hb
    omega

theorem preview_zeroBasis_rejected {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} {loss : Uint256} {s : ContractState}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (hC : s.readAddrSlot IdleCreditVault.idleCDO.slot = cdo)
    (hcs : cdo ≠ strat) (hct : cdo ≠ tok) (hst : strat ≠ tok)
    (hST : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hTok : (s.enterHop s.thisAddress cdo).readAddrSlot IdleCDOEpochVariant.token.slot = tok)
    (hL : loss ≠ 0)
    (hZero : (lossActiveBasisValue s cdo strat tok).val +
      (s.readSlot IdleCreditVault.pendingWithdraws.slot).val = 0) :
    ¬ ∃ result t, IdleCreditVault.previewLossAdjustedWithdrawFunds ctx loss s = .success result t := by
  rintro ⟨result, t, h⟩
  have hp := preview_explicitAllocation href hne hC hcs hct hst hST hTok hL h
  have ht := hp.1
  omega

/-- Allocation at a CDO state immediately before the actual strategy preview. -/
def PrefixAllocation (s : ContractState) (strat tok : Address) (loss : Uint256) : Prop :=
  let w := s.enterHop s.thisAddress strat
  Spec.ExplicitLossAllocation loss.val
    (w.readSlot IdleCreditVault.pendingWithdraws.slot).val
    (lossActiveBasisValue w s.thisAddress strat tok).val
    ((w.readSlot IdleCreditVault.pendingWithdraws.slot).val -
      (stopLossPreviewValue s strat tok loss).1.val)
    (stopLossPreviewValue s strat tok loss).2.val

/-- Journaling cannot change any of the actual preview allocation inputs. -/
theorem prefixAllocation_withJ (s : ContractState) e c r (strat tok : Address) (loss : Uint256) :
    PrefixAllocation (withJ s e c r) strat tok loss = PrefixAllocation s strat tok loss := rfl

set_option maxHeartbeats 1500000 in
theorem stopPreview_explicitAllocation {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {loss : Uint256} {s t : ContractState} {result : Uint256 × Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hL : loss ≠ 0)
    (h : IdleCDOEpochVariant._strategyPreviewLossAdjustedWithdrawFunds ctx strat loss s = .success result t) :
    PrefixAllocation s strat tok loss := by
  unfold IdleCDOEpochVariant._strategyPreviewLossAdjustedWithdrawFunds at h
  peel value u hhop
  obtain ⟨hv, ht⟩ := pure_success.mp h
  subst result
  subst t
  obtain ⟨post, hb, hu⟩ := (hopCallView_success hI.base.this_ne_strat).mp hhop
  have hc : (s.enterHop s.thisAddress strat).readAddrSlot IdleCreditVault.idleCDO.slot = s.thisAddress := hC
  have hst : ((s.enterHop s.thisAddress strat).enterHop strat s.thisAddress).readAddrSlot
      IdleCDOEpochVariant.strategyToken.slot = strat := by
    rw [stopHop_back_readAddrSlot]
    exact hST
  have htk : ((s.enterHop s.thisAddress strat).enterHop strat s.thisAddress).readAddrSlot
      IdleCDOEpochVariant.token.slot = tok := by
    rw [stopHop_back_readAddrSlot]
    exact hI.base.tok_eq
  obtain ⟨hr, hf⟩ := lossPreview_value href hI.base.this_ne_strat.symm hc hI.base.this_ne_strat
    hI.base.this_ne_tok hI.base.tok_ne_strat.symm hst htk hb
  have hp := preview_explicitAllocation href hI.base.this_ne_strat.symm hc
    hI.base.this_ne_strat hI.base.this_ne_tok hI.base.tok_ne_strat.symm hst htk hL hb
  rw [hr] at hp
  exact hp

set_option maxHeartbeats 1500000 in
theorem stopS2_explicitAllocation {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss pendingFees expected borrowed gross amount pending : Uint256}
    {mint : Bool} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hL : loss ≠ 0)
    (h : stopS2 ctx apr loss false strat 0 pendingFees expected borrowed gross mint amount pending
      PUnit.unit s = .success () t) :
    PrefixAllocation (stopAccrualState s strat gross pendingFees) strat tok loss := by
  unfold stopAccrualState
  generalize hX : managementAccruedState s strat = X
  simp only [stopS2, pure_bind_c] at h
  peel ignored v haccrue
  cases ignored
  have hj := frame_jrnl (accrueManagementFee_value href hI.base.this_ne_strat
    hI.base.tok_ne_strat.symm hST haccrue)
  have hf := stop_accrue_frame (strat := strat) (tok := tok) (aa := aa) ctx s () v hI haccrue
  have hcv : stratTok v strat IdleCreditVault.idleCDO.slot = v.thisAddress := by
    rw [hf.1.this_eq]
    obtain ⟨e, c, r, hv⟩ := hj.exists'
    rw [hv]
    exact hC
  have hstv : v.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat :=
    (hf.1.addr_eq _).trans hST
  rw [hX] at hj
  peel wroteGross v1 hw1
  have hv1 := setStorage_inv hw1
  subst v1
  have hi1 := (stop_writeSlot (strat := strat) (tok := tok) (aa := aa) (keep := stopKeep)
    IdleCDOEpochVariant.expectedEpochInterest.slot gross (by simp [stopKeep]) (by decide) v hf.2).2
  peel wroteFees v2 hw2
  have hv2 := setStorage_inv hw2
  subst v2
  have hi2 := (stop_writeSlot (strat := strat) (tok := tok) (aa := aa) (keep := stopKeep)
    IdleCDOEpochVariant.pendingWithdrawFees.slot pendingFees (by simp [stopKeep]) (by decide)
    (v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot gross) hi1).2
  peel result u hpreview
  have hp := stopPreview_explicitAllocation
    (by change RefinesPareto ctx v.thisAddress strat tok; rw [hf.1.this_eq]; exact href) hi2
    (by simpa [stratTok, ContractState.writeSlot] using hcv)
    (by exact hstv) hL hpreview
  have hjw := (hj.write IdleCDOEpochVariant.expectedEpochInterest.slot gross).write
    IdleCDOEpochVariant.pendingWithdrawFees.slot pendingFees
  obtain ⟨e, c, r, hvJ⟩ := hjw.exists'
  rw [hvJ, prefixAllocation_withJ] at hp
  exact hp

set_option maxHeartbeats 2500000 in
theorem cash_explicitAllocation {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hL : loss ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    Spec.ExplicitLossAllocation loss.val (pendingBasis s strat tok).val
      (activeBasis s strat tok).val
      ((pendingBasis s strat tok).val -
        (stopLossPreviewValue (stopLossCashPrefixState s strat tok) strat tok loss).1.val)
      (stopLossPreviewValue (stopLossCashPrefixState s strat tok) strat tok loss).2.val := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := stopS0_loss_success hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  obtain ⟨v, hjv, h2⟩ := stopS1_loss_cash_success
    (href_of_keep href (keep_withJ s e c r)) hiu hC hP hM hL h1
  rw [stopLossPreparationState_withJ] at hjv
  have hjv' := hjv.of_withJ
  have hk := (keep_stopLossPreparation hI).of_jrnl hjv'
  have hiv : StopInv strat tok aa v := by
    apply stopInv_of_keep hI hk
    rw [stopJrnl_readSlot hjv', stopLossPreparationState_pb0 hI]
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
  exact hp

set_option maxHeartbeats 2500000 in
theorem minted_explicitAllocation {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hL : loss ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    Spec.ExplicitLossAllocation loss.val (pendingBasis s strat tok).val
      (activeBasis s strat tok).val
      ((pendingBasis s strat tok).val -
        (stopLossPreviewValue (stopLossCashPrefixState s strat tok) strat tok loss).1.val)
      (stopLossPreviewValue (stopLossCashPrefixState s strat tok) strat tok loss).2.val := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := stopS0_loss_success hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  obtain ⟨v, hjv, h2⟩ := stopS1_loss_minted_success
    (href_of_keep href (keep_withJ s e c r)) hiu hC hP hM hL h1
  rw [stopLossPreparationState_withJ] at hjv
  have hjv' := hjv.of_withJ
  have hk := (keep_stopLossPreparation hI).of_jrnl hjv'
  have hiv : StopInv strat tok aa v := by
    apply stopInv_of_keep hI hk
    rw [stopJrnl_readSlot hjv', stopLossPreparationState_pb0 hI]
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
  exact hp

open scoped BigOperators

/-- The real normal receipt channel, summed over the complete address domain.
No participant list or arithmetic mapping-slot assumption is used. -/
def normalReceiptSum (s : ContractState) (epoch : Uint256) : Nat :=
  ∑ u : Fin (2 ^ 160),
    (s.readMapChain IdleCreditVault.withdrawsRequestsByEpoch.slot
      [(Core.Address.ofNat u.val).toNat, epoch.val] 0).val

/-- Normal receipt bucket in the parked strategy world of a CDO prestate. -/
def entryNormalReceiptSum (s : ContractState) (strat : Address) (epoch : Uint256) : Nat :=
  ∑ u : Fin (2 ^ 160),
    (s.storageWords (.scoped strat.toNat
      (.mapChain IdleCreditVault.withdrawsRequestsByEpoch.slot
        [(Core.Address.ofNat u.val).toNat, epoch.val] 0))).val

/-- Parked-world ghost receipts are exactly the real mapping channel after
entering the strategy, not an independent ghost allocation. -/
theorem entryReceiptSum_channel (s : ContractState) (strat : Address) (epoch : Uint256) :
    entryNormalReceiptSum s strat epoch = normalReceiptSum (s.enterHop s.thisAddress strat) epoch := by
  rfl

/-- The distinct instant receipt channel, with the same full-domain convention. -/
def instantReceiptSum (s : ContractState) (epoch : Uint256) : Nat :=
  ∑ u : Fin (2 ^ 160),
    (s.readMapChain IdleCreditVault.instantWithdrawsRequestsByEpoch.slot
      [(Core.Address.ofNat u.val).toNat, epoch.val] 0).val

/-- Collection changes the funding marker, never a symbolic receipt record. -/
theorem collectBasis_receipt (s : ContractState) (amount : Uint256)
    (n : Nat) (keys : List Nat) (offset : Nat) :
    (lossCollectBasisState s amount).storageWords (.mapChain n keys offset) =
      s.storageWords (.mapChain n keys offset) := by
  simp only [lossCollectBasisState]
  split <;> simp [lossRecoveryCommitState, ContractState.writeSlot, ContractState.writeMapUint]

/-- The token hop also leaves the receipt record untouched. -/
theorem collectTransfer_receipt (s : ContractState) (amount : Uint256)
    (n : Nat) (keys : List Nat) (offset : Nat) :
    (lossTransferState s amount).storageWords (.mapChain n keys offset) =
      s.storageWords (.mapChain n keys offset) := by
  unfold lossTransferState
  split
  · apply hopEffect_sw (.mapChain n keys offset) (by simp [OwnAlias]) trivial
    apply erc20TransferFromState_sw <;> simp [toInner]
  · rfl

/-- Earlier epochs retain their recovery multipliers in the funding summary. -/
theorem collectBasis_oldPrice (s : ContractState) (amount epoch : Uint256)
    (hOld : epoch ≠ s.readSlot IdleCreditVault.epochNumber.slot) :
    (lossCollectBasisState s amount).readMapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot epoch =
      s.readMapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot epoch := by
  simp only [lossCollectBasisState]
  split <;> simp [lossRecoveryCommitState, ContractState.readMapUint,
    ContractState.storageMapUint, ContractState.writeSlot, ContractState.writeMapUint, hOld]

/-- Token collection leaves the strategy's recovery-price mapping untouched. -/
theorem collectTransfer_price (s : ContractState) (amount epoch : Uint256) :
    (lossTransferState s amount).readMapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot epoch =
      s.readMapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot epoch := by
  change (lossTransferState s amount).storageWords
    (.mapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot epoch) = _
  unfold lossTransferState
  split
  · apply hopEffect_sw (.mapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot epoch)
      (by simp [OwnAlias]) trivial
    apply erc20TransferFromState_sw <;> simp [toInner]
  · rfl

/-- Successful collection cannot overwrite a different epoch's loss price. -/
theorem collect_oldPrice {ctx : Contracts.ExecutableCallContext} {amount epoch : Uint256}
    {s t : ContractState} (hne : s.thisAddress ≠ s.readAddrSlot IdleCreditVault.underlyingToken.slot)
    (hOld : epoch ≠ s.readSlot IdleCreditVault.epochNumber.slot)
    (h : IdleCreditVault.collectWithdrawFunds ctx amount s = .success () t) :
    t.readMapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot epoch =
      s.readMapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot epoch := by
  have hj := lossCollect_success hne h
  change t.storageWords (.mapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot epoch) = _
  rw [hj.sw]
  change (lossCollectState s amount).readMapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot epoch = _
  unfold lossCollectState
  rw [collectTransfer_price, collectBasis_oldPrice s amount epoch hOld]

/-- Successful generated collection preserves each stored normal/instant record,
and hence funded receipts cannot be rewritten by this loss funding stage. -/
theorem collect_receipt {ctx : Contracts.ExecutableCallContext} {amount : Uint256}
    {s t : ContractState} (hne : s.thisAddress ≠ s.readAddrSlot IdleCreditVault.underlyingToken.slot)
    (h : IdleCreditVault.collectWithdrawFunds ctx amount s = .success () t)
    (n : Nat) (keys : List Nat) (offset : Nat) :
    t.readMapChain n keys offset = s.readMapChain n keys offset := by
  have hj := lossCollect_success hne h
  change t.storageWords (.mapChain n keys offset) = s.storageWords (.mapChain n keys offset)
  rw [hj.sw]
  unfold lossCollectState
  rw [collectTransfer_receipt, collectBasis_receipt]

/-- Both full-address-domain ghost sums survive successful generated collection. -/
theorem collect_fullDomain_sums {ctx : Contracts.ExecutableCallContext} {amount : Uint256}
    {s t : ContractState} (hne : s.thisAddress ≠ s.readAddrSlot IdleCreditVault.underlyingToken.slot)
    (h : IdleCreditVault.collectWithdrawFunds ctx amount s = .success () t) (epoch : Uint256) :
    normalReceiptSum t epoch = normalReceiptSum s epoch ∧
      instantReceiptSum t epoch = instantReceiptSum s epoch := by
  constructor <;> simp only [normalReceiptSum, instantReceiptSum] <;>
    apply Finset.sum_congr rfl <;> intro u _ <;>
    rw [collect_receipt hne h]

/-- The existing collection CPS summary rejects a zero recovery multiplier. -/
theorem recoveryFinish_nonzero {price : Uint256} {s t : ContractState} {k : Unit → Contract Unit}
    (h : lossRecoveryFinishCps price k s = .success () t) : price ≠ 0 := by
  intro hz
  subst price
  simp only [lossRecoveryFinishCps, beq_self_eq_true, if_true] at h
  obtain ⟨x, u, hx, _⟩ := bind_success.mp h
  exact revertCustomError_not_success hx

/-- Nonzero price is a necessary condition of the checked scaled collection summary. -/
theorem recoveryCalc_nonzero {amount basis : Uint256} {s t : ContractState} {k : Unit → Contract Unit}
    (h : lossRecoveryCalcCps amount basis k s = .success () t) :
    EVM.Uint256.div (EVM.Uint256.mul amount IdleCreditVault.RECOVERY_FULL) basis ≠ 0 := by
  unfold lossRecoveryCalcCps lossRecoveryCalcScaledCps at h
  peel prod u2 hm
  obtain ⟨hma, hu2⟩ := mulU_success.mp hm
  subst u2
  peel price u3 hd
  obtain ⟨hda, hu3⟩ := divU_success.mp hd
  subst u3
  have hn := recoveryFinish_nonzero h
  rw [request_div_value hda, request_mul_value hma] at hn
  exact hn

/-- Successful partial generated collection rules out a price rounded to zero.
The proof composes the existing CPS factorization rather than the generated body. -/
theorem collect_partial_nonzero {ctx : Contracts.ExecutableCallContext} {amount : Uint256}
    {s t : ContractState} (hPartial : amount < s.readSlot IdleCreditVault.pendingWithdraws.slot)
    (h : IdleCreditVault.collectWithdrawFunds ctx amount s = .success () t) :
    EVM.Uint256.div (EVM.Uint256.mul amount IdleCreditVault.RECOVERY_FULL)
      (s.readSlot IdleCreditVault.pendingWithdraws.slot) ≠ 0 := by
  rw [lossCollect_cps_segments] at h
  peel ignored s1 hown
  have hs1 := stopEpoch_onlyCdo_state _ _ _ hown
  subst s1
  peel basis s2 hb
  obtain ⟨hv, hs2⟩ := getStorage_inv hb
  subst s2
  subst basis
  rw [lossCollectBasisCps, if_pos hPartial] at h
  unfold lossCollectPartialCps at h
  exact recoveryCalc_nonzero (lossInitializedGuard_success h)

/-- Zero-price partial funding has no successful generated collection poststate. -/
theorem collect_zeroPrice_rejected {ctx : Contracts.ExecutableCallContext} {amount : Uint256}
    {s : ContractState} (hPartial : amount < s.readSlot IdleCreditVault.pendingWithdraws.slot)
    (hZero : EVM.Uint256.div (EVM.Uint256.mul amount IdleCreditVault.RECOVERY_FULL)
      (s.readSlot IdleCreditVault.pendingWithdraws.slot) = 0) :
    ¬ ∃ t, IdleCreditVault.collectWithdrawFunds ctx amount s = .success () t := by
  rintro ⟨t, h⟩
  exact collect_partial_nonzero hPartial h hZero

/-- Partial funding also requires the actual recovery-initialization flag. -/
theorem initializedGuard_nonzero {body : Contract Unit} {s t : ContractState}
    (h : lossInitializedGuard body s = .success () t) :
    s.readSlot IdleCreditVault.defaultRecoveryInitialized.slot ≠ 0 := by
  intro hz
  simp only [lossInitializedGuard, pure_bind_c] at h
  peel initialized u hi
  obtain ⟨hv, hu⟩ := getStorage_inv hi
  subst u
  rw [hv, hz] at h
  simp only [beq_self_eq_true, if_true] at h
  obtain ⟨x, v, hx, _⟩ := bind_success.mp h
  exact revertCustomError_not_success hx

/-- Successful generated partial funding cannot use an uninitialized recovery flag. -/
theorem collect_partial_initialized {ctx : Contracts.ExecutableCallContext} {amount : Uint256}
    {s t : ContractState} (hPartial : amount < s.readSlot IdleCreditVault.pendingWithdraws.slot)
    (h : IdleCreditVault.collectWithdrawFunds ctx amount s = .success () t) :
    s.readSlot IdleCreditVault.defaultRecoveryInitialized.slot ≠ 0 := by
  rw [lossCollect_cps_segments] at h
  peel ignored s1 hown
  have hs1 := stopEpoch_onlyCdo_state _ _ _ hown
  subst s1
  peel basis s2 hb
  obtain ⟨hv, hs2⟩ := getStorage_inv hb
  subst s2
  subst basis
  rw [lossCollectBasisCps, if_pos hPartial] at h
  unfold lossCollectPartialCps at h
  exact initializedGuard_nonzero h

open StopValuesSupport

/-- Actual settlement state immediately before the registered-loss burn. -/
def cashBeforeLoss (s : ContractState) (strat tok : Address) (apr loss : Uint256) : ContractState :=
  let pref := stopLossCashPrefixState s strat tok
  let preview := stopLossPreviewValue pref strat tok loss
  lossCashBeforeFinalState (stopPullState pref strat (stopLossCashPullAmount s strat tok loss))
    strat tok apr preview.1 (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
    (lossExpectedInterestValue s)

/-- The actual preview remainder is burned before forced accounting. -/
def cashRepricingInput (s : ContractState) (strat tok : Address) (apr loss : Uint256) : ContractState :=
  (stopLossBurnState (cashBeforeLoss s strat tok apr loss) strat
    (stopLossPreviewValue (stopLossCashPrefixState s strat tok) strat tok loss).2).writeSlot
      IdleCDOEpochVariant.skipDefaultCheck.slot 1

/-- Both tranche NAVs and prices in the successful full cash loss stop come
from accounting after burning its computed active remainder. -/
theorem cash_repricing {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hReady : StopLossCashPullReady ctx s strat tok loss)
    (hR : (stopLossPreviewValue (stopLossCashPrefixState s strat tok) strat tok loss).2 ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    let burned := cashRepricingInput s strat tok apr loss
    t.readSlot IdleCDOEpochVariant.lastNAVAA.slot = uaNewNavAA burned strat tok ∧
    t.readSlot IdleCDOEpochVariant.lastNAVBB.slot = uaNewNavBB burned strat tok ∧
    t.readSlot IdleCDOEpochVariant.priceAA.slot =
      (if uaShutdown burned strat tok && uaNav burned strat tok == 0 then 0 else (uaAA burned strat tok).1) ∧
    t.readSlot IdleCDOEpochVariant.priceBB.slot = (uaBB burned strat tok).1 := by
  have hL : loss ≠ 0 := by
    intro h0
    subst h0
    apply hR
    simp [stopLossPreviewValue, lossPreviewValue]
  have hx := stopEpoch_loss_cash_values href hI hST hC hUT hP hM hL hReady h
  simp only [LossCashEndValues] at hx
  have hr : ((stopLossPreviewValue (stopLossCashPrefixState s strat tok) strat tok loss).2 != 0) = true :=
    bne_iff_ne.mpr hR
  simp only [hr, if_true] at hx
  exact ⟨hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩

/-- Actual settlement state immediately before the registered-loss burn. -/
def mintBeforeLoss (s : ContractState) (strat tok aa : Address) (apr loss : Uint256) : ContractState :=
  let pref := stopLossCashPrefixState s strat tok
  let preview := stopLossPreviewValue pref strat tok loss
  lossMintBeforeFinalState (stopPullState pref strat (stopLossMintPullAmount s strat tok loss))
    strat tok aa apr preview.1 (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
    (lossExpectedInterestValue s)

/-- The actual preview remainder is burned before forced accounting. -/
def mintRepricingInput (s : ContractState) (strat tok aa : Address) (apr loss : Uint256) : ContractState :=
  (stopLossBurnState (mintBeforeLoss s strat tok aa apr loss) strat
    (stopLossPreviewValue (stopLossCashPrefixState s strat tok) strat tok loss).2).writeSlot
      IdleCDOEpochVariant.skipDefaultCheck.slot 1

/-- Both tranche NAVs and prices in the successful full minted loss stop come
from accounting after burning its computed active remainder. -/
theorem mint_repricing {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hReady : StopLossMintPullReady ctx s strat tok loss)
    (hR : (stopLossPreviewValue (stopLossCashPrefixState s strat tok) strat tok loss).2 ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    let burned := mintRepricingInput s strat tok aa apr loss
    t.readSlot IdleCDOEpochVariant.lastNAVAA.slot = uaNewNavAA burned strat tok ∧
    t.readSlot IdleCDOEpochVariant.lastNAVBB.slot = uaNewNavBB burned strat tok ∧
    t.readSlot IdleCDOEpochVariant.priceAA.slot =
      (if uaShutdown burned strat tok && uaNav burned strat tok == 0 then 0 else (uaAA burned strat tok).1) ∧
    t.readSlot IdleCDOEpochVariant.priceBB.slot = (uaBB burned strat tok).1 := by
  have hL : loss ≠ 0 := by
    intro h0
    subst h0
    apply hR
    simp [stopLossPreviewValue, lossPreviewValue]
  have hx := stopEpoch_loss_minted_values href hI hST hC hUT hP hM hL hReady h
  simp only [LossMintEndValues] at hx
  have hr : ((stopLossPreviewValue (stopLossCashPrefixState s strat tok) strat tok loss).2 != 0) = true :=
    bne_iff_ne.mpr hR
  simp only [hr, if_true] at hx
  exact ⟨hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩

namespace Witness
open StopWitness StopFundedWitness StopRegisteredLossWitness
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option Elab.async false

theorem runStageCheck_pull_withJ (s : ContractState) (amount : Uint256) e c r :
    StopWitness.runStageCheck (Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower StopFundedWitness.ctx amount)) () (withJ s e c r) =
    StopWitness.runStageCheck (Contract.selfCall (IdleCDOEpochVariant.getFundsFromBorrower StopFundedWitness.ctx amount)) () s := by
  simp (maxSteps := 1000000) [StopWitness.runStageCheck, Contract.selfCall, IdleCDOEpochVariant.getFundsFromBorrower,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._borrower,
    IdleCDOEpochVariant._strategyBorrower, IdleCDOEpochVariant._transferUnderlyingsFrom,
    IdleCDOEpochVariant._safeTransferFrom, withJ, Verity.bind, Verity.pure,
    Verity.msgSender, Verity.contractAddress,
    getStorageAddr, Contract.hopCallView,
    Tokens.ERC20.transferFrom, Tokens.ERC20._spendAllowance,
    Tokens.ERC20._approve, Tokens.ERC20._transfer,
    Tokens.ERC20._beforeTokenTransfer, Tokens.ERC20._afterTokenTransfer,
    Contracts.emit,
    Bind.bind, Pure.pure, Contracts.EventArg.toWord, List.mapM, List.mapM.loop,
    ContractState.readAddrSlot, ContractState.storageAddr,
    ContractState.enterHop, ContractState.switchSlotWorld,
    ContractState.withStorageWords]
  all_goals split_ifs <;> simp_all [Contract.selfCall, Verity.bind, Verity.pure, Verity.msgSender,
    getStorageAddr, Contract.hopCall, getMapping2, getMapping, setMapping, require,
    emitEvent, ContractState.readAddrSlot, ContractState.storageAddr,
    ContractState.enterHop, ContractState.exitHop, ContractState.switchSlotWorld,
    ContractState.withStorageWords, ContractState.storageMap, ContractState.storageMap2,
    ContractState.readMap, ContractState.writeMap, ContractState.readMap2]
  all_goals split_ifs <;> simp_all [Verity.bind, Verity.pure, setMapping2, require, emitEvent, ContractState.writeMap2]
  all_goals split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all

/-- Nonzero actual A, Q and L; floor rounding leaves one unit pending loss. -/
theorem bases : activeBasis state stratAddr tokAddr = 100 ∧
    pendingBasis state stratAddr tokAddr = 20 ∧
    stopLossPreviewValue (stopLossCashPrefixState state stratAddr tokAddr)
      stratAddr tokAddr 20 = (17, 17) := by decide +kernel

/-- Independent specification instantiated with the actual summary bases and
actual preview output of a successful generated registered-loss stop. -/
theorem explicitAllocation :
    let preview := stopLossPreviewValue (stopLossCashPrefixState state stratAddr tokAddr)
      stratAddr tokAddr 20
    Spec.ExplicitLossAllocation 20 (pendingBasis state stratAddr tokAddr).val
      (activeBasis state stratAddr tokAddr).val
      ((pendingBasis state stratAddr tokAddr).val - preview.1.val) preview.2.val := by
  dsimp only
  rw [bases.1, bases.2.1, bases.2.2]
  unfold Spec.ExplicitLossAllocation
  decide +kernel

/-- Every hypothesis of the cash composition is inhabited simultaneously by
this kernel-checked successful loss stop. No reachability assumption is added. -/
theorem composedHypotheses :
    RefinesPareto ctx state.thisAddress stratAddr tokAddr ∧
    StopInv stratAddr tokAddr aaAddr state ∧
    state.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = stratAddr ∧
    stratTok state stratAddr IdleCreditVault.idleCDO.slot = state.thisAddress ∧
    stratAddr ≠ stratTok state stratAddr IdleCreditVault.underlyingToken.slot ∧
    state.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
    state.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0 ∧
    StopLossCashPullReady ctx state stratAddr tokAddr 20 ∧
    IdleCDOEpochVariant._stopEpoch ctx 7 0 20 state = .success () StopRegisteredLossWitness.finished ∧
    activeBasis state stratAddr tokAddr ≠ 0 ∧ pendingBasis state stratAddr tokAddr ≠ 0 := by
  refine ⟨pareto_refines cdoAddr stratAddr tokAddr, StopRegisteredLossWitness.stopInv,
    ?_, ?_, ?_, ?_, ?_, StopRegisteredLossWitness.pullReady,
    StopRegisteredLossWitness.run, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [bases.1]; decide +kernel
  · rw [bases.2.1]; decide +kernel


/-- A successful partial collection occurring inside the same nonzero loss stop. -/
def collectionState : ContractState :=
  StopRegisteredLossWitness.pulled.enterHop StopRegisteredLossWitness.pulled.thisAddress stratAddr

def collectionFinished : ContractState :=
  StopWitness.runStagePost (IdleCreditVault.collectWithdrawFunds ctx 17) collectionState

theorem collection_check :
    StopWitness.runStageCheck (IdleCreditVault.collectWithdrawFunds ctx 17) () collectionState = true := by
  decide +kernel

/-- All collection hypotheses are inhabited, with nonzero actual loss bases
and a successful complete registered-loss stop from the same prestate. -/
theorem collection_nonvacuous :
    collectionState.thisAddress ≠ collectionState.readAddrSlot IdleCreditVault.underlyingToken.slot ∧
    IdleCreditVault.collectWithdrawFunds ctx 17 collectionState = .success () collectionFinished ∧
    collectionState.readSlot IdleCreditVault.pendingWithdraws.slot = 20 ∧
    activeBasis state stratAddr tokAddr = 100 ∧ pendingBasis state stratAddr tokAddr = 20 ∧
    IdleCDOEpochVariant._stopEpoch ctx 7 0 20 state = .success () StopRegisteredLossWitness.finished := by
  refine ⟨?_, StopWitness.runStage_success collection_check, ?_, bases.1, bases.2.1,
    StopRegisteredLossWitness.run⟩ <;> decide +kernel

theorem collection_differentEpoch : (1 : Uint256) ≠ collectionState.readSlot IdleCreditVault.epochNumber.slot := by
  decide +kernel

theorem collection_partial : (17 : Uint256) < collectionState.readSlot IdleCreditVault.pendingWithdraws.slot := by
  rw [collection_nonvacuous.2.2.1]
  decide +kernel

/-- The zero-price rejection antecedents have a kernel witness at the same
collection prestate, by attempting to fund zero of its nonzero pending basis. -/
theorem collection_zeroPrice_case :
    (0 : Uint256) < collectionState.readSlot IdleCreditVault.pendingWithdraws.slot ∧
    EVM.Uint256.div (EVM.Uint256.mul 0 IdleCreditVault.RECOVERY_FULL)
      (collectionState.readSlot IdleCreditVault.pendingWithdraws.slot) = 0 := by
  rw [collection_nonvacuous.2.2.1]
  decide +kernel

/-- Non-vacuity of the additional active-burn selector in cash_repricing. -/
theorem cashRemainder_nonzero :
    (stopLossPreviewValue (stopLossCashPrefixState state stratAddr tokAddr) stratAddr tokAddr 20).2 ≠ 0 := by
  rw [bases.2.2]
  decide +kernel

/-- The existing stop witness does not assert ledger coherence: its receipt
words are zero although its pending scalar is nonzero. This observation is
not a claim that the state is reachable from deployment. -/
theorem entryReceipt_zero (u : Address) (epoch : Uint256) :
    state.storageWords (.scoped stratAddr.toNat
      (.mapChain IdleCreditVault.withdrawsRequestsByEpoch.slot [u.toNat, epoch.val] 0)) = 0 := by
  have hs : stratAddr.toNat = 3 := by decide +kernel
  have ht : tokAddr.toNat = 4 := by decide +kernel
  have hc : cdoAddr.toNat = 7 := by decide +kernel
  have ha : aaAddr.toNat = 5 := by decide +kernel
  simp [StopRegisteredLossWitness.state, fundedState, stopState, word,
    Links.writeScopedAddr, Links.writeKey, ContractState.writeContractSlot,
    ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
    Verity.defaultState, IdleCreditVault.withdrawsRequestsByEpoch, hs, ht, hc, ha]

/-- This full-domain sum is proved zero symbolically, without enumeration. -/
theorem entryReceiptSum_zero (epoch : Uint256) : entryNormalReceiptSum state stratAddr epoch = 0 := by
  unfold entryNormalReceiptSum
  apply Finset.sum_eq_zero
  intro u _
  rw [entryReceipt_zero]
  rfl

/-- The merged successful-stop hypotheses alone cannot establish Q equals
the real full-domain receipt bucket. Reachable ledger coherence is a separate
obligation; this witness remains a successful generated nonzero loss stop. -/
theorem entryLedger_mismatch (epoch : Uint256) :
    (pendingBasis state stratAddr tokAddr).val ≠ entryNormalReceiptSum state stratAddr epoch := by
  rw [bases.2.1, entryReceiptSum_zero]
  decide +kernel

end Witness
namespace MintedWitness
open StopWitness StopFundedWitness
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option Elab.async false

def state := StopMintedWitness.state
def entry := runStagePost (stopNormalEntry) state
def preparation := runStagePost (stopInterest0Preparation ctx stratAddr 20) entry
def accrual := runStagePost (interest0Accrual ctx stratAddr 20 10 10) preparation
def pulled := runStagePost (stopNormalPull ctx 0 17) accrual
def funding := runStagePost (stopMintFunding ctx stratAddr 17 10 10) pulled
def accounting := runStagePost (stopMintAccounting ctx) funding
def netted := runStagePost (stopMintNet 10 10) accounting
def finish := runStagePost (stopFinishWithDeposit ctx 7 stratAddr 10 0 10 0 0) netted
def finished := runStagePost (stopLossFinal ctx stratAddr 17) finish

theorem entry_check : runStageCheck (stopNormalEntry) stratAddr state = true := by decide +kernel

theorem preparation_check : runStageCheck (stopInterest0Preparation ctx stratAddr 20) (⟨0, 10, 10, 20, true⟩ : StopPreparationPacket) entry = true := by decide +kernel

theorem accrual_check : runStageCheck (interest0Accrual ctx stratAddr 20 10 10) (17, 17) preparation = true := by decide +kernel

theorem pulled_check : runStageCheck (stopNormalPull ctx 0 17) () accrual = true := by decide +kernel

theorem funding_check : runStageCheck (stopMintFunding ctx stratAddr 17 10 10) () pulled = true := by decide +kernel

theorem accounting_check : runStageCheck (stopMintAccounting ctx) 10 funding = true := by decide +kernel

theorem netted_check : runStageCheck (stopMintNet 10 10) 0 accounting = true := by decide +kernel

theorem finish_check : runStageCheck (stopFinishWithDeposit ctx 7 stratAddr 10 0 10 0 0) () netted = true := by decide +kernel

theorem finished_check : runStageCheck (stopLossFinal ctx stratAddr 17) () finish = true := by decide +kernel

theorem accrual_pb0 : accrual.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel

theorem run : IdleCDOEpochVariant._stopEpoch ctx 7 0 20 state = .success () finished := by
  rw [stopEpoch_segments, stopS0_interest0_factor]
  apply bindM_success.mpr
  refine ⟨stratAddr, entry, runStage_success entry_check, ?_⟩
  rw [stopS1_interest0_factor]
  apply bindM_success.mpr
  refine ⟨⟨0, 10, 10, 20, true⟩, preparation, runStage_success preparation_check, ?_⟩
  dsimp only
  rw [stopS2_interest0_factor]
  apply bindM_success.mpr
  refine ⟨(17, 17), accrual, runStage_success accrual_check, ?_⟩
  dsimp only
  apply stopS3_interest0_of_pull accrual_pb0 (runStage_success pulled_check)
  rw [stopS5_loss_minted_factor]
  apply bindM_success.mpr
  refine ⟨(), funding, runStage_success funding_check, ?_⟩
  rw [stopS6_loss_minted_factor]
  apply bindM_success.mpr
  refine ⟨10, accounting, runStage_success accounting_check, ?_⟩
  rw [stopS7_loss_minted_factor]
  apply bindM_success.mpr
  refine ⟨0, netted, runStage_success netted_check, ?_⟩
  apply bindM_success.mpr
  exact ⟨(), finish, runStage_success finish_check, runStage_success finished_check⟩

theorem stopInv : StopInv stratAddr tokAddr aaAddr state where
  base := {
    strat_eq := by decide +kernel
    tok_eq := by decide +kernel
    this_ne_strat := by decide +kernel
    this_ne_tok := by decide +kernel
    tok_ne_strat := by decide +kernel
    wired := ⟨by decide +kernel, by decide +kernel⟩
    pb0 := by decide +kernel }
  aa_eq := by decide +kernel
  this_ne_aa := by decide +kernel
  aa_ne_strat := by decide +kernel

theorem pullReady : StopLossMintPullReady ctx state stratAddr tokAddr 20 := by
  intro e c r
  exact ⟨_, StopWitness.runStage_success (by rw [Witness.runStageCheck_pull_withJ]; decide +kernel)⟩

theorem bases : activeBasis state stratAddr tokAddr = 110 ∧
    pendingBasis state stratAddr tokAddr = 20 ∧
    stopLossPreviewValue (stopLossCashPrefixState state stratAddr tokAddr)
      stratAddr tokAddr 20 = (17, 17) := by decide +kernel

theorem explicitAllocation :
    let preview := stopLossPreviewValue (stopLossCashPrefixState state stratAddr tokAddr)
      stratAddr tokAddr 20
    Spec.ExplicitLossAllocation 20 (pendingBasis state stratAddr tokAddr).val
      (activeBasis state stratAddr tokAddr).val
      ((pendingBasis state stratAddr tokAddr).val - preview.1.val) preview.2.val := by
  dsimp only
  rw [bases.1, bases.2.1, bases.2.2]
  unfold Spec.ExplicitLossAllocation
  decide +kernel

/-- All hypotheses of the minted composition hold simultaneously at a full
successful generated loss stop, with nonzero actual L, A and Q. -/
theorem composedHypotheses :
    RefinesPareto ctx state.thisAddress stratAddr tokAddr ∧
    StopInv stratAddr tokAddr aaAddr state ∧
    state.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = stratAddr ∧
    stratTok state stratAddr IdleCreditVault.idleCDO.slot = state.thisAddress ∧
    stratAddr ≠ stratTok state stratAddr IdleCreditVault.underlyingToken.slot ∧
    state.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
    state.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0 ∧
    StopLossMintPullReady ctx state stratAddr tokAddr 20 ∧
    IdleCDOEpochVariant._stopEpoch ctx 7 0 20 state = .success () finished ∧
    activeBasis state stratAddr tokAddr ≠ 0 ∧ pendingBasis state stratAddr tokAddr ≠ 0 := by
  refine ⟨pareto_refines cdoAddr stratAddr tokAddr, stopInv,
    ?_, ?_, ?_, ?_, ?_, pullReady, run, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [bases.1]; decide +kernel
  · rw [bases.2.1]; decide +kernel

theorem remainder_nonzero :
    (stopLossPreviewValue (stopLossCashPrefixState state stratAddr tokAddr) stratAddr tokAddr 20).2 ≠ 0 := by
  rw [bases.2.2]
  decide +kernel

end MintedWitness

namespace Witness
open StopWitness StopFundedWitness StopRegisteredLossWitness

/-- The raw stop witness has a funded borrower balance but zero underlying supply. -/
theorem entryToken_words :
    state.storageWords (.scoped tokAddr.toNat (.map Tokens.ERC20._balances.slot borrowerAddr)) = 1000 ∧
    state.storageWords (.contractSlot tokAddr.toNat Tokens.ERC20._totalSupply.slot) = 0 := by
  decide +kernel

/-- The ledger obstruction witness is excluded by the underlying-token component
of A-DEPLOY-1. This does not establish the ledger clause on its remaining domain. -/
theorem entryToken_inconsistent :
    ¬ Recovery1Full.TokenConsistency state tokAddr
      Tokens.ERC20._balances.slot Tokens.ERC20._totalSupply.slot := by
  intro hi
  let i : Fin (2 ^ 160) := ⟨10, by decide⟩
  have hb := Finset.single_le_sum
    (f := fun u : Fin (2 ^ 160) =>
      (state.storageWords (.scoped tokAddr.toNat
        (.map Tokens.ERC20._balances.slot (Core.Address.ofNat u.val)))).val)
    (fun u _ => Nat.zero_le _) (Finset.mem_univ i)
  have hc := hb.trans hi.balances_le_supply
  change (state.storageWords (.scoped tokAddr.toNat
    (.map Tokens.ERC20._balances.slot borrowerAddr))).val ≤
      (state.storageWords (.contractSlot tokAddr.toNat Tokens.ERC20._totalSupply.slot)).val at hc
  rw [entryToken_words.1, entryToken_words.2] at hc
  have hn : (1000 : Uint256).val = 1000 := by decide +kernel
  rw [hn, Core.Uint256.val_zero] at hc
  omega

end Witness


namespace Witness
open StopWitness StopFundedWitness StopRegisteredLossWitness
set_option maxHeartbeats 6000000

/-- All universal cash allocation premises hold simultaneously at a nonzero
registered-loss stop; its conclusion is obtained from that universal theorem. -/
theorem allocationNonvacuous :
    ∃ s t, RefinesPareto ctx s.thisAddress stratAddr tokAddr ∧
      StopInv stratAddr tokAddr aaAddr s ∧
      s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = stratAddr ∧
      stratTok s stratAddr IdleCreditVault.idleCDO.slot = s.thisAddress ∧
      s.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
      s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0 ∧
      (20 : Uint256) ≠ 0 ∧
      IdleCDOEpochVariant._stopEpoch ctx 7 0 20 s = .success () t ∧
      Spec.ExplicitLossAllocation (20 : Uint256).val (pendingBasis s stratAddr tokAddr).val
        (activeBasis s stratAddr tokAddr).val
        ((pendingBasis s stratAddr tokAddr).val -
          (stopLossPreviewValue (stopLossCashPrefixState s stratAddr tokAddr) stratAddr tokAddr 20).1.val)
        (stopLossPreviewValue (stopLossCashPrefixState s stratAddr tokAddr) stratAddr tokAddr 20).2.val := by
  obtain ⟨href, hi, hst, hc, hut, hp, hm, hready, hr, ha, hq⟩ := composedHypotheses
  have hl : (20 : Uint256) ≠ 0 := by decide +kernel
  exact ⟨state, StopRegisteredLossWitness.finished, href, hi, hst, hc, hp, hm, hl, hr,
    cash_explicitAllocation href hi hst hc hp hm hl hr⟩

end Witness


namespace MintedWitness
open StopWitness StopFundedWitness StopRegisteredLossWitness
set_option maxHeartbeats 6000000

/-- All universal minted allocation premises hold simultaneously at a nonzero
registered-loss stop; its conclusion is obtained from that universal theorem. -/
theorem allocationNonvacuous :
    ∃ s t, RefinesPareto ctx s.thisAddress stratAddr tokAddr ∧
      StopInv stratAddr tokAddr aaAddr s ∧
      s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = stratAddr ∧
      stratTok s stratAddr IdleCreditVault.idleCDO.slot = s.thisAddress ∧
      s.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
      s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0 ∧
      (20 : Uint256) ≠ 0 ∧
      IdleCDOEpochVariant._stopEpoch ctx 7 0 20 s = .success () t ∧
      Spec.ExplicitLossAllocation (20 : Uint256).val (pendingBasis s stratAddr tokAddr).val
        (activeBasis s stratAddr tokAddr).val
        ((pendingBasis s stratAddr tokAddr).val -
          (stopLossPreviewValue (stopLossCashPrefixState s stratAddr tokAddr) stratAddr tokAddr 20).1.val)
        (stopLossPreviewValue (stopLossCashPrefixState s stratAddr tokAddr) stratAddr tokAddr 20).2.val := by
  obtain ⟨href, hi, hst, hc, hut, hp, hm, hready, hr, ha, hq⟩ := composedHypotheses
  have hl : (20 : Uint256) ≠ 0 := by decide +kernel
  exact ⟨state, finished, href, hi, hst, hc, hp, hm, hl, hr,
    minted_explicitAllocation href hi hst hc hp hm hl hr⟩

end MintedWitness


namespace Witness
open StopWitness StopFundedWitness StopRegisteredLossWitness
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option Elab.async false

/-- Actual strategy coordinates of the empty normal-stop world. -/
def zeroWorld := stopState.enterHop cdoAddr stratAddr

/-- Actual strategy coordinates of the nonzero cash-loss prefix. -/
def cashPreviewWorld := (stopLossCashPrefixState state stratAddr tokAddr).enterHop cdoAddr stratAddr


/-- Every rejection premise is inhabited in the generated strategy world. -/
theorem zeroBasisHypotheses :
    RefinesPareto ctx cdoAddr stratAddr tokAddr ∧
    zeroWorld.thisAddress ≠ cdoAddr ∧
    zeroWorld.readAddrSlot IdleCreditVault.idleCDO.slot = cdoAddr ∧
    cdoAddr ≠ stratAddr ∧ cdoAddr ≠ tokAddr ∧ stratAddr ≠ tokAddr ∧
    (zeroWorld.enterHop zeroWorld.thisAddress cdoAddr).readAddrSlot IdleCDOEpochVariant.strategyToken.slot = stratAddr ∧
    (zeroWorld.enterHop zeroWorld.thisAddress cdoAddr).readAddrSlot IdleCDOEpochVariant.token.slot = tokAddr ∧
    (1 : Uint256) ≠ 0 ∧
    ((lossActiveBasisValue zeroWorld cdoAddr stratAddr tokAddr).val +
      (zeroWorld.readSlot IdleCreditVault.pendingWithdraws.slot).val = 0) := by
  refine ⟨pareto_refines cdoAddr stratAddr tokAddr, ?_⟩
  decide +kernel

/-- Kernel-inhabited rejection follows from the universal generated preview theorem. -/
theorem zeroBasis_rejected :
    ¬ ∃ result t, IdleCreditVault.previewLossAdjustedWithdrawFunds ctx 1 zeroWorld = .success result t := by
  obtain ⟨href, hn, hc, hcs, hct, hst, hST, hTok, hL, hBad⟩ := zeroBasisHypotheses
  exact preview_zeroBasis_rejected href hn hc hcs hct hst hST hTok hL hBad


/-- Every rejection premise is inhabited in the generated strategy world. -/
theorem excessBasisHypotheses :
    RefinesPareto ctx cdoAddr stratAddr tokAddr ∧
    cashPreviewWorld.thisAddress ≠ cdoAddr ∧
    cashPreviewWorld.readAddrSlot IdleCreditVault.idleCDO.slot = cdoAddr ∧
    cdoAddr ≠ stratAddr ∧ cdoAddr ≠ tokAddr ∧ stratAddr ≠ tokAddr ∧
    (cashPreviewWorld.enterHop cashPreviewWorld.thisAddress cdoAddr).readAddrSlot IdleCDOEpochVariant.strategyToken.slot = stratAddr ∧
    (cashPreviewWorld.enterHop cashPreviewWorld.thisAddress cdoAddr).readAddrSlot IdleCDOEpochVariant.token.slot = tokAddr ∧
    (201 : Uint256) ≠ 0 ∧
    (cashPreviewWorld.readSlot IdleCreditVault.pendingWithdraws.slot ≠ 0 ∧
      (201 : Uint256).val ≥ (lossActiveBasisValue cashPreviewWorld cdoAddr stratAddr tokAddr).val +
        (cashPreviewWorld.readSlot IdleCreditVault.pendingWithdraws.slot).val) := by
  refine ⟨pareto_refines cdoAddr stratAddr tokAddr, ?_⟩
  decide +kernel

/-- Kernel-inhabited rejection follows from the universal generated preview theorem. -/
theorem excessBasis_rejected :
    ¬ ∃ result t, IdleCreditVault.previewLossAdjustedWithdrawFunds ctx 201 cashPreviewWorld = .success result t := by
  obtain ⟨href, hn, hc, hcs, hct, hst, hST, hTok, hL, hBad⟩ := excessBasisHypotheses
  exact preview_excessLoss_rejected href hn hc hcs hct hst hST hTok hL (Or.inr hBad)

end Witness

namespace DualWitness
open StopWitness StopFundedWitness
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option Elab.async false

def state := word
  ((fundedState.writeSlot IdleCDOEpochVariant.lastNAVAA.slot 60).writeSlot
    IdleCDOEpochVariant.lastNAVBB.slot 40)
  (.scoped bbAddr.toNat (.slot Tokens.IdleCDOTranche._totalSupply.slot)) 100
def entry := runStagePost (stopNormalEntry) state
def preparation := runStagePost (stopInterest0Preparation ctx stratAddr 20) entry
def accrual := runStagePost (interest0Accrual ctx stratAddr 20 10 10) preparation
def pulled := runStagePost (stopNormalPull ctx 10 17) accrual
def funding := runStagePost (stopCashFunding ctx stratAddr 17 10 10) pulled
def accounting := runStagePost (stopCashAccounting ctx 10 10) funding
def netted := runStagePost (stopCashNet 10 10 0) accounting
def finish := runStagePost (stopCashFinish ctx 7 stratAddr 10 0 10 0) netted
def finished := runStagePost (stopLossFinal ctx stratAddr 17) finish

theorem entry_check : runStageCheck (stopNormalEntry) stratAddr state = true := by decide +kernel

theorem preparation_check : runStageCheck (stopInterest0Preparation ctx stratAddr 20) (⟨0, 10, 10, 20, false⟩ : StopPreparationPacket) entry = true := by decide +kernel

theorem accrual_check : runStageCheck (interest0Accrual ctx stratAddr 20 10 10) (17, 17) preparation = true := by decide +kernel

theorem pulled_check : runStageCheck (stopNormalPull ctx 10 17) () accrual = true := by decide +kernel

theorem funding_check : runStageCheck (stopCashFunding ctx stratAddr 17 10 10) () pulled = true := by decide +kernel

theorem accounting_check : runStageCheck (stopCashAccounting ctx 10 10) 0 funding = true := by decide +kernel

theorem netted_check : runStageCheck (stopCashNet 10 10 0) (10, 0) accounting = true := by decide +kernel

theorem finish_check : runStageCheck (stopCashFinish ctx 7 stratAddr 10 0 10 0) () netted = true := by decide +kernel

theorem finished_check : runStageCheck (stopLossFinal ctx stratAddr 17) () finish = true := by decide +kernel

theorem accrual_pb0 : accrual.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel

theorem run : IdleCDOEpochVariant._stopEpoch ctx 7 0 20 state = .success () finished := by
  rw [stopEpoch_segments, stopS0_interest0_factor]
  apply bindM_success.mpr
  refine ⟨stratAddr, entry, runStage_success entry_check, ?_⟩
  rw [stopS1_interest0_factor]
  apply bindM_success.mpr
  refine ⟨⟨0, 10, 10, 20, false⟩, preparation, runStage_success preparation_check, ?_⟩
  dsimp only
  rw [stopS2_interest0_factor]
  apply bindM_success.mpr
  refine ⟨(17, 17), accrual, runStage_success accrual_check, ?_⟩
  dsimp only
  apply stopS3_interest0_of_pull accrual_pb0 (runStage_success pulled_check)
  rw [stopS5_loss_cash_factor]
  apply bindM_success.mpr
  refine ⟨(), funding, runStage_success funding_check, ?_⟩
  rw [stopS6_loss_cash_factor]
  apply bindM_success.mpr
  refine ⟨0, accounting, runStage_success accounting_check, ?_⟩
  rw [stopS7_loss_cash_factor]
  apply bindM_success.mpr
  refine ⟨(10, 0), netted, runStage_success netted_check, ?_⟩
  apply bindM_success.mpr
  exact ⟨(), finish, runStage_success finish_check, runStage_success finished_check⟩

theorem stopInv : StopInv stratAddr tokAddr aaAddr state where
  base := {
    strat_eq := by decide +kernel
    tok_eq := by decide +kernel
    this_ne_strat := by decide +kernel
    this_ne_tok := by decide +kernel
    tok_ne_strat := by decide +kernel
    wired := ⟨by decide +kernel, by decide +kernel⟩
    pb0 := by decide +kernel }
  aa_eq := by decide +kernel
  this_ne_aa := by decide +kernel
  aa_ne_strat := by decide +kernel

theorem pullReady : StopLossCashPullReady ctx state stratAddr tokAddr 20 := by
  intro e c r
  exact ⟨_, StopWitness.runStage_success (by rw [Witness.runStageCheck_pull_withJ]; decide +kernel)⟩

theorem bases : activeBasis state stratAddr tokAddr = 100 ∧
    pendingBasis state stratAddr tokAddr = 20 ∧
    stopLossPreviewValue (stopLossCashPrefixState state stratAddr tokAddr)
      stratAddr tokAddr 20 = (17, 17) := by decide +kernel

/-- Without nonzero tranche supply in the generated `.contractSlot` channel,
`_virtualPriceAux` hits its zero-supply guard and retains BB NAV 40 despite active remainder 17. -/
theorem retainedBB : state.readSlot IdleCDOEpochVariant.lastNAVBB.slot = 40 ∧
    finished.readSlot IdleCDOEpochVariant.lastNAVBB.slot = 40 ∧
    (cashRepricingInput state stratAddr tokAddr 7 20).readSlot IdleCDOEpochVariant.lastNAVBB.slot = 40 ∧
    uaLastNAV (cashRepricingInput state stratAddr tokAddr 7 20) = 100 ∧
    uaNav (cashRepricingInput state stratAddr tokAddr 7 20) stratAddr tokAddr = 83 := by
  decide +kernel

/-- The literal unconditional "BB absorbs active remainder first" formula
is false for this generated successful stop; its net accounting gain is positive. -/
theorem unconditionalBB_debit_false :
    finished.readSlot IdleCDOEpochVariant.lastNAVBB.slot ≠
      EVM.Uint256.sub (state.readSlot IdleCDOEpochVariant.lastNAVBB.slot)
        (stopLossPreviewValue (stopLossCashPrefixState state stratAddr tokAddr)
          stratAddr tokAddr 20).2 := by
  rw [retainedBB.1, retainedBB.2.1, bases.2.2]
  decide +kernel

theorem composedHypotheses :
    RefinesPareto ctx state.thisAddress stratAddr tokAddr ∧
    StopInv stratAddr tokAddr aaAddr state ∧
    state.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = stratAddr ∧
    stratTok state stratAddr IdleCreditVault.idleCDO.slot = state.thisAddress ∧
    stratAddr ≠ stratTok state stratAddr IdleCreditVault.underlyingToken.slot ∧
    state.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
    state.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0 ∧
    StopLossCashPullReady ctx state stratAddr tokAddr 20 ∧
    IdleCDOEpochVariant._stopEpoch ctx 7 0 20 state = .success () finished ∧
    activeBasis state stratAddr tokAddr ≠ 0 ∧ pendingBasis state stratAddr tokAddr ≠ 0 := by
  refine ⟨pareto_refines cdoAddr stratAddr tokAddr, stopInv,
    ?_, ?_, ?_, ?_, ?_, pullReady, run, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [bases.1]; decide +kernel
  · rw [bases.2.1]; decide +kernel

end DualWitness
/-! Receipt observations transported through the merged complete stop summaries.
The frame protects every real mapChain word, both in the executing world
and in non-alias parked worlds. Only existing hop wiring is required. -/
namespace ReceiptFrame
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
structure ChainFrame (s t : ContractState) : Prop where
  addresses : AddrKeep s t
  own : ∀ n ks o, t.storageWords (.mapChain n ks o) = s.storageWords (.mapChain n ks o)
  parked : ∀ c n ks o, c ≠ s.thisAddress.toNat →
    t.storageWords (.scoped c (.mapChain n ks o)) = s.storageWords (.scoped c (.mapChain n ks o))

theorem ChainFrame.refl (s : ContractState) : ChainFrame s s :=
  ⟨AddrKeep.refl s, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
theorem ChainFrame.trans {s t u : ContractState} (h : ChainFrame s t) (g : ChainFrame t u) : ChainFrame s u :=
  ⟨h.addresses.trans g.addresses, fun n ks o => (g.own n ks o).trans (h.own n ks o),
    fun c n ks o hn => (g.parked c n ks o (by rw [h.addresses.this_eq]; exact hn)).trans (h.parked c n ks o hn)⟩
theorem ChainFrame.writeSlot (s : ContractState) (n : Nat) (v : Uint256) : ChainFrame s (s.writeSlot n v) := by
  refine ⟨AddrKeep.writeSlot s n v, ?_, ?_⟩
  · intro k ks o; simp [ContractState.writeSlot]
  · intro c k ks o _; simp [ContractState.writeSlot]
theorem ChainFrame.mapState (s : ContractState) (n : Nat) (a : Address) (v : Uint256) : ChainFrame s (mapState s n a v) := by
  refine ⟨AddrKeep.mapState s n a v, ?_, ?_⟩
  · intro k ks o; simp [ContractState.writeMap]
  · intro c k ks o _; simp [ContractState.writeMap]
theorem ChainFrame.writeMap2 (s : ContractState) (n : Nat) (a b : Address) (v : Uint256) : ChainFrame s (s.writeMap2 n a b v) := by
  refine ⟨AddrKeep.writeMap2 s n a b v, ?_, ?_⟩
  · intro k ks o; simp [ContractState.writeMap2]
  · intro c k ks o _; simp [ContractState.writeMap2]
theorem ChainFrame.writeMapUint (s : ContractState) (n : Nat) (a v : Uint256) : ChainFrame s (s.writeMapUint n a v) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨rfl,rfl,?_⟩
    intro k hk
    cases k <;> simp [IsAddrKey] at hk <;> simp [ContractState.writeMapUint]
  · intro k ks o; simp [ContractState.writeMapUint]
  · intro c k ks o _; simp [ContractState.writeMapUint]
theorem ChainFrame.hop {s : ContractState} {callee : Address} {f : ContractState → ContractState}
    (hne : s.thisAddress ≠ callee)
    (h : ChainFrame (s.enterHop s.thisAddress callee) (f (s.enterHop s.thisAddress callee))) :
    ChainFrame s (hopEffect s callee f) := by
  refine ⟨AddrKeep.hop (natne hne) h.addresses, ?_, ?_⟩
  · intro n ks o
    apply hopEffect_sw (.mapChain n ks o) (by simp [OwnAlias]) trivial
    exact h.parked _ n ks o (natne hne)
  · intro c n ks o hn
    apply hopEffect_sw (.scoped c (.mapChain n ks o)) hn (by simp [HopKey, StorageKey.isPlainNonSlot])
    by_cases hc : c = callee.toNat
    · simpa [toInner,hc] using h.own n ks o
    · simpa [toInner,hc] using h.parked c n ks o hc

theorem ercMove (s : ContractState) (a b : Address) (v : Uint256) : ChainFrame s (erc20Move s a b v) :=
  (ChainFrame.mapState _ _ _ _).trans (ChainFrame.mapState _ _ _ _)
theorem ercFrom (s : ContractState) (a b : Address) (v : Uint256) : ChainFrame s (erc20TransferFromState s a b v) := by
  unfold erc20TransferFromState
  try dsimp only
  split
  · exact ercMove _ _ _ _
  · exact (ChainFrame.writeMap2 _ _ _ _ _).trans (ercMove _ _ _ _)
theorem ercTo (s : ContractState) (a : Address) (v : Uint256) : ChainFrame s (erc20TransferState s a v) := ercMove _ _ _ _
theorem ercMint (s : ContractState) (a : Address) (v : Uint256) : ChainFrame s (erc20Mint s a v) :=
  (ChainFrame.writeSlot _ _ _).trans (ChainFrame.mapState _ _ _ _)
theorem trancheMint (s : ContractState) (a : Address) (v : Uint256) : ChainFrame s (trancheMintState s a v) := by
  unfold trancheMintState
  split
  · exact (ercMint _ _ _).trans (ercMint _ _ _)
  · exact ercMint _ _ _
theorem stratMint (s : ContractState) (a : Address) (v : Uint256) : ChainFrame s (strategyMint s a v) :=
  (ChainFrame.writeSlot _ _ _).trans (ChainFrame.mapState _ _ _ _)
theorem stratBurn (s : ContractState) (a : Address) (v : Uint256) : ChainFrame s (strategyBurn s a v) :=
  (ChainFrame.mapState _ _ _ _).trans (ChainFrame.writeSlot _ _ _)
theorem managed (s : ContractState) (strat : Address) : ChainFrame s (managementAccruedState s strat) :=
  ((ChainFrame.writeSlot _ _ _).trans (ChainFrame.writeSlot _ _ _)).trans (ChainFrame.writeSlot _ _ _)
theorem accounted (s : ContractState) (strat tok : Address) : ChainFrame s (updateAccountingState sdEpoch s strat tok) := by
  have hfee : ChainFrame s (uaFeeState s strat tok) := managed s strat
  have hnav : ChainFrame s (uaNavState s strat tok) :=
    ((hfee.trans (ChainFrame.writeSlot _ _ _)).trans (ChainFrame.writeSlot _ _ _)).trans (ChainFrame.writeSlot _ _ _)
  have hpost : ChainFrame s (uaPostSplit s strat tok) := by
    unfold uaPostSplit uaFullSplitState
    split
    · exact hnav
    · split
      · exact hnav.trans (ChainFrame.writeSlot _ _ _)
      · exact hnav
  have hsd : ChainFrame s (sdEpoch (uaPostSplit s strat tok)) := by
    unfold sdEpoch
    try dsimp only
    have hbase : ChainFrame s (if (uaPostSplit s strat tok).readSlot pausedSlot != 0 then
        uaPostSplit s strat tok else (uaPostSplit s strat tok).writeSlot pausedSlot 1) := by
      split
      · exact hpost
      · exact hpost.trans (ChainFrame.writeSlot _ _ _)
    exact (hbase.trans (ChainFrame.writeSlot _ _ _)).trans (ChainFrame.writeSlot _ _ _)
  unfold updateAccountingState
  try dsimp only
  have hbase : ChainFrame s (if uaShutdown s strat tok then sdEpoch (uaPostSplit s strat tok) else uaNavState s strat tok) := by
    split
    · exact hsd
    · exact hnav
  exact (hbase.trans (ChainFrame.writeSlot _ _ _)).trans (ChainFrame.writeSlot _ _ _)
theorem force (s : ContractState) (strat tok : Address) : ChainFrame s (stopForceState s strat tok) := by
  unfold stopForceState
  try dsimp only
  split
  · exact (ChainFrame.writeSlot _ _ _).trans (accounted _ _ _)
  · exact ((ChainFrame.writeSlot _ _ _).trans (accounted _ _ _)).trans (ChainFrame.writeSlot _ _ _)
theorem toUnderlying (s : ContractState) (a : Address) (v : Uint256)
    (hn : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot) : ChainFrame s (underlyingsToState s a v) := by
  unfold underlyingsToState
  split
  · exact ChainFrame.refl _
  · exact ChainFrame.hop hn (ercTo _ _ _)
theorem fromUnderlying (s : ContractState) (a b : Address) (v : Uint256)
    (hn : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot) : ChainFrame s (underlyingsFromState s a b v) := by
  unfold underlyingsFromState
  split
  · exact ChainFrame.refl _
  · exact ChainFrame.hop hn (ercFrom _ _ _ _)
theorem transferredFees (s : ContractState) (v : Uint256)
    (hn : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot) : ChainFrame s (stopTransferFeeState s v) := by
  unfold stopTransferFeeState
  try dsimp only
  have hf := toUnderlying s (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) (stopFeeReceiverValue s v) hn
  apply hf.trans
  apply toUnderlying
  rw [hf.addresses.this_eq]
  change s.thisAddress ≠ wordToAddress _
  rw [hf.addresses.keys (.addr tokenAddrSlot) trivial]
  exact hn


theorem ChainFrame.readAddr {s t : ContractState} (h : ChainFrame s t) (n : Nat) :
    t.readAddrSlot n = s.readAddrSlot n := by
  change wordToAddress _ = wordToAddress _
  rw [h.addresses.keys (.addr n) trivial]
theorem ChainFrame.ne_readAddr {s t : ContractState} (h : ChainFrame s t) (n : Nat)
    (hn : s.thisAddress ≠ s.readAddrSlot n) : t.thisAddress ≠ t.readAddrSlot n := by
  rw [h.addresses.this_eq, h.readAddr n]
  exact hn
theorem ChainFrame.ne_addr {s t : ContractState} (h : ChainFrame s t) (a : Address)
    (hn : s.thisAddress ≠ a) : t.thisAddress ≠ a := by
  rw [h.addresses.this_eq]
  exact hn
theorem ChainFrame.stratTok {s t : ContractState} (h : ChainFrame s t) (strat : Address) (n : Nat)
    (hn : s.thisAddress ≠ strat) : StepsCdo.stratTok t strat n = StepsCdo.stratTok s strat n := by
  unfold StepsCdo.stratTok
  rw [h.addresses.keys (.scoped strat.toNat (.addr n)) (natne hn.symm)]
theorem collectedBasis (s : ContractState) (v : Uint256) : ChainFrame s (lossCollectBasisState s v) := by
  unfold lossCollectBasisState
  try dsimp only
  split
  · exact (ChainFrame.writeSlot _ _ _).trans (ChainFrame.writeMapUint _ _ _ _)
  · exact ChainFrame.writeSlot _ _ _
theorem collected (s : ContractState) (v : Uint256)
    (hn : s.thisAddress ≠ s.readAddrSlot IdleCreditVault.underlyingToken.slot) : ChainFrame s (lossCollectState s v) := by
  have h := collectedBasis s v
  unfold lossCollectState lossTransferState
  split
  · exact h.trans (ChainFrame.hop (h.ne_readAddr _ hn) (ercFrom _ _ _ _))
  · exact h
theorem strategyDeposit (s : ContractState) (v : Uint256)
    (hn : s.thisAddress ≠ s.readAddrSlot 204) : ChainFrame s (strategyDepositState s v) := by
  have hbase : ChainFrame s (if v > 0 then
      strategyMint (hopEffect s (s.readAddrSlot 204) (fun w =>
        erc20TransferFromState w s.sender s.thisAddress v)) s.sender v else s) := by
    split
    · exact (ChainFrame.hop hn (ercFrom _ _ _ _)).trans (stratMint _ _ _)
    · exact ChainFrame.refl _
  unfold strategyDepositState
  try dsimp only
  generalize hu : (if v > 0 then strategyMint (hopEffect s (s.readAddrSlot 204)
    (fun w => erc20TransferFromState w s.sender s.thisAddress v)) s.sender v else s) = u1 at hbase ⊢
  split
  · exact (hbase.trans (ChainFrame.writeSlot _ _ _)).trans (ChainFrame.writeSlot _ _ _)
  · exact hbase.trans (ChainFrame.writeSlot _ _ _)
theorem strategyDepositHop (s : ContractState) (strat : Address) (v : Uint256)
    (hn : s.thisAddress ≠ strat) (hu : strat ≠ StepsCdo.stratTok s strat 204) : ChainFrame s (stopStrategyDepositState s strat v) :=
  ChainFrame.hop hn (strategyDeposit _ v hu)
theorem normalPrepared (s : ContractState) (strat tok : Address)
    (hn : s.thisAddress ≠ strat) (ht : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot) : ChainFrame s (stopPreparationState s strat tok) := by
  have h := toUnderlying s (s.readAddrSlot feeReceiverSlot) (s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress))) ht
  exact h.trans (ChainFrame.hop (h.ne_addr strat hn) (ChainFrame.refl _))
theorem normalPrefixed (s : ContractState) (strat tok : Address)
    (hn : s.thisAddress ≠ strat) (ht : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot) : ChainFrame s (stopNormalCashPrefixState s strat tok) :=
  ((((normalPrepared s strat tok hn ht).trans (managed _ _)).trans (ChainFrame.writeSlot _ _ _)).trans (ChainFrame.writeSlot _ _ _))
theorem prepared (s : ContractState) (strat tok : Address)
    (hn : s.thisAddress ≠ strat) (ht : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot) : ChainFrame s (stopLossPreparationState s strat tok) := by
  unfold stopLossPreparationState lossSkimState
  split
  · have h := toUnderlying s (s.readAddrSlot feeReceiverSlot)
      (s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress))) ht
    exact h.trans (ChainFrame.hop (h.ne_addr strat hn) (ChainFrame.refl _))
  · have h := (toUnderlying s (s.readAddrSlot feeReceiverSlot)
      (s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress))) ht).trans
      (ChainFrame.writeSlot _ IdleCDOEpochVariant.expectedEpochInterest.slot
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot))
    exact h.trans (ChainFrame.hop (h.ne_addr strat hn) (ChainFrame.refl _))
theorem prefixed (s : ContractState) (strat tok : Address)
    (hn : s.thisAddress ≠ strat) (ht : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot) : ChainFrame s (stopLossCashPrefixState s strat tok) :=
  ((((prepared s strat tok hn ht).trans (managed _ _)).trans (ChainFrame.writeSlot _ _ _)).trans (ChainFrame.writeSlot _ _ _))
theorem pulled (s : ContractState) (strat : Address) (v : Uint256)
    (hn : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot) : ChainFrame s (stopPullState s strat v) := by
  have h := fromUnderlying {s with sender := s.thisAddress, msgValue := 0, returndata := []}
    (strategyBorrowerValue s strat) s.thisAddress v hn
  refine ⟨?_, h.own, ?_⟩
  · exact ⟨rfl, rfl, h.addresses.keys⟩
  · exact h.parked
theorem perfCharged (s : ContractState) (g f : Uint256) : ChainFrame s (stopPerfChargeState s g f) :=
  ChainFrame.writeSlot _ _ _
theorem cashFunded (s : ContractState) (strat : Address) (p f : Uint256)
    (hn : s.thisAddress ≠ strat) (ht : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot)
    (hu : strat ≠ StepsCdo.stratTok s strat 204) (g : Uint256) :
    ChainFrame s (stopLossCashFundingState s strat p f g) := by
  have h := ChainFrame.hop (f := fun u => lossCollectState u p) hn (collected (s.enterHop s.thisAddress strat) p hu)
  exact (h.trans (transferredFees _ f (h.ne_readAddr _ ht))).trans (perfCharged _ g f)
theorem cashAccounted (s : ContractState) (strat tok : Address) (g f : Uint256)
    (ht : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot) : ChainFrame s (stopCashAccountingState s strat tok g f) := by
  have h := accounted s strat tok
  exact (h.trans (transferredFees _ _ (h.ne_readAddr _ ht))).trans (ChainFrame.writeSlot _ _ _)
theorem flags (s : ContractState) : ChainFrame s (stopCashFlagsState s) := by
  let u := ((s.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 0).writeSlot
    IdleCDOEpochVariant.expectedEpochInterest.slot 0).writeSlot IdleCDOEpochVariant.pendingWithdrawFees.slot 0
  have h : ChainFrame s u := ((ChainFrame.writeSlot _ _ _).trans
    (ChainFrame.writeSlot _ _ _)).trans (ChainFrame.writeSlot _ _ _)
  have hbase : ChainFrame s (if u.readSlot IdleCDOEpochVariant.skipDefaultCheck.slot == 0 then
      ((u.writeSlot IdleCDOEpochVariant._paused.slot 0).writeSlot
        IdleCDOEpochVariant.allowAAWithdrawRequest.slot 1).writeSlot IdleCDOEpochVariant.allowBBWithdrawRequest.slot 1 else u) := by
    split
    · exact ((h.trans (ChainFrame.writeSlot _ _ _)).trans (ChainFrame.writeSlot _ _ _)).trans (ChainFrame.writeSlot _ _ _)
    · exact h
  exact hbase.trans (ChainFrame.writeSlot _ _ _)
theorem aprSet (s : ContractState) (strat : Address) (apr : Uint256)
    (hn : s.thisAddress ≠ strat) : ChainFrame s (stopSetScaledAprState s strat apr) :=
  ChainFrame.hop hn ((ChainFrame.writeSlot _ _ _).trans (ChainFrame.writeSlot _ _ _))
theorem finished (s : ContractState) (strat : Address) (apr net dep : Uint256)
    (hn : s.thisAddress ≠ strat) (hu : strat ≠ StepsCdo.stratTok s strat 204) : ChainFrame s (stopFinishWithDepositState s strat apr net dep) := by
  have h1 := ChainFrame.writeSlot s IdleCDOEpochVariant.lastEpochInterest.slot net
  have h2 := strategyDepositHop _ strat dep (h1.ne_addr _ hn) (by rw [h1.stratTok strat 204 hn]; exact hu)
  let s2 := stopStrategyDepositState (s.writeSlot IdleCDOEpochVariant.lastEpochInterest.slot net) strat dep
  have h3 := (h1.trans h2).trans (ChainFrame.writeSlot s2 IdleCDOEpochVariant.lastEpochApr.slot
    (strategyUnscaledAprValue s2 strat))
  exact (h3.trans (aprSet _ strat apr (h3.ne_addr _ hn))).trans (flags _)
theorem lossFinal (s : ContractState) (strat tok : Address) (loss : Uint256)
    (hn : s.thisAddress ≠ strat) : ChainFrame s (stopLossFinalState s strat tok loss) := by
  unfold stopLossFinalState
  split
  · exact (ChainFrame.hop hn (stratBurn _ _ _)).trans (force _ _ _)
  · exact ChainFrame.refl _


theorem ChainFrame.underlying {s t : ContractState} (h : ChainFrame s t) (strat : Address)
    (hn : s.thisAddress ≠ strat) (hu : strat ≠ StepsCdo.stratTok s strat 204) : strat ≠ StepsCdo.stratTok t strat 204 := by
  rw [h.stratTok strat 204 hn]
  exact hu

theorem mintedAtPrice (s : ContractState) (a tr : Address) (v : Uint256)
    (hn : s.thisAddress ≠ tr) : ChainFrame s (mintAtPriceState s v a tr) := by
  have h : ChainFrame s (hopEffect s tr (fun u => trancheMintState u a (mintedValue s v tr))) :=
    ChainFrame.hop hn (trancheMint _ _ _)
  unfold mintAtPriceState mintSharesState
  try dsimp only
  split <;> exact h.trans (ChainFrame.writeSlot _ _ _)
theorem mintedReceiver (s : ContractState) (a tr : Address) (v : Uint256)
    (hn : s.thisAddress ≠ tr) : ChainFrame s (stopMintReceiverState s v a tr) := by
  unfold stopMintReceiverState
  split
  · exact mintedAtPrice _ _ _ _ hn
  · exact ChainFrame.refl _
theorem splitUpdated (s : ContractState) (v : Uint256) : ChainFrame s (updateSplitState s v) := by
  unfold updateSplitState
  split
  · exact ChainFrame.writeSlot _ _ _
  · exact ChainFrame.refl _
theorem mintedFees (s : ContractState) (aa : Address) (v : Uint256)
    (hn : s.thisAddress ≠ aa) : ChainFrame s (stopMintFeeSharesState s aa v) := by
  have h1 := mintedReceiver s (s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot) aa (stopFeeReceiverValue s v) hn
  have h2 := mintedAtPrice _ (s.readAddrSlot IdleCDOEpochVariant._owner.slot) aa
    (EVM.Uint256.sub v (stopFeeReceiverValue s v)) (h1.ne_addr _ hn)
  exact (h1.trans h2).trans (splitUpdated _ _)
theorem mintedFeePayment (s : ContractState) (aa : Address) (v : Uint256)
    (hn : s.thisAddress ≠ aa) : ChainFrame s (stopMintFeePaymentState s aa v) := by
  unfold stopMintFeePaymentState
  split
  · exact mintedFees _ _ _ hn
  · exact ChainFrame.refl _
theorem mintAccounted (s : ContractState) (strat tok aa : Address)
    (hn : s.thisAddress ≠ aa) : ChainFrame s (stopMintAccountingState s strat tok aa) := by
  have h := accounted s strat tok
  exact (h.trans (mintedFeePayment _ aa _ (h.ne_addr _ hn))).trans (ChainFrame.writeSlot _ _ _)
theorem interestMinted (s : ContractState) (strat : Address) (v : Uint256)
    (hn : s.thisAddress ≠ strat) : ChainFrame s (stopMintInterestState s strat v) := by
  unfold stopMintInterestState
  split
  · exact ChainFrame.hop hn (stratMint _ _ _)
  · exact ChainFrame.refl _
theorem mintFunded (s : ContractState) (strat : Address) (p f g : Uint256)
    (hn : s.thisAddress ≠ strat) (hu : strat ≠ StepsCdo.stratTok s strat 204) : ChainFrame s (stopLossMintFundingState s strat p f g) := by
  have h := (ChainFrame.hop (f := fun u => lossCollectState u p) hn
    (collected (s.enterHop s.thisAddress strat) p hu)).trans (perfCharged _ g f)
  exact (h.trans (interestMinted _ strat g (h.ne_addr _ hn))).trans (ChainFrame.writeSlot _ _ _)
theorem cashTail (s : ContractState) (strat tok : Address) (apr p f g loss : Uint256)
    (hn : s.thisAddress ≠ strat) (ht : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot)
    (hu : strat ≠ StepsCdo.stratTok s strat 204) : ChainFrame s (stopLossCashTailState s strat tok apr p f g loss) := by
  let funded := stopLossCashFundingState s strat p f g
  let acc := stopCashAccountingState funded strat tok g f
  let net := stopCashNetValue g f (stopCashFees funded strat tok g f)
  have hfund := cashFunded s strat p f hn ht hu g
  have hacc := cashAccounted funded strat tok g f (hfund.ne_readAddr _ ht)
  have h := hfund.trans hacc
  have hfinish := finished acc strat apr net net (h.ne_addr _ hn) (h.underlying _ hn hu)
  exact (h.trans hfinish).trans (lossFinal _ strat tok loss ((h.trans hfinish).ne_addr _ hn))
theorem mintTail (s : ContractState) (strat tok aa : Address) (apr p f g loss : Uint256)
    (hn : s.thisAddress ≠ strat) (ha : s.thisAddress ≠ aa)
    (hu : strat ≠ StepsCdo.stratTok s strat 204) : ChainFrame s (stopLossMintTailState s strat tok aa apr p f g loss) := by
  let funded := stopLossMintFundingState s strat p f g
  let acc := stopMintAccountingState funded strat tok aa
  let net := stopMintNetValue g ((updateAccountingState sdEpoch funded strat tok).readSlot IdleCDOEpochVariant.unclaimedFees.slot)
  have hfund := mintFunded s strat p f g hn hu
  have hacc := mintAccounted funded strat tok aa (hfund.ne_addr _ ha)
  have h := hfund.trans hacc
  have hfinish := finished acc strat apr net 0 (h.ne_addr _ hn) (h.underlying _ hn hu)
  exact (h.trans hfinish).trans (lossFinal _ strat tok loss ((h.trans hfinish).ne_addr _ hn))
theorem cashState (s : ContractState) (strat tok : Address) (apr loss : Uint256)
    (hn : s.thisAddress ≠ strat) (ht : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot)
    (hu : strat ≠ StepsCdo.stratTok s strat 204) : ChainFrame s (stopLossCashState s strat tok apr loss) := by
  let pref := stopLossCashPrefixState s strat tok
  let preview := stopLossPreviewValue pref strat tok loss
  have hp := prefixed s strat tok hn ht
  have hl := pulled pref strat (stopLossCashPullAmount s strat tok loss) (hp.ne_readAddr _ ht)
  have h := hp.trans hl
  exact h.trans (cashTail _ strat tok apr preview.1
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
    (lossExpectedInterestValue s) preview.2
    (h.ne_addr _ hn) (h.ne_readAddr _ ht) (h.underlying _ hn hu))
theorem mintState (s : ContractState) (strat tok aa : Address) (apr loss : Uint256)
    (hn : s.thisAddress ≠ strat) (ht : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot)
    (ha : s.thisAddress ≠ aa) (hu : strat ≠ StepsCdo.stratTok s strat 204) : ChainFrame s (stopLossMintState s strat tok aa apr loss) := by
  let pref := stopLossCashPrefixState s strat tok
  let preview := stopLossPreviewValue pref strat tok loss
  have hp := prefixed s strat tok hn ht
  have hl := pulled pref strat (stopLossMintPullAmount s strat tok loss) (hp.ne_readAddr _ ht)
  have h := hp.trans hl
  exact h.trans (mintTail _ strat tok aa apr preview.1
    (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
    (lossExpectedInterestValue s) preview.2
    (h.ne_addr _ hn) (h.ne_addr _ ha) (h.underlying _ hn hu))

end ReceiptFrame
theorem cash_receipts {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hL : loss ≠ 0)
    (hReady : StopLossCashPullReady ctx s strat tok loss)
    (n : Nat) (keys : List Nat) (offset : Nat)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    t.storageWords (.scoped strat.toNat (.mapChain n keys offset)) =
      s.storageWords (.scoped strat.toNat (.mapChain n keys offset)) := by
  have ht : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot := by
    change s.thisAddress ≠ s.readAddrSlot tokenSlot
    rw [hI.base.tok_eq]
    exact hI.base.this_ne_tok
  have hj := stopEpoch_loss_cash_success href hI hST hC hUT hP hM hL hReady h
  have hf := ReceiptFrame.cashState s strat tok apr loss hI.base.this_ne_strat ht hUT
  rw [hj.sw]
  exact hf.parked strat.toNat n keys offset (natne hI.base.this_ne_strat.symm)

theorem cash_fullDomain_sums {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hL : loss ≠ 0)
    (hReady : StopLossCashPullReady ctx s strat tok loss)
    (epoch : Uint256)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    entryNormalReceiptSum t strat epoch = entryNormalReceiptSum s strat epoch ∧
      instantReceiptSum (t.enterHop t.thisAddress strat) epoch =
        instantReceiptSum (s.enterHop s.thisAddress strat) epoch := by
  constructor
  · unfold entryNormalReceiptSum
    apply Finset.sum_congr rfl
    intro u _
    rw [cash_receipts href hI hST hC hUT hP hM hL hReady _ _ _ h]
  · unfold instantReceiptSum
    apply Finset.sum_congr rfl
    intro u _
    change (t.storageWords (.scoped strat.toNat (.mapChain _ _ _))).val =
      (s.storageWords (.scoped strat.toNat (.mapChain _ _ _))).val
    rw [cash_receipts href hI hST hC hUT hP hM hL hReady _ _ _ h]

theorem mint_receipts {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hL : loss ≠ 0)
    (hReady : StopLossMintPullReady ctx s strat tok loss)
    (n : Nat) (keys : List Nat) (offset : Nat)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    t.storageWords (.scoped strat.toNat (.mapChain n keys offset)) =
      s.storageWords (.scoped strat.toNat (.mapChain n keys offset)) := by
  have ht : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot := by
    change s.thisAddress ≠ s.readAddrSlot tokenSlot
    rw [hI.base.tok_eq]
    exact hI.base.this_ne_tok
  have hj := stopEpoch_loss_minted_success href hI hST hC hUT hP hM hL hReady h
  have hf := ReceiptFrame.mintState s strat tok aa apr loss hI.base.this_ne_strat ht hI.this_ne_aa hUT
  rw [hj.sw]
  exact hf.parked strat.toNat n keys offset (natne hI.base.this_ne_strat.symm)

theorem mint_fullDomain_sums {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hL : loss ≠ 0)
    (hReady : StopLossMintPullReady ctx s strat tok loss)
    (epoch : Uint256)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    entryNormalReceiptSum t strat epoch = entryNormalReceiptSum s strat epoch ∧
      instantReceiptSum (t.enterHop t.thisAddress strat) epoch =
        instantReceiptSum (s.enterHop s.thisAddress strat) epoch := by
  constructor
  · unfold entryNormalReceiptSum
    apply Finset.sum_congr rfl
    intro u _
    rw [mint_receipts href hI hST hC hUT hP hM hL hReady _ _ _ h]
  · unfold instantReceiptSum
    apply Finset.sum_congr rfl
    intro u _
    change (t.storageWords (.scoped strat.toNat (.mapChain _ _ _))).val =
      (s.storageWords (.scoped strat.toNat (.mapChain _ _ _))).val
    rw [mint_receipts href hI hST hC hUT hP hM hL hReady _ _ _ h]




namespace Witness
open StopWitness StopFundedWitness StopRegisteredLossWitness
set_option maxHeartbeats 6000000
/-- Full-stop receipt and ghost-sum preservation has simultaneous kernel non-vacuity. -/
theorem receiptsNonvacuous :
    ∃ s t, RefinesPareto ctx s.thisAddress stratAddr tokAddr ∧
      StopInv stratAddr tokAddr aaAddr s ∧
      s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = stratAddr ∧
      stratTok s stratAddr IdleCreditVault.idleCDO.slot = s.thisAddress ∧
      stratAddr ≠ stratTok s stratAddr IdleCreditVault.underlyingToken.slot ∧
      s.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
      s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0 ∧
      StopLossCashPullReady ctx s stratAddr tokAddr 20 ∧
      IdleCDOEpochVariant._stopEpoch ctx 7 0 20 s = .success () t ∧
      (∀ n keys offset, t.storageWords (.scoped stratAddr.toNat (.mapChain n keys offset)) =
        s.storageWords (.scoped stratAddr.toNat (.mapChain n keys offset))) ∧
      (∀ epoch, entryNormalReceiptSum t stratAddr epoch = entryNormalReceiptSum s stratAddr epoch ∧
        instantReceiptSum (t.enterHop t.thisAddress stratAddr) epoch =
          instantReceiptSum (s.enterHop s.thisAddress stratAddr) epoch) := by
  obtain ⟨href, hi, hst, hc, hut, hp, hm, hready, hr, ha, hq⟩ := composedHypotheses
  have hl : (20 : Uint256) ≠ 0 := by decide +kernel
  refine ⟨state, StopRegisteredLossWitness.finished, href, hi, hst, hc, hut, hp, hm, hready, hr, ?_, ?_⟩
  · intro n keys offset
    exact cash_receipts href hi hst hc hut hp hm hl hready n keys offset hr
  · intro epoch
    exact cash_fullDomain_sums href hi hst hc hut hp hm hl hready epoch hr
end Witness

namespace MintedWitness
open StopWitness StopFundedWitness StopRegisteredLossWitness
set_option maxHeartbeats 6000000
/-- Full-stop receipt and ghost-sum preservation has simultaneous kernel non-vacuity. -/
theorem receiptsNonvacuous :
    ∃ s t, RefinesPareto ctx s.thisAddress stratAddr tokAddr ∧
      StopInv stratAddr tokAddr aaAddr s ∧
      s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = stratAddr ∧
      stratTok s stratAddr IdleCreditVault.idleCDO.slot = s.thisAddress ∧
      stratAddr ≠ stratTok s stratAddr IdleCreditVault.underlyingToken.slot ∧
      s.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
      s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0 ∧
      StopLossMintPullReady ctx s stratAddr tokAddr 20 ∧
      IdleCDOEpochVariant._stopEpoch ctx 7 0 20 s = .success () t ∧
      (∀ n keys offset, t.storageWords (.scoped stratAddr.toNat (.mapChain n keys offset)) =
        s.storageWords (.scoped stratAddr.toNat (.mapChain n keys offset))) ∧
      (∀ epoch, entryNormalReceiptSum t stratAddr epoch = entryNormalReceiptSum s stratAddr epoch ∧
        instantReceiptSum (t.enterHop t.thisAddress stratAddr) epoch =
          instantReceiptSum (s.enterHop s.thisAddress stratAddr) epoch) := by
  obtain ⟨href, hi, hst, hc, hut, hp, hm, hready, hr, ha, hq⟩ := composedHypotheses
  have hl : (20 : Uint256) ≠ 0 := by decide +kernel
  refine ⟨state, finished, href, hi, hst, hc, hut, hp, hm, hready, hr, ?_, ?_⟩
  · intro n keys offset
    exact mint_receipts href hi hst hc hut hp hm hl hready n keys offset hr
  · intro epoch
    exact mint_fullDomain_sums href hi hst hc hut hp hm hl hready epoch hr
end MintedWitness

/-- Actual selectors of the mixed-tranche negative-gain waterfall, including
nonzero supplies and the forced-accounting selector. This is a branch
predicate in the conclusion, not a reachability assumption. -/
def NegativeWaterfallEnabled (s : ContractState) (strat tok : Address) : Prop :=
  let u := uaFeeState s strat tok
  let mgmtFees := accruedPendingManagementFees s strat
  supplyAt u (s.readAddrSlot aaTrancheSlot) ≠ 0 ∧
  supplyAt u (s.readAddrSlot bbTrancheSlot) ≠ 0 ∧
  uaLastNAV s ≠ 0 ∧
  s.readSlot lastNAVAASlot ≠ 0 ∧ s.readSlot lastNAVBBSlot ≠ 0 ∧
  uaLastNAV s ≠ s.readSlot lastNAVAASlot ∧ uaLastNAV s ≠ s.readSlot lastNAVBBSlot ∧
  s.readAddrSlot bbTrancheSlot ≠ s.readAddrSlot aaTrancheSlot ∧
  s.readSlot skipDefaultCheckSlot ≠ 0 ∧
  ¬ accountingNetGain u (uaNav s strat tok) (uaLastNAV s) mgmtFees > toInt256 0

/-- BB absorbs the actual negative accounting gain to its saved NAV cap;
AA receives exactly the signed remainder. The positive-gain and zero-supply
branches remain distinct. -/
def BBFirstAccounting (s : ContractState) (strat tok : Address) : Prop :=
  let mgmtFees := accruedPendingManagementFees s strat
  let gain := accountingNetGain (uaFeeState s strat tok) (uaNav s strat tok) (uaLastNAV s) mgmtFees
  let bbFee := EVM.Uint256.div (EVM.Uint256.mul mgmtFees (s.readSlot lastNAVBBSlot)) (uaLastNAV s)
  let bbFeeAA := EVM.Uint256.div
    (EVM.Uint256.mul mgmtFees (EVM.Uint256.sub (uaLastNAV s) (s.readSlot lastNAVAASlot)))
    (uaLastNAV s)
  let cap := Core.Int256.sub (toInt256 bbFee) (toInt256 (s.readSlot lastNAVBBSlot))
  let capAA := Core.Int256.sub (toInt256 bbFeeAA)
    (toInt256 (EVM.Uint256.sub (uaLastNAV s) (s.readSlot lastNAVAASlot)))
  let bb := if gain > cap then gain else cap
  let bbAA := if gain > capAA then gain else capAA
  NegativeWaterfallEnabled s strat tok →
    (uaBB s strat tok).2 = Core.Int256.sub bb (toInt256 bbFee) ∧
    (uaAA s strat tok).2 = Core.Int256.sub
      (Core.Int256.ofUint256
        (EVM.Uint256.sub (Core.Int256.toUint256 gain) (Core.Int256.toUint256 bbAA)))
      (toInt256 (EVM.Uint256.sub mgmtFees bbFeeAA))

theorem accounting_bbFirst (s : ContractState) (strat tok : Address) : BBFirstAccounting s strat tok := by
  unfold BBFirstAccounting
  dsimp only
  intro hcase
  obtain ⟨ha, hb, hl, hna, hnb, hla, hlb, htr, hskip, hg⟩ := hcase
  have haddr := uaFeeState_readAddrSlot s strat tok aaTrancheSlot
  have hBB := uaFeeState_readSlot s strat tok lastNAVBBSlot (by decide) (by decide)
  have hSkip : (uaFeeState s strat tok).readSlot skipDefaultCheckSlot ≠ 0 := by
    rw [uaFeeState_readSlot s strat tok skipDefaultCheckSlot (by decide) (by decide)]
    exact hskip
  constructor
  · simp only [uaBB, virtualPriceValue, Bool.and_eq_true, beq_iff_eq, hb,
      hSkip, and_false, if_false, priceFinish,
      accountingTrancheGain, trancheGainOf, hnb, hlb, hg, haddr, htr]
  · simp only [uaAA, virtualPriceValue, Bool.and_eq_true, beq_iff_eq, ha,
      hSkip, and_false, if_false, priceFinish,
      accountingTrancheGain, trancheGainOf, hna, hla, hg, haddr,
      beq_self_eq_true, if_true]
theorem cash_waterfall {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hReady : StopLossCashPullReady ctx s strat tok loss)
    (hR : (stopLossPreviewValue (stopLossCashPrefixState s strat tok) strat tok loss).2 ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    let burned := cashRepricingInput s strat tok apr loss
    BBFirstAccounting burned strat tok ∧
      t.readSlot IdleCDOEpochVariant.lastNAVAA.slot =
        toUint256 (Core.Int256.add (toInt256 (burned.readSlot lastNAVAASlot)) (uaAA burned strat tok).2) ∧
      t.readSlot IdleCDOEpochVariant.lastNAVBB.slot =
        toUint256 (Core.Int256.add (toInt256 (burned.readSlot lastNAVBBSlot)) (uaBB burned strat tok).2) := by
  have hp := cash_repricing href hI hST hC hUT hP hM hReady hR h
  exact ⟨accounting_bbFirst _ _ _, hp.1, hp.2.1⟩

theorem mint_waterfall {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr loss : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0)
    (hReady : StopLossMintPullReady ctx s strat tok loss)
    (hR : (stopLossPreviewValue (stopLossCashPrefixState s strat tok) strat tok loss).2 ≠ 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 0 loss s = .success () t) :
    let burned := mintRepricingInput s strat tok aa apr loss
    BBFirstAccounting burned strat tok ∧
      t.readSlot IdleCDOEpochVariant.lastNAVAA.slot =
        toUint256 (Core.Int256.add (toInt256 (burned.readSlot lastNAVAASlot)) (uaAA burned strat tok).2) ∧
      t.readSlot IdleCDOEpochVariant.lastNAVBB.slot =
        toUint256 (Core.Int256.add (toInt256 (burned.readSlot lastNAVBBSlot)) (uaBB burned strat tok).2) := by
  have hp := mint_repricing href hI hST hC hUT hP hM hReady hR h
  exact ⟨accounting_bbFirst _ _ _, hp.1, hp.2.1⟩


namespace NegativeWitness
open StopWitness StopFundedWitness
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option Elab.async false

def state := word (word
  ((((fundedState.writeSlot IdleCDOEpochVariant.lastNAVAA.slot 60).writeSlot
    IdleCDOEpochVariant.lastNAVBB.slot 40).writeSlot
    IdleCDOEpochVariant.expectedEpochInterest.slot 0).writeSlot
    IdleCDOEpochVariant.pendingWithdrawFees.slot 0)
  (.contractSlot aaAddr.toNat Tokens.IdleCDOTranche._totalSupply.slot) 100)
  (.contractSlot bbAddr.toNat Tokens.IdleCDOTranche._totalSupply.slot) 100
def entry := runStagePost (stopNormalEntry) state
def preparation := runStagePost (stopInterest0Preparation ctx stratAddr 20) entry
def accrual := runStagePost (interest0Accrual ctx stratAddr 20 0 0) preparation
def pulled := runStagePost (stopNormalPull ctx 0 17) accrual
def funding := runStagePost (stopCashFunding ctx stratAddr 17 0 0) pulled
def accounting := runStagePost (stopCashAccounting ctx 0 0) funding
def netted := runStagePost (stopCashNet 0 0 0) accounting
def finish := runStagePost (stopCashFinish ctx 7 stratAddr 0 0 0 0) netted
def finished := runStagePost (stopLossFinal ctx stratAddr 17) finish

theorem entry_check : runStageCheck (stopNormalEntry) stratAddr state = true := by decide +kernel

theorem preparation_check : runStageCheck (stopInterest0Preparation ctx stratAddr 20) (⟨0, 0, 0, 20, false⟩ : StopPreparationPacket) entry = true := by decide +kernel

theorem accrual_check : runStageCheck (interest0Accrual ctx stratAddr 20 0 0) (17, 17) preparation = true := by decide +kernel

theorem pulled_check : runStageCheck (stopNormalPull ctx 0 17) () accrual = true := by decide +kernel

theorem funding_check : runStageCheck (stopCashFunding ctx stratAddr 17 0 0) () pulled = true := by decide +kernel

theorem accounting_check : runStageCheck (stopCashAccounting ctx 0 0) 0 funding = true := by decide +kernel

theorem netted_check : runStageCheck (stopCashNet 0 0 0) (0, 0) accounting = true := by decide +kernel

theorem finish_check : runStageCheck (stopCashFinish ctx 7 stratAddr 0 0 0 0) () netted = true := by decide +kernel

theorem finished_check : runStageCheck (stopLossFinal ctx stratAddr 17) () finish = true := by decide +kernel

theorem accrual_pb0 : accrual.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel

theorem run : IdleCDOEpochVariant._stopEpoch ctx 7 0 20 state = .success () finished := by
  rw [stopEpoch_segments, stopS0_interest0_factor]
  apply bindM_success.mpr
  refine ⟨stratAddr, entry, runStage_success entry_check, ?_⟩
  rw [stopS1_interest0_factor]
  apply bindM_success.mpr
  refine ⟨⟨0, 0, 0, 20, false⟩, preparation, runStage_success preparation_check, ?_⟩
  dsimp only
  rw [stopS2_interest0_factor]
  apply bindM_success.mpr
  refine ⟨(17, 17), accrual, runStage_success accrual_check, ?_⟩
  dsimp only
  apply stopS3_interest0_of_pull accrual_pb0 (runStage_success pulled_check)
  rw [stopS5_loss_cash_factor]
  apply bindM_success.mpr
  refine ⟨(), funding, runStage_success funding_check, ?_⟩
  rw [stopS6_loss_cash_factor]
  apply bindM_success.mpr
  refine ⟨0, accounting, runStage_success accounting_check, ?_⟩
  rw [stopS7_loss_cash_factor]
  apply bindM_success.mpr
  refine ⟨(0, 0), netted, runStage_success netted_check, ?_⟩
  apply bindM_success.mpr
  exact ⟨(), finish, runStage_success finish_check, runStage_success finished_check⟩

theorem stopInv : StopInv stratAddr tokAddr aaAddr state where
  base := {
    strat_eq := by decide +kernel
    tok_eq := by decide +kernel
    this_ne_strat := by decide +kernel
    this_ne_tok := by decide +kernel
    tok_ne_strat := by decide +kernel
    wired := ⟨by decide +kernel, by decide +kernel⟩
    pb0 := by decide +kernel }
  aa_eq := by decide +kernel
  this_ne_aa := by decide +kernel
  aa_ne_strat := by decide +kernel

theorem pullReady : StopLossCashPullReady ctx state stratAddr tokAddr 20 := by
  intro e c r
  exact ⟨_, StopWitness.runStage_success (by rw [Witness.runStageCheck_pull_withJ]; decide +kernel)⟩

theorem bases : activeBasis state stratAddr tokAddr = 100 ∧
    pendingBasis state stratAddr tokAddr = 20 ∧
    stopLossPreviewValue (stopLossCashPrefixState state stratAddr tokAddr)
      stratAddr tokAddr 20 = (17, 17) := by decide +kernel

/-- A full nonzero loss stop whose net accounting gain is negative:
BB absorbs the complete active remainder before AA is charged. -/
theorem negativeAccounting :
    (cashRepricingInput state stratAddr tokAddr 7 20).readSlot IdleCDOEpochVariant.lastNAVAA.slot = 60 ∧
    (cashRepricingInput state stratAddr tokAddr 7 20).readSlot IdleCDOEpochVariant.lastNAVBB.slot = 40 ∧
    uaLastNAV (cashRepricingInput state stratAddr tokAddr 7 20) = 100 ∧
    uaNav (cashRepricingInput state stratAddr tokAddr 7 20) stratAddr tokAddr = 83 ∧
    (uaAA (cashRepricingInput state stratAddr tokAddr 7 20) stratAddr tokAddr).2 = Core.Int256.ofInt 0 ∧
    (uaBB (cashRepricingInput state stratAddr tokAddr 7 20) stratAddr tokAddr).2 = Core.Int256.ofInt (-17) ∧
    finished.readSlot IdleCDOEpochVariant.lastNAVAA.slot = 60 ∧
    finished.readSlot IdleCDOEpochVariant.lastNAVBB.slot = 23 := by
  decide +kernel

theorem composedHypotheses :
    RefinesPareto ctx state.thisAddress stratAddr tokAddr ∧
    StopInv stratAddr tokAddr aaAddr state ∧
    state.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = stratAddr ∧
    stratTok state stratAddr IdleCreditVault.idleCDO.slot = state.thisAddress ∧
    stratAddr ≠ stratTok state stratAddr IdleCreditVault.underlyingToken.slot ∧
    state.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
    state.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0 ∧
    StopLossCashPullReady ctx state stratAddr tokAddr 20 ∧
    IdleCDOEpochVariant._stopEpoch ctx 7 0 20 state = .success () finished ∧
    activeBasis state stratAddr tokAddr ≠ 0 ∧ pendingBasis state stratAddr tokAddr ≠ 0 := by
  refine ⟨pareto_refines cdoAddr stratAddr tokAddr, stopInv,
    ?_, ?_, ?_, ?_, ?_, pullReady, run, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [bases.1]; decide +kernel
  · rw [bases.2.1]; decide +kernel

end NegativeWitness
namespace NegativeMintWitness
open StopWitness StopFundedWitness
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option Elab.async false

def state := NegativeWitness.state.writeSlot IdleCDOEpochVariant.isInterestMinted.slot 1
def entry := runStagePost (stopNormalEntry) state
def preparation := runStagePost (stopInterest0Preparation ctx stratAddr 20) entry
def accrual := runStagePost (interest0Accrual ctx stratAddr 20 0 0) preparation
def pulled := runStagePost (stopNormalPull ctx 0 17) accrual
def funding := runStagePost (stopMintFunding ctx stratAddr 17 0 0) pulled
def accounting := runStagePost (stopMintAccounting ctx) funding
def netted := runStagePost (stopMintNet 0 0) accounting
def finish := runStagePost (stopFinishWithDeposit ctx 7 stratAddr 0 0 0 0 0) netted
def finished := runStagePost (stopLossFinal ctx stratAddr 17) finish

theorem entry_check : runStageCheck (stopNormalEntry) stratAddr state = true := by decide +kernel

theorem preparation_check : runStageCheck (stopInterest0Preparation ctx stratAddr 20) (⟨0, 0, 0, 20, true⟩ : StopPreparationPacket) entry = true := by decide +kernel

theorem accrual_check : runStageCheck (interest0Accrual ctx stratAddr 20 0 0) (17, 17) preparation = true := by decide +kernel

theorem pulled_check : runStageCheck (stopNormalPull ctx 0 17) () accrual = true := by decide +kernel

theorem funding_check : runStageCheck (stopMintFunding ctx stratAddr 17 0 0) () pulled = true := by decide +kernel

theorem accounting_check : runStageCheck (stopMintAccounting ctx) 0 funding = true := by decide +kernel

theorem netted_check : runStageCheck (stopMintNet 0 0) 0 accounting = true := by decide +kernel

theorem finish_check : runStageCheck (stopFinishWithDeposit ctx 7 stratAddr 0 0 0 0 0) () netted = true := by decide +kernel

theorem finished_check : runStageCheck (stopLossFinal ctx stratAddr 17) () finish = true := by decide +kernel

theorem accrual_pb0 : accrual.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel

theorem run : IdleCDOEpochVariant._stopEpoch ctx 7 0 20 state = .success () finished := by
  rw [stopEpoch_segments, stopS0_interest0_factor]
  apply bindM_success.mpr
  refine ⟨stratAddr, entry, runStage_success entry_check, ?_⟩
  rw [stopS1_interest0_factor]
  apply bindM_success.mpr
  refine ⟨⟨0, 0, 0, 20, true⟩, preparation, runStage_success preparation_check, ?_⟩
  dsimp only
  rw [stopS2_interest0_factor]
  apply bindM_success.mpr
  refine ⟨(17, 17), accrual, runStage_success accrual_check, ?_⟩
  dsimp only
  apply stopS3_interest0_of_pull accrual_pb0 (runStage_success pulled_check)
  rw [stopS5_loss_minted_factor]
  apply bindM_success.mpr
  refine ⟨(), funding, runStage_success funding_check, ?_⟩
  rw [stopS6_loss_minted_factor]
  apply bindM_success.mpr
  refine ⟨0, accounting, runStage_success accounting_check, ?_⟩
  rw [stopS7_loss_minted_factor]
  apply bindM_success.mpr
  refine ⟨0, netted, runStage_success netted_check, ?_⟩
  apply bindM_success.mpr
  exact ⟨(), finish, runStage_success finish_check, runStage_success finished_check⟩

theorem stopInv : StopInv stratAddr tokAddr aaAddr state where
  base := {
    strat_eq := by decide +kernel
    tok_eq := by decide +kernel
    this_ne_strat := by decide +kernel
    this_ne_tok := by decide +kernel
    tok_ne_strat := by decide +kernel
    wired := ⟨by decide +kernel, by decide +kernel⟩
    pb0 := by decide +kernel }
  aa_eq := by decide +kernel
  this_ne_aa := by decide +kernel
  aa_ne_strat := by decide +kernel

theorem pullReady : StopLossMintPullReady ctx state stratAddr tokAddr 20 := by
  intro e c r
  exact ⟨_, StopWitness.runStage_success (by rw [Witness.runStageCheck_pull_withJ]; decide +kernel)⟩

theorem bases : activeBasis state stratAddr tokAddr = 100 ∧
    pendingBasis state stratAddr tokAddr = 20 ∧
    stopLossPreviewValue (stopLossCashPrefixState state stratAddr tokAddr)
      stratAddr tokAddr 20 = (17, 17) := by decide +kernel

/-- A full nonzero loss stop whose net accounting gain is negative:
BB absorbs the complete active remainder before AA is charged. -/
theorem negativeAccounting :
    (mintRepricingInput state stratAddr tokAddr aaAddr 7 20).readSlot IdleCDOEpochVariant.lastNAVAA.slot = 60 ∧
    (mintRepricingInput state stratAddr tokAddr aaAddr 7 20).readSlot IdleCDOEpochVariant.lastNAVBB.slot = 40 ∧
    uaLastNAV (mintRepricingInput state stratAddr tokAddr aaAddr 7 20) = 100 ∧
    uaNav (mintRepricingInput state stratAddr tokAddr aaAddr 7 20) stratAddr tokAddr = 83 ∧
    (uaAA (mintRepricingInput state stratAddr tokAddr aaAddr 7 20) stratAddr tokAddr).2 = Core.Int256.ofInt 0 ∧
    (uaBB (mintRepricingInput state stratAddr tokAddr aaAddr 7 20) stratAddr tokAddr).2 = Core.Int256.ofInt (-17) ∧
    finished.readSlot IdleCDOEpochVariant.lastNAVAA.slot = 60 ∧
    finished.readSlot IdleCDOEpochVariant.lastNAVBB.slot = 23 := by
  decide +kernel

theorem composedHypotheses :
    RefinesPareto ctx state.thisAddress stratAddr tokAddr ∧
    StopInv stratAddr tokAddr aaAddr state ∧
    state.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = stratAddr ∧
    stratTok state stratAddr IdleCreditVault.idleCDO.slot = state.thisAddress ∧
    stratAddr ≠ stratTok state stratAddr IdleCreditVault.underlyingToken.slot ∧
    state.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
    state.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0 ∧
    StopLossMintPullReady ctx state stratAddr tokAddr 20 ∧
    IdleCDOEpochVariant._stopEpoch ctx 7 0 20 state = .success () finished ∧
    activeBasis state stratAddr tokAddr ≠ 0 ∧ pendingBasis state stratAddr tokAddr ≠ 0 := by
  refine ⟨pareto_refines cdoAddr stratAddr tokAddr, stopInv,
    ?_, ?_, ?_, ?_, ?_, pullReady, run, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [bases.1]; decide +kernel
  · rw [bases.2.1]; decide +kernel

end NegativeMintWitness

namespace NegativeWitness
open StopWitness StopFundedWitness
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option Elab.async false
/-- Both generated tranche supply reads are nonzero in their real slot channel. -/
theorem supplies : supplyAt state aaAddr = 100 ∧ supplyAt state bbAddr = 100 := by decide +kernel
/-- The conditional negative waterfall is exercised, not vacuous, at the actual burn input. -/
theorem waterfallEnabled : NegativeWaterfallEnabled (cashRepricingInput state stratAddr tokAddr 7 20) stratAddr tokAddr := by
  unfold NegativeWaterfallEnabled
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
/-- Every full-stop waterfall premise and every negative-branch selector holds together. -/
theorem waterfallNonvacuous :
    ∃ s t, RefinesPareto ctx s.thisAddress stratAddr tokAddr ∧
      StopInv stratAddr tokAddr aaAddr s ∧
      s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = stratAddr ∧
      stratTok s stratAddr IdleCreditVault.idleCDO.slot = s.thisAddress ∧
      stratAddr ≠ stratTok s stratAddr IdleCreditVault.underlyingToken.slot ∧
      s.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
      s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0 ∧
      StopLossCashPullReady ctx s stratAddr tokAddr 20 ∧
      (stopLossPreviewValue (stopLossCashPrefixState s stratAddr tokAddr) stratAddr tokAddr 20).2 ≠ 0 ∧
      IdleCDOEpochVariant._stopEpoch ctx 7 0 20 s = .success () t ∧
      NegativeWaterfallEnabled (cashRepricingInput s stratAddr tokAddr 7 20) stratAddr tokAddr ∧
      BBFirstAccounting (cashRepricingInput s stratAddr tokAddr 7 20) stratAddr tokAddr := by
  obtain ⟨href, hi, hst, hc, hut, hp, hm, hready, hr, ha, hq⟩ := composedHypotheses
  have hrem : (stopLossPreviewValue (stopLossCashPrefixState state stratAddr tokAddr) stratAddr tokAddr 20).2 ≠ 0 := by
    rw [bases.2.2]
    decide +kernel
  exact ⟨state, finished, href, hi, hst, hc, hut, hp, hm, hready, hrem, hr,
    waterfallEnabled, (cash_waterfall href hi hst hc hut hp hm hready hrem hr).1⟩
end NegativeWitness

namespace NegativeMintWitness
open StopWitness StopFundedWitness
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option Elab.async false
/-- Both generated tranche supply reads are nonzero in their real slot channel. -/
theorem supplies : supplyAt state aaAddr = 100 ∧ supplyAt state bbAddr = 100 := by decide +kernel
/-- The conditional negative waterfall is exercised, not vacuous, at the actual burn input. -/
theorem waterfallEnabled : NegativeWaterfallEnabled (mintRepricingInput state stratAddr tokAddr aaAddr 7 20) stratAddr tokAddr := by
  unfold NegativeWaterfallEnabled
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
/-- Every full-stop waterfall premise and every negative-branch selector holds together. -/
theorem waterfallNonvacuous :
    ∃ s t, RefinesPareto ctx s.thisAddress stratAddr tokAddr ∧
      StopInv stratAddr tokAddr aaAddr s ∧
      s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = stratAddr ∧
      stratTok s stratAddr IdleCreditVault.idleCDO.slot = s.thisAddress ∧
      stratAddr ≠ stratTok s stratAddr IdleCreditVault.underlyingToken.slot ∧
      s.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0 ∧
      s.readSlot IdleCDOEpochVariant.isInterestMinted.slot ≠ 0 ∧
      StopLossMintPullReady ctx s stratAddr tokAddr 20 ∧
      (stopLossPreviewValue (stopLossCashPrefixState s stratAddr tokAddr) stratAddr tokAddr 20).2 ≠ 0 ∧
      IdleCDOEpochVariant._stopEpoch ctx 7 0 20 s = .success () t ∧
      NegativeWaterfallEnabled (mintRepricingInput s stratAddr tokAddr aaAddr 7 20) stratAddr tokAddr ∧
      BBFirstAccounting (mintRepricingInput s stratAddr tokAddr aaAddr 7 20) stratAddr tokAddr := by
  obtain ⟨href, hi, hst, hc, hut, hp, hm, hready, hr, ha, hq⟩ := composedHypotheses
  have hrem : (stopLossPreviewValue (stopLossCashPrefixState state stratAddr tokAddr) stratAddr tokAddr 20).2 ≠ 0 := by
    rw [bases.2.2]
    decide +kernel
  exact ⟨state, finished, href, hi, hst, hc, hut, hp, hm, hready, hrem, hr,
    waterfallEnabled, (mint_waterfall href hi hst hc hut hp hm hready hrem hr).1⟩
end NegativeMintWitness

namespace DualWitness
open StopWitness
/-- The salvaged fixture's scoped slot writes do not populate the generated
tranche supply channel. Its two actual supplies are zero. -/
theorem supplies_zero : supplyAt state aaAddr = 0 ∧ supplyAt state bbAddr = 0 := by decide +kernel
end DualWitness

end ParetoCreditVault.Audit.Verity.Source.Loss1Full
