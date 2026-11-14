import ParetoCreditVault.Audit.Verity.Source.Steps.StopCloseSettlement
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy ParetoCreditVault.Audit.Verity.Source.StepsCdo

set_option maxHeartbeats 2000000 in
theorem stopS0_close_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (hI : StopInv strat tok aa s)
    (h : stopS0 ctx apr 1 0 s = .success () t) :
    ∃ u, Jrnl s u ∧
      stopS1 ctx apr 1 0 true strat (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) u = .success () t := by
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
    have hz : ((1 : Uint256) == 1) = true := by decide
    have hg : ¬ (1 : Uint256) > 1 := by decide
    simp only [hz, hg, if_false, if_true, pure_bind_c] at h
    refine ⟨u, ?_, ?_⟩
    · rw [hu]
      rfl
    · change stopS1 ctx apr 1 0 true (s.readAddrSlot strategySlot)
        (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) u = .success () t at h
      rw [hI.base.strat_eq] at h
      exact h

set_option maxHeartbeats 2000000 in
theorem stopS2_close_noLoss_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr interest pendingFees expected borrowed gross amount pending : Uint256}
    {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (h : stopS2 ctx apr 0 true strat interest pendingFees expected borrowed gross false amount pending
      PUnit.unit s = .success () t) :
    ∃ u, Jrnl (stopAccrualState s strat gross pendingFees) u ∧
      stopS3 ctx apr true strat pendingFees expected borrowed gross false amount
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 u = .success () t := by
  unfold stopAccrualState
  generalize hX : managementAccruedState s strat = X
  simp only [stopS2, Bool.false_and, Bool.false_eq_true, if_false, pure_bind_c] at h
  peel ignored v haccrue
  cases ignored
  have hj := frame_jrnl (accrueManagementFee_value href hI.base.this_ne_strat
    hI.base.tok_ne_strat.symm hST haccrue)
  have hf := stop_accrue_frame (strat := strat) (tok := tok) (aa := aa) ctx s () v hI haccrue
  rw [hX] at hj
  peel wroteGross v1 hw1
  have hv1 := setStorage_inv hw1
  subst v1
  peel wroteFees v2 hw2
  have hv2 := setStorage_inv hw2
  subst v2
  peel result u hpreview
  have hne : ((v.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot gross).writeSlot
      IdleCDOEpochVariant.pendingWithdrawFees.slot pendingFees).thisAddress ≠ strat := by
    change v.thisAddress ≠ strat
    rw [hf.1.this_eq]
    exact hI.base.this_ne_strat
  obtain ⟨hr, hju⟩ := stopPreview_noLoss_success hne hpreview
  have hjs : Jrnl ((X.writeSlot IdleCDOEpochVariant.expectedEpochInterest.slot gross).writeSlot
      IdleCDOEpochVariant.pendingWithdrawFees.slot pendingFees) u := by
    have hjw := (hj.write IdleCDOEpochVariant.expectedEpochInterest.slot gross).write
      IdleCDOEpochVariant.pendingWithdrawFees.slot pendingFees
    obtain ⟨e, c, r, hvJ⟩ := hjw.exists'
    rw [hvJ] at hju
    exact hju.of_withJ
  rw [hr] at h
  obtain ⟨e, c, r, hvJ⟩ := hj.exists'
  have hpend : v.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) =
      s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) := by
    rw [hvJ, withJ_storageWords, ← hX]
    rfl
  change stopS3 ctx apr true strat pendingFees expected borrowed gross false amount
    (v.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 u = .success () t at h
  rw [hpend] at h
  exact ⟨u, hjs, h⟩
def stopCloseBorrowed (s : ContractState) (strat tok : Address) : Uint256 :=
  let u := stopPreparationState s strat tok
  u.storageWords (.scoped strat.toNat (.map 101 u.thisAddress))

set_option maxHeartbeats 3000000 in
theorem stopS1_close_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr pendingFees : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (h : stopS1 ctx apr 1 0 true strat pendingFees s = .success () t) :
    ∃ u, Jrnl (stopPreparationState s strat tok) u ∧
      stopS2 ctx apr 0 true strat 1 (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
        (EVM.Uint256.add (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
          (stopCloseBorrowed s strat tok)) (stopCloseBorrowed s strat tok)
        (EVM.Uint256.sub (EVM.Uint256.add (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
          (stopCloseBorrowed s strat tok)) (stopCloseBorrowed s strat tok)) false
        (EVM.Uint256.add (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
          (stopCloseBorrowed s strat tok))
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
  rw [stopEpoch_resolveInterest_success 1 v hf.2.base.pb0] at hresolve
  have hresolve' := ContractResult.success.inj hresolve
  obtain ⟨hresolved, hw⟩ := hresolve'
  subst resolved
  subst w
  peel isProg2 w2 hprog2
  obtain ⟨hisProg2, hw2⟩ := getStorage_inv hprog2
  subst isProg2
  subst w2
  rw [hf.2.base.pb0] at h
  simp only [bne_self_eq_false] at h
  change (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx strat 1 >>= _) v = .success () t at h
  peel result z hprepare
  obtain ⟨hr, hjp⟩ := stopPrepareEmptyHop_success (href_of_keep href hk) hf.2 hc hp hprepare
  have hfp := stop_prepare_frame ctx 1 strat ⟨v, hf.2, hf.2.base.strat_eq.symm⟩ v result z hf.2 hprepare
  have hzread (n : Nat) : z.readSlot n = s.readSlot n :=
    ((stopJrnl_readSlot hjp n).trans (stopPrepareEmpty_readSlot hf.2.base.this_ne_strat n)).trans (hvread n)
  have hresult : result = (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot,
      s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot) := by
    have hgt : ¬ (1 : Uint256) > 1 := by decide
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
  simp only [if_true] at h
  have hku : AddrKeep z u := (AddrKeep.refl z).of_jrnl hju
  have hiu : StopInv strat tok aa u := stopInv_of_keep hfp.2 hku
    (by rw [stopJrnl_readSlot hju]; exact hfp.2.base.pb0)
  gaddrK strategyToken htoken
  have hToken : strategyToken = strat := htoken.trans
    ((show u.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = z.readAddrSlot IdleCDOEpochVariant.strategyToken.slot from by
      change wordToAddress _ = wordToAddress _; rw [hku.keys (.addr _) trivial]).trans
      ((hfp.1.addr_eq _).trans ((hf.1.addr_eq _).trans hST)))
  rw [hToken] at h
  peel balance ub hbalance
  obtain ⟨hbal, hbalFrame⟩ := accounting_strategyBalance_value
    (ctx := ctx) (cdo := u.thisAddress) (s := u) (by rw [hku.this_eq, hfp.1.this_eq, hf.1.this_eq]; exact href)
    hiu.base.this_ne_strat hiu.base.tok_ne_strat.symm hbalance
  have hub : Jrnl (stopPrepareEmptyState v strat) ub := by
    have huf : Jrnl u ub := frame_jrnl hbalFrame
    obtain ⟨e, c, r, huJ⟩ := hzu.exists'
    rw [huJ] at huf
    exact huf.of_withJ
  have hb : balance = stopCloseBorrowed s strat tok := by
    rw [hbal]
    obtain ⟨e, c, r, huJ⟩ := hzu.exists'
    rw [huJ, withJ_storageWords, withJ_thisAddress]
    rw [hX] at hj
    obtain ⟨e1, c1, r1, hvJ⟩ := hj.exists'
    rw [hvJ, stopPrepareEmptyState_withJ, hY, withJ_storageWords, withJ_thisAddress]
    rw [← hY, ← hX]
    rfl
  peel borrowed ub1 hborrowed
  obtain ⟨hba, hub1⟩ := addU_success.mp hborrowed
  subst ub1
  have hbval := request_add_value hba
  rw [hb] at hbval
  have hzadd : EVM.Uint256.add (0 : Uint256) (stopCloseBorrowed s strat tok) =
      stopCloseBorrowed s strat tok := by
        change (0 : Uint256) + stopCloseBorrowed s strat tok = stopCloseBorrowed s strat tok
        exact Core.Uint256.zero_add _
  rw [hzadd] at hbval
  rw [hbval] at h
  peel expected ue hexpected
  obtain ⟨hea, hue⟩ := addU_success.mp hexpected
  subst ue
  have heval := request_add_value hea
  rw [heval] at h
  peel gross ug hgross
  obtain ⟨hga, hug⟩ := subU_success.mp hgross
  subst ug
  have hgval := request_sub_value hga
  rw [hgval] at h
  peel minted um hminted
  obtain ⟨-, hum⟩ := getStorage_inv hminted
  subst um
  have hfalse : (true == false) = false := by decide
  simp only [hfalse, Bool.and_false, Bool.false_eq_true, if_false] at h
  rw [hpend] at h
  rw [hX] at hj
  obtain ⟨e, c, r, hvJ⟩ := hj.exists'
  rw [hvJ, stopPrepareEmptyState_withJ, hY] at hub
  exact ⟨ub, hub.of_withJ, h⟩


theorem stopCloseBorrowed_withJ (s : ContractState) e c r (strat tok : Address) :
    stopCloseBorrowed (withJ s e c r) strat tok = stopCloseBorrowed s strat tok := by
  unfold stopCloseBorrowed
  rw [stopPreparationState_withJ]
  rfl

def stopCloseGross (s : ContractState) (strat tok : Address) : Uint256 :=
  EVM.Uint256.sub (EVM.Uint256.add (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
    (stopCloseBorrowed s strat tok)) (stopCloseBorrowed s strat tok)

def stopClosePrefixState (s : ContractState) (strat tok : Address) : ContractState :=
  stopAccrualState (stopPreparationState s strat tok) strat
    (stopCloseGross s strat tok) (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)

set_option maxHeartbeats 2500000 in
theorem stopEpoch_close_prefix_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa : Address} {apr : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hI : StopInv strat tok aa s)
    (hST : s.readAddrSlot IdleCDOEpochVariant.strategyToken.slot = strat)
    (hC : stratTok s strat IdleCreditVault.idleCDO.slot = s.thisAddress)
    (hP : s.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot) = 0)
    (h : IdleCDOEpochVariant._stopEpoch ctx apr 1 0 s = .success () t) :
    ∃ u, Jrnl (stopClosePrefixState s strat tok) u ∧
      stopS3 ctx apr true strat (s.readSlot IdleCDOEpochVariant.pendingWithdrawFees.slot)
        (EVM.Uint256.add (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
          (stopCloseBorrowed s strat tok)) (stopCloseBorrowed s strat tok)
        (stopCloseGross s strat tok) false
        (EVM.Uint256.add (s.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot)
          (stopCloseBorrowed s strat tok))
        (s.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)) 0 u = .success () t := by
  rw [stopEpoch_segments] at h
  obtain ⟨u, hju, h1⟩ := stopS0_close_success hI h
  obtain ⟨e, c, r, hu⟩ := hju.exists'
  subst u
  have hiu : StopInv strat tok aa (withJ s e c r) :=
    stopInv_of_keep hI (keep_withJ s e c r) hI.base.pb0
  obtain ⟨v, hjv, h2⟩ := stopS1_close_success
    (href_of_keep href (keep_withJ s e c r)) hiu hST hC hP h1
  simp only [stopCloseBorrowed_withJ, withJ_readSlot, withJ_storageWords] at h2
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
  obtain ⟨w, hjw, h3⟩ := stopS2_close_noLoss_success (href_of_keep href hk) hiv hstv h2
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
  unfold stopClosePrefixState
  exact ⟨w, hjw.of_withJ, h3⟩

end ParetoCreditVault.Audit.Verity.Source.Steps
