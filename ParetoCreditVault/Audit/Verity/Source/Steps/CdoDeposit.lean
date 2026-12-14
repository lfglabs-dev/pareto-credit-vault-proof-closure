import ParetoCreditVault.Audit.Verity.Source.Steps.CdoOps

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo

/-- Deployment wiring of the CDO state `s` (scope facts, not accounting invariants). -/
structure CdoWired (strat tok aa bb : Address) (s : ContractState) : Prop where
  strat_eq : s.readAddrSlot 212 = strat
  stratTok_eq : s.readAddrSlot 213 = strat
  tok_eq : s.readAddrSlot 207 = tok
  aa_eq : s.readAddrSlot 214 = aa
  bb_eq : s.readAddrSlot 215 = bb
  ne_strat : s.thisAddress ≠ strat
  ne_tok : s.thisAddress ≠ tok
  ne_aa : s.thisAddress ≠ aa
  ne_bb : s.thisAddress ≠ bb
  strat_ne_tok : strat ≠ tok
  strat_cdo : wordToAddress (s.storageWords (.scoped strat.toNat (.addr 205))) = s.thisAddress
  strat_tok : wordToAddress (s.storageWords (.scoped strat.toNat (.addr 204))) = tok
  /-- Operator-approved deployment premise (SPEC-CHANGES §9): the two tranche tokens are distinct. -/
  aa_ne_bb : aa ≠ bb

theorem CdoWired.of_keep {strat tok aa bb : Address} {s u : ContractState}
    (hw : CdoWired strat tok aa bb s) (hk : AddrKeep s u) : CdoWired strat tok aa bb u where
  strat_eq := by rw [← hw.strat_eq]; exact congrArg wordToAddress (hk.keys (.addr 212) trivial)
  stratTok_eq := by rw [← hw.stratTok_eq]; exact congrArg wordToAddress (hk.keys (.addr 213) trivial)
  tok_eq := by rw [← hw.tok_eq]; exact congrArg wordToAddress (hk.keys (.addr 207) trivial)
  aa_eq := by rw [← hw.aa_eq]; exact congrArg wordToAddress (hk.keys (.addr 214) trivial)
  bb_eq := by rw [← hw.bb_eq]; exact congrArg wordToAddress (hk.keys (.addr 215) trivial)
  ne_strat := by rw [hk.this_eq]; exact hw.ne_strat
  ne_tok := by rw [hk.this_eq]; exact hw.ne_tok
  ne_aa := by rw [hk.this_eq]; exact hw.ne_aa
  ne_bb := by rw [hk.this_eq]; exact hw.ne_bb
  strat_ne_tok := hw.strat_ne_tok
  strat_cdo := by
    rw [hk.this_eq, ← hw.strat_cdo]
    exact congrArg wordToAddress (hk.keys (.scoped strat.toNat (.addr 205))
      (fun e => hw.ne_strat (Verity.Core.Address.toNat_injective _ _ e.symm)))
  strat_tok := by
    rw [← hw.strat_tok]
    exact congrArg wordToAddress (hk.keys (.scoped strat.toNat (.addr 204))
      (fun e => hw.ne_strat (Verity.Core.Address.toNat_injective _ _ e.symm)))
  aa_ne_bb := hw.aa_ne_bb

theorem strategyDeposit_success {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {s t : ContractState} {v amount : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOCreditVault._strategyDeposit ctx strat amount s = .success v t) :
    v = amount ∧ Jrnl (hopEffect s strat (fun w => strategyDepositState w amount)) t := by
  unfold IdleCDOCreditVault._strategyDeposit at h
  peel m sm hm
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  have hne : s.thisAddress ≠ strat := hw.ne_strat
  have hJ := (hopCall_effect' hne (f := fun w => strategyDepositState w amount) (fun t' w' hb =>
    (strategy_deposit_success href (u := s.enterHop s.thisAddress strat) (cdo := s.thisAddress)
      (show wordToAddress (s.storageWords (.scoped strat.toNat (.addr 205))) = s.thisAddress from hw.strat_cdo)
      (show strat ≠ s.thisAddress from hne.symm)
      (show strat ≠ wordToAddress (s.storageWords (.scoped strat.toNat (.addr 204))) by
        rw [hw.strat_tok]; exact hw.strat_ne_tok) hb).2.2) hm)
  obtain ⟨t0, ht0, -⟩ := (hopCall_success hne).mp hm
  have hv := (strategy_deposit_success href (u := s.enterHop s.thisAddress strat) (cdo := s.thisAddress)
      (show wordToAddress (s.storageWords (.scoped strat.toNat (.addr 205))) = s.thisAddress from hw.strat_cdo)
      (show strat ≠ s.thisAddress from hne.symm)
      (show strat ≠ wordToAddress (s.storageWords (.scoped strat.toNat (.addr 204))) by
        rw [hw.strat_tok]; exact hw.strat_ne_tok) ht0).2.1
  exact ⟨hv, hJ⟩


theorem keep_strategyDeposit (u : ContractState) (amount : Uint256)
    (hAB : u.thisAddress.toNat ≠ (u.readAddrSlot 204).toNat) :
    AddrKeep u (strategyDepositState u amount) := by
  unfold strategyDepositState; dsimp only
  by_cases hp : amount > 0
  · simp only [if_pos hp]
    have hM : AddrKeep u (strategyMint (hopEffect u (u.readAddrSlot 204) (fun w =>
        erc20TransferFromState w u.sender u.thisAddress amount)) u.sender amount) := by
      refine AddrKeep.trans (AddrKeep.hop (f := fun w => erc20TransferFromState w u.sender u.thisAddress amount)
        hAB (keep_erc20TransferFrom _ _ _ _)) ?_
      unfold strategyMint
      exact (AddrKeep.writeSlot _ _ _).trans (AddrKeep.mapState _ _ _ _)
    refine hM.trans ?_
    split
    · exact (AddrKeep.writeSlot _ _ _).trans (AddrKeep.writeSlot _ _ _)
    · exact AddrKeep.writeSlot _ _ _
  · simp only [if_neg hp]
    split
    · exact (AddrKeep.writeSlot _ _ _).trans (AddrKeep.writeSlot _ _ _)
    · exact AddrKeep.writeSlot _ _ _

theorem keep_accrue (s : ContractState) (strat : Address) : AddrKeep s (managementAccruedState s strat) :=
  ((AddrKeep.writeSlot _ _ _).trans (AddrKeep.writeSlot _ _ _)).trans (AddrKeep.writeSlot _ _ _)

theorem keep_feeState (s : ContractState) (strat tok : Address) : AddrKeep s (uaFeeState s strat tok) :=
  keep_accrue s strat

theorem keep_uaFullSplit (u : ContractState) : AddrKeep u (uaFullSplitState u) := by
  unfold uaFullSplitState
  split
  · exact AddrKeep.writeSlot _ _ _
  · exact AddrKeep.refl _

theorem keep_uaPostSplit (s : ContractState) (strat tok : Address) :
    AddrKeep (uaNavState s strat tok) (uaPostSplit s strat tok) := by
  unfold uaPostSplit
  split
  · exact AddrKeep.refl _
  · exact keep_uaFullSplit _

theorem keep_updateAccounting (sd : ContractState → ContractState) (hsd : ∀ u, AddrKeep u (sd u))
    (s : ContractState) (strat tok : Address) : AddrKeep s (updateAccountingState sd s strat tok) := by
  unfold updateAccountingState; dsimp only
  have h1 : AddrKeep s (uaNavState s strat tok) := by
    unfold uaNavState
    exact (keep_feeState _ _ _).trans (((AddrKeep.writeSlot _ _ _).trans (AddrKeep.writeSlot _ _ _)).trans
      (AddrKeep.writeSlot _ _ _))
  have h2 : AddrKeep s (if uaShutdown s strat tok = true then sd (uaPostSplit s strat tok) else
      uaNavState s strat tok) := by
    split
    · exact (h1.trans (keep_uaPostSplit s strat tok)).trans (hsd _)
    · exact h1
  exact h2.trans ((AddrKeep.writeSlot _ _ _).trans (AddrKeep.writeSlot _ _ _))

theorem keep_sdParent : ∀ u, AddrKeep u (sdParent u) := fun u => AddrKeep.refl u

theorem keep_sdEpoch : ∀ u, AddrKeep u (sdEpoch u) := by
  intro u; unfold sdEpoch
  have : AddrKeep u (if u.readSlot pausedSlot != 0 then u else u.writeSlot pausedSlot 1) := by
    split
    · exact AddrKeep.refl _
    · exact AddrKeep.writeSlot _ _ _
  exact this.trans ((AddrKeep.writeSlot _ _ _).trans (AddrKeep.writeSlot _ _ _))


theorem guarded_frame {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {s t : ContractState} {x : Unit} (href : RefinesPareto ctx s.thisAddress strat tok)
    (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOCreditVault._guarded ctx amount s = .success x t) : Frame s t := by
  unfold IdleCDOCreditVault._guarded at h
  peel l sl hl
  obtain ⟨hl', hs⟩ := getStorage_inv hl
  obtain rfl := hs.symm
  by_cases hp : l > 0
  · rw [if_pos hp] at h
    peel cv scv hcv
    obtain ⟨-, c1, r1, rfl⟩ := contractValue_value href hw.ne_strat hw.ne_tok hw.strat_ne_tok
      (hw.stratTok_eq) hw.tok_eq hcv
    astepE tot htot
    by_cases hg : tot > l
    · rw [if_pos hg] at h
      exact absurd h revertCustomError_not_success
    · rw [if_neg hg] at h
      obtain ⟨-, rfl⟩ := pure_success.mp h
      exact ⟨c1, r1, rfl⟩
  · rw [if_neg hp] at h
    obtain ⟨-, rfl⟩ := pure_success.mp h
    exact frame_refl _


theorem CdoWired.withJ' {strat tok aa bb : Address} {X : ContractState} {e c r}
    (hw : CdoWired strat tok aa bb X) : CdoWired strat tok aa bb (withJ X e c r) :=
  hw.of_keep (keep_withJ X e c r)

theorem href_of_keep {ctx : Contracts.ExecutableCallContext} {strat tok : Address} {s X : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hk : AddrKeep s X) :
    RefinesPareto ctx X.thisAddress strat tok := by rw [hk.this_eq]; exact href


@[simp] theorem underlyingsFromState_withJ (X : ContractState) e c r a b n :
    underlyingsFromState (withJ X e c r) a b n = withJ (underlyingsFromState X a b n) e c r := by
  unfold underlyingsFromState
  split
  · rfl
  · simp only [withJ_readAddrSlot]
    exact hopEffect_withJ (f := fun w => erc20TransferFromState w a b n)
      (fun X e c r => erc20TransferFromState_withJ X e c r a b n) X e c r _

@[simp] theorem mintAtPriceState_withJ (X : ContractState) e c r n a tr :
    mintAtPriceState (withJ X e c r) n a tr = withJ (mintAtPriceState X n a tr) e c r := by
  unfold mintAtPriceState mintedValue
  exact mintSharesState_withJ X e c r tr a _ n

@[simp] theorem updateSplitState_withJ (X : ContractState) e c r n :
    updateSplitState (withJ X e c r) n = withJ (updateSplitState X n) e c r := by
  unfold updateSplitState; simp only [withJ_readSlot]; split <;> rfl

@[simp] theorem strategyDepositState_withJ (X : ContractState) e c r n :
    strategyDepositState (withJ X e c r) n = withJ (strategyDepositState X n) e c r := by
  unfold strategyDepositState
  simp only [withJ_readAddrSlot, withJ_thisAddress, withJ_sender]
  by_cases hp : n > 0
  · simp only [if_pos hp]
    rw [hopEffect_withJ (f := fun w => erc20TransferFromState w X.sender X.thisAddress n)
      (fun X e c r => erc20TransferFromState_withJ X e c r _ _ n)]
    simp only [strategyMint_withJ, withJ_storageWords, withJ_readSlot, writeSlot_withJ]
    split <;> rfl
  · simp only [if_neg hp, withJ_storageWords, withJ_readSlot, writeSlot_withJ]
    split <;> rfl

/-- Underlying received by the vault from the depositor. -/
def depositReceived (u : ContractState) (tok sender : Address) (amount : Uint256) : Uint256 :=
  EVM.Uint256.sub
    ((underlyingsFromState u sender u.thisAddress amount).storageWords (.scoped tok.toNat (.map 0 u.thisAddress)))
    (u.storageWords (.scoped tok.toNat (.map 0 u.thisAddress)))

/-- The part of `_deposit` after the accounting step. -/
def depositCore (u : ContractState) (strat tok tr sender : Address) (amount : Uint256) : ContractState :=
  let u1 := underlyingsFromState u sender u.thisAddress amount
  let u2 := mintAtPriceState u1 (depositReceived u tok sender amount) sender tr
  let u3 := updateSplitState u2 (aaRatioInstant u2)
  hopEffect u3 strat (fun w => strategyDepositState w amount)

/-- Shares minted by `_deposit`. -/
def depositMinted (u : ContractState) (tok tr sender : Address) (amount : Uint256) : Uint256 :=
  mintedValue (underlyingsFromState u sender u.thisAddress amount) (depositReceived u tok sender amount) tr

@[simp] theorem aaRatioInstant_withJ (X : ContractState) e c r : aaRatioInstant (withJ X e c r) = aaRatioInstant X := rfl
@[simp] theorem tranchePriceValue_withJ (X : ContractState) e c r t : tranchePriceValue (withJ X e c r) t = tranchePriceValue X t := rfl
@[simp] theorem supplyAt_withJ (X : ContractState) e c r t : supplyAt (withJ X e c r) t = supplyAt X t := rfl

theorem keep_mintAtPrice (s : ContractState) (amount : Uint256) (dst tr : Address)
    (hAB : s.thisAddress.toNat ≠ tr.toNat) : AddrKeep s (mintAtPriceState s amount dst tr) :=
  keep_mintShares s tr dst _ _ hAB

theorem depositCore_success {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amount : Uint256} {u t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx u.thisAddress strat tok) (hw : CdoWired strat tok aa bb u)
    (htr : u.thisAddress ≠ tr)
    (h : (do
      let _token ← getStorageAddr IdleCDOCreditVault.token
      let _preBal ← IdleCDOCreditVault._contractTokenBalance ctx _token
      let sender ← msgSender
      let self ← contractAddress
      IdleCDOCreditVault._transferUnderlyingsFrom ctx sender self amount
      let _postBal ← IdleCDOCreditVault._contractTokenBalance ctx _token
      let received ← Stdlib.Math.subPanic _postBal _preBal
      let _minted ← IdleCDOCreditVault._mintSharesAtCurrPrice ctx received sender tr
      let ratio ← IdleCDOCreditVault._getAARatio ctx true
      IdleCDOCreditVault._updateSplitRatio ratio
      let _strategy ← getStorageAddr IdleCDOCreditVault.strategy
      let _ ← IdleCDOCreditVault._strategyDeposit ctx _strategy amount
      Pure.pure _minted : Contract Uint256) u = .success v t) :
    v = depositMinted u tok tr u.sender amount ∧ Jrnl (depositCore u strat tok tr u.sender amount) t := by
  peel tk s1 htk
  obtain ⟨htk', hs1⟩ := getStorageAddr_inv htk
  obtain rfl := hs1.symm
  have e1 : tk = tok := htk'.trans hw.tok_eq
  subst e1
  peel pre s2 hpre
  obtain ⟨hprev, c1, r1, rfl⟩ := accounting_tokenBalance_value href hw.ne_tok hpre
  peel snd s3 hsnd
  obtain ⟨rfl, hs3⟩ := msgSender_inv hsnd
  obtain rfl := hs3.symm
  peel slf s4 hslf
  obtain ⟨rfl, hs4⟩ := contractAddress_inv hslf
  obtain rfl := hs4.symm
  peel _t s5 htf
  have hJ1 := transferUnderlyingsFrom_success (s := withCallsRd u c1 r1) (fun e => hw.ne_tok (e.trans hw.tok_eq)) htf
  have hAB : u.thisAddress.toNat ≠ (u.readAddrSlot tokenAddrSlot).toNat := fun e =>
    hw.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hw.tok_eq)))
  have hJ1' : Jrnl (underlyingsFromState u u.sender u.thisAddress amount) s5 := by
    have e : withCallsRd u c1 r1 = withJ u u.events c1 r1 := rfl
    rw [e, underlyingsFromState_withJ] at hJ1
    exact hJ1.of_withJ
  obtain ⟨e2, c2, r2, rfl⟩ := hJ1'.exists'
  have hk1 := keep_underlyingsFrom u u.sender u.thisAddress amount hAB
  have hw1 := (hw.of_keep hk1)
  peel post s6 hpost
  obtain ⟨hpostv, c3, r3, rfl⟩ := accounting_tokenBalance_value (s := withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2)
    (href_of_keep href hk1) hw1.ne_tok hpost
  astepE rc hrc
  peel mint s7 hmint
  have hk1' : AddrKeep u (withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2) := hk1.trans (keep_withJ _ e2 c2 r2)
  have hthis1 : (withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2).thisAddress = u.thisAddress :=
    hk1'.this_eq
  obtain ⟨hmv, hJ2⟩ := mintSharesAtCurrPrice_success
    (s := withCallsRd (withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2) c3 r3)
    (fun e => htr (hthis1.symm.trans e)) hmint
  simp only [withCallsRd_withJ, mintAtPriceState_withJ] at hJ2
  obtain ⟨e3, c4, r4, rfl⟩ := hJ2.of_withJ.exists'
  peel ratio s8 hratio
  obtain ⟨hratv, c5, r5, rfl⟩ := getAARatio_instant_value hratio
  peel _u s9 hsplit
  have hJ3 := updateSplitRatio_success hsplit
  simp only [withCallsRd_withJ, updateSplitState_withJ] at hJ3
  obtain ⟨e4, c6, r6, rfl⟩ := hJ3.of_withJ.exists'
  peel stt s10 hstt
  obtain ⟨hstt', hs10⟩ := getStorageAddr_inv hstt
  obtain rfl := hs10.symm
  have htrn : (underlyingsFromState u u.sender u.thisAddress amount).thisAddress.toNat ≠ tr.toNat := fun e =>
    htr (hk1.this_eq.symm.trans (Verity.Core.Address.toNat_injective _ _ e))
  have hk2 := hk1.trans (keep_mintAtPrice _ (depositReceived u tk u.sender amount) u.sender tr htrn)
  have hk3 := hk2.trans (keep_updateSplit _ (aaRatioInstant (mintAtPriceState (underlyingsFromState u u.sender u.thisAddress amount) (depositReceived u tk u.sender amount) u.sender tr)))
  have hrcv : rc = depositReceived u tk u.sender amount := by
    rw [hrc, hpostv, hprev]
    unfold depositReceived
    simp only [withJ_storageWords, withJ_thisAddress, hk1.this_eq, withCallsRd_storageWords]
  subst hrcv
  have hw3 := hw.of_keep hk3
  subst hratv
  have hstv : stt = strat := hstt'.trans hw3.strat_eq
  rw [hstv] at h
  peel dep s11 hdep
  simp only [withCallsRd_sender, aaRatioInstant_withJ] at hdep
  obtain ⟨-, hJ4⟩ := strategyDeposit_success (href_of_keep href (hk3.trans (keep_withJ _ e4 c6 r6)))
    hw3.withJ' hdep
  obtain ⟨hpm, rfl⟩ := pure_success.mp h
  rw [hopEffect_withJ (f := fun w => strategyDepositState w amount)
    (fun X e c r => strategyDepositState_withJ X e c r amount)] at hJ4
  exact ⟨hpm.symm.trans hmv, hJ4.of_withJ⟩


@[simp] theorem contractValue_withJ (X : ContractState) e c r a b :
    contractValue (withJ X e c r) a b = contractValue X a b := rfl
@[simp] theorem uaLastNAV_withJ (X : ContractState) e c r : uaLastNAV (withJ X e c r) = uaLastNAV X := rfl
@[simp] theorem managedValue_withJ (X : ContractState) e c r a :
    managedValue (withJ X e c r) a = managedValue X a := rfl
@[simp] theorem managementFeeValue_withJ (X : ContractState) e c r a b :
    managementFeeValue (withJ X e c r) a b = managementFeeValue X a b := rfl
@[simp] theorem accruedManagementFees_withJ (X : ContractState) e c r a :
    accruedManagementFees (withJ X e c r) a = accruedManagementFees X a := rfl
@[simp] theorem accruedPendingManagementFees_withJ (X : ContractState) e c r a :
    accruedPendingManagementFees (withJ X e c r) a = accruedPendingManagementFees X a := rfl
theorem managementAccruedState_withJ (X : ContractState) e c r a :
    managementAccruedState (withJ X e c r) a = withJ (managementAccruedState X a) e c r := rfl
@[simp] theorem uaNav_withJ (X : ContractState) e c r a b : uaNav (withJ X e c r) a b = uaNav X a b := rfl


@[simp] theorem uaFeeState_withJ (X : ContractState) e c r a b :
    uaFeeState (withJ X e c r) a b = withJ (uaFeeState X a b) e c r :=
  managementAccruedState_withJ X e c r a

@[simp] theorem virtualPriceValue_withJ (X : ContractState) e c r t a b d f :
    virtualPriceValue (withJ X e c r) t a b d f = virtualPriceValue X t a b d f := rfl

@[simp] theorem uaAA_withJ (X : ContractState) e c r a b : uaAA (withJ X e c r) a b = uaAA X a b := by
  unfold uaAA; simp only [uaFeeState_withJ, virtualPriceValue_withJ, uaNav_withJ, uaLastNAV_withJ,
    accruedPendingManagementFees_withJ, withJ_readAddrSlot, withJ_readSlot]
@[simp] theorem uaBB_withJ (X : ContractState) e c r a b : uaBB (withJ X e c r) a b = uaBB X a b := by
  unfold uaBB; simp only [uaFeeState_withJ, virtualPriceValue_withJ, uaNav_withJ, uaLastNAV_withJ,
    accruedPendingManagementFees_withJ, withJ_readAddrSlot, withJ_readSlot]
@[simp] theorem uaNewNavAA_withJ (X : ContractState) e c r a b : uaNewNavAA (withJ X e c r) a b = uaNewNavAA X a b := by
  unfold uaNewNavAA; simp only [uaAA_withJ, withJ_readSlot]
@[simp] theorem uaNewNavBB_withJ (X : ContractState) e c r a b : uaNewNavBB (withJ X e c r) a b = uaNewNavBB X a b := by
  unfold uaNewNavBB; simp only [uaBB_withJ, withJ_readSlot]
@[simp] theorem uaShutdown_withJ (X : ContractState) e c r a b : uaShutdown (withJ X e c r) a b = uaShutdown X a b := by
  unfold uaShutdown; simp only [uaNewNavBB_withJ, uaNav_withJ, uaLastNAV_withJ, withJ_readSlot]
theorem uaNavState_withJ (X : ContractState) e c r a b :
    uaNavState (withJ X e c r) a b = withJ (uaNavState X a b) e c r := by
  unfold uaNavState; simp only [uaFeeState_withJ, uaNewNavAA_withJ, uaNewNavBB_withJ, writeSlot_withJ]

theorem uaFullSplitState_withJ (X : ContractState) e c r :
    uaFullSplitState (withJ X e c r) = withJ (uaFullSplitState X) e c r := by
  unfold uaFullSplitState
  simp only [withJ_readSlot]
  split
  · simp only [writeSlot_withJ]
  · rfl

theorem uaPostSplit_withJ (X : ContractState) e c r a b :
    uaPostSplit (withJ X e c r) a b = withJ (uaPostSplit X a b) e c r := by
  unfold uaPostSplit
  simp only [uaNav_withJ, uaNavState_withJ, uaFullSplitState_withJ]
  by_cases h : (uaNav X a b == 0) = true
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem updateAccountingState_withJ (sd : ContractState → ContractState)
    (hsd : ∀ X e c r, sd (withJ X e c r) = withJ (sd X) e c r)
    (X : ContractState) e c r a b :
    updateAccountingState sd (withJ X e c r) a b = withJ (updateAccountingState sd X a b) e c r := by
  unfold updateAccountingState
  simp only [uaShutdown_withJ, uaNavState_withJ, uaPostSplit_withJ, uaAA_withJ, uaBB_withJ, uaNav_withJ,
    writeSlot_withJ]
  split
  · rw [hsd]; rfl
  · rfl


theorem sdParent_withJ (X : ContractState) e c r : sdParent (withJ X e c r) = withJ (sdParent X) e c r := rfl
theorem sdEpoch_withJ (X : ContractState) e c r : sdEpoch (withJ X e c r) = withJ (sdEpoch X) e c r := by
  unfold sdEpoch
  by_cases h : (X.readSlot pausedSlot != 0) = true
  · have h' : ((withJ X e c r).readSlot pausedSlot != 0) = true := h
    rw [if_pos h, if_pos h']; rfl
  · have h' : ¬ ((withJ X e c r).readSlot pausedSlot != 0) = true := h
    rw [if_neg h, if_neg h']; rfl


@[simp] theorem depositReceived_withJ (X : ContractState) e c r tok s n :
    depositReceived (withJ X e c r) tok s n = depositReceived X tok s n := by
  unfold depositReceived; simp only [underlyingsFromState_withJ, withJ_storageWords, withJ_thisAddress]

theorem depositCore_withJ (X : ContractState) e c r strat tok tr snd n :
    depositCore (withJ X e c r) strat tok tr snd n = withJ (depositCore X strat tok tr snd n) e c r := by
  unfold depositCore
  simp only [underlyingsFromState_withJ, depositReceived_withJ, mintAtPriceState_withJ,
    aaRatioInstant_withJ, updateSplitState_withJ, withJ_thisAddress]
  exact hopEffect_withJ (f := fun w => strategyDepositState w n)
    (fun X e c r => strategyDepositState_withJ X e c r n) _ e c r strat

@[simp] theorem depositMinted_withJ (X : ContractState) e c r tok tr s n :
    depositMinted (withJ X e c r) tok tr s n = depositMinted X tok tr s n := by
  unfold depositMinted; simp only [underlyingsFromState_withJ, depositReceived_withJ, withJ_thisAddress]; rfl

/-- Post-state of `CreditVault._deposit` (parent). -/
def depositState (s : ContractState) (strat tok tr : Address) (amount : Uint256) : ContractState :=
  if amount == 0 then s
  else depositCore (updateAccountingState sdParent s strat tok) strat tok tr s.sender amount

/-- Shares returned by `CreditVault._deposit`. -/
def depositReturn (s : ContractState) (strat tok tr : Address) (amount : Uint256) : Uint256 :=
  if amount == 0 then 0
  else depositMinted (updateAccountingState sdParent s strat tok) tok tr s.sender amount

theorem deposit_success {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (htr : s.thisAddress ≠ tr)
    (h : IdleCDOCreditVault._deposit ctx amount tr s = .success v t) :
    v = depositReturn s strat tok tr amount ∧ Jrnl (depositState s strat tok tr amount) t := by
  unfold IdleCDOCreditVault._deposit at h
  rw [if_pos rfl] at h
  peel p sp hp
  obtain ⟨hpv, hs⟩ := getStorage_inv hp
  obtain rfl := hs.symm
  peel _r sr hr
  obtain ⟨-, hs2⟩ := require_inv hr
  obtain rfl := hs2.symm
  clear hr hp
  dsimp only at h
  by_cases hz : (amount == 0) = true
  · rw [if_pos hz] at h
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    unfold depositReturn depositState
    rw [if_pos hz, if_pos hz]
    exact ⟨rfl, Jrnl.refl _⟩
  · rw [if_neg hz] at h
    peelu
    peel _g sg hg
    obtain ⟨c0, r0, rfl⟩ := guarded_frame href hw hg
    peel _b sb hb
    have hne_strat : (withCallsRd s c0 r0).thisAddress ≠ strat := hw.ne_strat
    obtain ⟨-, -, hJ⟩ := updateAccounting_success (s := withCallsRd s c0 r0) (cdo := s.thisAddress) href
      hw.ne_strat hw.ne_tok hw.strat_ne_tok hw.stratTok_eq hw.tok_eq hb
    have hJ' : Jrnl (updateAccountingState sdParent s strat tok) sb := by
      have e : withCallsRd s c0 r0 = withJ s s.events c0 r0 := rfl
      rw [e, updateAccountingState_withJ sdParent sdParent_withJ] at hJ
      exact hJ.of_withJ
    obtain ⟨e1, c1, r1, rfl⟩ := hJ'.exists'
    have hk := keep_updateAccounting sdParent keep_sdParent s strat tok
    have hw1 := (hw.of_keep hk).withJ' (e := e1) (c := c1) (r := r1)
    have hthis : (withJ (updateAccountingState sdParent s strat tok) e1 c1 r1).thisAddress = s.thisAddress :=
      hk.this_eq
    simp only [IdleCDOCreditVault._depositInStrategy, bind_assoc_c, pure_bind_c] at h
    obtain ⟨hmin, hJc⟩ := depositCore_success (u := withJ (updateAccountingState sdParent s strat tok) e1 c1 r1)
      (tr := tr) (href_of_keep href (hk.trans (keep_withJ _ e1 c1 r1))) hw1
      (fun e => htr (hthis.symm.trans e)) h
    rw [depositCore_withJ] at hJc
    have hsnd : (withJ (updateAccountingState sdParent s strat tok) e1 c1 r1).sender = s.sender := hk.sender_eq
    rw [hsnd] at hmin hJc
    simp only [depositMinted_withJ] at hmin
    unfold depositReturn depositState
    rw [if_neg hz, if_neg hz]
    exact ⟨hmin, hJc.of_withJ⟩

end ParetoCreditVault.Audit.Verity.Source.Steps
