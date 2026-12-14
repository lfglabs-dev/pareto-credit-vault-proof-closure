import ParetoCreditVault.Audit.Verity.Source.Steps.Projections

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-!
`Steps.epochDeposit_success` and `Steps.epochDepositAA_success` / `epochDepositBB_success` (with
frames): the deployed `IdleCDOEpochVariant._deposit` (source L644-650: the keyring check, the
skim of donated assets and the inlined `super._deposit`) and the entry points `depositAA` /
`depositBB` that call it.
-/
namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo

/-- The tail of the epoch `_deposit` after the accounting step: the parent's `depositCore` run, with
the token address and the sender already read. -/
theorem epochDepositTail_success {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amount : Uint256} {u t : ContractState} {v : Uint256} {tk snd : Address}
    (href : RefinesPareto ctx u.thisAddress strat tok) (hw : CdoWired strat tok aa bb u)
    (htr : u.thisAddress ≠ tr) (hsnd : snd = u.sender) (htk : tk = u.readAddrSlot IdleCDOEpochVariant.token.slot)
    (h : (do
      let _preBal ← IdleCDOEpochVariant._contractTokenBalance ctx tk
      let self ← contractAddress
      IdleCDOEpochVariant._transferUnderlyingsFrom ctx snd self amount
      let _postBal ← IdleCDOEpochVariant._contractTokenBalance ctx tk
      let received ← Stdlib.Math.subPanic _postBal _preBal
      let _minted ← IdleCDOEpochVariant._mintSharesAtCurrPrice ctx received snd tr
      let ratio ← IdleCDOEpochVariant._getAARatio ctx true
      IdleCDOEpochVariant._updateSplitRatio ratio
      let _strategy ← getStorageAddr IdleCDOEpochVariant.strategy
      let _ ← IdleCDOEpochVariant._strategyDeposit ctx _strategy amount
      Pure.pure _minted : Contract Uint256) u = .success v t) :
    v = depositMinted u tok tr u.sender amount ∧ Jrnl (depositCore u strat tok tr u.sender amount) t := by
  have e1 : tk = tok := htk.trans hw.tok_eq
  obtain rfl := e1.symm
  subst hsnd
  peel pre s2 hpre
  obtain ⟨hprev, c1, r1, rfl⟩ := accounting_tokenBalance_value href hw.ne_tok hpre
  peel slf s4 hslf
  obtain ⟨rfl, hs4⟩ := contractAddress_inv hslf
  obtain rfl := hs4.symm
  peel _t s5 htf
  have hJ1 := transferUnderlyingsFrom_success (ctx := ctx) (s := withCallsRd u c1 r1) (fun e => hw.ne_tok (e.trans hw.tok_eq)) htf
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
  obtain ⟨hmv, hJ2⟩ := mintSharesAtCurrPrice_success (ctx := ctx)
    (s := withCallsRd (withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2) c3 r3)
    (fun e => htr (hthis1.symm.trans e)) hmint
  simp only [withCallsRd_withJ, mintAtPriceState_withJ] at hJ2
  obtain ⟨e3, c4, r4, rfl⟩ := hJ2.of_withJ.exists'
  peel ratio s8 hratio
  obtain ⟨hratv, c5, r5, rfl⟩ := getAARatio_instant_value (ctx := ctx) hratio
  peel _u s9 hsplit
  have hJ3 := updateSplitRatio_success hsplit
  simp only [withCallsRd_withJ, updateSplitState_withJ] at hJ3
  obtain ⟨e4, c6, r6, rfl⟩ := hJ3.of_withJ.exists'
  peel stt s10 hstt
  obtain ⟨hstt', hs10⟩ := getStorageAddr_inv hstt
  obtain rfl := hs10.symm
  have htrn : (underlyingsFromState u u.sender u.thisAddress amount).thisAddress.toNat ≠ tr.toNat := fun e =>
    htr (hk1.this_eq.symm.trans (Verity.Core.Address.toNat_injective _ _ e))
  have hk2 := hk1.trans (keep_mintAtPrice _ (depositReceived u tok u.sender amount) u.sender tr htrn)
  have hk3 := hk2.trans (keep_updateSplit _ (aaRatioInstant (mintAtPriceState (underlyingsFromState u u.sender u.thisAddress amount) (depositReceived u tok u.sender amount) u.sender tr)))
  have hrcv : rc = depositReceived u tok u.sender amount := by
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



/-- Explicit post-state of the deployed `IdleCDOEpochVariant._deposit`. -/
def epochDepositState (s : ContractState) (strat tok tr : Address) (amount : Uint256) : ContractState :=
  if amount == 0 then skimState s tok
  else depositCore (epochPrelude s strat tok) strat tok tr s.sender amount

/-- Shares returned by the deployed `_deposit`. -/
def epochDepositReturn (s : ContractState) (strat tok tr : Address) (amount : Uint256) : Uint256 :=
  if amount == 0 then 0 else depositMinted (epochPrelude s strat tok) tok tr s.sender amount

theorem epochDeposit_success {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (htr : s.thisAddress ≠ tr) (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant._deposit ctx amount tr s = .success v t) :
    s.readSlot pausedSlot = 0 ∧ v = epochDepositReturn s strat tok tr amount ∧
      Jrnl (epochDepositState s strat tok tr amount) t := by
  unfold IdleCDOEpochVariant._deposit at h
  rw [if_pos rfl] at h
  peel p sp hp
  obtain ⟨hpv, hs⟩ := getStorage_inv hp
  obtain rfl := hs.symm
  peel _r sr hr
  obtain ⟨hreq, hs2⟩ := require_inv hr
  obtain rfl := hs2.symm
  clear hr hp
  dsimp only at h
  have hp0 : s.readSlot pausedSlot = 0 := by
    have h' := hreq
    rw [hpv] at h'
    exact (by simpa using h' : s.readSlot IdleCDOEpochVariant._paused.slot = 0)
  peel snd s2 hsnd
  obtain ⟨rfl, hs3⟩ := msgSender_inv hsnd
  obtain rfl := hs3.symm
  gaddrK kr hkr
  have hkr' : kr = zeroAddress := hkr.trans hkey
  subst hkr'
  rw [if_pos (by simp)] at h
  peelu
  gaddrK fr hfr
  gaddrK tk htk
  have e : tk = tok := htk.trans hw.tok_eq
  obtain rfl := e.symm
  peel donated s3 hdon
  obtain ⟨hdv, c1, r1, rfl⟩ := accounting_tokenBalance_value href hw.ne_tok hdon
  peel _t s4 htu
  have hx := transferUnderlyings_success (ctx := ctx) (s := withCallsRd s c1 r1) (dst := fr) (amount := donated)
    (fun e => hw.ne_tok (e.trans hw.tok_eq)) htu
  have e2 : withCallsRd s c1 r1 = withJ s s.events c1 r1 := rfl
  rw [e2, underlyingsToState_withJ] at hx
  have hsk : Jrnl (skimState s tok) s4 := by
    subst hfr hdv
    exact hx.of_withJ
  obtain ⟨e0, c0, r0, rfl⟩ := hsk.exists'
  have hAB : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat := fun e =>
    hw.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hw.tok_eq)))
  have hkS : AddrKeep s (skimState s tok) := keep_underlyingsTo s _ _ hAB
  have hwS := (hw.of_keep hkS).withJ' (e := e0) (c := c0) (r := r0)
  have hrefS := href_of_keep href (hkS.trans (keep_withJ _ e0 c0 r0))
  by_cases hz : (amount == 0) = true
  · rw [if_pos hz] at h
    obtain ⟨hv, ht⟩ := pure_success.mp h
    subst hv
    refine ⟨hp0, ?_, ?_⟩
    · unfold epochDepositReturn; rw [if_pos hz]
    · unfold epochDepositState; rw [if_pos hz, ← ht]; exact jrnl_withJ _ _ _ _
  · rw [if_neg hz] at h
    peelu
    peel _gd s9 hgd
    obtain ⟨e1, c1', r1', rfl⟩ := (frame_jrnl (guarded_frame hrefS hwS hgd)).of_withJ.exists'
    have hwS1 := (hw.of_keep hkS).withJ' (e := e1) (c := c1') (r := r1')
    have hrefS1 := href_of_keep href (hkS.trans (keep_withJ _ e1 c1' r1'))
    peel acc s10 hacc
    obtain ⟨-, -, hJu⟩ := epochUpdateAccounting_success (cdo := s.thisAddress) href hwS1.ne_strat hwS1.ne_tok
      hwS1.strat_ne_tok hwS1.stratTok_eq hwS1.tok_eq hacc
    rw [updateAccountingState_withJ sdEpoch sdEpoch_withJ] at hJu
    have hJu' : Jrnl (epochPrelude s strat tok) s10 := hJu.of_withJ
    obtain ⟨e2', c2, r2, rfl⟩ := hJu'.exists'
    have hkU : AddrKeep s (epochPrelude s strat tok) := epochPrelude_keep hw
    have hwU := (hw.of_keep hkU).withJ' (e := e2') (c := c2) (r := r2)
    have hrefU := href_of_keep href (hkU.trans (keep_withJ _ e2' c2 r2))
    have hsndU : (withJ (epochPrelude s strat tok) e2' c2 r2).sender = s.sender := hkU.sender_eq
    have hthisU : (withJ (epochPrelude s strat tok) e2' c2 r2).thisAddress = s.thisAddress := hkU.this_eq
    simp only [IdleCDOEpochVariant._depositInStrategy, bind_assoc_c, pure_bind_c] at h
    obtain ⟨hmin, hJc⟩ := epochDepositTail_success (ctx := ctx) (tr := tr) (tk := tok) (snd := s.sender)
      hrefU hwU (fun e => htr (hthisU.symm.trans e)) hsndU.symm hwU.tok_eq.symm h
    rw [depositCore_withJ] at hJc
    rw [hsndU] at hmin hJc
    simp only [depositMinted_withJ] at hmin
    refine ⟨hp0, ?_, ?_⟩
    · unfold epochDepositReturn; rw [if_neg hz]; exact hmin
    · unfold epochDepositState; rw [if_neg hz]; exact hJc.of_withJ

/-- Keys the deployed `_deposit` may change (own-world aliases excluded). -/
def EpochDepositW (s : ContractState) (strat tok tr : Address) (k : StorageKey) : Prop :=
  DepositW s strat tok tr k ∨ SkimW s tok k

theorem epochDepositState_frame {strat tok aa bb tr : Address} {s : ContractState} (amount : Uint256)
    (hw : CdoWired strat tok aa bb s) (htr : s.thisAddress ≠ tr) (k : StorageKey)
    (hk : ¬ OwnAlias s.thisAddress.toNat k) (hwf : WfKey k) (hn : ¬ EpochDepositW s strat tok tr k) :
    (epochDepositState s strat tok tr amount).storageWords k = s.storageWords k := by
  simp only [EpochDepositW, DepositW, not_or] at hn
  obtain ⟨⟨hA, hSp, hT1, hT2, hT3, hT4, hT5, hR1, hR2, hR3, hS1, hS2, hS3, hS4⟩, hSk⟩ := hn
  have hSk' := hSk
  unfold epochDepositState
  split
  · unfold skimState
    refine underlyingsTo_frame s _ _ k hk hwf ?_
    have htk : s.readAddrSlot tokenAddrSlot = tok := hw.tok_eq
    rw [htk]
    simp only [SkimW, not_or] at hSk
    exact fun he => he.elim hSk.1 hSk.2
  · have hkU := epochPrelude_keep hw
    have hthis : (epochPrelude s strat tok).thisAddress = s.thisAddress := hkU.this_eq
    have hsend : (epochPrelude s strat tok).sender = s.sender := hkU.sender_eq
    have hwU := hw.of_keep hkU
    have hpre := prelude_frame hw k hk hwf hA hSk'
    have hkU' : ¬ OwnAlias (epochPrelude s strat tok).thisAddress.toNat k := by rw [hthis]; exact hk
    rw [← hsend]
    rw [depositCore_relU amount hwU (by rw [hthis]; exact htr) k hkU' hwf ?_]
    · exact hpre
    · simp only [DepositCoreW, not_or]
      have hA3 : k ≠ .slot lastNAVAASlot := fun he => hA (by simp [AccW, he])
      have hA4 : k ≠ .slot lastNAVBBSlot := fun he => hA (by simp [AccW, he])
      rw [hsend, hthis]
      exact ⟨hA3, hA4, hSp, hT1, hT2, hT3, hT4, hT5, hR1, hR2, hR3, hS1, hS2, hS3, hS4⟩

theorem epochDeposit_frame {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (htr : s.thisAddress ≠ tr) (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant._deposit ctx amount tr s = .success v t) :
    ∀ k, ¬ OwnAlias s.thisAddress.toNat k → WfKey k → ¬ EpochDepositW s strat tok tr k →
      t.storageWords k = s.storageWords k := by
  intro k hk hwf hn
  rw [(epochDeposit_success href hw htr hkey h).2.2.sw]
  exact epochDepositState_frame amount hw htr k hk hwf hn

/-- The deployed `depositAA` (source L99-101, over the epoch `_deposit`). -/
theorem epochDepositAA_success {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) :
    s.readSlot pausedSlot = 0 ∧ v = epochDepositReturn s strat tok aa amount ∧
      Jrnl (epochDepositState s strat tok aa amount) t := by
  unfold IdleCDOEpochVariant.depositAA at h
  peel a s1 ha
  obtain ⟨ha', hs1⟩ := getStorageAddr_inv ha
  obtain rfl := hs1.symm
  peel m sm hm
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  have e : a = aa := ha'.trans hw.aa_eq
  subst e
  exact epochDeposit_success href hw hw.ne_aa hkey hm

theorem epochDepositAA_frame {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) :
    ∀ k, ¬ OwnAlias s.thisAddress.toNat k → WfKey k → ¬ EpochDepositW s strat tok aa k →
      t.storageWords k = s.storageWords k := by
  intro k hk hwf hn
  rw [(epochDepositAA_success href hw hkey h).2.2.sw]
  exact epochDepositState_frame amount hw hw.ne_aa k hk hwf hn

/-- The deployed `depositBB` (source L107-110, over the epoch `_deposit`). -/
theorem epochDepositBB_success {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) :
    s.readSlot IdleCDOEpochVariant.isBBDepositEnabled.slot ≠ 0 ∧ s.readSlot pausedSlot = 0 ∧
      v = epochDepositReturn s strat tok bb amount ∧ Jrnl (epochDepositState s strat tok bb amount) t := by
  unfold IdleCDOEpochVariant.depositBB at h
  peel en s1 hen
  obtain ⟨hen', hs1⟩ := getStorage_inv hen
  obtain rfl := hs1.symm
  peel _c s2 hc
  unfold IdleCDOEpochVariant._checkNotAuthorized at hc
  have hne : ¬ (en == 0) = true := by
    intro hz
    rw [if_pos hz] at hc
    exact revertCustomError_not_success hc
  rw [if_neg hne] at hc
  obtain ⟨-, rfl⟩ := pure_success.mp hc
  peel b s3 hb
  obtain ⟨hb', hs3⟩ := getStorageAddr_inv hb
  obtain rfl := hs3.symm
  peel m sm hm
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  have e : b = bb := hb'.trans hw.bb_eq
  subst e
  refine ⟨?_, epochDeposit_success href hw hw.ne_bb hkey hm⟩
  intro h0
  apply hne
  rw [hen', h0]
  rfl

theorem epochDepositBB_frame {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) :
    ∀ k, ¬ OwnAlias s.thisAddress.toNat k → WfKey k → ¬ EpochDepositW s strat tok bb k →
      t.storageWords k = s.storageWords k := by
  intro k hk hwf hn
  rw [(epochDepositBB_success href hw hkey h).2.2.2.sw]
  exact epochDepositState_frame amount hw hw.ne_bb k hk hwf hn

/-! ### Non-vacuity of the deployed deposit entry points -/

section Witnesses
open ParetoCreditVault.Audit.Verity.Source.Steps.Witness

def epochDepAACheck : Bool := okB ((IdleCDOEpochVariant.depositAA ctx 1000000).run cdoBase)
theorem epochDepAACheck_true : epochDepAACheck = true := by decide +kernel

/-- Non-vacuity of `epochDepositAA_success`. -/
theorem epochDepositAA_witness :
    ∃ v t, IdleCDOEpochVariant.depositAA ctx 1000000 cdoBase = .success v t ∧
      RefinesPareto ctx cdoBase.thisAddress strat tok ∧ CdoWired strat tok aa bb cdoBase ∧
      cdoBase.readAddrSlot keyringSlot = zeroAddress := by
  obtain ⟨v, t, h⟩ := ok_of_okB epochDepAACheck_true
  exact ⟨v, t, run_success_iff.mp h, pareto_refines cdo strat tok, cdoBase_wired, by decide +kernel⟩

def epochDepBBCheck : Bool := okB ((IdleCDOEpochVariant.depositBB ctx 1000000).run cdoBase)
theorem epochDepBBCheck_true : epochDepBBCheck = true := by decide +kernel

/-- Non-vacuity of `epochDepositBB_success`. -/
theorem epochDepositBB_witness :
    ∃ v t, IdleCDOEpochVariant.depositBB ctx 1000000 cdoBase = .success v t ∧
      RefinesPareto ctx cdoBase.thisAddress strat tok ∧ CdoWired strat tok aa bb cdoBase ∧
      cdoBase.readAddrSlot keyringSlot = zeroAddress := by
  obtain ⟨v, t, h⟩ := ok_of_okB epochDepBBCheck_true
  exact ⟨v, t, run_success_iff.mp h, pareto_refines cdo strat tok, cdoBase_wired, by decide +kernel⟩

end Witnesses

end ParetoCreditVault.Audit.Verity.Source.Steps
