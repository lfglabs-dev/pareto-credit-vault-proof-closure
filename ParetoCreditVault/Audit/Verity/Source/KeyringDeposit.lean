import ParetoCreditVault.Audit.Verity.Source.KeyringHelpers
import ParetoCreditVault.Audit.Verity.Source.Steps.EpochDepositEntry

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

namespace ParetoCreditVault.Audit.Verity.Source.Keyring
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Common.Exec

theorem epochDeposit_success (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts) {strat tok aa bb tr : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (htr : s.thisAddress ≠ tr)
    (h : Cdo.IdleCDOEpochVariantKeyring._deposit (context base allowed fails) amount tr s = .success v t) :
    (s.readAddrSlot keyringSlot = zeroAddress ∨
      allowed (s.readSlot Cdo.IdleCDOEpochVariantKeyring.keyringPolicyId.slot).val s.sender = true) ∧
    s.readSlot pausedSlot = 0 ∧ v = epochDepositReturn s strat tok tr amount ∧
      Jrnl (epochDepositState s strat tok tr amount) t := by
  let ctx := context base allowed fails
  have href := context_refines href allowed fails
  unfold Cdo.IdleCDOEpochVariantKeyring._deposit at h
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
    exact (by simpa [Cdo.IdleCDOEpochVariantKeyring._paused, IdleCDOEpochVariant._paused] using h' : s.readSlot IdleCDOEpochVariant._paused.slot = 0)
  peel snd s2 hsnd
  obtain ⟨rfl, hs3⟩ := msgSender_inv hsnd
  obtain rfl := hs3.symm
  gaddrK kr hkr
  by_cases hz : kr = zeroAddress
  on_goal 1 =>
    subst hz
    rw [if_pos (by simp)] at h
    peelu
    let cg := s.calls
    let rg := s.returndata
    have hallowed : s.readAddrSlot keyringSlot = zeroAddress ∨
        allowed (s.readSlot Cdo.IdleCDOEpochVariantKeyring.keyringPolicyId.slot).val s.sender = true :=
      Or.inl hkr.symm
  on_goal 2 =>
    rw [if_neg (by simpa using hz)] at h
    ggetK policy hpolicy
    peel al sa hcall
    obtain ⟨hanswer, hframe⟩ := credential_success base allowed fails kr policy s.sender hcall
    obtain ⟨cg, rg, rfl⟩ := hframe
    have ht : al = true := by
      cases he : al
      · rw [he, if_neg (by decide)] at h
        peel err se herr
        exact absurd herr revertCustomError_not_success
      · rfl
    rw [ht, if_pos rfl] at h
    peelu
    have hallowed : s.readAddrSlot keyringSlot = zeroAddress ∨
        allowed (s.readSlot Cdo.IdleCDOEpochVariantKeyring.keyringPolicyId.slot).val s.sender = true := by
      right
      simpa [← hpolicy, ht] using hanswer.symm
  all_goals
    refine ⟨hallowed, ?_⟩
    gaddrK fr hfr
    gaddrK tk htk
    have e : tk = tok := htk.trans hw.tok_eq
    obtain rfl := e.symm
    peel donated s3 hdon
    obtain ⟨hdv, c1, r1, rfl⟩ := accounting_tokenBalance_value (s := withCallsRd s cg rg) href hw.ne_tok hdon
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
      have hsndU : (withJ (epochPrelude s strat tok) e2' c2 r2).sender = s.sender := by
        rw [withJ_sender]
        exact hkU.sender_eq
      have hthisU : (withJ (epochPrelude s strat tok) e2' c2 r2).thisAddress = s.thisAddress := by
        rw [withJ_thisAddress]
        exact hkU.this_eq
      rw [show IdleCDOEpochVariantKeyring._depositInStrategy = IdleCDOEpochVariant._depositInStrategy from rfl] at h
      simp only [shared_balance, shared_transferFrom, shared_mint, shared_ratio, shared_split,
        shared_strategyDeposit, shared_strategySlot, IdleCDOEpochVariant._depositInStrategy,
        bind_assoc_c, pure_bind_c] at h
      obtain ⟨hmin, hJc⟩ := epochDepositTail_success (ctx := ctx) (tr := tr) (tk := tok) (snd := s.sender)
        hrefU hwU (fun e => htr (hthisU.symm.trans e)) hsndU.symm hwU.tok_eq.symm h
      rw [depositCore_withJ] at hJc
      rw [hsndU] at hmin hJc
      simp only [depositMinted_withJ] at hmin
      refine ⟨hp0, ?_, ?_⟩
      · unfold epochDepositReturn; rw [if_neg hz]; exact hmin
      · unfold epochDepositState; rw [if_neg hz]; exact hJc.of_withJ


theorem epochDepositAA_success (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts) {strat tok aa bb : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : Cdo.IdleCDOEpochVariantKeyring.depositAA (context base allowed fails) amount s = .success v t) :
    (s.readAddrSlot keyringSlot = zeroAddress ∨
      allowed (s.readSlot Cdo.IdleCDOEpochVariantKeyring.keyringPolicyId.slot).val s.sender = true) ∧
    s.readSlot pausedSlot = 0 ∧ v = epochDepositReturn s strat tok aa amount ∧
      Jrnl (epochDepositState s strat tok aa amount) t := by
  unfold Cdo.IdleCDOEpochVariantKeyring.depositAA at h
  peel a s1 ha
  obtain ⟨ha', hs1⟩ := getStorageAddr_inv ha
  obtain rfl := hs1.symm
  peel m sm hm
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  have e : a = aa := ha'.trans hw.aa_eq
  subst e
  exact epochDeposit_success base allowed fails href hw hw.ne_aa hm


theorem epochDepositBB_success (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts) {strat tok aa bb : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : Cdo.IdleCDOEpochVariantKeyring.depositBB (context base allowed fails) amount s = .success v t) :
    (s.readAddrSlot keyringSlot = zeroAddress ∨
      allowed (s.readSlot Cdo.IdleCDOEpochVariantKeyring.keyringPolicyId.slot).val s.sender = true) ∧
    s.readSlot IdleCDOEpochVariant.isBBDepositEnabled.slot ≠ 0 ∧ s.readSlot pausedSlot = 0 ∧
      v = epochDepositReturn s strat tok bb amount ∧ Jrnl (epochDepositState s strat tok bb amount) t := by
  unfold Cdo.IdleCDOEpochVariantKeyring.depositBB at h
  peel en s1 hen
  obtain ⟨hen', hs1⟩ := getStorage_inv hen
  obtain rfl := hs1.symm
  peel _c s2 hc
  unfold Cdo.IdleCDOEpochVariantKeyring._checkNotAuthorized at hc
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
  obtain ⟨hallowed, hsummary⟩ := epochDeposit_success base allowed fails href hw hw.ne_bb hm
  refine ⟨hallowed, ?_, hsummary⟩
  intro h0
  apply hne
  rw [hen']
  have h0' : s.readSlot Cdo.IdleCDOEpochVariantKeyring.isBBDepositEnabled.slot = 0 := by
    simpa only [Cdo.IdleCDOEpochVariantKeyring.isBBDepositEnabled, IdleCDOEpochVariant.isBBDepositEnabled] using h0
  rw [h0']
  rfl


/-- The old keyring-zero shape is an immediate corollary on the oracle model. -/
theorem epochDeposit_zero (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts) {strat tok aa bb tr : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (htr : s.thisAddress ≠ tr) (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : Cdo.IdleCDOEpochVariantKeyring._deposit (context base allowed fails) amount tr s = .success v t) :
    s.readSlot pausedSlot = 0 ∧ v = epochDepositReturn s strat tok tr amount ∧
      Jrnl (epochDepositState s strat tok tr amount) t :=
  (epochDeposit_success base allowed fails href hw htr h).2

/-- All pre-existing deposit storage frames are unchanged for every oracle. -/
theorem epochDeposit_frame (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts) {strat tok aa bb tr : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (htr : s.thisAddress ≠ tr)
    (h : Cdo.IdleCDOEpochVariantKeyring._deposit (context base allowed fails) amount tr s = .success v t) :
    ∀ k, ¬ OwnAlias s.thisAddress.toNat k → WfKey k → ¬ EpochDepositW s strat tok tr k →
      t.storageWords k = s.storageWords k := by
  intro k hk hwf hn
  rw [(epochDeposit_success base allowed fails href hw htr h).2.2.2.sw]
  exact epochDepositState_frame amount hw htr k hk hwf hn

theorem epochDepositAA_success_zero (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts) {strat tok aa bb : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : Cdo.IdleCDOEpochVariantKeyring.depositAA (context base allowed fails) amount s = .success v t) :
    s.readSlot pausedSlot = 0 ∧ v = epochDepositReturn s strat tok aa amount ∧
      Jrnl (epochDepositState s strat tok aa amount) t :=
  (epochDepositAA_success base allowed fails href hw h).2

theorem epochDepositBB_success_zero (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts) {strat tok aa bb : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : Cdo.IdleCDOEpochVariantKeyring.depositBB (context base allowed fails) amount s = .success v t) :
    s.readSlot IdleCDOEpochVariant.isBBDepositEnabled.slot ≠ 0 ∧ s.readSlot pausedSlot = 0 ∧
      v = epochDepositReturn s strat tok bb amount ∧ Jrnl (epochDepositState s strat tok bb amount) t :=
  (epochDepositBB_success base allowed fails href hw h).2

theorem epochDepositAA_frame (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts) {strat tok aa bb : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : Cdo.IdleCDOEpochVariantKeyring.depositAA (context base allowed fails) amount s = .success v t) :
    ∀ k, ¬ OwnAlias s.thisAddress.toNat k → WfKey k → ¬ EpochDepositW s strat tok aa k →
      t.storageWords k = s.storageWords k := by
  intro k hk hwf hn
  rw [(epochDepositAA_success base allowed fails href hw h).2.2.2.sw]
  exact epochDepositState_frame amount hw hw.ne_aa k hk hwf hn

theorem epochDepositBB_frame (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts) {strat tok aa bb : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : Cdo.IdleCDOEpochVariantKeyring.depositBB (context base allowed fails) amount s = .success v t) :
    ∀ k, ¬ OwnAlias s.thisAddress.toNat k → WfKey k → ¬ EpochDepositW s strat tok bb k →
      t.storageWords k = s.storageWords k := by
  intro k hk hwf hn
  rw [(epochDepositBB_success base allowed fails href hw h).2.2.2.2.sw]
  exact epochDepositState_frame amount hw hw.ne_bb k hk hwf hn

end ParetoCreditVault.Audit.Verity.Source.Keyring
