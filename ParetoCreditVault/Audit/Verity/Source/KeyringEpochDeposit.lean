import ParetoCreditVault.Audit.Verity.Source.KeyringGate
import ParetoCreditVault.Audit.Verity.Source.Steps.EpochDepositFrame
import ParetoCreditVault.Audit.Verity.Source.Steps.EpochRequest

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace ParetoCreditVault.Audit.Verity.Source.Keyring
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Common.Exec

theorem depositDuringEpoch_success (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts) {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : Cdo.IdleCDOEpochVariantKeyring.depositDuringEpoch (context base allowed fails) amount tr s = .success v t) :
    (s.readAddrSlot keyringSlot = zeroAddress ∨
      allowed (s.readSlot Cdo.IdleCDOEpochVariantKeyring.keyringPolicyId.slot).val s.sender = true) ∧
    (tr = aa ∨ tr = bb) ∧ ddGateBad s tr = false ∧ (amount ≠ 0 → supplyAt s tr ≠ 0) ∧
    v = ddReturn s strat tok tr amount ∧ Jrnl (ddState s strat tok tr amount) t := by
  let ctx := context base allowed fails
  have href := context_refines href allowed fails
  unfold Cdo.IdleCDOEpochVariantKeyring.depositDuringEpoch at h
  peel _c1 s1 hc1
  obtain ⟨htr0, hs1⟩ := checkTranche_success hc1
  obtain rfl := hs1.symm
  have htr : tr = aa ∨ tr = bb := by
    rcases htr0 with e | e
    · exact Or.inl (e.trans hw.aa_eq)
    · exact Or.inr (e.trans hw.bb_eq)
  have hne_tr : s.thisAddress ≠ tr := by
    rcases htr with e | e
    · rw [e]; exact hw.ne_aa
    · rw [e]; exact hw.ne_bb
  gaddrK bbT hbb
  ggetK e1 h1
  ggetK e2 h2
  ggetK e3 h3
  ggetK e4 h4
  ggetK e5 h5
  ggetK e6 h6
  peel now s2 hnow
  obtain ⟨hnowv, hs2⟩ := ParetoCreditVault.Audit.Common.Exec.blockTimestamp_inv hnow
  obtain rfl := hs2.symm
  ggetK eed heed
  peel _g s3 hg
  obtain ⟨hgb, hs3⟩ := checkNotAllowed_success hg
  obtain rfl := hs3.symm
  have hgate : ddGateBad s tr = false := by
    unfold ddGateBad
    rw [hnowv, heed, h1, h2, h3, h4, h5, h6, hbb] at hgb
    exact hgb
  peel snd s4 hsnd
  obtain ⟨rfl, hs4⟩ := msgSender_inv hsnd
  obtain rfl := hs4.symm
  peel al s5 hal
  obtain ⟨ha, hf⟩ := wallet_success base allowed fails s.sender hal
  obtain ⟨cg, rg, rfl⟩ := hf
  have ht : al = true := by
    cases he : al
    · rw [he, if_neg (by decide)] at h
      peel err se herr
      exact absurd herr revertCustomError_not_success
    · rfl
  have hallowed : s.readAddrSlot keyringSlot = zeroAddress ∨
      allowed (s.readSlot Cdo.IdleCDOEpochVariantKeyring.keyringPolicyId.slot).val s.sender = true := by
    by_cases hk : s.readAddrSlot keyringSlot = zeroAddress
    · exact Or.inl hk
    · right
      have hk' : s.readAddrSlot Cdo.IdleCDOEpochVariantKeyring.keyring.slot ≠ zeroAddress := by
        simpa only [keyringSlot, Cdo.IdleCDOEpochVariantKeyring.keyring, IdleCDOEpochVariant.keyring] using hk
      rw [if_neg hk'] at ha
      exact ha.symm.trans ht
  rw [ht, if_pos rfl] at h
  simp only [pure_bind_c] at h
  refine ⟨hallowed, ?_⟩
  by_cases hz : (amount == 0) = true
  · rw [if_pos hz] at h
    obtain ⟨hv, ht⟩ := pure_success.mp h
    subst hv
    refine ⟨htr, hgate, fun hne => absurd hz (by simpa using hne), ?_, ?_⟩
    · unfold ddReturn; rw [if_pos hz]
    · unfold ddState; rw [if_pos hz]; rw [← ht]; exact jrnl_withJ _ _ _ _
  · rw [if_neg hz] at h
    peel ts s6 hts
    obtain ⟨htsv, hts6⟩ := trancheSupply_inv hts
    change ts = supplyAt s tr at htsv
    obtain ⟨c0, r0, rfl⟩ := frame_withJ hts6
    peel _n s7 hn
    obtain ⟨hnb, hns⟩ := checkNotAllowed_success hn
    obtain rfl := hns.symm
    peel _sk s8 hskim
    have hJs := skim_success (href_of_keep href (keep_withJ s s.events c0 r0)) (hw.withJ') hskim
    rw [skimState_withJ] at hJs
    obtain ⟨e0, c0', r0', rfl⟩ := hJs.of_withJ.exists'
    have hAB : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat := fun e =>
      hw.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hw.tok_eq)))
    have hkS : AddrKeep s (skimState s tok) := keep_underlyingsTo s _ _ hAB
    have hwS := (hw.of_keep hkS).withJ' (e := e0) (c := c0') (r := r0')
    have hrefS := href_of_keep href (hkS.trans (keep_withJ _ e0 c0' r0'))
    peel _gd s9 hgd
    obtain ⟨e1, c1, r1, rfl⟩ := (frame_jrnl (guarded_frame hrefS hwS hgd)).of_withJ.exists'
    have hwS1 := (hw.of_keep hkS).withJ' (e := e1) (c := c1) (r := r1)
    have hrefS1 := href_of_keep href (hkS.trans (keep_withJ _ e1 c1 r1))
    peel acc s10 hacc
    obtain ⟨-, -, hJu⟩ := epochUpdateAccounting_success (cdo := s.thisAddress) href hwS1.ne_strat hwS1.ne_tok
      hwS1.strat_ne_tok hwS1.stratTok_eq hwS1.tok_eq hacc
    rw [updateAccountingState_withJ sdEpoch sdEpoch_withJ] at hJu
    have hJu' : Jrnl (epochPrelude s strat tok) s10 := hJu.of_withJ
    obtain ⟨e2, c2, r2, rfl⟩ := hJu'.exists'
    have hkU : AddrKeep s (epochPrelude s strat tok) := epochPrelude_keep hw
    have hwU := (hw.of_keep hkU).withJ' (e := e2) (c := c2) (r := r2)
    peel slf s11 hslf
    obtain ⟨hslfv, hs11⟩ := contractAddress_inv hslf
    obtain rfl := hs11.symm
    rw [withJ_thisAddress] at hslfv
    subst hslfv
    peel _tf s12 htf
    have hJ1 := transferUnderlyingsFrom_success (ctx := ctx)
      (fun e => hwU.ne_tok (e.trans hwU.tok_eq)) htf
    rw [underlyingsFromState_withJ] at hJ1
    obtain ⟨e3, c3, r3, rfl⟩ := hJ1.of_withJ.exists'
    have hwU0 := hw.of_keep hkU
    have hABU : (epochPrelude s strat tok).thisAddress.toNat ≠
        ((epochPrelude s strat tok).readAddrSlot tokenAddrSlot).toNat := fun e =>
      hwU0.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hwU0.tok_eq)))
    have hk1 := hkU.trans (keep_underlyingsFrom (epochPrelude s strat tok) s.sender
      (epochPrelude s strat tok).thisAddress amount hABU)
    have hwX := (hw.of_keep hk1).withJ' (e := e3) (c := c3) (r := r3)
    have hrefX := href_of_keep href (hk1.trans (keep_withJ _ e3 c3 r3))
    have hthisX : (withJ (underlyingsFromState (epochPrelude s strat tok) s.sender
        (epochPrelude s strat tok).thisAddress amount) e3 c3 r3).thisAddress = s.thisAddress := hk1.this_eq
    have hsndX : s.sender = (withJ (underlyingsFromState (epochPrelude s strat tok) s.sender
        (epochPrelude s strat tok).thisAddress amount) e3 c3 r3).sender := hk1.sender_eq.symm
    obtain ⟨hmv, hJt⟩ := ddTail_success (ctx := ctx) (tr := tr) (amount := amount) (now := now) (ts := ts)
      (snd := s.sender) hrefX hwX (by rw [hthisX]; exact hne_tr) hsndX h
    rw [ddMinted_withJ] at hmv
    rw [ddTailState_withJ] at hJt
    refine ⟨htr, hgate, fun _ => ?_, ?_, ?_⟩
    · rw [← htsv]
      intro h0
      rw [h0] at hnb
      exact absurd hnb (by decide)
    · unfold ddReturn; rw [if_neg hz, ← hnowv, ← htsv]; exact hmv
    · unfold ddState; rw [if_neg hz, ← hnowv, ← htsv]; exact hJt.of_withJ

theorem depositDuringEpoch_success_zero (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts) {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : Cdo.IdleCDOEpochVariantKeyring.depositDuringEpoch (context base allowed fails) amount tr s = .success v t) :
    (tr = aa ∨ tr = bb) ∧ ddGateBad s tr = false ∧ (amount ≠ 0 → supplyAt s tr ≠ 0) ∧
    v = ddReturn s strat tok tr amount ∧ Jrnl (ddState s strat tok tr amount) t :=
  (depositDuringEpoch_success base allowed fails href hw h).2

theorem depositDuringEpoch_frame (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts) {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto base s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : Cdo.IdleCDOEpochVariantKeyring.depositDuringEpoch (context base allowed fails) amount tr s = .success v t) :
    ∀ k, ¬ OwnAlias s.thisAddress.toNat k → WfKey k → ¬ DdW s strat tok tr k →
      t.storageWords k = s.storageWords k := by
  intro k hk hwf hn
  obtain ⟨-, htr, -, -, -, hJ⟩ := depositDuringEpoch_success base allowed fails href hw h
  have hne : s.thisAddress ≠ tr := by
    rcases htr with e | e
    · rw [e]; exact hw.ne_aa
    · rw [e]; exact hw.ne_bb
  rw [hJ.sw]
  exact ddState_frame amount hw hne k hk hwf hn

end ParetoCreditVault.Audit.Verity.Source.Keyring
