import ParetoCreditVault.Audit.Verity.Source.KeyringBridge
import ParetoCreditVault.Audit.Verity.Source.Steps.Projections

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace ParetoCreditVault.Audit.Verity.Source.KeyringBridge
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps

theorem cdo_requestWithdraw_expectedEpochInterest {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    t.readSlot expectedEpochInterestSlot = s.readSlot expectedEpochInterestSlot := by
  rw [readSlot_eq_sw, readSlot_eq_sw]
  refine Keyring.cdo_requestWithdraw_frame ctx allowed fails href hw h (.slot expectedEpochInterestSlot) (by simp [OwnAlias]) trivial ?_
  simp [RequestW, AccW, SkimW, BurnW, StratReqW]
  decide

theorem cdo_requestWithdraw_sw {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) (k : StorageKey) :
    t.storageWords k = (requestWithdrawState s strat tok tr amount).storageWords k := by
  rw [(KeyringBridge.cdo_requestWithdraw_success ctx allowed fails href hw h).2.2.2.1.sw]

theorem cdo_requestWithdraw_priceAA {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    t.readSlot priceAASlot =
      (if uaShutdown (skimState s tok) strat tok && uaNav (skimState s tok) strat tok == 0 then 0
       else (uaAA (skimState s tok) strat tok).1) := by
  rw [readSlot_eq_sw, KeyringBridge.cdo_requestWithdraw_sw allowed fails href hw h,
    requestWithdrawState_relU (tr := tr) amount hw (.slot priceAASlot) (by simp [OwnAlias]) (by simp [WfKey]) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by simp [BurnW]) (by simp [StratReqW]),
    ← readSlot_eq_sw]
  exact updateAccounting_priceAA sdEpoch (skimState s tok) strat tok

theorem cdo_requestWithdraw_priceBB {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    t.readSlot priceBBSlot = (uaBB (skimState s tok) strat tok).1 := by
  rw [readSlot_eq_sw, KeyringBridge.cdo_requestWithdraw_sw allowed fails href hw h,
    requestWithdrawState_relU (tr := tr) amount hw (.slot priceBBSlot) (by simp [OwnAlias]) (by simp [WfKey]) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by simp [BurnW]) (by simp [StratReqW]),
    ← readSlot_eq_sw]
  exact updateAccounting_priceBB sdEpoch (skimState s tok) strat tok

theorem cdo_requestWithdraw_unclaimedFees {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    t.readSlot unclaimedFeesSlot = uaUnclaimedFees (skimState s tok) strat tok := by
  rw [readSlot_eq_sw, KeyringBridge.cdo_requestWithdraw_sw allowed fails href hw h,
    requestWithdrawState_relU (tr := tr) amount hw (.slot unclaimedFeesSlot) (by simp [OwnAlias]) (by simp [WfKey]) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by simp [BurnW]) (by simp [StratReqW]),
    ← readSlot_eq_sw]
  exact updateAccounting_unclaimedFees sdEpoch (fun u => sdEpoch_unclaimedFees u) (skimState s tok) strat tok

theorem cdo_requestWithdraw_pendingWithdrawFees {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    t.readSlot pendingWithdrawFeesSlot =
      (if instantTaken (epochPrelude s strat tok) strat then s.readSlot pendingWithdrawFeesSlot
       else reqPendingFees (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr) := by
  have hkU := epochPrelude_keep hw
  have hthis : (epochPrelude s strat tok).thisAddress = s.thisAddress := hkU.this_eq
  have hsend : (epochPrelude s strat tok).sender = s.sender := hkU.sender_eq
  have hkU' : ¬ OwnAlias (epochPrelude s strat tok).thisAddress.toNat (.slot pendingWithdrawFeesSlot) := by
    simp [OwnAlias]
  have hpre : (epochPrelude s strat tok).storageWords (.slot pendingWithdrawFeesSlot) =
      s.storageWords (.slot pendingWithdrawFeesSlot) :=
    prelude_frame hw _ (by simp [OwnAlias]) (by simp [WfKey]) (by simp [AccW]; decide) (by simp [SkimW])
  rw [readSlot_eq_sw, KeyringBridge.cdo_requestWithdraw_sw allowed fails href hw h]
  unfold requestWithdrawState
  dsimp only
  split
  · rw [reqInstant_frame (tr := tr) _ _ _ _ hkU' (by simp [WfKey])
      (by simp [BurnW, StratReqW]; decide), hpre]
    rfl
  · rw [reqNormal_frame_pre (strat := strat) (tr := tr) _ _ _ _ hkU' (by simp [WfKey])
      (by simp [BurnW, StratReqW]; decide)]
    unfold reqPreState
    rw [ContractState.storageWords_writeSlot, if_neg (by simp; decide)]
    rw [ContractState.storageWords_writeSlot]
    simp

theorem cdo_requestWithdraw_adjustment {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    t.readSlot adjustmentSlot =
      (if instantTaken (epochPrelude s strat tok) strat then s.readSlot adjustmentSlot
       else reqAdjustment (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr) := by
  have hkU := epochPrelude_keep hw
  have hthis : (epochPrelude s strat tok).thisAddress = s.thisAddress := hkU.this_eq
  have hkU' : ¬ OwnAlias (epochPrelude s strat tok).thisAddress.toNat (.slot adjustmentSlot) := by
    simp [OwnAlias]
  have hpre : (epochPrelude s strat tok).storageWords (.slot adjustmentSlot) =
      s.storageWords (.slot adjustmentSlot) :=
    prelude_frame hw _ (by simp [OwnAlias]) (by simp [WfKey]) (by simp [AccW]; decide) (by simp [SkimW])
  rw [readSlot_eq_sw, KeyringBridge.cdo_requestWithdraw_sw allowed fails href hw h]
  unfold requestWithdrawState
  dsimp only
  split
  · rw [reqInstant_frame (tr := tr) _ _ _ _ hkU' (by simp [WfKey])
      (by simp [BurnW, StratReqW]; decide), hpre]
    rfl
  · rw [reqNormal_frame_pre (strat := strat) (tr := tr) _ _ _ _ hkU' (by simp [WfKey])
      (by simp [BurnW, StratReqW]; decide)]
    unfold reqPreState
    rw [ContractState.storageWords_writeSlot]
    simp

theorem cdo_requestWithdraw_lastNAVAA_U {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    t.readSlot lastNAVAASlot =
      (if tr == s.readAddrSlot aaTrancheSlot then
        EVM.Uint256.sub ((epochPrelude s strat tok).readSlot lastNAVAASlot)
          (reqUnderlyings (epochPrelude s strat tok) tr amount)
       else (epochPrelude s strat tok).readSlot lastNAVAASlot) := by
  have hkU := epochPrelude_keep hw
  have hthis : (epochPrelude s strat tok).thisAddress = s.thisAddress := hkU.this_eq
  have hne : s.thisAddress ≠ tr := by
    obtain ⟨htr, -⟩ := KeyringBridge.cdo_requestWithdraw_success ctx allowed fails href hw h
    rcases htr with e | e
    · rw [e]; exact hw.ne_aa
    · rw [e]; exact hw.ne_bb
  have hkU' : ∀ k, ¬ OwnAlias s.thisAddress.toNat k → ¬ OwnAlias (epochPrelude s strat tok).thisAddress.toNat k :=
    fun k hk => by rw [hthis]; exact hk
  have hSN : (reqHopState (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr).readSlot
      lastNAVAASlot = (epochPrelude s strat tok).readSlot lastNAVAASlot := by
    rw [readSlot_eq_sw, readSlot_eq_sw]
    exact reqHopState_sw _ _ _ _ _ (hkU' _ (by simp [OwnAlias])) (by simp [WfKey]) (by decide) (by decide)
      (by simp [StratReqW])
  have hSA : (reqHopState (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr).readAddrSlot
      aaTrancheSlot = s.readAddrSlot aaTrancheSlot := by
    have h1 := reqHopState_sw (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr
      (.addr aaTrancheSlot) (hkU' _ (by simp [OwnAlias])) (by simp [WfKey]) (by simp) (by simp)
      (by simp [StratReqW])
    have h2 := hkU.keys (.addr aaTrancheSlot) trivial
    show wordToAddress _ = wordToAddress _
    rw [h1, h2]
  rw [readSlot_eq_sw t, KeyringBridge.cdo_requestWithdraw_sw allowed fails href hw h, requestWithdrawState_eq_ops, ← readSlot_eq_sw,
    withdrawOps_lastNAVAA _ _ _ _ (by rw [reqHopState_thisAddress, hthis]; exact hne), hSN, hSA]

theorem cdo_requestWithdraw_lastNAVBB_U {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    t.readSlot lastNAVBBSlot =
      (if tr == s.readAddrSlot aaTrancheSlot then (epochPrelude s strat tok).readSlot lastNAVBBSlot
       else EVM.Uint256.sub ((epochPrelude s strat tok).readSlot lastNAVBBSlot)
          (reqUnderlyings (epochPrelude s strat tok) tr amount)) := by
  have hkU := epochPrelude_keep hw
  have hthis : (epochPrelude s strat tok).thisAddress = s.thisAddress := hkU.this_eq
  have hne : s.thisAddress ≠ tr := by
    obtain ⟨htr, -⟩ := KeyringBridge.cdo_requestWithdraw_success ctx allowed fails href hw h
    rcases htr with e | e
    · rw [e]; exact hw.ne_aa
    · rw [e]; exact hw.ne_bb
  have hkU' : ∀ k, ¬ OwnAlias s.thisAddress.toNat k → ¬ OwnAlias (epochPrelude s strat tok).thisAddress.toNat k :=
    fun k hk => by rw [hthis]; exact hk
  have hSN : (reqHopState (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr).readSlot
      lastNAVBBSlot = (epochPrelude s strat tok).readSlot lastNAVBBSlot := by
    rw [readSlot_eq_sw, readSlot_eq_sw]
    exact reqHopState_sw _ _ _ _ _ (hkU' _ (by simp [OwnAlias])) (by simp [WfKey]) (by decide) (by decide)
      (by simp [StratReqW])
  have hSA : (reqHopState (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr).readAddrSlot
      aaTrancheSlot = s.readAddrSlot aaTrancheSlot := by
    have h1 := reqHopState_sw (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr
      (.addr aaTrancheSlot) (hkU' _ (by simp [OwnAlias])) (by simp [WfKey]) (by simp) (by simp)
      (by simp [StratReqW])
    have h2 := hkU.keys (.addr aaTrancheSlot) trivial
    show wordToAddress _ = wordToAddress _
    rw [h1, h2]
  rw [readSlot_eq_sw t, KeyringBridge.cdo_requestWithdraw_sw allowed fails href hw h, requestWithdrawState_eq_ops, ← readSlot_eq_sw,
    withdrawOps_lastNAVBB _ _ _ _ (by rw [reqHopState_thisAddress, hthis]; exact hne), hSN, hSA]

theorem cdo_requestWithdraw_lastNAVAA {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    t.readSlot lastNAVAASlot =
      (if tr == s.readAddrSlot aaTrancheSlot then
        EVM.Uint256.sub (uaNewNavAA (skimState s tok) strat tok)
          (reqUnderlyings (epochPrelude s strat tok) tr amount)
       else uaNewNavAA (skimState s tok) strat tok) := by
  rw [KeyringBridge.cdo_requestWithdraw_lastNAVAA_U allowed fails href hw h]
  have := updateAccounting_lastNAVAA sdEpoch (fun u => sdEpoch_nav_aa u) (skimState s tok) strat tok
  unfold epochPrelude
  rw [this]

theorem cdo_requestWithdraw_lastNAVBB {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    t.readSlot lastNAVBBSlot =
      (if tr == s.readAddrSlot aaTrancheSlot then uaNewNavBB (skimState s tok) strat tok
       else EVM.Uint256.sub (uaNewNavBB (skimState s tok) strat tok)
          (reqUnderlyings (epochPrelude s strat tok) tr amount)) := by
  rw [KeyringBridge.cdo_requestWithdraw_lastNAVBB_U allowed fails href hw h]
  have := updateAccounting_lastNAVBB sdEpoch (fun u => sdEpoch_nav_bb u) (skimState s tok) strat tok
  unfold epochPrelude
  rw [this]

theorem cdo_requestWithdraw_tranche_ne {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) : s.thisAddress ≠ tr := by
  obtain ⟨htr, -⟩ := KeyringBridge.cdo_requestWithdraw_success ctx allowed fails href hw h
  rcases htr with e | e
  · rw [e]; exact hw.ne_aa
  · rw [e]; exact hw.ne_bb

theorem cdo_requestWithdraw_trancheSupply {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    t.storageWords (.contractSlot tr.toNat trancheSupplySlot) =
      EVM.Uint256.sub (s.storageWords (.contractSlot tr.toNat trancheSupplySlot))
        (reqAmount (epochPrelude s strat tok) tr amount) := by
  have hne := KeyringBridge.cdo_requestWithdraw_tranche_ne allowed fails href hw h
  have hkU := epochPrelude_keep hw
  have hthis : (epochPrelude s strat tok).thisAddress = s.thisAddress := hkU.this_eq
  have hk : ¬ OwnAlias s.thisAddress.toNat (.contractSlot tr.toNat trancheSupplySlot) := by
    simp only [OwnAlias]; exact fun e => hne (Verity.Core.Address.toNat_injective _ _ e).symm
  have hkU' : ¬ OwnAlias (epochPrelude s strat tok).thisAddress.toNat (.contractSlot tr.toNat trancheSupplySlot) := by
    rw [hthis]; exact hk
  rw [KeyringBridge.cdo_requestWithdraw_sw allowed fails href hw h, requestWithdrawState_eq_ops, withdrawOps_supply,
    reqHopState_sw _ _ _ _ _ hkU' (by simp [WfKey]) (by simp) (by simp) (by simp [StratReqW]),
    prelude_frame hw _ hk (by simp [WfKey]) (by simp [AccW]) (by simp [SkimW])]

theorem cdo_requestWithdraw_shareBalance_U {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    t.storageWords (.scoped tr.toNat (.map 0 s.sender)) =
      EVM.Uint256.sub ((epochPrelude s strat tok).storageWords (.scoped tr.toNat (.map 0 s.sender)))
        (reqAmount (epochPrelude s strat tok) tr amount) := by
  have hne := KeyringBridge.cdo_requestWithdraw_tranche_ne allowed fails href hw h
  have hkU := epochPrelude_keep hw
  have hthis : (epochPrelude s strat tok).thisAddress = s.thisAddress := hkU.this_eq
  have hsend : (epochPrelude s strat tok).sender = s.sender := hkU.sender_eq
  have hkU' : ¬ OwnAlias (epochPrelude s strat tok).thisAddress.toNat (.scoped tr.toNat (.map 0 s.sender)) := by
    rw [hthis]; simp only [OwnAlias]; exact fun e => hne (Verity.Core.Address.toNat_injective _ _ e).symm
  rw [KeyringBridge.cdo_requestWithdraw_sw allowed fails href hw h, requestWithdrawState_eq_ops]
  have := withdrawOps_shareBalance (reqHopState (epochPrelude s strat tok) strat
    (reqUnderlyings (epochPrelude s strat tok) tr amount) tr) tr (reqAmount (epochPrelude s strat tok) tr amount)
    (reqUnderlyings (epochPrelude s strat tok) tr amount)
  rw [reqHopState_sender, hsend] at this
  rw [this, reqHopState_sw _ _ _ _ _ hkU' (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp) (by simp)
    (by simp [StratReqW])]

theorem cdo_requestWithdraw_stratPendingWithdraws {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    t.storageWords (.contractSlot strat.toNat stratPendingWithdrawsSlot) =
      (if instantTaken (epochPrelude s strat tok) strat then stratInit211 s strat
       else if reqNet (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr == 0
         then stratInit211 s strat
       else if s.storageWords (.contractSlot strat.toNat 225) != 0 then stratInit211 s strat
       else if s.storageWords (.slot epochEndDateSlot) == 0 then stratInit211 s strat
       else EVM.Uint256.add (stratInit211 s strat)
         (reqNet (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr)) := by
  have hkU := epochPrelude_keep hw
  have hpre : ∀ k, ¬ OwnAlias s.thisAddress.toNat k → WfKey k → ¬ AccW k → ¬ SkimW s tok k →
      (epochPrelude s strat tok).storageWords k = s.storageWords k :=
    fun k hk hwf hA hS => prelude_frame hw k hk hwf hA hS
  have hne : s.thisAddress.toNat ≠ strat.toNat := natne hw.ne_strat
  have hk : ∀ c n, c ≠ s.thisAddress.toNat → ¬ OwnAlias s.thisAddress.toNat (.contractSlot c n) := by
    intro c n hc; simp only [OwnAlias]; exact hc
  have hstrat : strat.toNat ≠ s.thisAddress.toNat := fun e => hne e.symm
  have h231 := hpre (.contractSlot strat.toNat 231) (hk _ _ hstrat) (by simp [WfKey]) (by simp [AccW]) (by simp [SkimW])
  have h211 := hpre (.contractSlot strat.toNat 211) (hk _ _ hstrat) (by simp [WfKey]) (by simp [AccW]) (by simp [SkimW])
  have h225 := hpre (.contractSlot strat.toNat 225) (hk _ _ hstrat) (by simp [WfKey]) (by simp [AccW]) (by simp [SkimW])
  have hend := hpre (.slot epochEndDateSlot) (by simp [OwnAlias]) (by simp [WfKey]) (by simp [AccW]; decide) (by simp [SkimW])
  have hI : stratInit211 (epochPrelude s strat tok) strat = stratInit211 s strat := by
    unfold stratInit211; rw [h231, h211]
  rw [KeyringBridge.cdo_requestWithdraw_sw allowed fails href hw h, requestWithdrawState_eq_ops,
    withdrawOps_frame _ _ _ _ _ (by
      have hth : (reqHopState (epochPrelude s strat tok) strat
          (reqUnderlyings (epochPrelude s strat tok) tr amount) tr).thisAddress = s.thisAddress := by
        rw [reqHopState_thisAddress]; exact hkU.this_eq
      rw [hth]; exact hk _ _ hstrat) (by simp [WfKey]) (by simp [show stratPendingWithdrawsSlot = 211 by decide]),
    reqHopState_pending, hI, h225, hend]

theorem depositDuringEpoch_expectedEpochInterest {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    t.readSlot expectedEpochInterestSlot =
      (if amount == 0 then s.readSlot expectedEpochInterestSlot
       else EVM.Uint256.add ((ddReceived s strat tok amount).readSlot expectedEpochInterestSlot)
         (ddInterest (ddReceived s strat tok amount) strat amount s.blockTimestamp)) := by
  obtain ⟨htr0, -, -, -, hJ⟩ := KeyringBridge.depositDuringEpoch_success ctx allowed fails href hw h
  have hne : s.thisAddress ≠ tr := by
    rcases htr0 with e | e
    · rw [e]; exact hw.ne_aa
    · rw [e]; exact hw.ne_bb
  rw [readSlot_eq_sw, hJ.sw]
  by_cases hz : (amount == 0) = true
  · unfold ddState; rw [if_pos hz, if_pos hz]; rfl
  · rw [if_neg hz, ddState_eq_tail (tr := tr) amount hw hz, underlyingsTo_slot,
      ddX4_toX3 amount _ _ hw hne _ (by simp [OwnAlias]) (by simp [WfKey]) (by simp) (by simp)]
    unfold ddX3
    rw [ContractState.storageWords_writeSlot]
    simp

theorem depositDuringEpoch_lastNAVAA {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    t.readSlot lastNAVAASlot =
      (if amount == 0 then s.readSlot lastNAVAASlot
       else if tr == s.readAddrSlot aaTrancheSlot then
         EVM.Uint256.add (uaNewNavAA (skimState s tok) strat tok) amount
       else uaNewNavAA (skimState s tok) strat tok) := by
  obtain ⟨htr0, -, -, -, hJ⟩ := KeyringBridge.depositDuringEpoch_success ctx allowed fails href hw h
  have hne : s.thisAddress ≠ tr := by
    rcases htr0 with e | e
    · rw [e]; exact hw.ne_aa
    · rw [e]; exact hw.ne_bb
  rw [readSlot_eq_sw, hJ.sw]
  by_cases hz : (amount == 0) = true
  · unfold ddState; rw [if_pos hz, if_pos hz]; rfl
  · rw [if_neg hz, ddState_slot_X2 (tr := tr) amount hw hne hz _ (by decide), ← readSlot_eq_sw,
      mintShares_lastNAVAA _ _ _ _ _ (by rw [ddReceived_this s strat tok amount hw]; exact hne),
      ddReceived_lastNAV_aa s strat tok amount hw, ddReceived_aaTranche s strat tok amount hw]

theorem depositDuringEpoch_lastNAVBB {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    t.readSlot lastNAVBBSlot =
      (if amount == 0 then s.readSlot lastNAVBBSlot
       else if tr == s.readAddrSlot aaTrancheSlot then uaNewNavBB (skimState s tok) strat tok
       else EVM.Uint256.add (uaNewNavBB (skimState s tok) strat tok) amount) := by
  obtain ⟨htr0, -, -, -, hJ⟩ := KeyringBridge.depositDuringEpoch_success ctx allowed fails href hw h
  have hne : s.thisAddress ≠ tr := by
    rcases htr0 with e | e
    · rw [e]; exact hw.ne_aa
    · rw [e]; exact hw.ne_bb
  rw [readSlot_eq_sw, hJ.sw]
  by_cases hz : (amount == 0) = true
  · unfold ddState; rw [if_pos hz, if_pos hz]; rfl
  · rw [if_neg hz, ddState_slot_X2 (tr := tr) amount hw hne hz _ (by decide), ← readSlot_eq_sw,
      mintShares_lastNAVBB _ _ _ _ _ (by rw [ddReceived_this s strat tok amount hw]; exact hne),
      ddReceived_lastNAV_bb s strat tok amount hw, ddReceived_aaTranche s strat tok amount hw]

theorem depositDuringEpoch_priceAA {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    t.readSlot priceAASlot =
      (if amount == 0 then s.readSlot priceAASlot
       else if uaShutdown (skimState s tok) strat tok && uaNav (skimState s tok) strat tok == 0 then 0
       else (uaAA (skimState s tok) strat tok).1) := by
  obtain ⟨htr0, -, -, -, hJ⟩ := KeyringBridge.depositDuringEpoch_success ctx allowed fails href hw h
  have hne : s.thisAddress ≠ tr := by
    rcases htr0 with e | e
    · rw [e]; exact hw.ne_aa
    · rw [e]; exact hw.ne_bb
  rw [readSlot_eq_sw, hJ.sw]
  by_cases hz : (amount == 0) = true
  · unfold ddState; rw [if_pos hz, if_pos hz]; rfl
  · rw [if_neg hz, ddState_slot_X2 (tr := tr) amount hw hne hz _ (by decide),
      ddX2_slot_other s strat tok tr amount _ _ (by decide) (by decide), ddReceived_slot, ← readSlot_eq_sw]
    exact updateAccounting_priceAA sdEpoch (skimState s tok) strat tok

theorem depositDuringEpoch_priceBB {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    t.readSlot priceBBSlot =
      (if amount == 0 then s.readSlot priceBBSlot else (uaBB (skimState s tok) strat tok).1) := by
  obtain ⟨htr0, -, -, -, hJ⟩ := KeyringBridge.depositDuringEpoch_success ctx allowed fails href hw h
  have hne : s.thisAddress ≠ tr := by
    rcases htr0 with e | e
    · rw [e]; exact hw.ne_aa
    · rw [e]; exact hw.ne_bb
  rw [readSlot_eq_sw, hJ.sw]
  by_cases hz : (amount == 0) = true
  · unfold ddState; rw [if_pos hz, if_pos hz]; rfl
  · rw [if_neg hz, ddState_slot_X2 (tr := tr) amount hw hne hz _ (by decide),
      ddX2_slot_other s strat tok tr amount _ _ (by decide) (by decide), ddReceived_slot, ← readSlot_eq_sw]
    exact updateAccounting_priceBB sdEpoch (skimState s tok) strat tok

theorem depositDuringEpoch_unclaimedFees {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    t.readSlot unclaimedFeesSlot =
      (if amount == 0 then s.readSlot unclaimedFeesSlot else uaUnclaimedFees (skimState s tok) strat tok) := by
  obtain ⟨htr0, -, -, -, hJ⟩ := KeyringBridge.depositDuringEpoch_success ctx allowed fails href hw h
  have hne : s.thisAddress ≠ tr := by
    rcases htr0 with e | e
    · rw [e]; exact hw.ne_aa
    · rw [e]; exact hw.ne_bb
  rw [readSlot_eq_sw, hJ.sw]
  by_cases hz : (amount == 0) = true
  · unfold ddState; rw [if_pos hz, if_pos hz]; rfl
  · rw [if_neg hz, ddState_slot_X2 (tr := tr) amount hw hne hz _ (by decide),
      ddX2_slot_other s strat tok tr amount _ _ (by decide) (by decide), ddReceived_slot, ← readSlot_eq_sw]
    exact updateAccounting_unclaimedFees sdEpoch (fun u => sdEpoch_unclaimedFees u) (skimState s tok) strat tok

theorem depositDuringEpoch_trancheSupply {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    t.storageWords (.contractSlot tr.toNat trancheSupplySlot) =
      (if amount == 0 then s.storageWords (.contractSlot tr.toNat trancheSupplySlot)
       else trancheSupplyAfterMint (s.storageWords (.contractSlot tr.toNat trancheSupplySlot))
         (ddMinted (ddReceived s strat tok amount) strat tr amount s.blockTimestamp (supplyAt s tr))) := by
  obtain ⟨htr0, -, -, -, hJ⟩ := KeyringBridge.depositDuringEpoch_success ctx allowed fails href hw h
  have hne : s.thisAddress ≠ tr := by
    rcases htr0 with e | e
    · rw [e]; exact hw.ne_aa
    · rw [e]; exact hw.ne_bb
  rw [hJ.sw]
  by_cases hz : (amount == 0) = true
  · unfold ddState; rw [if_pos hz, if_pos hz]
  · rw [if_neg hz]
    have hkk : ¬ OwnAlias s.thisAddress.toNat (.contractSlot tr.toNat trancheSupplySlot) := by
      simp only [OwnAlias]; exact fun e => hne (Verity.Core.Address.toNat_injective _ _ e).symm
    have hkX3 := ddX3_keep (tr := tr) amount
      (ddMinted (ddReceived s strat tok amount) strat tr amount s.blockTimestamp (supplyAt s tr))
      (EVM.Uint256.add ((ddReceived s strat tok amount).readSlot expectedEpochInterestSlot)
        (ddInterest (ddReceived s strat tok amount) strat amount s.blockTimestamp)) hw hne
    have hkX4 : AddrKeep s (ddX4 s strat tok tr amount
        (ddMinted (ddReceived s strat tok amount) strat tr amount s.blockTimestamp (supplyAt s tr))
        (EVM.Uint256.add ((ddReceived s strat tok amount).readSlot expectedEpochInterestSlot)
          (ddInterest (ddReceived s strat tok amount) strat amount s.blockTimestamp))) :=
      ddX4_keep' amount hw hne _ _
    rw [ddState_eq_tail (tr := tr) amount hw hz,
      underlyingsTo_frame _ _ _ _ (by rw [hkX4.this_eq]; exact hkk) (by simp [WfKey]) (by simp),
      ddX4_toX3 amount _ _ hw hne _ hkk (by simp [WfKey]) (by simp [trancheSupplySlot]) (by simp),
      ddX3_sw_X2 _ _ _ _ _ _ _ _ (by simp), mintShares_supply]
    have h1 : (ddReceived s strat tok amount).storageWords (.contractSlot tr.toNat trancheSupplySlot) =
        s.storageWords (.contractSlot tr.toNat trancheSupplySlot) := by
      unfold ddReceived
      rw [underlyingsFrom_frame _ _ _ _ _ (by rw [(epochPrelude_keep hw).this_eq]; exact hkk) (by simp [WfKey]) (by simp)]
      exact prelude_frame hw _ hkk (by simp [WfKey]) (by simp [AccW]) (by simp [SkimW])
    rw [h1]

theorem cdo_requestWithdraw_stratWord {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) (k : StorageKey)
    (hk : ¬ OwnAlias s.thisAddress.toNat k) (hwf : WfKey k) (hkB : ¬ BurnW (epochPrelude s strat tok) tr k)
    (hN1 : k ≠ .slot lastNAVAASlot) (hN2 : k ≠ .slot lastNAVBBSlot) (hSp : k ≠ .slot trancheAPRSplitRatioSlot) :
    t.storageWords k =
      (if instantTaken (epochPrelude s strat tok) strat then
        (instantRequestState ((epochPrelude s strat tok).enterHop (epochPrelude s strat tok).thisAddress strat)
          (reqUnderlyings (epochPrelude s strat tok) tr amount) (epochPrelude s strat tok).sender).storageWords
          (toInner (epochPrelude s strat tok).thisAddress.toNat strat.toNat k)
       else
        (strategyWithdrawState
          ((reqPreState (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr).enterHop
            (epochPrelude s strat tok).thisAddress strat)
          (reqNet (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr)
          (epochPrelude s strat tok).sender (reqUnderlyings (epochPrelude s strat tok) tr amount)
          ((reqPreState (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr).enterHop
            (epochPrelude s strat tok).thisAddress strat |>.storageWords
              (.contractSlot (epochPrelude s strat tok).thisAddress.toNat 290))).storageWords
          (toInner (epochPrelude s strat tok).thisAddress.toNat strat.toNat k)) := by
  have hkU := epochPrelude_keep hw
  have hthis : (epochPrelude s strat tok).thisAddress = s.thisAddress := hkU.this_eq
  have hsend : (epochPrelude s strat tok).sender = s.sender := hkU.sender_eq
  have hkU' : ¬ OwnAlias (epochPrelude s strat tok).thisAddress.toNat k := by rw [hthis]; exact hk
  rw [KeyringBridge.cdo_requestWithdraw_sw allowed fails href hw h, requestWithdrawState_eq_ops,
    withdrawOps_frame _ _ _ _ k (by rw [reqHopState_thisAddress]; exact hkU') hwf (by
      rw [reqHopState_sender]
      simp only [not_or]
      refine ⟨fun e => hkB (Or.inl e), fun e => hkB (Or.inr e), ?_, ?_, ?_⟩
      · exact hN1
      · exact hN2
      · exact hSp)]
  unfold reqHopState
  split
  · rw [hopEffect_sw_val _ _ _ _ hwf.hop]
  · rw [hopEffect_sw_val _ _ _ _ hwf.hop]
    simp only [reqPreState_thisAddress]

end ParetoCreditVault.Audit.Verity.Source.KeyringBridge
