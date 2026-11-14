import ParetoCreditVault.Audit.Verity.Source.Steps.HopEffect

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo

abbrev tokenAddrSlot : Nat := IdleCDOCreditVault.token.slot
abbrev strategyAddrSlot : Nat := IdleCDOCreditVault.strategy.slot

/-- Post-state of `_transferUnderlyingsFrom` (skipped for a zero amount). -/
def underlyingsFromState (s : ContractState) (src dst : Address) (amount : Uint256) : ContractState :=
  if amount == 0 then s
  else hopEffect s (s.readAddrSlot tokenAddrSlot) (fun w => erc20TransferFromState w src dst amount)

theorem transferUnderlyingsFrom_success {ctx : Contracts.ExecutableCallContext}
    {src dst : Address} {amount : Uint256} {s t : ContractState} {x : Unit}
    (hne : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot)
    (h : IdleCDOCreditVault._transferUnderlyingsFrom ctx src dst amount s = .success x t) :
    Jrnl (underlyingsFromState s src dst amount) t := by
  unfold IdleCDOCreditVault._transferUnderlyingsFrom at h
  unfold underlyingsFromState
  by_cases hz : (amount == 0) = true
  · rw [if_pos hz] at h ⊢
    obtain ⟨-, rfl⟩ := pure_success.mp h
    exact Jrnl.refl _
  · rw [if_neg hz] at h ⊢
    peel tk s1 htk
    obtain ⟨htk', hs1⟩ := getStorageAddr_inv htk
    obtain rfl := hs1.symm
    subst htk'
    unfold IdleCDOCreditVault._safeTransferFrom at h
    rw [bindM_success] at h
    obtain ⟨ok, s2, hhop, hreq⟩ := h
    obtain ⟨-, rfl⟩ := require_inv hreq
    exact hopCall_effect hne (fun u t w hb => (erc20_transferFrom_success hb).2) hhop

/-- Post-state of `_transferUnderlyings` (skipped for a zero amount). -/
def underlyingsToState (s : ContractState) (dst : Address) (amount : Uint256) : ContractState :=
  if amount == 0 then s
  else hopEffect s (s.readAddrSlot tokenAddrSlot) (fun w => erc20TransferState w dst amount)

theorem transferUnderlyings_success {ctx : Contracts.ExecutableCallContext}
    {dst : Address} {amount : Uint256} {s t : ContractState} {x : Unit}
    (hne : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot)
    (h : IdleCDOCreditVault._transferUnderlyings ctx dst amount s = .success x t) :
    Jrnl (underlyingsToState s dst amount) t := by
  unfold IdleCDOCreditVault._transferUnderlyings at h
  unfold underlyingsToState
  by_cases hz : (amount == 0) = true
  · rw [if_pos hz] at h ⊢
    obtain ⟨-, rfl⟩ := pure_success.mp h
    exact Jrnl.refl _
  · rw [if_neg hz] at h ⊢
    peel tk s1 htk
    obtain ⟨htk', hs1⟩ := getStorageAddr_inv htk
    obtain rfl := hs1.symm
    subst htk'
    unfold IdleCDOCreditVault._safeTransfer at h
    rw [bindM_success] at h
    obtain ⟨ok, s2, hhop, hreq⟩ := h
    obtain ⟨-, rfl⟩ := require_inv hreq
    exact hopCall_effect hne (fun u t w hb => (erc20_transfer_success hb).2) hhop


open ParetoCreditVault.Audit.Verity.Source.ClaimCore in
theorem erc20Mint_ownWorld (u : ContractState) (a : Address) (amt : Uint256) :
    OwnWorld u (erc20Mint u a amt) :=
  ownWorld_trans (ownWorld_writeSlot _ _ _) (ownWorld_mapState _ _ _ _)

open ParetoCreditVault.Audit.Verity.Source.ClaimCore in
theorem erc20Burn_ownWorld (u : ContractState) (a : Address) (amt : Uint256) :
    OwnWorld u (erc20Burn u a amt) :=
  ownWorld_trans (ownWorld_mapState _ _ _ _) (ownWorld_writeSlot _ _ _)

open ParetoCreditVault.Audit.Verity.Source.ClaimCore in
theorem trancheMintState_ownWorld (u : ContractState) (a : Address) (amt : Uint256) :
    OwnWorld u (trancheMintState u a amt) := by
  unfold trancheMintState
  split
  · exact ownWorld_trans (ownWorld_trans (erc20Mint_ownWorld _ _ _) (erc20Mint_ownWorld _ _ _)) (ownWorld_refl _) 
  · exact erc20Mint_ownWorld _ _ _

/-- Post-state of `_mintShares`: mint on the tranche, then bump the saved NAV. -/
def mintSharesState (s : ContractState) (tr dst : Address) (shares und : Uint256) : ContractState :=
  let s1 := hopEffect s tr (fun w => trancheMintState w dst shares)
  if tr == s.readAddrSlot IdleCDOCreditVault.AATranche.slot then
    s1.writeSlot lastNAVAASlot (EVM.Uint256.add (s.readSlot lastNAVAASlot) und)
  else s1.writeSlot lastNAVBBSlot (EVM.Uint256.add (s.readSlot lastNAVBBSlot) und)


theorem Jrnl.of_withJ {X t : ContractState} {e c r} (h : Jrnl (withJ X e c r) t) : Jrnl X t := h

@[simp] theorem erc20Move_withJ (X : ContractState) e c r a b n :
    erc20Move (withJ X e c r) a b n = withJ (erc20Move X a b n) e c r := by simp [erc20Move]
@[simp] theorem erc20TransferState_withJ (X : ContractState) e c r a n :
    erc20TransferState (withJ X e c r) a n = withJ (erc20TransferState X a n) e c r := by
  simp [erc20TransferState]
@[simp] theorem erc20Mint_withJ (X : ContractState) e c r a n :
    erc20Mint (withJ X e c r) a n = withJ (erc20Mint X a n) e c r := by simp [erc20Mint]
@[simp] theorem erc20Burn_withJ (X : ContractState) e c r a n :
    erc20Burn (withJ X e c r) a n = withJ (erc20Burn X a n) e c r := by simp [erc20Burn]
@[simp] theorem trancheMintState_withJ (X : ContractState) e c r a n :
    trancheMintState (withJ X e c r) a n = withJ (trancheMintState X a n) e c r := by
  unfold trancheMintState; simp only [withJ_readSlot, erc20Mint_withJ]; split <;> rfl

theorem mintShares_success {ctx : Contracts.ExecutableCallContext}
    {tr dst : Address} {shares und : Uint256} {s t : ContractState} {x : Unit}
    (hne : s.thisAddress ≠ tr)
    (h : IdleCDOCreditVault._mintShares ctx tr dst shares und s = .success x t) :
    Jrnl (mintSharesState s tr dst shares und) t := by
  unfold IdleCDOCreditVault._mintShares at h
  peel _y s1 hm
  unfold IdleCDOCreditVault._trancheMint at hm
  have hJ := hopCall_effect hne (fun u t w hb => (tranche_mint_success hb)) hm
  obtain ⟨e1, c1, r1, rfl⟩ := hJ.exists'
  clear hm hJ
  peel aa s2 haa
  obtain ⟨haa', hs2⟩ := getStorageAddr_inv haa
  obtain rfl := hs2.symm
  have hOW := trancheMintState_ownWorld (s.enterHop s.thisAddress tr) dst shares
  have hne' : s.thisAddress.toNat ≠ tr.toNat := fun e => hne (Verity.Core.Address.toNat_injective _ _ e)
  have hra := hopEffect_readAddrSlot (f := fun w => trancheMintState w dst shares) hne' hOW IdleCDOCreditVault.AATranche.slot
  have hrs22 := hopEffect_readSlot (f := fun w => trancheMintState w dst shares) hne' hOW lastNAVAASlot
  have hrs23 := hopEffect_readSlot (f := fun w => trancheMintState w dst shares) hne' hOW lastNAVBBSlot
  simp only [withJ_readAddrSlot] at haa'
  rw [hra] at haa'
  subst haa'
  unfold mintSharesState
  by_cases hA : (tr == s.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true
  · rw [if_pos hA] at h ⊢
    gget nv hnv
    astepE nx hnx
    obtain rfl := setStorage_inv h
    subst hnv hnx
    simp only [withJ_readSlot, writeSlot_withJ, withJ_withJ]
    rw [hrs22]
    exact jrnl_of_eq' rfl _ _ _
  · rw [if_neg hA] at h ⊢
    gget nv hnv
    astepE nx hnx
    obtain rfl := setStorage_inv h
    subst hnv hnx
    simp only [withJ_readSlot, writeSlot_withJ, withJ_withJ]
    rw [hrs23]
    exact jrnl_of_eq' rfl _ _ _


theorem mintSharesState_withJ (X : ContractState) e c r tr dst sh und :
    mintSharesState (withJ X e c r) tr dst sh und = withJ (mintSharesState X tr dst sh und) e c r := by
  unfold mintSharesState
  rw [hopEffect_withJ (f := fun w => trancheMintState w dst sh) (fun X e c r => trancheMintState_withJ X e c r dst sh) X e c r tr]
  simp only [withJ_readAddrSlot, withJ_readSlot]
  split <;> rfl

/-- The shares `_mintSharesAtCurrPrice` mints for `amount` underlyings:
    when `supply == 0`, `amount * 1e18 / oneToken`; otherwise `amount * supply / _lastSavedNAV(tr)`. -/
def mintedValue (s : ContractState) (amount : Uint256) (tr : Address) : Uint256 :=
  if supplyAt s tr == 0 then
    EVM.Uint256.div (EVM.Uint256.mul amount IdleCDOCreditVault.ONE_TRANCHE_TOKEN)
      (s.readSlot IdleCDOCreditVault.oneToken.slot)
  else
    EVM.Uint256.div (EVM.Uint256.mul amount (supplyAt s tr)) (lastSavedNAVValue s tr)

/-- Post-state of `_mintSharesAtCurrPrice`. -/
def mintAtPriceState (s : ContractState) (amount : Uint256) (dst tr : Address) : ContractState :=
  mintSharesState s tr dst (mintedValue s amount tr) amount

@[simp] theorem lastSavedNAVValue_withCallsRd (s : ContractState) (c r) (tr : Address) :
    lastSavedNAVValue (withCallsRd s c r) tr = lastSavedNAVValue s tr := rfl

theorem mintSharesAtCurrPrice_success {ctx : Contracts.ExecutableCallContext}
    {amount : Uint256} {dst tr : Address} {s t : ContractState} {v : Uint256}
    (hne : s.thisAddress ≠ tr)
    (h : IdleCDOCreditVault._mintSharesAtCurrPrice ctx amount dst tr s = .success v t) :
    v = mintedValue s amount tr ∧ Jrnl (mintAtPriceState s amount dst tr) t := by
  unfold IdleCDOCreditVault._mintSharesAtCurrPrice at h
  peel sup s1 hsup
  obtain ⟨rfl, c1, r1, rfl⟩ := trancheSupply_inv hsup
  clear hsup
  by_cases hz : (supplyAt s tr == 0) = true
  · rw [if_pos hz] at h
    gget ot hot
    rw [withCallsRd_readSlot] at hot
    subst hot
    astepE sc hsc
    astepE mn hmn
    repeat peelu
    peel _y s2 hms
    have hJ := mintShares_success (by simpa using hne) hms
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    have hmn' : mn = mintedValue s amount tr := by
      subst hmn hsc
      unfold mintedValue
      rw [if_pos hz]
    refine ⟨hmn', ?_⟩
    subst hmn'
    have : withCallsRd s c1 r1 = withJ s s.events c1 r1 := rfl
    rw [this, mintSharesState_withJ] at hJ
    exact hJ.of_withJ
  · rw [if_neg hz] at h
    peel nav snav hnav
    obtain ⟨hnavv, rfl⟩ := lastSavedNAV_value hnav
    rw [lastSavedNAVValue_withCallsRd] at hnavv
    subst hnavv
    astepE pr hpr
    astepE mn hmn
    repeat peelu
    peel _y s2 hms
    have hJ := mintShares_success (by simpa using hne) hms
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    have hmn' : mn = mintedValue s amount tr := by
      subst hmn hpr
      unfold mintedValue
      rw [if_neg hz]
    refine ⟨hmn', ?_⟩
    subst hmn'
    have : withCallsRd s c1 r1 = withJ s s.events c1 r1 := rfl
    rw [this, mintSharesState_withJ] at hJ
    exact hJ.of_withJ


/-- `_virtualBalance(_, true)`: tranche supply times its saved price. -/
def instantBalanceValue (s : ContractState) (tr : Address) : Uint256 :=
  EVM.Uint256.div (EVM.Uint256.mul (supplyAt s tr) (tranchePriceValue s tr))
    IdleCDOCreditVault.ONE_TRANCHE_TOKEN

theorem instantBalance_value {ctx : Contracts.ExecutableCallContext} {tr : Address} {s t : ContractState} {v : Uint256}
    (h : IdleCDOCreditVault._virtualBalance ctx tr true s = .success v t) :
    v = instantBalanceValue s tr ∧ Frame s t := by
  unfold IdleCDOCreditVault._virtualBalance at h
  peel sup s1 hs
  obtain ⟨hsv, c1, r1, rfl⟩ := trancheSupply_inv hs
  rw [if_pos rfl] at h
  peel p s2 hp
  obtain ⟨hpv, c2, r2, rfl⟩ := tranchePrice_value hp
  repeat peelu
  astepE pr hpr
  astepE rr hrr
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  refine ⟨?_, _, _, rfl⟩
  subst hrr hpr hsv hpv
  simp [instantBalanceValue]

/-- The instant AA share of total value used by `_getAARatio(true)`. -/
def aaRatioInstant (s : ContractState) : Uint256 :=
  if EVM.Uint256.add (instantBalanceValue s (s.readAddrSlot aaTrancheSlot))
      (instantBalanceValue s (s.readAddrSlot bbTrancheSlot)) == 0 then 0
  else EVM.Uint256.div
    (EVM.Uint256.mul (instantBalanceValue s (s.readAddrSlot aaTrancheSlot))
      IdleCDOCreditVault.FULL_ALLOC)
    (EVM.Uint256.add (instantBalanceValue s (s.readAddrSlot aaTrancheSlot))
      (instantBalanceValue s (s.readAddrSlot bbTrancheSlot)))

@[simp] theorem instantBalanceValue_withCallsRd (s : ContractState) (c r) (tr : Address) :
    instantBalanceValue (withCallsRd s c r) tr = instantBalanceValue s tr := rfl

theorem getAARatio_instant_value {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {v : Uint256}
    (h : IdleCDOCreditVault._getAARatio ctx true s = .success v t) :
    v = aaRatioInstant s ∧ Frame s t := by
  unfold IdleCDOCreditVault._getAARatio at h
  gaddr A hA
  gaddr B hB
  peel a s1 ha
  obtain ⟨hav, c1, r1, rfl⟩ := instantBalance_value ha
  peel b s2 hb
  obtain ⟨hbv, c2, r2, rfl⟩ := instantBalance_value hb
  astepE cv hcv
  by_cases hz : (cv == 0) = true
  · rw [if_pos hz] at h
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    refine ⟨?_, _, _, rfl⟩
    subst hA hB hav hbv hcv
    simp only [aaRatioInstant, withCallsRd_readAddrSlot, instantBalanceValue_withCallsRd] at hz ⊢
    rw [if_pos hz]
  · rw [if_neg hz] at h
    peelu
    astepE pr hpr
    astepE rr hrr
    obtain ⟨rfl, rfl⟩ := pure_success.mp h
    refine ⟨?_, _, _, rfl⟩
    subst hA hB hav hbv hcv hpr hrr
    simp only [aaRatioInstant, withCallsRd_readAddrSlot, instantBalanceValue_withCallsRd] at hz ⊢
    rw [if_neg hz]


abbrev isAYSActiveSlot : Nat := IdleCDOCreditVault.isAYSActive.slot
abbrev minAprSplitAYSSlot : Nat := IdleCDOCreditVault.minAprSplitAYS.slot

/-- New APR split ratio computed by `_updateSplitRatio`. -/
def splitRatioValue (s : ContractState) (r : Uint256) : Uint256 :=
  let ms := if s.readSlot minAprSplitAYSSlot == 0 then IdleCDOCreditVault.AA_RATIO_LIM_DOWN
    else s.readSlot minAprSplitAYSSlot
  let aux := if r ≥ IdleCDOCreditVault.AA_RATIO_LIM_UP then
      (if r == IdleCDOCreditVault.FULL_ALLOC then IdleCDOCreditVault.FULL_ALLOC
        else IdleCDOCreditVault.AA_RATIO_LIM_UP)
    else (if r > ms then r else ms)
  EVM.Uint256.div (EVM.Uint256.mul aux r) IdleCDOCreditVault.FULL_ALLOC

/-- Post-state of `_updateSplitRatio`. -/
def updateSplitState (s : ContractState) (r : Uint256) : ContractState :=
  if (s.readSlot isAYSActiveSlot != 0) = true then
    s.writeSlot trancheAPRSplitRatioSlot (splitRatioValue s r)
  else s

set_option hygiene false in
macro "us_tail" : tactic => `(tactic| (
  ggetK ay hay
  subst hay
  by_cases hA : (s.readSlot isAYSActiveSlot != 0) = true
  · rw [if_pos hA] at h
    by_cases hU : r ≥ IdleCDOCreditVault.AA_RATIO_LIM_UP
    · rw [if_pos hU] at h
      by_cases hF : (r == IdleCDOCreditVault.FULL_ALLOC) = true
      · rw [if_pos hF] at h
        peelu
        astepE pr hpr
        astepE rr hrr
        obtain rfl := setStorage_inv h
        subst hpr hrr
        simp only [updateSplitState, splitRatioValue, hA, hU, hF, if_true]
        exact Jrnl.refl _
      · rw [if_neg hF] at h
        peelu
        astepE pr hpr
        astepE rr hrr
        obtain rfl := setStorage_inv h
        subst hpr hrr
        simp only [updateSplitState, splitRatioValue, hA, hU, hF, if_true, if_false]
        exact Jrnl.refl _
    · rw [if_neg hU] at h
      by_cases hG : r > ms
      · rw [if_pos hG] at h
        peelu
        astepE pr hpr
        astepE rr hrr
        obtain rfl := setStorage_inv h
        subst hpr hrr
        simp only [updateSplitState, splitRatioValue, hA, hU, hG, hms, if_true, if_false]
        exact Jrnl.refl _
      · rw [if_neg hG] at h
        peelu
        astepE pr hpr
        astepE rr hrr
        obtain rfl := setStorage_inv h
        subst hpr hrr
        simp only [updateSplitState, splitRatioValue, hA, hU, hG, hms, if_true, if_false]
        exact Jrnl.refl _
  · rw [if_neg hA] at h
    obtain ⟨-, rfl⟩ := pure_success.mp h
    simp only [updateSplitState, hA, if_false]
    exact Jrnl.refl _))

theorem updateSplitRatio_success {r : Uint256} {s t : ContractState} {x : Unit}
    (h : IdleCDOCreditVault._updateSplitRatio r s = .success x t) :
    Jrnl (updateSplitState s r) t := by
  unfold IdleCDOCreditVault._updateSplitRatio at h
  peel m0 s1 hm
  obtain ⟨hm', hs1⟩ := getStorage_inv hm
  obtain rfl := hs1.symm
  subst hm'
  dsimp only at h
  by_cases hm0 : (s.readSlot minAprSplitAYSSlot == 0) = true
  · rw [if_pos hm0] at h
    peelu
    obtain ⟨ms, hmsv⟩ : ∃ ms, ms = IdleCDOCreditVault.AA_RATIO_LIM_DOWN := ⟨_, rfl⟩
    rw [← hmsv] at h
    have hms : (if s.readSlot minAprSplitAYSSlot == 0 then IdleCDOCreditVault.AA_RATIO_LIM_DOWN
        else s.readSlot minAprSplitAYSSlot) = ms := by rw [if_pos hm0, hmsv]
    us_tail
  · rw [if_neg hm0] at h
    peelu
    obtain ⟨ms, hmsv⟩ : ∃ ms, ms = s.readSlot minAprSplitAYSSlot := ⟨_, rfl⟩
    rw [← hmsv] at h
    have hms : (if s.readSlot minAprSplitAYSSlot == 0 then IdleCDOCreditVault.AA_RATIO_LIM_DOWN
        else s.readSlot minAprSplitAYSSlot) = ms := by rw [if_neg hm0, hmsv]
    us_tail


/-- Keys holding addresses (plain or parked). -/
def IsAddrKey (me : Nat) : StorageKey → Prop
  | .addr _ => True
  | .scoped c (.addr _) => c ≠ me
  | _ => False

/-- `u` has the same executing address, sender and address-valued storage as `s`. -/
structure AddrKeep (s u : ContractState) : Prop where
  this_eq : u.thisAddress = s.thisAddress
  sender_eq : u.sender = s.sender
  keys : ∀ k, IsAddrKey s.thisAddress.toNat k → u.storageWords k = s.storageWords k

theorem AddrKeep.refl (s : ContractState) : AddrKeep s s := ⟨rfl, rfl, fun _ _ => rfl⟩
theorem AddrKeep.trans {a b c : ContractState} (h1 : AddrKeep a b) (h2 : AddrKeep b c) : AddrKeep a c :=
  ⟨h2.this_eq.trans h1.this_eq, h2.sender_eq.trans h1.sender_eq, fun k hk =>
    (h2.keys k (by rw [h1.this_eq]; exact hk)).trans (h1.keys k hk)⟩

theorem AddrKeep.writeSlot (s : ContractState) (n : Nat) (v : Uint256) : AddrKeep s (s.writeSlot n v) :=
  ⟨rfl, rfl, fun k hk => by
    cases k <;> simp [IsAddrKey] at hk <;> simp [ContractState.writeSlot]
    all_goals (rename_i k'; cases k' <;> simp [IsAddrKey] at hk <;> simp [ContractState.writeSlot])⟩


theorem AddrKeep.mapState (s : ContractState) (n : Nat) (a : Address) (v : Uint256) :
    AddrKeep s (mapState s n a v) :=
  ⟨rfl, rfl, fun k hk => by
    cases k <;> simp [IsAddrKey] at hk <;> simp [mapState, ContractState.writeMap]
    all_goals (rename_i k'; cases k' <;> simp [IsAddrKey] at hk <;> simp [mapState, ContractState.writeMap])⟩

theorem AddrKeep.writeMap2 (s : ContractState) (n : Nat) (a b : Address) (v : Uint256) :
    AddrKeep s (s.writeMap2 n a b v) :=
  ⟨rfl, rfl, fun k hk => by
    cases k <;> simp [IsAddrKey] at hk <;> simp [ContractState.writeMap2]
    all_goals (rename_i k'; cases k' <;> simp [IsAddrKey] at hk <;> simp [ContractState.writeMap2])⟩

theorem keep_withJ (s : ContractState) e c r : AddrKeep s (withJ s e c r) :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem AddrKeep.of_jrnl {s X t : ContractState} (h : AddrKeep s X) (hj : Jrnl X t) : AddrKeep s t := by
  obtain ⟨e, c, r, rfl⟩ := hj.exists'
  exact ⟨h.this_eq, h.sender_eq, h.keys⟩

theorem AddrKeep.hop {s : ContractState} {callee : Address} {f : ContractState → ContractState}
    (hAB : s.thisAddress.toNat ≠ callee.toNat)
    (hf : AddrKeep (s.enterHop s.thisAddress callee) (f (s.enterHop s.thisAddress callee))) :
    AddrKeep s (hopEffect s callee f) := by
  refine ⟨rfl, rfl, fun k hk => ?_⟩
  unfold hopEffect
  simp only [withJ_storageWords]
  rcases k with n | ⟨c, n⟩ | n | n | ⟨n, a⟩ | ⟨n, a⟩ | ⟨n, a, b⟩ | ⟨n, ks, o⟩ | ⟨n, ks⟩ | ⟨c, k'⟩ <;>
    simp only [IsAddrKey] at hk
  · have := hf.keys (.scoped s.thisAddress.toNat (.addr n)) (show s.thisAddress.toNat ≠ callee.toNat from hAB)
    show (f (s.enterHop s.thisAddress callee)).storageWords (.scoped s.thisAddress.toNat (.addr n)) = _
    rw [this]
    simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot]
  · rcases k' with n' | ⟨c', n'⟩ | n' | n' | ⟨n', a⟩ | ⟨n', a⟩ | ⟨n', a, b⟩ | ⟨n', ks, o⟩ | ⟨n', ks⟩ | ⟨c', k''⟩ <;>
      simp only [IsAddrKey] at hk
    have h2 := hf.keys (.addr n') trivial
    by_cases hc : c = callee.toNat
    · subst hc
      rw [ClaimCore.exitHop_scoped_callee s _ s.thisAddress callee hAB (.addr n') rfl, h2]
      simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]
    · have h1 := hf.keys (.scoped c (.addr n')) (show c ≠ callee.toNat from hc)
      show (if (c == callee.toNat && (StorageKey.addr n').isPlainNonSlot) = true then _ else _) = _
      have hb : (c == callee.toNat && (StorageKey.addr n').isPlainNonSlot) = false := by
        simp [hc, StorageKey.isPlainNonSlot]
      rw [hb]
      simp only [Bool.false_eq_true, if_false]
      rw [h1]
      simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
        StorageKey.isPlainNonSlot, hk]


theorem AddrKeep.jrnl_state {s X : ContractState} {e c r} (h : AddrKeep s X) : AddrKeep s (withJ X e c r) :=
  ⟨h.this_eq, h.sender_eq, h.keys⟩

theorem keep_erc20Move (u : ContractState) (a b : Address) (n : Uint256) : AddrKeep u (erc20Move u a b n) :=
  (AddrKeep.mapState _ _ _ _).trans (AddrKeep.mapState _ _ _ _)

theorem keep_erc20TransferFrom (u : ContractState) (a b : Address) (n : Uint256) :
    AddrKeep u (erc20TransferFromState u a b n) := by
  unfold erc20TransferFromState; dsimp only; split
  · exact keep_erc20Move _ _ _ _
  · exact (AddrKeep.writeMap2 _ _ _ _ _).trans (keep_erc20Move _ _ _ _)

theorem keep_erc20Transfer (u : ContractState) (a : Address) (n : Uint256) :
    AddrKeep u (erc20TransferState u a n) := keep_erc20Move _ _ _ _

theorem keep_erc20Mint (u : ContractState) (a : Address) (n : Uint256) : AddrKeep u (erc20Mint u a n) :=
  (AddrKeep.writeSlot _ _ _).trans (AddrKeep.mapState _ _ _ _)

theorem keep_trancheMint (u : ContractState) (a : Address) (n : Uint256) :
    AddrKeep u (trancheMintState u a n) := by
  unfold trancheMintState; split
  · exact ((keep_erc20Mint _ _ _).trans (keep_erc20Mint _ _ _))
  · exact keep_erc20Mint _ _ _

theorem keep_underlyingsFrom (s : ContractState) (a b : Address) (n : Uint256)
    (hAB : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat) :
    AddrKeep s (underlyingsFromState s a b n) := by
  unfold underlyingsFromState; split
  · exact AddrKeep.refl _
  · exact AddrKeep.hop hAB (keep_erc20TransferFrom _ _ _ _)

theorem keep_underlyingsTo (s : ContractState) (a : Address) (n : Uint256)
    (hAB : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat) :
    AddrKeep s (underlyingsToState s a n) := by
  unfold underlyingsToState; split
  · exact AddrKeep.refl _
  · exact AddrKeep.hop hAB (keep_erc20Transfer _ _ _)

theorem keep_mintShares (s : ContractState) (tr dst : Address) (sh und : Uint256)
    (hAB : s.thisAddress.toNat ≠ tr.toNat) : AddrKeep s (mintSharesState s tr dst sh und) := by
  unfold mintSharesState; dsimp only; split
  · exact (AddrKeep.hop hAB (keep_trancheMint _ _ _)).trans (AddrKeep.writeSlot _ _ _)
  · exact (AddrKeep.hop hAB (keep_trancheMint _ _ _)).trans (AddrKeep.writeSlot _ _ _)

theorem keep_updateSplit (s : ContractState) (r : Uint256) : AddrKeep s (updateSplitState s r) := by
  unfold updateSplitState; split
  · exact AddrKeep.writeSlot _ _ _
  · exact AddrKeep.refl _

end ParetoCreditVault.Audit.Verity.Source.Steps
