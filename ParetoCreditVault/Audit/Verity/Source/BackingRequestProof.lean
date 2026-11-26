import ParetoCreditVault.Audit.Verity.Source.BackingShardWriteOff
import ParetoCreditVault.Audit.Verity.Source.BackingShardAccountingProof
import ParetoCreditVault.Audit.Verity.Source.G1Apr0Claims
import ParetoCreditVault.Audit.Verity.Source.KeyringRequest

/-!
Gen-2 Backing, B3 (`Pending.BackingRequest`): `backingRequest_proved_of`, conditional on
`UpdateAccountingBackingNe`.

Claims: the strategy claim only touches the claimant's strategy keys and parked token
worlds other than the CDO's, so with `CdoDoesNotRequestItself` the CDO's strategy shares
(`map 101 this`), the CDO's own slots and the tranche supplies are framed.

Requests: skim + `_updateAccounting` preserves `BackingInv` (`hacc`); both instant and
non-instant strategy requests burn at most `und` from the CDO's strategy balance (with
`CdoDoesNotRequestItself` preventing user-mint aliasing, and `RecoveryOpenOrInstant`
ensuring `interest = 0` and hence `net ≤ und` in the finalized-recovery branch);
`_withdrawOps` drops the tranche NAV by `und` and preserves `SupplyZeroImpliesNavZero`.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingRequestProof
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.Invariant
open BackingDefs BackingShardAccounting
open Invariant.InstantClaimClosure

/-- `backingInv_of_frame` with only the address-slot reads (not the parked address words). -/
theorem backingInv_of_reads {s u : ContractState} (hb : BackingInv s)
    (hadr : ∀ n, u.readAddrSlot n = s.readAddrSlot n) (hthis : u.thisAddress = s.thisAddress)
    (h222 : u.readSlot 222 = s.readSlot 222) (h223 : u.readSlot 223 = s.readSlot 223)
    (h225 : u.readSlot 225 = s.readSlot 225) (h243 : u.readSlot 243 = s.readSlot 243)
    (hsa : Price1Proof.supplyOf u (s.readAddrSlot 214) = Price1Proof.supplyOf s (s.readAddrSlot 214))
    (hsb : Price1Proof.supplyOf u (s.readAddrSlot 215) = Price1Proof.supplyOf s (s.readAddrSlot 215))
    (hst : u.storageWords (.scoped (s.readAddrSlot 213).toNat (.map 101 s.thisAddress)) =
      s.storageWords (.scoped (s.readAddrSlot 213).toNat (.map 101 s.thisAddress))) :
    BackingInv u := by
  have h0 := hb.supplyZero
  unfold SupplyZeroImpliesNavZero at h0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hb.fees_le
    simp only [pendingMgmtFeesOf, unclaimedFeesOf, Price1.pendingManagementFeesOf,
      Price1.unclaimedFeesOf] at this ⊢
    show (u.readSlot 243).val ≤ (u.readSlot 225).val
    rw [h243, h225]; exact this
  · have := hb.backing
    simp only [navAAOf, navBBOf, stratBalOf, pendingMgmtFeesOf, unclaimedFeesOf,
      Price1.pendingManagementFeesOf, Price1.unclaimedFeesOf] at this ⊢
    show (u.readSlot 222).val + (u.readSlot 223).val + ((u.readSlot 225).val - (u.readSlot 243).val) ≤
      (u.storageWords (.scoped (u.readAddrSlot 213).toNat (.map 101 u.thisAddress))).val
    rw [h222, h223, h225, h243, hadr, hthis, hst]
    exact this
  · unfold SupplyZeroImpliesNavZero
    show ((Price1Proof.supplyOf u (u.readAddrSlot 214)).val = 0 → (u.readSlot 222).val = 0) ∧
      ((Price1Proof.supplyOf u (u.readAddrSlot 215)).val = 0 → (u.readSlot 223).val = 0)
    rw [hadr, hadr, hsa, hsb, h222, h223]
    exact h0
  · show u.readAddrSlot 228 ≠ u.thisAddress
    rw [hadr, hthis]; exact hb.feeReceiver_ne
  · show u.readAddrSlot 101 ≠ u.thisAddress
    rw [hadr, hthis]; exact hb.owner_ne

/-- The strategy withdraw claim leaves every parked slot outside the strategy's own id. -/
theorem withdrawClaimPost_foreign {ctx : Contracts.ExecutableCallContext} {e q : ContractState}
    {u : Address} {amount : Uint256} (hp : WithdrawClaimPost ctx e q u amount) (c n : Nat)
    (hc : c ≠ e.thisAddress.toNat) :
    q.storageWords (.contractSlot c n) = e.storageWords (.contractSlot c n) := by
  rcases hp.2 with ⟨_, _, hpd⟩ | ⟨d, l, aD, aL, aF, hd, hl, hf, _⟩
  · rcases hpd.2 with ⟨_, rfl⟩ | ⟨_, m, hm, ha, _, hr⟩
    · rfl
    · rw [recovery_payment_foreign_slots hr c n (by rw [ha]; exact hc), hm]
      simp [postDefaultBurnWords]
  · have hdT : d.thisAddress = e.thisAddress ∧
        d.storageWords (.contractSlot c n) = e.storageWords (.contractSlot c n) := by
      rcases hd with ⟨_, rfl, _⟩ | ⟨_, _, hd⟩
      · exact ⟨rfl, rfl⟩
      · refine ⟨(defaultedClaimPost_wiring hd).1, ?_⟩
        obtain ⟨_, m, hm, ha, _, hr⟩ := hd
        rw [recovery_payment_foreign_slots hr c n (by rw [ha]; exact hc), hm]
        simp [defaultedBurnWords, clearedWords]
    have hlT : l.thisAddress = d.thisAddress := (lossAdjustedClaimPost_wiring hl).1
    have hl' : l.storageWords (.contractSlot c n) = d.storageWords (.contractSlot c n) := by
      obtain ⟨_, m, hm, ha, _, hr⟩ := hl
      rw [funded_payment_foreign_slots hr c n (by rw [ha, hdT.1]; exact hc), hm]
      simp [lossBurnWords, clearedWords]
    obtain ⟨⟨_, m, hm, ha, _, hr⟩, _⟩ := hf
    rw [funded_payment_foreign_slots hr c n (by rw [ha, hlT, hdT.1]; exact hc), hm, ← hdT.2, ← hl']
    simp [fundedWords, settledWords]

/-- The strategy instant claim leaves every parked slot outside the strategy's own id. -/
theorem instantClaimPost_foreign {e q : ContractState} {u : Address}
    (hp : InstantClaimPost e q u) (c n : Nat) (hc : c ≠ e.thisAddress.toNat) :
    q.storageWords (.contractSlot c n) = e.storageWords (.contractSlot c n) := by
  obtain ⟨_, d, hd, hf⟩ := hp
  have hdthis : d.thisAddress = e.thisAddress := by
    rcases hd with ⟨_, _, basis, hd⟩ | ⟨_, rfl⟩
    · exact (defaultInstantClaimPost_wiring hd).1
    · rfl
  rw [funded_foreign_slots hf c n (by rw [hdthis]; exact hc)]
  rcases hd with ⟨_, _, basis, hd⟩ | ⟨_, rfl⟩
  · exact default_foreign_slots hd c n hc
  · rfl

/-- Tranche supply transport across the claim hop. -/
theorem claim_supplyOf {s q : ContractState} {tr : Address}
    (h1 : s.thisAddress ≠ tr) (h2 : tr ≠ strategyOf s)
    (hq : q.storageWords (.contractSlot tr.toNat 2) =
      (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot tr.toNat 2)) :
    Price1Proof.supplyOf (s.exitHop q s.thisAddress (strategyOf s)) tr = Price1Proof.supplyOf s tr := by
  unfold Price1Proof.supplyOf
  change (if s.thisAddress = tr then _ else _) = (if s.thisAddress = tr then _ else _)
  rw [if_neg h1, if_neg h1]
  change (s.exitHop q s.thisAddress (strategyOf s)).storageWords (.contractSlot tr.toNat 2) =
    s.storageWords (.contractSlot tr.toNat 2)
  rw [exitHop_contractSlot_other_word s q _ _ _ _ (natne h1.symm) (natne h2), hq,
    enterHop_contractSlot_other s _ _ _ _ (natne h1.symm) (natne h2)]

theorem strat_hSU {s : ContractState} (hD : DeploymentWiring s) :
    (strategyOf s).toNat ≠ (StepsCdo.stratTok s (strategyOf s) 204).toNat := by
  change (strategyOf s).toNat ≠
    (wordToAddress (s.storageWords (.scoped (strategyOf s).toNat (.addr 204)))).toNat
  rw [hD.cdo.strat_tok]
  exact natne hD.cdo.strat_ne_tok

/-- B3 claim conjunct. -/
theorem backingInv_claimWithdraw {ctx : Contracts.ExecutableCallContext} {s t : ContractState}
    (hD : DeploymentWiring s) (hself : CdoDoesNotRequestItself s) (hb : BackingInv s)
    (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t) : BackingInv t := by
  have hI := deployment_cdoFrm hD (fun _ => True)
  have hc := (cdo_claimWithdrawRequest_frame (strategyOf s) (tokenOf s) ctx s () t hI h).1
  obtain ⟨amount, q, hp, ht⟩ := cdo_claimWithdrawRequest_success hI (strat_hSU hD) h
  have hne : s.thisAddress ≠ s.sender := fun e => hself e.symm
  have hfor (tr : Address) (h2 : tr ≠ strategyOf s) :
      q.storageWords (.contractSlot tr.toNat 2) =
        (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot tr.toNat 2) :=
    withdrawClaimPost_foreign hp _ _ (natne h2)
  have hsa := claim_supplyOf hD.cdo.ne_aa hD.tranche_fresh.2.1 (hfor _ hD.tranche_fresh.2.1)
  have hsb := claim_supplyOf hD.cdo.ne_bb hD.tranche_fresh.2.2.2 (hfor _ hD.tranche_fresh.2.2.2)
  have hst : (s.exitHop q s.thisAddress (strategyOf s)).storageWords
      (.scoped (strategyOf s).toNat (.map 101 s.thisAddress)) =
      s.storageWords (.scoped (strategyOf s).toNat (.map 101 s.thisAddress)) := by
    rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl,
      G1Apr0.withdrawClaimPost_key_frame hp _ (Or.inr rfl) (by simp [FundedKey, hne])
        (by simp [PostDefaultKey, hne]) (by intro e; simp [DefaultedKey, hne])
        (by intro e; simp [LossAdjustedKey, hne]),
      ClaimCore.enterHop_plainNonSlot s _ _ _ rfl]
  rw [← ht] at hsa hsb hst
  have h213 : s.readAddrSlot 213 = strategyOf s := hD.cdo.stratTok_eq
  rw [← h213] at hst
  exact backingInv_of_reads hb hc.addr_eq hc.this_eq (hc.keep_eq _ (Or.inl trivial))
    (hc.keep_eq _ (Or.inl trivial)) (hc.keep_eq _ (Or.inl trivial)) (hc.keep_eq _ (Or.inl trivial))
    hsa hsb hst

/-- B3 instant-claim conjunct. -/
theorem backingInv_claimInstant {ctx : Contracts.ExecutableCallContext} {s t : ContractState}
    (hD : DeploymentWiring s) (hself : CdoDoesNotRequestItself s) (hb : BackingInv s)
    (h : IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success () t) : BackingInv t := by
  have hI := deployment_cdoFrm hD (fun _ => True)
  have hc := (cdo_claimInstantWithdrawRequest_frame (strategyOf s) (tokenOf s) ctx s () t hI h).1
  obtain ⟨_, q, hp, ht⟩ := cdo_claimInstantWithdrawRequest_success hI (strat_hSU hD) h
  have hne : s.thisAddress ≠ s.sender := fun e => hself e.symm
  have hfor (tr : Address) (h2 : tr ≠ strategyOf s) :
      q.storageWords (.contractSlot tr.toNat 2) =
        (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot tr.toNat 2) :=
    instantClaimPost_foreign hp _ _ (natne h2)
  have hsa := claim_supplyOf hD.cdo.ne_aa hD.tranche_fresh.2.1 (hfor _ hD.tranche_fresh.2.1)
  have hsb := claim_supplyOf hD.cdo.ne_bb hD.tranche_fresh.2.2.2 (hfor _ hD.tranche_fresh.2.2.2)
  have hst : (s.exitHop q s.thisAddress (strategyOf s)).storageWords
      (.scoped (strategyOf s).toNat (.map 101 s.thisAddress)) =
      s.storageWords (.scoped (strategyOf s).toNat (.map 101 s.thisAddress)) := by
    rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl,
      G1Apr0.instantClaimPost_key_frame hp _ (Or.inr rfl) (by intro e; simp [DefaultInstantKey, hne]),
      ClaimCore.enterHop_plainNonSlot s _ _ _ rfl]
  rw [← ht] at hsa hsb hst
  have h213 : s.readAddrSlot 213 = strategyOf s := hD.cdo.stratTok_eq
  rw [← h213] at hst
  exact backingInv_of_reads hb hc.addr_eq hc.this_eq (hc.keep_eq _ (Or.inl trivial))
    (hc.keep_eq _ (Or.inl trivial)) (hc.keep_eq _ (Or.inl trivial)) (hc.keep_eq _ (Or.inl trivial))
    hsa hsb hst

/-! ### Request core: strategy balance, hop framing, and `_withdrawOps` -/

theorem uint256_sub_zero (x : Uint256) : EVM.Uint256.sub x 0 = x := by
  apply Core.Uint256.ext
  have h := Verity.Core.Uint256.subNoWrap (a := x) (b := (0 : Uint256)) (Nat.zero_le _)
  exact h.trans (Nat.sub_zero _)

theorem strategyMoveState_bal_sender (e : ContractState) (burn mint : Uint256) (user : Address)
    (hne : user ≠ e.sender) :
    (strategyMoveState e burn mint user).storageWords (.map 101 e.sender) =
      EVM.Uint256.sub (e.readMap 101 e.sender) burn := by
  unfold strategyMoveState
  simp [mapState, ContractState.writeMap, ContractState.writeSlot, hne.symm]

theorem instantRequestState_bal_sender (e : ContractState) (und : Uint256) (user : Address)
    (hne : user ≠ e.sender) :
    (instantRequestState e und user).storageWords (.map 101 e.sender) =
      EVM.Uint256.sub (e.readMap 101 e.sender) und := by
  unfold instantRequestState
  simp [mapState, ContractState.writeMap, ContractState.writeSlot,
    ContractState.writeMapChain, ContractState.writeMapUint, hne.symm]

theorem apr0SettledState_map101 (e : ContractState) (user a : Address) :
    (apr0SettledState e user).storageWords (.map 101 a) = e.storageWords (.map 101 a) := by
  unfold apr0SettledState
  dsimp only
  split_ifs <;> simp [ContractState.writeMapChain]

theorem apr0RequestState_map101 (e : ContractState) (amt : Uint256) (user a : Address) :
    (apr0RequestState e amt user).storageWords (.map 101 a) = e.storageWords (.map 101 a) := by
  unfold apr0RequestState
  dsimp only
  split_ifs <;> simp [ContractState.writeSlot, ContractState.writeMapChain, apr0SettledState_map101]

theorem normalWithdrawState_bal_sender (e : ContractState) (net : Uint256) (user : Address)
    (und endDate : Uint256) (hne : user ≠ e.sender) :
    (normalWithdrawState e net user und endDate).storageWords (.map 101 e.sender) =
      EVM.Uint256.sub (e.readMap 101 e.sender) und := by
  unfold normalWithdrawState
  dsimp only
  split_ifs with h1 h2 h3
  · rw [apr0RequestState_map101]
    simp [mapState, ContractState.writeMap, strategyMoveState_bal_sender _ _ _ _ hne]
  · rw [apr0RequestState_map101]
    simp [mapState, ContractState.writeMap, ContractState.writeSlot,
      strategyMoveState_bal_sender _ _ _ _ hne]
  · simp [ContractState.writeMapChain, mapState, ContractState.writeMap,
      strategyMoveState_bal_sender _ _ _ _ hne]
  · simp [ContractState.writeMapChain, mapState, ContractState.writeMap, ContractState.writeSlot,
      strategyMoveState_bal_sender _ _ _ _ hne]

theorem strategyWithdrawState_bal_sender (e : ContractState) (net : Uint256) (user : Address)
    (und endDate : Uint256) (hne : user ≠ e.sender) :
    (strategyWithdrawState e net user und endDate).storageWords (.map 101 e.sender) =
      if net == 0 then e.readMap 101 e.sender
      else if e.readSlot 225 != 0 then EVM.Uint256.sub (e.readMap 101 e.sender) net
      else EVM.Uint256.sub (e.readMap 101 e.sender) und := by
  unfold strategyWithdrawState
  dsimp only
  have h225 : (requestInitializedState e).readSlot 225 = e.readSlot 225 :=
    requestInitialized_readSlot e 225 (by decide) (by decide) (by decide) (by decide)
  have hsnd : (requestInitializedState e).sender = e.sender := requestInitialized_sender e
  have hrm : (requestInitializedState e).readMap 101 e.sender = e.readMap 101 e.sender :=
    requestInitialized_readMap e 101 e.sender
  rw [h225]
  split_ifs with h0 hfin
  · exact hrm
  · have hne' : user ≠ (requestInitializedState e).sender := by rw [hsnd]; exact hne
    have hm := strategyMoveState_bal_sender (requestInitializedState e) net net user hne'
    rw [hsnd, hrm] at hm
    simp [mapState, ContractState.writeMap, hm]
  · have hne' : user ≠ (requestInitializedState e).sender := by rw [hsnd]; exact hne
    have hm := normalWithdrawState_bal_sender (requestInitializedState e) net user und endDate hne'
    rw [hsnd, hrm] at hm
    exact hm

theorem reqPreState_sw_other (X : ContractState) (strat : Address) (und : Uint256) (tr : Address)
    (k : StorageKey) (hPf : k ≠ .slot pendingWithdrawFeesSlot) (hAd : k ≠ .slot adjustmentSlot) :
    (reqPreState X strat und tr).storageWords k = X.storageWords k := by
  unfold reqPreState
  simp only [ContractState.writeSlot]
  rw [if_neg (by simpa using hAd), if_neg (by simpa using hPf)]

theorem hop_stratBal_eq (X : ContractState) (strat : Address) (f : ContractState → ContractState) :
    (hopEffect X strat f).storageWords (.scoped strat.toNat (.map 101 X.thisAddress)) =
      (f (X.enterHop X.thisAddress strat)).storageWords (.map 101 X.thisAddress) := by
  rw [hopEffect_sw_val _ _ _ _ (by intro _; rfl)]
  simp only [toInner, ite_true]

/-- Core arithmetic + framing for `_withdrawOps` applied to any post-hop state `H` that
framed addresses/fees/NAVs/tranche supplies and burned `burn ≤ und` from the CDO's strategy
token balance. -/
theorem backingInv_withdrawOps_of_hop {U H : ContractState} {strat tok aa bb tr : Address}
    {amt und burn : Uint256}
    (hb : BackingInv U) (hw : CdoWired strat tok aa bb U)
    (htr : tr = aa ∨ tr = bb)
    (hle : und.val ≤ (lastSavedNAVValue U tr).val)
    (hund : und.val = amt.val * (lastSavedNAVValue U tr).val / (supplyAt U tr).val)
    (hburn_le : burn.val ≤ und.val)
    (hHthis : H.thisAddress = U.thisAddress)
    (hHadr : ∀ n, H.readAddrSlot n = U.readAddrSlot n)
    (hH222 : H.readSlot 222 = U.readSlot 222) (hH223 : H.readSlot 223 = U.readSlot 223)
    (hH225 : H.readSlot 225 = U.readSlot 225) (hH243 : H.readSlot 243 = U.readSlot 243)
    (hHsupA : H.storageWords (.contractSlot aa.toNat 2) = U.storageWords (.contractSlot aa.toNat 2))
    (hHsupB : H.storageWords (.contractSlot bb.toNat 2) = U.storageWords (.contractSlot bb.toNat 2))
    (hHbal : H.storageWords (.scoped strat.toNat (.map 101 U.thisAddress)) =
      EVM.Uint256.sub (U.storageWords (.scoped strat.toNat (.map 101 U.thisAddress))) burn) :
    BackingInv (withdrawOpsState H tr amt und) := by
  have hWthis : (withdrawOpsState H tr amt und).thisAddress = U.thisAddress :=
    (BackingShardWriteOff.withdrawOps_this H tr amt und).trans hHthis
  have hWadr (n : Nat) : (withdrawOpsState H tr amt und).readAddrSlot n = U.readAddrSlot n :=
    (BackingShardWriteOff.withdrawOps_addr H tr amt und n).trans (hHadr n)
  have hneTr : U.thisAddress ≠ tr := by
    rcases htr with rfl | rfl
    · exact hw.ne_aa
    · exact hw.ne_bb
  have hneTrH : H.thisAddress ≠ tr := by rw [hHthis]; exact hneTr
  have h225 : (withdrawOpsState H tr amt und).readSlot 225 = U.readSlot 225 :=
    (BackingShardWriteOff.withdrawOps_fee H tr amt und 225 (.inl rfl)).trans hH225
  have h243 : (withdrawOpsState H tr amt und).readSlot 243 = U.readSlot 243 :=
    (BackingShardWriteOff.withdrawOps_fee H tr amt und 243 (.inr rfl)).trans hH243
  have h222 : (withdrawOpsState H tr amt und).readSlot 222 =
      (if tr == U.readAddrSlot aaTrancheSlot then EVM.Uint256.sub (U.readSlot 222) und
       else U.readSlot 222) := by
    have := withdrawOps_lastNAVAA H tr amt und hneTrH
    change (withdrawOpsState H tr amt und).readSlot 222 =
      (if tr == H.readAddrSlot aaTrancheSlot then EVM.Uint256.sub (H.readSlot 222) und
       else H.readSlot 222) at this
    rw [hHadr, hH222] at this
    exact this
  have h223 : (withdrawOpsState H tr amt und).readSlot 223 =
      (if tr == U.readAddrSlot aaTrancheSlot then U.readSlot 223
       else EVM.Uint256.sub (U.readSlot 223) und) := by
    have := withdrawOps_lastNAVBB H tr amt und hneTrH
    change (withdrawOpsState H tr amt und).readSlot 223 =
      (if tr == H.readAddrSlot aaTrancheSlot then H.readSlot 223
       else EVM.Uint256.sub (H.readSlot 223) und) at this
    rw [hHadr, hH223] at this
    exact this
  have h213 : U.readAddrSlot 213 = strat := hw.stratTok_eq
  have haa : U.readAddrSlot 214 = aa := hw.aa_eq
  have hbb : U.readAddrSlot 215 = bb := hw.bb_eq
  have hbal : (withdrawOpsState H tr amt und).storageWords (.scoped strat.toNat (.map 101 U.thisAddress)) =
      EVM.Uint256.sub (U.storageWords (.scoped strat.toNat (.map 101 U.thisAddress))) burn := by
    rw [withdrawOps_frame H tr amt und _ (by rw [hHthis]; simp [OwnAlias, natne hw.ne_strat.symm])
      (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp), hHbal]
  have hsup (x : Address) (hxU : U.thisAddress ≠ x)
      (hHx : H.storageWords (.contractSlot x.toNat 2) = U.storageWords (.contractSlot x.toNat 2)) :
      Price1Proof.supplyOf (withdrawOpsState H tr amt und) x =
        if x = tr then EVM.Uint256.sub (Price1Proof.supplyOf U x) amt
        else Price1Proof.supplyOf U x := by
    unfold Price1Proof.supplyOf
    rw [hWthis, if_neg hxU, if_neg hxU]
    by_cases hx : x = tr
    · subst hx; rw [if_pos rfl]
      exact (withdrawOps_supply H x amt und).trans (congrArg (fun w => EVM.Uint256.sub w amt) hHx)
    · rw [if_neg hx]
      exact (withdrawOps_frame H tr amt und _ (by rw [hHthis]; simp [OwnAlias, natne hxU.symm])
        (by simp [WfKey]) (by simp [natne hx])).trans hHx
  have hsupAt (x : Address) (hxU : U.thisAddress ≠ x) :
      (supplyAt U x).val = (Price1Proof.supplyOf U x).val := by
    unfold supplyAt Price1Proof.supplyOf
    rw [if_neg hxU, if_neg hxU]
    rfl
  have hsupA := hsup aa hw.ne_aa hHsupA
  have hsupB := hsup bb hw.ne_bb hHsupB
  have hback : (U.readSlot 222).val + (U.readSlot 223).val +
      ((U.readSlot 225).val - (U.readSlot 243).val) ≤
      (U.storageWords (.scoped strat.toNat (.map 101 U.thisAddress))).val := by
    have := hb.backing; rw [← h213]; exact this
  have hfees : (U.readSlot 243).val ≤ (U.readSlot 225).val := hb.fees_le
  have hsZ := hb.supplyZero
  unfold SupplyZeroImpliesNavZero at hsZ
  have hsZA : (Price1Proof.supplyOf U aa).val = 0 → (U.readSlot 222).val = 0 := by
    rw [← haa]; exact hsZ.1
  have hsZB : (Price1Proof.supplyOf U bb).val = 0 → (U.readSlot 223).val = 0 := by
    rw [← hbb]; exact hsZ.2
  have hnavs : ((withdrawOpsState H tr amt und).readSlot 222).val +
      ((withdrawOpsState H tr amt und).readSlot 223).val +
      (((withdrawOpsState H tr amt und).readSlot 225).val -
        ((withdrawOpsState H tr amt und).readSlot 243).val) ≤
      ((withdrawOpsState H tr amt und).storageWords (.scoped strat.toNat (.map 101 U.thisAddress))).val ∧
      (((Price1Proof.supplyOf (withdrawOpsState H tr amt und) aa).val = 0 →
        ((withdrawOpsState H tr amt und).readSlot 222).val = 0) ∧
      ((Price1Proof.supplyOf (withdrawOpsState H tr amt und) bb).val = 0 →
        ((withdrawOpsState H tr amt und).readSlot 223).val = 0)) := by
    rw [h225, h243, hbal, hsupA, hsupB]
    rcases htr with rfl | rfl
    · have hA1 : (tr == U.readAddrSlot aaTrancheSlot) = true := beq_iff_eq.mpr haa.symm
      have hA2 : (tr == U.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true := hA1
      rw [if_pos hA1] at h222 h223
      unfold lastSavedNAVValue at hle hund
      rw [if_pos hA2] at hle hund
      rw [hsupAt tr hneTr] at hund
      have hle' : und.val ≤ (U.readSlot 222).val := hle
      have hund' : und.val = amt.val * (U.readSlot 222).val / (Price1Proof.supplyOf U tr).val := hund
      have hn22 : ((withdrawOpsState H tr amt und).readSlot 222).val = (U.readSlot 222).val - und.val := by
        rw [h222]; exact Verity.Core.Uint256.subNoWrap hle'
      have hn23 : ((withdrawOpsState H tr amt und).readSlot 223).val = (U.readSlot 223).val := by
        rw [h223]
      rw [hn22, hn23, if_pos rfl, if_neg hw.aa_ne_bb.symm,
        Verity.Core.Uint256.subNoWrap (show burn.val ≤ _ by omega)]
      refine ⟨by omega, ?_, hsZB⟩
      intro h0
      have heq := BackingShardWriteOff.sub_val_zero h0
      by_cases hs0 : (Price1Proof.supplyOf U tr).val = 0
      · have := hsZA hs0; omega
      · rw [heq, Nat.mul_div_cancel_left _ (by omega)] at hund'; omega
    · have hnA1 : ¬ (tr == U.readAddrSlot aaTrancheSlot) = true := by
        rw [beq_iff_eq]; intro e; exact hw.aa_ne_bb ((e.trans haa).symm)
      have hnA2 : ¬ (tr == U.readAddrSlot IdleCDOCreditVault.AATranche.slot) = true := hnA1
      rw [if_neg hnA1] at h222 h223
      unfold lastSavedNAVValue at hle hund
      rw [if_neg hnA2] at hle hund
      rw [hsupAt tr hneTr] at hund
      have hle' : und.val ≤ (U.readSlot 223).val := hle
      have hund' : und.val = amt.val * (U.readSlot 223).val / (Price1Proof.supplyOf U tr).val := hund
      have hn23 : ((withdrawOpsState H tr amt und).readSlot 223).val = (U.readSlot 223).val - und.val := by
        rw [h223]; exact Verity.Core.Uint256.subNoWrap hle'
      have hn22 : ((withdrawOpsState H tr amt und).readSlot 222).val = (U.readSlot 222).val := by
        rw [h222]
      rw [hn22, hn23, if_pos rfl, if_neg hw.aa_ne_bb,
        Verity.Core.Uint256.subNoWrap (show burn.val ≤ _ by omega)]
      refine ⟨by omega, hsZA, ?_⟩
      intro h0
      have heq := BackingShardWriteOff.sub_val_zero h0
      by_cases hs0 : (Price1Proof.supplyOf U tr).val = 0
      · have := hsZB hs0; omega
      · rw [heq, Nat.mul_div_cancel_left _ (by omega)] at hund'; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ((withdrawOpsState H tr amt und).readSlot 243).val ≤
      ((withdrawOpsState H tr amt und).readSlot 225).val
    rw [h243, h225]; exact hfees
  · show ((withdrawOpsState H tr amt und).readSlot 222).val +
      ((withdrawOpsState H tr amt und).readSlot 223).val +
      (((withdrawOpsState H tr amt und).readSlot 225).val -
        ((withdrawOpsState H tr amt und).readSlot 243).val) ≤
      ((withdrawOpsState H tr amt und).storageWords
        (.scoped ((withdrawOpsState H tr amt und).readAddrSlot 213).toNat
          (.map 101 (withdrawOpsState H tr amt und).thisAddress))).val
    rw [hWadr, hWthis, h213]; exact hnavs.1
  · unfold SupplyZeroImpliesNavZero
    show ((Price1Proof.supplyOf (withdrawOpsState H tr amt und)
        ((withdrawOpsState H tr amt und).readAddrSlot 214)).val = 0 →
        ((withdrawOpsState H tr amt und).readSlot 222).val = 0) ∧
      ((Price1Proof.supplyOf (withdrawOpsState H tr amt und)
        ((withdrawOpsState H tr amt und).readAddrSlot 215)).val = 0 →
        ((withdrawOpsState H tr amt und).readSlot 223).val = 0)
    rw [hWadr, hWadr, haa, hbb]; exact hnavs.2
  · show (withdrawOpsState H tr amt und).readAddrSlot 228 ≠
      (withdrawOpsState H tr amt und).thisAddress
    rw [hWadr, hWthis]; exact hb.feeReceiver_ne
  · show (withdrawOpsState H tr amt und).readAddrSlot 101 ≠
      (withdrawOpsState H tr amt und).thisAddress
    rw [hWadr, hWthis]; exact hb.owner_ne

/-- `BackingInv` on the instant-request post-state. -/
theorem backingInv_reqInstantState {U : ContractState} {strat tok aa bb tr : Address}
    {amt und : Uint256}
    (hb : BackingInv U) (hw : CdoWired strat tok aa bb U)
    (haS : aa ≠ strat) (hbS : bb ≠ strat) (htr : tr = aa ∨ tr = bb)
    (hself : CdoDoesNotRequestItself U)
    (hle : und.val ≤ (lastSavedNAVValue U tr).val)
    (hund : und.val = amt.val * (lastSavedNAVValue U tr).val / (supplyAt U tr).val) :
    BackingInv (reqInstantState U strat amt und tr) := by
  unfold reqInstantState
  have hfr (k : StorageKey) (hk : ¬ OwnAlias U.thisAddress.toNat k) (hwf : WfKey k)
      (hSt : ¬ StratReqW U.thisAddress strat U.sender k) :
      (hopEffect U strat (fun w => instantRequestState w und U.sender)).storageWords k =
        U.storageWords k :=
    strategyInstantHop_frame U strat und U.sender k hk hwf hSt
  have hbal : (hopEffect U strat (fun w => instantRequestState w und U.sender)).storageWords
      (.scoped strat.toNat (.map 101 U.thisAddress)) =
      EVM.Uint256.sub (U.storageWords (.scoped strat.toNat (.map 101 U.thisAddress))) und := by
    rw [hop_stratBal_eq]
    have hsnd : (U.enterHop U.thisAddress strat).sender = U.thisAddress := rfl
    have hne : U.sender ≠ (U.enterHop U.thisAddress strat).sender := hself
    have hm := instantRequestState_bal_sender (U.enterHop U.thisAddress strat) und U.sender hne
    have hrm : (U.enterHop U.thisAddress strat).readMap 101 U.thisAddress =
        U.storageWords (.scoped strat.toNat (.map 101 U.thisAddress)) :=
      ClaimCore.enterHop_plainNonSlot (s := U) (A := U.thisAddress) (B := strat)
        (.map 101 U.thisAddress) rfl
    rw [hsnd, hrm] at hm
    exact hm
  exact backingInv_withdrawOps_of_hop (burn := und) hb hw htr hle hund (Nat.le_refl _) rfl
    (fun n => congrArg wordToAddress (hfr (.addr n) (by simp [OwnAlias]) (by simp [WfKey]) (by simp [StratReqW])))
    (hfr (.slot 222) (by simp [OwnAlias]) (by simp [WfKey]) (by simp [StratReqW]))
    (hfr (.slot 223) (by simp [OwnAlias]) (by simp [WfKey]) (by simp [StratReqW]))
    (hfr (.slot 225) (by simp [OwnAlias]) (by simp [WfKey]) (by simp [StratReqW]))
    (hfr (.slot 243) (by simp [OwnAlias]) (by simp [WfKey]) (by simp [StratReqW]))
    (hfr (.contractSlot aa.toNat 2) (by simp [OwnAlias, natne hw.ne_aa.symm]) (by simp [WfKey])
      (by simp [StratReqW, natne haS]))
    (hfr (.contractSlot bb.toNat 2) (by simp [OwnAlias, natne hw.ne_bb.symm]) (by simp [WfKey])
      (by simp [StratReqW, natne hbS]))
    hbal

/-- `BackingInv` on the non-instant-request post-state. -/
theorem backingInv_reqNormalState {U : ContractState} {strat tok aa bb tr : Address}
    {amt und : Uint256}
    (hb : BackingInv U) (hw : CdoWired strat tok aa bb U)
    (haS : aa ≠ strat) (hbS : bb ≠ strat) (htr : tr = aa ∨ tr = bb)
    (hrec : U.storageWords (.contractSlot strat.toNat 225) = 0 ∨ U.readSlot epochDurationSlot = 0)
    (hself : CdoDoesNotRequestItself U)
    (hle : und.val ≤ (lastSavedNAVValue U tr).val)
    (hund : und.val = amt.val * (lastSavedNAVValue U tr).val / (supplyAt U tr).val)
    (hfees : (reqFees U strat und tr).val ≤
      (EVM.Uint256.add und (reqInterest U strat und tr)).val) :
    BackingInv (reqNormalState U strat amt und tr) := by
  unfold reqNormalState
  set P := reqPreState U strat und tr
  set H := hopEffect P strat (fun w =>
    strategyWithdrawState w (reqNet U strat und tr) U.sender und
      (w.storageWords (.contractSlot U.thisAddress.toNat 290)))
  have hPthis : P.thisAddress = U.thisAddress := rfl
  have hfr (k : StorageKey) (hk : ¬ OwnAlias U.thisAddress.toNat k) (hwf : WfKey k)
      (hPf : k ≠ .slot pendingWithdrawFeesSlot) (hAd : k ≠ .slot adjustmentSlot)
      (hSt : ¬ StratReqW U.thisAddress strat U.sender k) :
      H.storageWords k = U.storageWords k := by
    have h1 := strategyWithdrawHop_frame P strat (reqNet U strat und tr) und U.sender k
      (by simpa [P, hPthis] using hk) hwf (by simpa [P, hPthis] using hSt)
    exact h1.trans (reqPreState_sw_other U strat und tr k hPf hAd)
  have hPbal : P.storageWords (.scoped strat.toNat (.map 101 U.thisAddress)) =
      U.storageWords (.scoped strat.toNat (.map 101 U.thisAddress)) :=
    reqPreState_sw_other U strat und tr _ (by simp) (by simp)
  have hP225 : P.storageWords (.contractSlot strat.toNat 225) =
      U.storageWords (.contractSlot strat.toNat 225) :=
    reqPreState_sw_other U strat und tr _ (by simp) (by simp)
  have hburn : ∃ burn : Uint256,
      H.storageWords (.scoped strat.toNat (.map 101 U.thisAddress)) =
        EVM.Uint256.sub (U.storageWords (.scoped strat.toNat (.map 101 U.thisAddress))) burn ∧
      burn.val ≤ und.val := by
    have hstep : H.storageWords (.scoped strat.toNat (.map 101 U.thisAddress)) =
        (strategyWithdrawState (P.enterHop P.thisAddress strat) (reqNet U strat und tr) U.sender und
          ((P.enterHop P.thisAddress strat).storageWords (.contractSlot U.thisAddress.toNat 290))).storageWords
          (.map 101 U.thisAddress) := by
      simpa [H, hPthis] using hop_stratBal_eq P strat (fun w =>
        strategyWithdrawState w (reqNet U strat und tr) U.sender und
          (w.storageWords (.contractSlot U.thisAddress.toNat 290)))
    have hsnd : (P.enterHop P.thisAddress strat).sender = U.thisAddress := hPthis
    have hne : U.sender ≠ (P.enterHop P.thisAddress strat).sender := by
      rw [hsnd]; exact hself
    have hm := strategyWithdrawState_bal_sender (P.enterHop P.thisAddress strat)
      (reqNet U strat und tr) U.sender und
      ((P.enterHop P.thisAddress strat).storageWords (.contractSlot U.thisAddress.toNat 290)) hne
    have hrm : (P.enterHop P.thisAddress strat).readMap 101 U.thisAddress =
        U.storageWords (.scoped strat.toNat (.map 101 U.thisAddress)) := by
      change (P.enterHop P.thisAddress strat).storageWords (.map 101 U.thisAddress) = _
      rw [← hPthis, ClaimCore.enterHop_plainNonSlot (s := P) (A := P.thisAddress) (B := strat)
        (.map 101 P.thisAddress) rfl, hPthis, hPbal]
    have h225 : (P.enterHop P.thisAddress strat).readSlot 225 =
        U.storageWords (.contractSlot strat.toNat 225) := by
      change (P.enterHop P.thisAddress strat).storageWords (.slot 225) = _
      rw [ClaimCore.enterHop_slot (s := P) (A := P.thisAddress) (B := strat) 225, hP225]
    rw [hstep]
    rw [hsnd, hrm, h225] at hm
    rw [hm]
    by_cases h0 : (reqNet U strat und tr == 0) = true
    · rw [if_pos h0]
      exact ⟨0, (uint256_sub_zero _).symm, Nat.zero_le _⟩
    · rw [if_neg h0]
      by_cases hfin : (U.storageWords (.contractSlot strat.toNat 225) != 0) = true
      · rw [if_pos hfin]
        have hnz : U.storageWords (.contractSlot strat.toNat 225) ≠ 0 := by simpa using hfin
        have hed : U.readSlot epochDurationSlot = 0 := hrec.resolve_left hnz
        have hint : reqInterest U strat und tr = 0 := by
          unfold reqInterest withdrawInterestValue
          simp [hed]
        have hadd : EVM.Uint256.add und (reqInterest U strat und tr) = und := by
          rw [hint]; exact Core.Uint256.add_zero und
        have haddv : (EVM.Uint256.add und (reqInterest U strat und tr)).val = und.val :=
          congrArg Core.Uint256.val hadd
        have hfees' : (reqFees U strat und tr).val ≤ und.val := by omega
        have hnet_val : (reqNet U strat und tr).val = und.val - (reqFees U strat und tr).val := by
          unfold reqNet; rw [hadd]; exact Verity.Core.Uint256.subNoWrap hfees'
        exact ⟨reqNet U strat und tr, rfl, by omega⟩
      · rw [if_neg hfin]
        exact ⟨und, rfl, Nat.le_refl _⟩
  obtain ⟨burn, hHbal, hburn_le⟩ := hburn
  exact backingInv_withdrawOps_of_hop hb hw htr hle hund hburn_le rfl
    (fun n => congrArg wordToAddress (hfr (.addr n) (by simp [OwnAlias]) (by simp [WfKey])
      (by simp) (by simp) (by simp [StratReqW])))
    (hfr (.slot 222) (by simp [OwnAlias]) (by simp [WfKey]) (by decide) (by decide) (by simp [StratReqW]))
    (hfr (.slot 223) (by simp [OwnAlias]) (by simp [WfKey]) (by decide) (by decide) (by simp [StratReqW]))
    (hfr (.slot 225) (by simp [OwnAlias]) (by simp [WfKey]) (by decide) (by decide) (by simp [StratReqW]))
    (hfr (.slot 243) (by simp [OwnAlias]) (by simp [WfKey]) (by decide) (by decide) (by simp [StratReqW]))
    (hfr (.contractSlot aa.toNat 2) (by simp [OwnAlias, natne hw.ne_aa.symm]) (by simp [WfKey])
      (by simp) (by simp) (by simp [StratReqW, natne haS]))
    (hfr (.contractSlot bb.toNat 2) (by simp [OwnAlias, natne hw.ne_bb.symm]) (by simp [WfKey])
      (by simp) (by simp) (by simp [StratReqW, natne hbS]))
    hHbal

/-- Instant-tail execution preserves `BackingInv`. -/
theorem reqInstant_backing {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amt und v : Uint256} {snd : Address} {U t : ContractState} {e c r}
    (hb : BackingInv U) (hw : CdoWired strat tok aa bb U)
    (haS : aa ≠ strat) (hbS : bb ≠ strat) (htr : tr = aa ∨ tr = bb)
    (hself : CdoDoesNotRequestItself U)
    (hund : und.val = amt.val * (lastSavedNAVValue U tr).val / (supplyAt U tr).val)
    (hsnd : snd = U.sender)
    (h : (do
      IdleCDOEpochVariant._strategyRequestInstantWithdraw ctx strat und snd
      IdleCDOEpochVariant._withdrawOps ctx amt und tr
      Pure.pure und : Contract Uint256) (withJ U e c r) = .success v t) :
    BackingInv t := by
  subst hsnd
  have hneTr : U.thisAddress ≠ tr := by rcases htr with rfl | rfl; exact hw.ne_aa; exact hw.ne_bb
  have hres := reqInstant_success (hw.withJ' (e := e) (c := c) (r := r)) (by simpa using hneTr) rfl h
  rw [reqInstantState_withJ] at hres
  peel _r s1 hreq
  have hJ := strategyRequestInstantWithdraw_hop (hw.withJ' (e := e) (c := c) (r := r)) hreq
  rw [hopEffect_withJ (f := fun w => instantRequestState w und U.sender)
    (fun Y e' c' r' => instantRequestState_withJ Y e' c' r' _ _)] at hJ
  obtain ⟨e1, c1, r1, rfl⟩ := hJ.of_withJ.exists'
  peel _u s2 hwo
  have hle1 := BackingShardWriteOff.withdrawOps_und_le (by simpa using hneTr) hwo
  have hnav : lastSavedNAVValue (withJ (hopEffect U strat (fun w => instantRequestState w und U.sender)) e1 c1 r1) tr =
      lastSavedNAVValue U tr := by
    rw [lastSavedNAVValue_withJ]
    unfold lastSavedNAVValue
    have hfr (k : StorageKey) (hk : ¬ OwnAlias U.thisAddress.toNat k) (hwf : WfKey k)
        (hSt : ¬ StratReqW U.thisAddress strat U.sender k) :
        (hopEffect U strat (fun w => instantRequestState w und U.sender)).storageWords k = U.storageWords k :=
      strategyInstantHop_frame U strat und U.sender k hk hwf hSt
    have hA : (hopEffect U strat (fun w => instantRequestState w und U.sender)).readAddrSlot
        IdleCDOCreditVault.AATranche.slot = U.readAddrSlot IdleCDOCreditVault.AATranche.slot :=
      congrArg wordToAddress (hfr (.addr _) (by simp [OwnAlias]) (by simp [WfKey]) (by simp [StratReqW]))
    have h22 : (hopEffect U strat (fun w => instantRequestState w und U.sender)).readSlot lastNAVAASlot =
        U.readSlot lastNAVAASlot :=
      hfr (.slot _) (by simp [OwnAlias]) (by simp [WfKey]) (by simp [StratReqW])
    have h23 : (hopEffect U strat (fun w => instantRequestState w und U.sender)).readSlot lastNAVBBSlot =
        U.readSlot lastNAVBBSlot :=
      hfr (.slot _) (by simp [OwnAlias]) (by simp [WfKey]) (by simp [StratReqW])
    rw [hA, h22, h23]
  rw [hnav] at hle1
  exact BackingShardWriteOff.backingInv_of_jrnl
    (backingInv_reqInstantState hb hw haS hbS htr hself hle1 hund) hres.2.of_withJ

/-- Non-instant-tail execution preserves `BackingInv`. -/
theorem reqNormal_backing {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amt und v : Uint256} {snd : Address} {U t : ContractState} {e c r}
    (href : RefinesPareto ctx U.thisAddress strat tok)
    (hb : BackingInv U) (hw : CdoWired strat tok aa bb U)
    (haS : aa ≠ strat) (hbS : bb ≠ strat) (htr : tr = aa ∨ tr = bb)
    (hrec : U.storageWords (.contractSlot strat.toNat 225) = 0 ∨ U.readSlot epochDurationSlot = 0)
    (hself : CdoDoesNotRequestItself U)
    (hund : und.val = amt.val * (lastSavedNAVValue U tr).val / (supplyAt U tr).val)
    (hsnd : snd = U.sender)
    (h : (do
      let __discr ← IdleCDOEpochVariant._calcInterestWithdrawRequest ctx und tr
      let totalFees ← IdleCDOEpochVariant._totalWithdrawFees und __discr.1
      let gross ← Stdlib.Math.addPanic und __discr.1
      let net ← Stdlib.Math.subPanic gross totalFees
      let _pendingWithdrawFees ← getStorage IdleCDOEpochVariant.pendingWithdrawFees
      let feesNext ← Stdlib.Math.addPanic _pendingWithdrawFees totalFees
      setStorage IdleCDOEpochVariant.pendingWithdrawFees feesNext
      let adjustment ← getStorage IdleCDOEpochVariant.interestForOverUnderPerformance
      let adjustmentNext ← Stdlib.Math.addPanic (toInt256 adjustment) __discr.2
      setStorage IdleCDOEpochVariant.interestForOverUnderPerformance (toUint256 adjustmentNext)
      IdleCDOEpochVariant._strategyRequestWithdraw ctx strat net snd und
      IdleCDOEpochVariant._withdrawOps ctx amt und tr
      Pure.pure net : Contract Uint256) (withJ U e c r) = .success v t) :
    BackingInv t := by
  subst hsnd
  have hneTr : U.thisAddress ≠ tr := by rcases htr with rfl | rfl; exact hw.ne_aa; exact hw.ne_bb
  have hres := reqNormal_success (by simpa using href) (hw.withJ' (e := e) (c := c) (r := r))
    (by simpa using hneTr) rfl h
  rw [reqNormalState_withJ] at hres
  peel dsc s1 hci
  obtain ⟨hciv, hcij⟩ := calcInterestWithdrawRequest_value (by simpa using href)
    (hw.withJ' (e := e) (c := c) (r := r)) hci
  obtain ⟨e1a, c1a, r1a, rfl⟩ := hcij.of_withJ.exists'
  subst hciv
  dsimp only at h
  peel tf s2 htf
  obtain ⟨htfv, htff⟩ := totalWithdrawFees_value htf
  obtain ⟨e1, c1, r1, rfl⟩ := (frame_jrnl htff).of_withJ.exists'
  astepE gross hgross
  rw [bindM_success] at h
  obtain ⟨net, s2b, hnetS, h⟩ := h
  obtain ⟨hsub, rfl⟩ := subU_success.mp hnetS
  have hfees_le : (reqFees U strat und tr).val ≤
      (EVM.Uint256.add und (reqInterest U strat und tr)).val := by
    have h0 := (safeSubU_some hsub).1
    rw [htfv, totalWithdrawFeesValue_withJ, hgross] at h0
    simpa [reqFees, reqInterest] using h0
  gget pw hpw
  astepE fn hfn
  peel _w s3 hst3
  obtain rfl := setStorage_inv hst3
  gget adj hadj
  rw [bindM_success] at h
  obtain ⟨an, _, hsAn, h⟩ := h
  obtain ⟨hchk, rfl⟩ := addI_success.mp hsAn
  peel _w2 s4 hst4
  obtain rfl := setStorage_inv hst4
  peel _r s5 hreq
  set P0 := ((withJ U e1 c1 r1).writeSlot IdleCDOEpochVariant.pendingWithdrawFees.slot fn).writeSlot
      IdleCDOEpochVariant.interestForOverUnderPerformance.slot (toUint256 an)
  have hk : AddrKeep U P0 :=
    ((keep_withJ U e1 c1 r1).trans (AddrKeep.writeSlot _ _ _)).trans (AddrKeep.writeSlot _ _ _)
  have hJ := strategyRequestWithdraw_hop (href_of_keep href hk) (hw.of_keep hk) hreq
  obtain ⟨e2, c2, r2, rfl⟩ := hJ.exists'
  peel _u s6 hwo
  have hle1 := BackingShardWriteOff.withdrawOps_und_le (by simpa [P0] using hneTr) hwo
  have hnav : lastSavedNAVValue (withJ (hopEffect P0 strat
        (fun w => strategyWithdrawState w net U.sender und
          (w.storageWords (.contractSlot P0.thisAddress.toNat 290)))) e2 c2 r2) tr =
      lastSavedNAVValue U tr := by
    rw [lastSavedNAVValue_withJ]
    have hP0 (k : StorageKey) (hPf : k ≠ .slot pendingWithdrawFeesSlot) (hAd : k ≠ .slot adjustmentSlot) :
        P0.storageWords k = U.storageWords k := by
      simp only [P0, ContractState.writeSlot]
      rw [if_neg (by simpa [adjustmentSlot] using hAd), if_neg (by simpa [pendingWithdrawFeesSlot] using hPf)]
      rfl
    have hfr (k : StorageKey) (hk' : ¬ OwnAlias U.thisAddress.toNat k) (hwf : WfKey k)
        (hPf : k ≠ .slot pendingWithdrawFeesSlot) (hAd : k ≠ .slot adjustmentSlot)
        (hSt : ¬ StratReqW U.thisAddress strat U.sender k) :
        (hopEffect P0 strat (fun w => strategyWithdrawState w net U.sender und
          (w.storageWords (.contractSlot P0.thisAddress.toNat 290)))).storageWords k = U.storageWords k := by
      have h1 := strategyWithdrawHop_frame P0 strat net und U.sender k
        (by simpa [P0] using hk') hwf (by simpa [P0] using hSt)
      exact h1.trans (hP0 k hPf hAd)
    unfold lastSavedNAVValue
    have hA : (hopEffect P0 strat (fun w => strategyWithdrawState w net U.sender und
        (w.storageWords (.contractSlot P0.thisAddress.toNat 290)))).readAddrSlot
        IdleCDOCreditVault.AATranche.slot = U.readAddrSlot IdleCDOCreditVault.AATranche.slot :=
      congrArg wordToAddress (hfr (.addr _) (by simp [OwnAlias]) (by simp [WfKey]) (by simp) (by simp)
        (by simp [StratReqW]))
    have h22 : (hopEffect P0 strat (fun w => strategyWithdrawState w net U.sender und
        (w.storageWords (.contractSlot P0.thisAddress.toNat 290)))).readSlot lastNAVAASlot =
        U.readSlot lastNAVAASlot :=
      hfr (.slot _) (by simp [OwnAlias]) (by simp [WfKey]) (by decide) (by decide) (by simp [StratReqW])
    have h23 : (hopEffect P0 strat (fun w => strategyWithdrawState w net U.sender und
        (w.storageWords (.contractSlot P0.thisAddress.toNat 290)))).readSlot lastNAVBBSlot =
        U.readSlot lastNAVBBSlot :=
      hfr (.slot _) (by simp [OwnAlias]) (by simp [WfKey]) (by decide) (by decide) (by simp [StratReqW])
    rw [hA, h22, h23]
  rw [hnav] at hle1
  exact BackingShardWriteOff.backingInv_of_jrnl
    (backingInv_reqNormalState hb hw haS hbS htr hrec hself hle1 hund hfees_le) hres.2.1.of_withJ

/-- `epochPrelude` preserves `Pending.RecoveryOpenOrInstant` (expressed at `strat`). -/
theorem prelude_recovery {strat tok aa bb : Address} {s : ContractState}
    (hw : CdoWired strat tok aa bb s)
    (hrec : s.storageWords (.contractSlot strat.toNat 225) = 0 ∨ s.readSlot epochDurationSlot = 0) :
    (epochPrelude s strat tok).storageWords (.contractSlot strat.toNat 225) = 0 ∨
      (epochPrelude s strat tok).readSlot epochDurationSlot = 0 := by
  rcases hrec with h225 | hed
  · left
    rw [prelude_frame hw (.contractSlot strat.toNat 225)
      (by simp [OwnAlias, natne hw.ne_strat.symm]) (by simp [WfKey]) (by simp [AccW]) (by simp [SkimW])]
    exact h225
  · right
    rw [readSlot_eq_sw, prelude_frame hw (.slot epochDurationSlot)
      (by simp [OwnAlias]) (by simp [WfKey]) (by simp [AccW, epochDurationSlot]; decide) (by simp [SkimW])]
    exact hed

/-- Skim + `_updateAccounting` step yields `BackingInv` and `Jrnl` on `epochPrelude`. -/
theorem prelude_backing_step (hacc : UpdateAccountingBackingNe)
    {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {s s8 s9 : ContractState} {u : Unit} {acc : Bool} {e c r}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hb : BackingInv s)
    (hskim : IdleCDOEpochVariant._skimDonatedAssets ctx (withJ s e c r) = .success u s8)
    (haccStep : IdleCDOEpochVariant._updateAccounting ctx s8 = .success acc s9) :
    BackingInv (epochPrelude s strat tok) ∧ Jrnl (epochPrelude s strat tok) s9 := by
  have hJs := skim_success (s := withJ s e c r) (by simpa using href)
    (hw.withJ' (e := e) (c := c) (r := r)) hskim
  rw [skimState_withJ] at hJs
  obtain ⟨e0, c0, r0, rfl⟩ := hJs.of_withJ.exists'
  have hAB : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat := fun hEq =>
    hw.ne_tok (Verity.Core.Address.toNat_injective _ _ (hEq.trans (congrArg Verity.Core.Address.toNat hw.tok_eq)))
  have hkS : AddrKeep s (skimState s tok) := keep_underlyingsTo s _ _ hAB
  have hwS := (hw.of_keep hkS).withJ' (e := e0) (c := c0) (r := r0)
  have hBS := BackingShardWriteOff.backingInv_withJ e0 c0 r0
    (BackingShardWriteOff.backingInv_skimState hw hb)
  have hcash : (withJ (skimState s tok) e0 c0 r0).storageWords
      (.scoped tok.toNat (.map 0 (withJ (skimState s tok) e0 c0 r0).thisAddress)) = 0 := by
    rw [withJ_storageWords, withJ_thisAddress, hkS.this_eq]
    exact Pending.skim_cash_word hw hb
  have hrefS : RefinesPareto ctx (withJ (skimState s tok) e0 c0 r0).thisAddress strat tok := by
    rw [withJ_thisAddress, hkS.this_eq]; exact href
  obtain ⟨hBU9, -, -, -⟩ := hacc hrefS hwS hwS.aa_ne_bb hBS hcash haccStep
  obtain ⟨-, -, hJu⟩ := epochUpdateAccounting_success (cdo := s.thisAddress)
    (by simpa [hkS.this_eq] using hrefS) hwS.ne_strat hwS.ne_tok hwS.strat_ne_tok hwS.stratTok_eq
    hwS.tok_eq haccStep
  rw [updateAccountingState_withJ sdEpoch sdEpoch_withJ] at hJu
  have hJu' : Jrnl (epochPrelude s strat tok) s9 := hJu.of_withJ
  obtain ⟨e1, c1, r1, rfl⟩ := hJu'.exists'
  exact ⟨backingInv_of_reads hBU9 (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl,
    jrnl_withJ _ e1 c1 r1⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- B3 base `requestWithdraw` conjunct. -/
theorem backingInv_requestWithdraw (hacc : UpdateAccountingBackingNe)
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {tr : Address}
    {s t : ContractState} {v : Uint256}
    (hD : DeploymentWiring s) (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = zeroAddress) (hrec : Pending.RecoveryOpenOrInstant s)
    (hself : CdoDoesNotRequestItself s) (hb : BackingInv s)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : BackingInv t := by
  have hw := hD.cdo
  have haS : aaOf s ≠ strategyOf s := hD.tranche_fresh.2.1
  have hbS : bbOf s ≠ strategyOf s := hD.tranche_fresh.2.2.2
  unfold Pending.RecoveryOpenOrInstant at hrec
  generalize strategyOf s = strat at hw href haS hbS hrec
  generalize tokenOf s = tok at hw href
  generalize aaOf s = aa at hw haS
  generalize bbOf s = bb at hw hbS
  unfold IdleCDOEpochVariant.requestWithdraw at h
  peel _c1 s1 hc1
  obtain ⟨htr0, hs1⟩ := checkTranche_success hc1; obtain rfl := hs1.symm
  have htr : tr = aa ∨ tr = bb := by
    rcases htr0 with e | e
    · exact Or.inl (e.trans hw.aa_eq)
    · exact Or.inr (e.trans hw.bb_eq)
  have hne_tr : s.thisAddress ≠ tr := by rcases htr with rfl | rfl; exact hw.ne_aa; exact hw.ne_bb
  gaddrK aaT hadr
  ggetK alA hlA
  ggetK alB hlB
  dsimp only at h
  by_cases hT : (tr == aaT) = true
  on_goal 1 =>
    rw [if_pos hT] at h
    peel _y s5 hy
    obtain ⟨_, hs5⟩ := checkNotAllowed_success hy; obtain rfl := hs5.symm
  on_goal 2 =>
    rw [if_neg hT] at h
    peel _y s5 hy
    obtain ⟨_, hs5⟩ := checkNotAllowed_success hy; obtain rfl := hs5.symm
  all_goals
    peel snd s6 hsnd
    obtain ⟨rfl, hs6⟩ := msgSender_inv hsnd; obtain rfl := hs6.symm
    peel al s7 hal
    obtain ⟨hal1, hal2⟩ := isWalletAllowed_true hkey hal; obtain rfl := hal2.symm; subst hal1
    rw [if_pos rfl] at h
    peelu
    peel _sk s8 hskim
    peel acc s9 haccStep
    obtain ⟨hBU, hJu⟩ := prelude_backing_step hacc (e := s.events) (c := s.calls) (r := s.returndata)
      href hw hb hskim haccStep
    obtain ⟨e1, c1, r1, rfl⟩ := hJu.exists'
    set U := epochPrelude s strat tok
    have hkU : AddrKeep s U := epochPrelude_keep hw
    have hwU : CdoWired strat tok aa bb U := hw.of_keep hkU
    have hrefU : RefinesPareto ctx U.thisAddress strat tok := href_of_keep href hkU
    have hrecU := prelude_recovery hw hrec
    have hselfU : CdoDoesNotRequestItself U := by
      unfold CdoDoesNotRequestItself; rw [hkU.sender_eq, hkU.this_eq]; exact hself
    have hsndU : s.sender = U.sender := hkU.sender_eq.symm
    have hneTrU : U.thisAddress ≠ tr := by rw [hkU.this_eq]; exact hne_tr
    gaddrK cv hcv
    have hcv' : cv = strat := hcv.trans (show (withJ U e1 c1 r1).readAddrSlot _ = strat from hwU.strat_eq)
    obtain rfl := hcv'
    by_cases hz : (amount == 0) = true
    on_goal 1 =>
      rw [if_pos hz] at h
      peel bal s10 hbal
      obtain ⟨_, hj⟩ := userTrancheBal_value (by rw [withJ_thisAddress]; exact hneTrU) hbal
      obtain ⟨e1, c1, r1, rfl⟩ := hj.of_withJ.exists'
      peelu
      obtain ⟨am, hgen⟩ : ∃ am, bal = am := ⟨_, rfl⟩
      rw [hgen] at h
    on_goal 2 =>
      rw [if_neg hz] at h
      peelu
      obtain ⟨am, hgen⟩ : ∃ am, amount = am := ⟨_, rfl⟩
      rw [hgen] at h
    all_goals
      peel u0 s11 hundStep
      have hfloor := BackingShardWriteOff.writeOff_conv_floor hundStep
      obtain ⟨_, hundf⟩ := trancheToUnderlyings_value hundStep
      obtain ⟨e1, c1, r1, rfl⟩ := (frame_jrnl hundf).of_withJ.exists'
      peel ie s12 hie
      obtain ⟨_, hiet⟩ := isInstantWithdrawEnabled_value hie
      obtain rfl := hiet
      by_cases hI : ie = true
      · rw [if_pos hI] at h
        peel cur s13 hcur
        obtain ⟨_, hcurj⟩ := strategyUnscaledApr_value (by rw [withJ_thisAddress]; exact hwU.ne_strat) hcur
        obtain ⟨e1, c1, r1, rfl⟩ := hcurj.of_withJ.exists'
        gget lea hlea
        gget dl hdl
        astepE thr hthr
        by_cases hgt : lea > thr
        · rw [if_pos hgt] at h
          exact reqInstant_backing hBU hwU haS hbS htr hselfU hfloor hsndU h
        · rw [if_neg hgt] at h
          peelu
          exact reqNormal_backing hrefU hBU hwU haS hbS htr hrecU hselfU hfloor hsndU h
      · rw [if_neg hI] at h
        peelu
        exact reqNormal_backing hrefU hBU hwU haS hbS htr hrecU hselfU hfloor hsndU h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- B3 keyring `requestWithdraw` conjunct. -/
theorem backingInv_requestWithdraw_keyring (hacc : UpdateAccountingBackingNe)
    {ctx : Contracts.ExecutableCallContext} {allowed : Keyring.Allowed} {fails : Keyring.Reverts}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (hD : DeploymentWiring s) (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hrec : Pending.RecoveryOpenOrInstant s) (hself : CdoDoesNotRequestItself s) (hb : BackingInv s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s =
      .success v t) : BackingInv t := by
  have hw := hD.cdo
  have haS : aaOf s ≠ strategyOf s := hD.tranche_fresh.2.1
  have hbS : bbOf s ≠ strategyOf s := hD.tranche_fresh.2.2.2
  have hrefK := Keyring.context_refines href allowed fails
  unfold Pending.RecoveryOpenOrInstant at hrec
  generalize strategyOf s = strat at hw hrefK haS hbS hrec
  generalize tokenOf s = tok at hw hrefK
  generalize aaOf s = aa at hw haS
  generalize bbOf s = bb at hw hbS
  unfold IdleCDOEpochVariantKeyring.requestWithdraw at h
  peel _c1 s1 hc1
  obtain ⟨htr0, hs1⟩ := checkTranche_success hc1; obtain rfl := hs1.symm
  have htr : tr = aa ∨ tr = bb := by
    rcases htr0 with e | e
    · exact Or.inl (e.trans hw.aa_eq)
    · exact Or.inr (e.trans hw.bb_eq)
  have hne_tr : s.thisAddress ≠ tr := by rcases htr with rfl | rfl; exact hw.ne_aa; exact hw.ne_bb
  gaddrK aaT hadr
  ggetK alA hlA
  ggetK alB hlB
  dsimp only at h
  by_cases hT : (tr == aaT) = true
  on_goal 1 =>
    rw [if_pos hT] at h
    peel _y s5 hy
    obtain ⟨_, hs5⟩ := checkNotAllowed_success hy; obtain rfl := hs5.symm
  on_goal 2 =>
    rw [if_neg hT] at h
    peel _y s5 hy
    obtain ⟨_, hs5⟩ := checkNotAllowed_success hy; obtain rfl := hs5.symm
  all_goals
    peel snd s6 hsnd
    obtain ⟨rfl, hs6⟩ := msgSender_inv hsnd; obtain rfl := hs6.symm
    peel al s7 hal
    obtain ⟨_, cg, rg, rfl⟩ := Keyring.wallet_success ctx allowed fails s.sender hal
    have ht : al = true := by
      cases he : al
      · rw [he, if_neg (by decide)] at h
        peel err se herr
        exact absurd herr revertCustomError_not_success
      · rfl
    rw [ht, if_pos rfl] at h
    peelu
    peel _sk s8 hskim
    peel acc s9 haccStep
    obtain ⟨hBU, hJu⟩ := prelude_backing_step hacc (e := s.events) (c := cg) (r := rg)
      hrefK hw hb hskim haccStep
    obtain ⟨e1, c1, r1, rfl⟩ := hJu.exists'
    set U := epochPrelude s strat tok
    have hkU : AddrKeep s U := epochPrelude_keep hw
    have hwU : CdoWired strat tok aa bb U := hw.of_keep hkU
    have hrefU : RefinesPareto (Keyring.context ctx allowed fails) U.thisAddress strat tok :=
      href_of_keep hrefK hkU
    have hrecU := prelude_recovery hw hrec
    have hselfU : CdoDoesNotRequestItself U := by
      unfold CdoDoesNotRequestItself; rw [hkU.sender_eq, hkU.this_eq]; exact hself
    have hsndU : s.sender = U.sender := hkU.sender_eq.symm
    have hneTrU : U.thisAddress ≠ tr := by rw [hkU.this_eq]; exact hne_tr
    gaddrK cv hcv
    have hcv' : cv = strat := hcv.trans (show (withJ U e1 c1 r1).readAddrSlot _ = strat from hwU.strat_eq)
    obtain rfl := hcv'
    by_cases hz : (amount == 0) = true
    on_goal 1 =>
      rw [if_pos hz] at h
      peel bal s10 hbal
      obtain ⟨_, hj⟩ := userTrancheBal_value (by rw [withJ_thisAddress]; exact hneTrU) hbal
      obtain ⟨e1, c1, r1, rfl⟩ := hj.of_withJ.exists'
      peelu
      obtain ⟨am, hgen⟩ : ∃ am, bal = am := ⟨_, rfl⟩
      rw [hgen] at h
    on_goal 2 =>
      rw [if_neg hz] at h
      peelu
      obtain ⟨am, hgen⟩ : ∃ am, amount = am := ⟨_, rfl⟩
      rw [hgen] at h
    all_goals
      peel u0 s11 hundStep
      have hfloor := BackingShardWriteOff.writeOff_conv_floor hundStep
      obtain ⟨_, hundf⟩ := trancheToUnderlyings_value hundStep
      obtain ⟨e1, c1, r1, rfl⟩ := (frame_jrnl hundf).of_withJ.exists'
      peel ie s12 hie
      obtain ⟨_, hiet⟩ := isInstantWithdrawEnabled_value hie
      obtain rfl := hiet
      by_cases hI : ie = true
      · rw [if_pos hI] at h
        peel cur s13 hcur
        obtain ⟨_, hcurj⟩ := strategyUnscaledApr_value (by rw [withJ_thisAddress]; exact hwU.ne_strat) hcur
        obtain ⟨e1, c1, r1, rfl⟩ := hcurj.of_withJ.exists'
        gget lea hlea
        gget dl hdl
        astepE thr hthr
        by_cases hgt : lea > thr
        · rw [if_pos hgt] at h
          exact reqInstant_backing hBU hwU haS hbS htr hselfU hfloor hsndU h
        · rw [if_neg hgt] at h
          peelu
          exact reqNormal_backing hrefU hBU hwU haS hbS htr hrecU hselfU hfloor hsndU h
      · rw [if_neg hI] at h
        peelu
        exact reqNormal_backing hrefU hBU hwU haS hbS htr hrecU hselfU hfloor hsndU h

/-- B3 (`Pending.BackingRequest`), conditional on `UpdateAccountingBackingNe`. -/
theorem backingRequest_proved_of (hacc : UpdateAccountingBackingNe) : Pending.BackingRequest :=
  ⟨fun hD href hkey hrec hself hb h =>
      backingInv_requestWithdraw hacc hD href hkey hrec hself hb h,
   fun hD href hrec hself hb h =>
      backingInv_requestWithdraw_keyring hacc hD href hrec hself hb h,
   fun hD _ hself hb h => backingInv_claimWithdraw hD hself hb h,
   fun hD _ hself hb h => backingInv_claimInstant hD hself hb h⟩

/-- B3 (`Pending.BackingRequest`), discharged via B0 (`updateAccounting_backing_ne`). -/
theorem backingRequest_proved : Pending.BackingRequest :=
  backingRequest_proved_of BackingShardAccountingProof.updateAccounting_backing_ne

end ParetoCreditVault.Audit.Verity.Source.BackingRequestProof
