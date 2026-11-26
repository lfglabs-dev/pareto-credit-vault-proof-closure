import ParetoCreditVault.Audit.Verity.Source.BackingShardWriteOff
import ParetoCreditVault.Audit.Verity.Source.G1Apr0Claims

/-!
Gen-2 Backing, B3 (`Pending.BackingRequest`): `backingRequest_proved_of`, conditional on
`UpdateAccountingBackingNe`.

Claims: the strategy claim only touches the claimant's strategy keys and parked token
worlds other than the CDO's, so with `CdoDoesNotRequestItself` the CDO's strategy shares
(`map 101 this`), the CDO's own slots and the tranche supplies are framed.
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

/-- B3 base `requestWithdraw` conjunct (WIP stub, t40). -/
theorem backingInv_requestWithdraw (hacc : UpdateAccountingBackingNe)
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {tr : Address}
    {s t : ContractState} {v : Uint256}
    (hD : DeploymentWiring s) (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = zeroAddress) (hrec : Pending.RecoveryOpenOrInstant s)
    (hself : CdoDoesNotRequestItself s) (hb : BackingInv s)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : BackingInv t := by
  sorry

end ParetoCreditVault.Audit.Verity.Source.BackingRequestProof
