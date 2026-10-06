import ParetoCreditVault.Audit.Verity.Source.G1Apr0PublicHistory

set_option autoImplicit false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Invariant Apr0Full Steps StepsCdo Cdo Strategy Steps.StopValuesSupport
open ParetoCreditVault.Audit.Common.Exec

/-- A successful original APR0 request contains a successful actual settlement
before its new principal is recorded. No replacement transition is used. -/
theorem generated_apr0_request_settlement_prefix {s t : ContractState}
    {amount : Uint256} {u : Address}
    (h : IdleCreditVault._requestWithdrawApr0 amount u s = .success () t) :
    ∃ settled : ContractState, IdleCreditVault._settleApr0 u s = .success () settled := by
  simp only [IdleCreditVault._requestWithdrawApr0] at h
  peel ignored settled hsettle
  cases ignored
  exact ⟨settled, hsettle⟩

/-- The funded claim's implicit settlement is an actual generated call,
preceded only by the CDO observation journal and read/eligibility checks. -/
theorem generated_funded_claim_settlement_prefix {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {u : Address}
    (h : IdleCreditVault._claimFundedWithdrawRequest ctx u s = .success amount t) :
    ∃ before settled : ContractState,
      Frame s before ∧ IdleCreditVault._settleApr0 u before = .success () settled := by
  simp only [IdleCreditVault._claimFundedWithdrawRequest, IdleCreditVault._cdoEpochEndDate,
    IdleCreditVault.structMember, IdleCreditVault.setStructMember, bind_assoc_c, pure_bind_c] at h
  claims_run
  all_goals
    obtain ⟨c, r, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ (by assumption)
    exact ⟨_, _, ⟨c, r, rfl⟩, by assumption⟩

/-- Allocation at an actual implicit settlement after journal-only prefix reads. -/
theorem public_stop_epoch_history_journal_settlement
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256}
    {s t q before settled : ContractState} {u : Address}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0) (hf : Apr0RateFresh s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hpos : 0 < ((strategyView s).readSlot 218).val)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hp : principal (strategyView s) u ≠ 0)
    (hstamp : requestEpoch (strategyView s) u = epoch (strategyView s))
    (hstop : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t)
    (hhistory : PublicApr0EpochHistory u t q)
    (hprefix : Frame (strategyView q) before)
    (hsettle : IdleCreditVault._settleApr0 u before = .success () settled) :
    ∃ (v z : ContractState),
      Jrnl (skimState s (tokenOf s)) v ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx (strategyOf s) interest v =
        .success ((stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.2,
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.1) z ∧
      ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
        (principal (strategyView s) u).val
        ((settledPrincipal settled u).val - (settledPrincipal before u).val)
        ((settledInterest settled u).val - (settledInterest before u).val)
        ((principal (strategyView s) u).val *
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).1.val /
          epochPrincipalSum (strategyView s) (epoch (strategyView s))) ∧
      principal settled u = 0 ∧ requestEpoch settled u = 0 := by
  have hP : s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0 := by
    intro hz
    change ((strategyView s).readSlot 218) = 0 at hz
    rw [hz] at hpos
    exact Nat.not_lt_zero _ hpos
  have hI : StopInv (strategyOf s) (tokenOf s) (aaOf s) s :=
    ⟨deployment_cdoFrm hi.deployment (fun _ => True), hi.deployment.cdo.aa_eq,
      hi.deployment.cdo.ne_aa, hi.deployment.tranche_fresh.2.1⟩
  have hstop' : IdleCDOEpochVariant._stopEpoch ctx 0 interest 0 s = .success () t := by
    simpa only [IdleCDOEpochVariant.stopEpoch] using hstop
  have hrel := (stopEpoch_frame ctx (strategyOf s) (tokenOf s) (aaOf s) 0 interest 0)
    s () t hI hstop'
  have hstrategy : strategyOf t = strategyOf s := hrel.2.base.strat_eq
  have haccount := public_override_nonempty_cash_account_frame hi hInterest href hP hM hnd hstop
  have hwords (offset : Nat) :
      (strategyView t).readMapChain 219 [u.toNat] offset =
        (strategyView s).readMapChain 219 [u.toNat] offset := by
    simpa [strategyView, hstrategy, strategyAccountWord,
      ContractState.readMapChain, ContractState.storageMapChain,
      ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot] using haccount u offset
  have hep := public_override_nonempty_cash_epoch_nat hi hInterest href hP hM hnd hstop
  have htEpoch : epoch (strategyView t) = strategySlot t (strategyOf s) 216 := by
    simp [epoch, strategyView, hstrategy, ContractState.readSlot, ContractState.storage,
      ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StopValuesSupport.strategySlot]
  have hsEpoch : epoch (strategyView s) = strategySlot s (strategyOf s) 216 := rfl
  have hpast : (epoch (strategyView s)).val < (epoch (strategyView t)).val := by
    rw [htEpoch, hep, ← hsEpoch]; omega
  have hhistory := public_apr0_epoch_history_frames hhistory hpast
  have hpreword (offset : Nat) : before.readMapChain 219 [u.toNat] offset =
      (strategyView q).readMapChain 219 [u.toNat] offset := by
    change before.storageWords _ = (strategyView q).storageWords _
    rw [frame_storageWords hprefix]
  have hpreepoch : epoch before = epoch (strategyView q) := frame_readSlot hprefix 216
  have hprerate (e : Uint256) : before.readMapUint 220 e =
      (strategyView q).readMapUint 220 e := by
    change before.storageWords _ = (strategyView q).storageWords _
    rw [frame_storageWords hprefix]
  have hprincipal : principal before u = principal (strategyView s) u :=
    (hpreword 0).trans ((hhistory.2.1 0).trans (hwords 0))
  have hrequest : requestEpoch before u = epoch (strategyView s) :=
    (hpreword 1).trans ((hhistory.2.1 1).trans ((hwords 1).trans hstamp))
  have he : ¬ requestEpoch before u ≥ epoch before := by
    intro hge
    have hgeval := hge
    change (epoch before).val ≤ (requestEpoch before u).val at hgeval
    rw [hrequest, hpreepoch] at hgeval
    have hmono := hhistory.2.2
    omega
  have hrate : before.readMapUint 220 (requestEpoch before u) =
      strategyRate t (strategyOf s) (epoch (strategyView s)) := by
    rw [hrequest, hprerate, hhistory.1]
    simp [strategyView, hstrategy, ContractState.readMapUint, ContractState.storageMapUint,
      ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      strategyRate, StorageKey.isPlainNonSlot, IdleCreditVault.apr0RateByEpoch]
  exact public_stop_settlement_under_transport hi hInterest hn hf href hpos hM hnd
    hstop hsettle (by rw [hprincipal]; exact hp) he hrate hprincipal

/-- A successful funded claim contains a settlement satisfying the original
actual-stop allocation bound. This credits the implicit settlement, not the
entire payout (which can include unrelated previously settled/normal amounts). -/
theorem public_stop_epoch_history_funded_claim_settlement
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256}
    {s t q claimed : ContractState} {claimAmount : Uint256} {u : Address}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0) (hf : Apr0RateFresh s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hpos : 0 < ((strategyView s).readSlot 218).val)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hp : principal (strategyView s) u ≠ 0)
    (hstamp : requestEpoch (strategyView s) u = epoch (strategyView s))
    (hstop : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t)
    (hhistory : PublicApr0EpochHistory u t q)
    (hclaim : IdleCreditVault._claimFundedWithdrawRequest ctx u (strategyView q) =
      .success claimAmount claimed) :
    ∃ before settled : ContractState,
      Frame (strategyView q) before ∧
      IdleCreditVault._settleApr0 u before = .success () settled ∧
    ∃ (v z : ContractState),
      Jrnl (skimState s (tokenOf s)) v ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx (strategyOf s) interest v =
        .success ((stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.2,
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.1) z ∧
      ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
        (principal (strategyView s) u).val
        ((settledPrincipal settled u).val - (settledPrincipal before u).val)
        ((settledInterest settled u).val - (settledInterest before u).val)
        ((principal (strategyView s) u).val *
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).1.val /
          epochPrincipalSum (strategyView s) (epoch (strategyView s))) ∧
      principal settled u = 0 ∧ requestEpoch settled u = 0 := by
  obtain ⟨before, settled, hprefix, hsettle⟩ := generated_funded_claim_settlement_prefix hclaim
  exact ⟨before, settled, hprefix, hsettle,
    public_stop_epoch_history_journal_settlement hi hInterest hn hf href hpos hM hnd
      hp hstamp hstop hhistory hprefix hsettle⟩

/-- A successful same-user APR0 request settles the old episode within the
original generated helper before opening its new principal. The clearing
conclusion concerns that intermediate settlement, not the final request state. -/
theorem public_stop_epoch_history_apr0_request_settlement
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256}
    {s t q requested : ContractState} {requestAmount : Uint256} {u : Address}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0) (hf : Apr0RateFresh s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hpos : 0 < ((strategyView s).readSlot 218).val)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hp : principal (strategyView s) u ≠ 0)
    (hstamp : requestEpoch (strategyView s) u = epoch (strategyView s))
    (hstop : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t)
    (hhistory : PublicApr0EpochHistory u t q)
    (hrequest : IdleCreditVault._requestWithdrawApr0 requestAmount u (strategyView q) =
      .success () requested) :
    ∃ settled : ContractState,
      IdleCreditVault._settleApr0 u (strategyView q) = .success () settled ∧
    ∃ (v z : ContractState),
      Jrnl (skimState s (tokenOf s)) v ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx (strategyOf s) interest v =
        .success ((stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.2,
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.1) z ∧
      ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
        (principal (strategyView s) u).val
        ((settledPrincipal settled u).val - (settledPrincipal (strategyView q) u).val)
        ((settledInterest settled u).val - (settledInterest (strategyView q) u).val)
        ((principal (strategyView s) u).val *
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).1.val /
          epochPrincipalSum (strategyView s) (epoch (strategyView s))) ∧
      principal settled u = 0 ∧ requestEpoch settled u = 0 := by
  obtain ⟨settled, hsettle⟩ := generated_apr0_request_settlement_prefix hrequest
  exact ⟨settled, hsettle,
    public_stop_epoch_history_settlement_under_facts_fresh hi hInterest hn hf href hpos hM hnd
      hp hstamp hstop hhistory hsettle⟩

/-- Non-finalized, zero-loss-price strategy claims reach the funded claim
without changing storage. This extracts an actual generated funded call. -/
theorem generated_regular_claim_funded_prefix {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {u : Address}
    (hfinal : s.readSlot 225 = 0)
    (hloss : s.readMapUint 230 (s.readMap 215 u) = 0)
    (h : IdleCreditVault.claimWithdrawRequest ctx u s = .success amount t) :
    ∃ funded : ContractState, IdleCreditVault._claimFundedWithdrawRequest ctx u s =
      .success amount funded := by
  simp only [IdleCreditVault.claimWithdrawRequest, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._claimLossAdjustedWithdrawRequest, bind_assoc_c, pure_bind_c] at h
  claims_run
  all_goals simp_all [pure_success, IdleCreditVault.defaultRecoveryFinalized,
    IdleCreditVault.lossRecoveryPriceByEpoch, IdleCreditVault.lastWithdrawRequest]
  all_goals exact ⟨_, by assumption⟩

/-- Successful regular public CDO claims contain the original funded call,
under the explicitly restricted non-finalized/zero-loss-price branch. -/
theorem public_regular_claim_funded_prefix {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext}
    (hi : InvInterface.InvFacts s)
    (hfinal : (strategyView s).readSlot 225 = 0)
    (hloss : (strategyView s).readMapUint 230 ((strategyView s).readMap 215 s.sender) = 0)
    (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t) :
    ∃ (amount : Uint256) (funded : ContractState),
      IdleCreditVault._claimFundedWithdrawRequest ctx s.sender (strategyView s) =
        .success amount funded := by
  have hI := deployment_cdoFrm hi.deployment (fun _ => True)
  simp only [IdleCDOEpochVariant.claimWithdrawRequest,
    IdleCDOEpochVariant._strategyClaimWithdrawRequest, bind_assoc_c, pure_bind_c] at h
  peel target s1 h1
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv h1
  peel sender s2 h2
  obtain ⟨rfl, rfl⟩ := msgSender_inv h2
  peel amount s3 h3
  have hcall := h3
  rw [hI.strat_eq] at hcall
  obtain ⟨inner, hinner, _⟩ := (hopCall_success hI.this_ne_strat).mp hcall
  obtain ⟨funded, hfunded⟩ := generated_regular_claim_funded_prefix hfinal hloss hinner
  exact ⟨amount, funded, hfunded⟩

/-- Actual public regular CDO claim closes the old episode at its implicit
settlement, after the included generated public history. Default/finalized and
loss-adjusted terminal branches remain excluded explicitly. -/
theorem public_stop_epoch_history_public_regular_claim_settlement
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256}
    {s t q claimed : ContractState} {u : Address}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0) (hf : Apr0RateFresh s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hpos : 0 < ((strategyView s).readSlot 218).val)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hp : principal (strategyView s) u ≠ 0)
    (hstamp : requestEpoch (strategyView s) u = epoch (strategyView s))
    (hstop : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t)
    (hhistory : PublicApr0EpochHistory u t q)
    (hiq : InvInterface.InvFacts q) (huser : u = q.sender)
    (hfinal : (strategyView q).readSlot 225 = 0)
    (hloss : (strategyView q).readMapUint 230 ((strategyView q).readMap 215 u) = 0)
    (hclaim : IdleCDOEpochVariant.claimWithdrawRequest ctx q = .success () claimed) :
    ∃ before settled : ContractState,
      Frame (strategyView q) before ∧
      IdleCreditVault._settleApr0 u before = .success () settled ∧
    ∃ (v z : ContractState),
      Jrnl (skimState s (tokenOf s)) v ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx (strategyOf s) interest v =
        .success ((stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.2,
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.1) z ∧
      ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
        (principal (strategyView s) u).val
        ((settledPrincipal settled u).val - (settledPrincipal before u).val)
        ((settledInterest settled u).val - (settledInterest before u).val)
        ((principal (strategyView s) u).val *
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).1.val /
          epochPrincipalSum (strategyView s) (epoch (strategyView s))) ∧
      principal settled u = 0 ∧ requestEpoch settled u = 0 := by
  have hloss' : (strategyView q).readMapUint 230 ((strategyView q).readMap 215 q.sender) = 0 := by
    simpa only [huser] using hloss
  obtain ⟨amount, funded, hfunded⟩ := public_regular_claim_funded_prefix hiq hfinal hloss' hclaim
  have hfunded' : IdleCreditVault._claimFundedWithdrawRequest ctx u (strategyView q) =
      .success amount funded := by simpa only [huser] using hfunded
  exact public_stop_epoch_history_funded_claim_settlement hi hInterest hn hf href hpos hM hnd
    hp hstamp hstop hhistory hfunded'

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
