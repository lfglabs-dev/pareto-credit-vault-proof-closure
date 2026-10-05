import ParetoCreditVault.Audit.Verity.Source.G1Apr0RequestCredit

set_option autoImplicit false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Invariant Apr0Full Steps StepsCdo Cdo Strategy Steps.StopValuesSupport
open ParetoCreditVault.Audit.Common.Exec

/-- Old settlement credit depends only on its receipt, epoch and rate words. -/
theorem settlement_credit_of_words {s q : ContractState} {u : Address}
    (hw : ∀ offset, q.readMapChain 219 [u.toNat] offset = s.readMapChain 219 [u.toNat] offset)
    (he : q.readSlot 216 = s.readSlot 216)
    (hr : ∀ e, q.readMapUint 220 e = s.readMapUint 220 e) :
    settledPrincipal (apr0SettledState q u) u = settledPrincipal (apr0SettledState s u) u ∧
    settledInterest (apr0SettledState q u) u = settledInterest (apr0SettledState s u) u := by
  simp only [apr0SettledState, hw, he, hr]
  split_ifs <;>
    simp [settledPrincipal, settledInterest, ContractState.readMapChain,
      ContractState.storageMapChain, ContractState.writeMapChain, ContractState.withStorageWords,
      show ∀ offset, q.storageWords (.mapChain 219 [u.toNat] offset) =
        s.storageWords (.mapChain 219 [u.toNat] offset) from hw]

/-- The strategy request pre-settlement balance/pending/stamp writes preserve
all old-episode credit inputs. -/
theorem moved_request_settlement_credit (s : ContractState) (amount burn : Uint256)
    (u : Address) (endDate : Uint256) :
    let moved := strategyMoveState s burn amount u
    let pending := if endDate == 0 then moved else
      moved.writeSlot 211 (EVM.Uint256.add (s.readSlot 211) amount)
    let stamped := mapState pending 215 u (s.readSlot 216)
    settledPrincipal (apr0SettledState stamped u) u = settledPrincipal (apr0SettledState s u) u ∧
    settledInterest (apr0SettledState stamped u) u = settledInterest (apr0SettledState s u) u := by
  dsimp only
  apply settlement_credit_of_words
  all_goals
    intros
    split <;> simp [strategyMoveState, mapState, ContractState.readMapChain,
      ContractState.storageMapChain, ContractState.readMapUint, ContractState.storageMapUint,
      ContractState.readSlot, ContractState.storage, ContractState.writeMap,
      ContractState.writeSlot, ContractState.withStorageWords]

/-- In APR0 mode a complete generated strategy request retains exactly the
old settlement's credits at the public strategy endpoint. Actual burn/mint
and pending updates are covered; this is not a replacement request body. -/
theorem generated_strategy_apr0_request_credit_frame {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount burn : Uint256} {u : Address}
    (hi : InvInterface.InvFacts s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hamount : amount ≠ 0)
    (hfinal : (strategyView s).readSlot 225 = 0)
    (hapr : (strategyView s).readSlot 217 = 0)
    (hend : s.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0)
    (hrequest : IdleCreditVault.requestWithdraw ctx amount u burn (strategyView s) = .success () t) :
    settledPrincipal t u = settledPrincipal (apr0SettledState (strategyView s) u) u ∧
    settledInterest t u = settledInterest (apr0SettledState (strategyView s) u) u := by
  have hout := strategy_requestWithdraw_success href amount u burn rfl
    hi.deployment.cdo.ne_strat.symm (run_success_iff.mpr hrequest)
  have hinit : (strategyView s).readSlot 231 ≠ 0 := hi.recovery_initialized
  have hend' : (strategyView s).storageWords (.contractSlot s.thisAddress.toNat 290) ≠ 0 := by
    simpa [strategyView, ContractState.enterHop, ContractState.switchSlotWorld,
      ContractState.withStorageWords, ContractState.readSlot, ContractState.storage,
      IdleCDOEpochVariant.epochEndDate] using hend
  have hinitEq : requestInitializedState (strategyView s) = strategyView s := by
    simp [requestInitializedState, hinit]
  have hstate : strategyWithdrawState (strategyView s) amount u burn
      ((strategyView s).storageWords (.contractSlot s.thisAddress.toNat 290)) =
      apr0RequestState
        (mapState ((strategyMoveState (strategyView s) burn amount u).writeSlot 211
          (EVM.Uint256.add ((strategyView s).readSlot 211) amount)) 215 u ((strategyView s).readSlot 216))
        amount u := by
    simp [strategyWithdrawState, hinitEq, hamount, hfinal, normalWithdrawState, hapr, hend']
  rw [hout, hstate]
  have h := apr0_request_settled_words
    (mapState ((strategyMoveState (strategyView s) burn amount u).writeSlot 211
      (EVM.Uint256.add ((strategyView s).readSlot 211) amount)) 215 u ((strategyView s).readSlot 216))
    amount u
  have hm := moved_request_settlement_credit (strategyView s) amount burn u
    ((strategyView s).storageWords (.contractSlot s.thisAddress.toNat 290))
  simp only [hend', beq_iff_eq, if_false] at hm
  exact ⟨h.1.trans hm.1, h.2.trans hm.2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
/-- Success inversion of the complete generated strategy APR0 request,
retaining the actual old settlement and deriving its input word frames. -/
theorem generated_strategy_apr0_settlement_prefix {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {cdo strat tok u : Address} {amount burn : Uint256}
    (href : RefinesPareto ctx cdo strat tok) (hne : s.thisAddress ≠ cdo)
    (hcaller : s.sender = cdo) (hi : s.readSlot 231 ≠ 0)
    (hfinal : s.readSlot 225 = 0) (hapr : s.readSlot 217 = 0)
    (hamount : amount ≠ 0) (hend : s.storageWords (.contractSlot cdo.toNat 290) ≠ 0)
    (h : IdleCreditVault.requestWithdraw ctx amount u burn s = .success () t) :
    ∃ before settled : ContractState,
      IdleCreditVault._settleApr0 u before = .success () settled ∧
      (∀ offset, before.readMapChain 219 [u.toNat] offset = s.readMapChain 219 [u.toNat] offset) ∧
      before.readSlot 216 = s.readSlot 216 ∧
      (∀ e, before.readMapUint 220 e = s.readMapUint 220 e) := by
  simp only [IdleCreditVault.requestWithdraw, bind_assoc_c, pure_bind_c] at h
  peel u0 s0 hauth
  obtain ⟨heq0, hcdo⟩ := request_onlyCDO_state hauth
  subst s0
  peel u1 s1 hinit
  obtain ⟨ci, ri, rfl⟩ := requestInitialized_success ctx hinit
  have hinitEq : requestInitializedState s = s := by simp [requestInitializedState, hi]
  simp only [hinitEq, withCallsRd_readSlot, hamount, beq_iff_eq, if_false] at h
  peel snd s2 hsender
  obtain ⟨rfl, rfl⟩ := msgSender_inv hsender
  peel finalized s3 hf
  obtain ⟨rfl, rfl⟩ := getStorage_inv hf
  simp [IdleCreditVault.defaultRecoveryFinalized, hfinal] at h
  peel observed s4 hc
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv hc
  peel endDate s5 hread
  have haddr : (withCallsRd s ci ri).readAddrSlot 205 = cdo := hcdo.symm.trans hcaller
  have hread' := hread
  rw [show IdleCreditVault.idleCDO.slot = 205 from rfl, haddr] at hread'
  have hevalue := request_endDate_value href (by simpa using hne) hread'
  have heopen : endDate ≠ 0 := by
    rw [hevalue]; exact hend
  obtain ⟨ce, re, rfl⟩ := request_endDate_frame ctx _ hread
  simp [IdleCreditVault._burn, IdleCreditVault._mint,
    IdleCreditVault._beforeTokenTransfer, IdleCreditVault._afterTokenTransfer,
    IdleCreditVault.structMember, Contracts.emit, bind_assoc_c, pure_bind_c, ite_bind_c] at h
  request_run
  all_goals try clear hauth hinit hsender hf hc hread hread' hevalue
  all_goals simp [IdleCreditVault.unscaledApr, hapr, heopen, pure_success,
    ContractState.readSlot_writeSlot_same, ContractState.readSlot_writeSlot_other,
    IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws,
    mapState, ContractState.readSlot, ContractState.storage, ContractState.writeSlot,
    ContractState.writeMap, ContractState.withStorageWords] at *
  all_goals try contradiction
  all_goals
    obtain ⟨settled, hsettle⟩ := generated_apr0_request_settlement_prefix (by assumption)
    refine ⟨_, ⟨settled, hsettle⟩, ?_, ?_, ?_⟩
    all_goals intros
    all_goals simp [withEvent, withCallsRd, mapState, ContractState.readMapChain,
      ContractState.storageMapChain, ContractState.readMapUint, ContractState.storageMapUint,
      ContractState.readSlot, ContractState.storage, ContractState.writeMap,
      ContractState.writeSlot, ContractState.withStorageWords]

/-- Internal composition at a settlement whose input words are derived
from the surrounding generated request. -/
theorem public_stop_epoch_history_word_settlement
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
    (hpreword : ∀ offset, before.readMapChain 219 [u.toNat] offset =
      (strategyView q).readMapChain 219 [u.toNat] offset)
    (hpreepoch : epoch before = epoch (strategyView q))
    (hprerate : ∀ e, before.readMapUint 220 e = (strategyView q).readMapUint 220 e)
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

/-- Complete successful generated strategy request endpoint credits the old
episode according to its actual original preparation net and bucket.
No historical or pre-settlement transport equalities are theorem premises. -/
theorem public_stop_epoch_history_strategy_request_credit
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256}
    {s t q requested : ContractState} {requestAmount burn : Uint256} {u : Address}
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
    (hiq : InvInterface.InvFacts q)
    (hrefq : RefinesPareto ctx q.thisAddress (strategyOf q) (tokenOf q))
    (hamount : requestAmount ≠ 0) (hfinal : (strategyView q).readSlot 225 = 0)
    (hapr : (strategyView q).readSlot 217 = 0)
    (hend : q.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0)
    (hrequest : IdleCreditVault.requestWithdraw ctx requestAmount u burn (strategyView q) =
      .success () requested) :
    ∃ (v z : ContractState),
      Jrnl (skimState s (tokenOf s)) v ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx (strategyOf s) interest v =
        .success ((stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.2,
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.1) z ∧
      ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
        (principal (strategyView s) u).val
        ((settledPrincipal requested u).val - (settledPrincipal (strategyView q) u).val)
        ((settledInterest requested u).val - (settledInterest (strategyView q) u).val)
        ((principal (strategyView s) u).val *
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).1.val /
          epochPrincipalSum (strategyView s) (epoch (strategyView s))) := by
  have hend' : (strategyView q).storageWords (.contractSlot q.thisAddress.toNat 290) ≠ 0 := by
    simpa [strategyView, ContractState.enterHop, ContractState.switchSlotWorld,
      ContractState.withStorageWords, ContractState.readSlot, ContractState.storage,
      IdleCDOEpochVariant.epochEndDate] using hend
  have hinit : (strategyView q).readSlot 231 ≠ 0 := hiq.recovery_initialized
  have hne : (strategyView q).thisAddress ≠ q.thisAddress := hiq.deployment.cdo.ne_strat.symm
  obtain ⟨before, settled, hsettle, hw, he, hr⟩ := generated_strategy_apr0_settlement_prefix
    hrefq hne rfl hinit
    hfinal hapr hamount hend' hrequest
  obtain ⟨v, z, hv, hprepare, hspec, hclear⟩ := public_stop_epoch_history_word_settlement
    hi hInterest hn hf href hpos hM hnd hp hstamp hstop hhistory hw he hr hsettle
  have hfinalCredit := generated_strategy_apr0_request_credit_frame hiq hrefq hamount hfinal hapr hend hrequest
  have hbeforeCredit := settlement_credit_of_words hw he hr
  have hstate := settleApr0_success u hsettle
  have hprincipalCredit : settledPrincipal requested u = settledPrincipal settled u := by
    rw [hstate]; exact hfinalCredit.1.trans hbeforeCredit.1.symm
  have hinterestCredit : settledInterest requested u = settledInterest settled u := by
    rw [hstate]; exact hfinalCredit.2.trans hbeforeCredit.2.symm
  exact ⟨v, z, hv, hprepare, by
    simpa only [hprincipalCredit, hinterestCredit, show settledPrincipal before u =
      settledPrincipal (strategyView q) u from hw 2, show settledInterest before u =
      settledInterest (strategyView q) u from hw 3] using hspec⟩

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
