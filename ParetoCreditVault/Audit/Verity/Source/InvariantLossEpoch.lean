import ParetoCreditVault.Audit.Verity.Source.InvariantRunningKeyring
import ParetoCreditVault.Audit.Verity.Source.Deployment
import ParetoCreditVault.Audit.Verity.Source.InvariantLiveCounterexamples

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Transaction-boundary clause (vi): every nonzero loss price belongs to a
strictly completed strategy epoch. The loss collection prefix is intermediate;
the enclosing successful stop advances epochNumber before returning. -/
def LossPriceEpochs (s : ContractState) : Prop :=
  ∀ e : Uint256,
    s.storageWords (.scoped (strategyOf s).toNat (.mapUint 230 e)) ≠ 0 →
    e.val < (s.storageWords (.contractSlot (strategyOf s).toNat 216)).val

/-- Strategy-world view of clause (vi). -/
def ActiveLossPriceEpochs (s : ContractState) : Prop :=
  ∀ e : Uint256, s.readMapUint 230 e ≠ 0 → e.val < (s.readSlot 216).val

/-- Candidate with clause (vi), pending preservation on the remaining entries.
It is not yet the globally adopted InvD domain. -/
def LossPriceInvD (s : ContractState) : Prop := InvD s ∧ LossPriceEpochs s

theorem lossPriceEpochs_of_zero {s : ContractState}
    (hz : ∀ e : Uint256, s.storageWords (.scoped (strategyOf s).toNat (.mapUint 230 e)) = 0) :
    LossPriceEpochs s := fun e hn => False.elim (hn (hz e))

theorem lossPriceEpochs_transport {s t : ContractState} (hi : LossPriceEpochs s)
    (hm : ∀ e : Uint256, t.storageWords (.scoped (strategyOf t).toNat (.mapUint 230 e)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapUint 230 e)))
    (he : (s.storageWords (.contractSlot (strategyOf s).toNat 216)).val ≤
      (t.storageWords (.contractSlot (strategyOf t).toNat 216)).val) : LossPriceEpochs t := by
  intro e hn
  exact Nat.lt_of_lt_of_le (hi e (by simpa only [hm e] using hn)) he

theorem lossPriceEpochs_enter {s : ContractState} (hi : LossPriceEpochs s) :
    ActiveLossPriceEpochs (s.enterHop s.thisAddress (strategyOf s)) := by
  intro e hn
  have hm := ClaimCore.enterHop_plainNonSlot s s.thisAddress (strategyOf s) (.mapUint 230 e) rfl
  have hs := ClaimCore.enterHop_slot s s.thisAddress (strategyOf s) 216
  simpa only [ContractState.readMapUint,ContractState.storageMapUint,ContractState.readSlot,ContractState.storage,hm,hs] using
    hi e (by simpa only [ContractState.readMapUint,ContractState.storageMapUint,hm] using hn)

theorem claimWithdrawRequest_preserves_activeLossPriceEpochs {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {user : Address} {amount : Uint256}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat) (hi : ActiveLossPriceEpochs s)
    (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) :
    ActiveLossPriceEpochs t := by
  have hm (e : Uint256) : t.readMapUint 230 e = s.readMapUint 230 e := by
    apply claimWithdrawRequest_frame hSU h _ (Or.inr rfl)
    all_goals simp [FundedKey,PostDefaultKey,DefaultedKey,LossAdjustedKey]
  have he : t.readSlot 216 = s.readSlot 216 := by
    apply claimWithdrawRequest_frame hSU h _ (Or.inl rfl)
    all_goals simp [FundedKey,PostDefaultKey,DefaultedKey,LossAdjustedKey]
  intro e hn
  rw [he]
  exact hi e (by simpa only [hm e] using hn)

open Steps.Witness in
theorem CurrentLossClaimCE.excluded_lossPriceEpochs : ¬ LossPriceEpochs CurrentLossClaimCE.before := by
  intro hi
  have h := hi 1 (by decide +kernel)
  exact (by decide +kernel : ¬ ((1 : Uint256).val < (CurrentLossClaimCE.before.storageWords
    (.contractSlot (strategyOf CurrentLossClaimCE.before).toNat 216)).val)) h

open Steps.Witness in
theorem CurrentLossClaimPausedCE.excluded_lossPriceEpochs : ¬ LossPriceEpochs CurrentLossClaimPausedCE.before := by
  intro hi
  have h := hi 1 (by decide +kernel)
  exact (by decide +kernel : ¬ ((1 : Uint256).val < (CurrentLossClaimPausedCE.before.storageWords
    (.contractSlot (strategyOf CurrentLossClaimPausedCE.before).toNat 216)).val)) h

theorem lossPriceInvD_of_cdoShareFrame {s t : ContractState} (hi : LossPriceInvD s)
    (hd : DeployState t) (hf : CdoShareFrame s t) : LossPriceInvD t := by
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
  refine ⟨invD_of_cdoShareFrame_strong hi.1 hd hf,lossPriceEpochs_transport hi.2 ?_ ?_⟩
  · intro e
    rw [hst]
    exact hf.maps _ _ (Steps.natne hi.1.1.deployment.cdo.ne_strat.symm) rfl (by simp)
  · rw [hst,hf.slots _ _ (Steps.natne hi.1.1.deployment.cdo.ne_strat.symm) (by decide)]

theorem lossPriceEpochs_exit {s t : ContractState} (hi : InvD s)
    (ha : AddrKeep (s.enterHop s.thisAddress (strategyOf s)) t)
    (hl : ActiveLossPriceEpochs t) : LossPriceEpochs (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hne := Steps.natne hi.1.deployment.cdo.ne_strat
  have hao : AddrKeep s (s.exitHop t s.thisAddress (strategyOf s)) := by
    refine ⟨rfl,rfl,?_⟩
    intro k hk
    have hh := (AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
    simpa only [hopEffect,withJ_storageWords] using hh
  have hst : strategyOf (s.exitHop t s.thisAddress (strategyOf s)) = strategyOf s :=
    congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
  intro e hn
  rw [hst,ClaimCore.exitHop_scoped_callee s t s.thisAddress (strategyOf s) hne _ rfl] at hn
  rw [hst,ClaimCore.exitHop_contractSlot_callee s t s.thisAddress (strategyOf s) hne 216]
  simpa only [ContractState.readSlot,ContractState.storage] using hl e hn

theorem strategy_claimWithdrawRequest_preserves_lossPriceEpochs {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {user : Address} {amount : Uint256}
    (hi : LossPriceInvD s)
    (h : IdleCreditVault.claimWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success amount t) :
    LossPriceEpochs (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf,_⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
    _ amount t (strategyTokenState_enter hi.1.1) h
  have wi := strategyTokenState_enter hi.1.1
  have hSU : (s.enterHop s.thisAddress (strategyOf s)).thisAddress.toNat ≠
      ((s.enterHop s.thisAddress (strategyOf s)).readAddrSlot 204).toNat := by
    rw [wi.this_eq,wi.underlying_eq]
    exact wi.ne_token
  exact lossPriceEpochs_exit hi.1 hf.addr
    (claimWithdrawRequest_preserves_activeLossPriceEpochs hSU (lossPriceEpochs_enter hi.2) h)

theorem cdo_claimWithdrawRequest_preserves_lossPriceEpochs {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : LossPriceInvD s)
    (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) : LossPriceEpochs t := by
  simp only [IdleCDOEpochVariant.claimWithdrawRequest,IdleCDOEpochVariant._strategyClaimWithdrawRequest,
    bind_assoc_c,pure_bind_c] at h
  peel strat q1 hStrat
  obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hStrat
  peel sender q2 hSender
  obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
  peel claimed q3 hClaim
  obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.1.1.deployment.cdo.ne_strat).mp hClaim
  obtain ⟨rfl,rfl⟩ := pure_success.mp h
  exact strategy_claimWithdrawRequest_preserves_lossPriceEpochs hi hq

theorem mintStrategyTokens_preserves_lossPriceInvD {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : LossPriceInvD s)
    (h : IdleCreditVault.mintStrategyTokens amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    LossPriceInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hd := mintStrategyTokens_preserves_DeployState hi.1.1 h
  have hj := (Steps.strategy_mintStrategyTokens_success h).2
  have hj' : Steps.Jrnl
      (Steps.strategyMint (s.enterHop s.thisAddress (strategyOf s))
        (s.enterHop s.thisAddress (strategyOf s)).sender amount) t := hj
  have ha := (Steps.keep_strategyMint _ _ _).of_jrnl hj'
  apply lossPriceInvD_of_cdoShareFrame hi hd
  apply cdoShareFrame_of_strategyFrame (Steps.natne hi.1.1.deployment.cdo.ne_strat) ha
  intro k hn hm
  rw [hj'.sw]
  simp only [Steps.strategyMint, mapState_storageWords, ContractState.storageWords_writeMap]
  rw [if_neg (by simpa [ContractState.enterHop] using hm)]
  rw [ContractState.storageWords_writeSlot, if_neg (by simpa using hn)]

theorem burnStrategyTokens_preserves_lossPriceInvD {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : LossPriceInvD s)
    (h : IdleCreditVault.burnStrategyTokens amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    LossPriceInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hd := burnStrategyTokens_preserves_DeployState hi.1.1 h
  have hj := (Steps.strategy_burnStrategyTokens_success h).2
  have ha' : Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s))
      (Steps.strategyBurn (s.enterHop s.thisAddress (strategyOf s))
        (s.enterHop s.thisAddress (strategyOf s)).sender amount) :=
    (Steps.AddrKeep.mapState _ _ _ _).trans (Steps.AddrKeep.writeSlot _ _ _)
  have ha := ha'.of_jrnl hj
  apply lossPriceInvD_of_cdoShareFrame hi hd
  apply cdoShareFrame_of_strategyFrame (Steps.natne hi.1.1.deployment.cdo.ne_strat) ha
  intro k hn hm
  rw [hj.sw]
  simp only [Steps.strategyBurn, ContractState.storageWords_writeSlot]
  rw [if_neg (by simpa using hn)]
  rw [mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simpa [ContractState.enterHop] using hm)]


open Steps.Witness in
theorem DepositNonvacuity.before_lossPriceInvD : LossPriceInvD DepositNonvacuity.before := by
  refine ⟨DepositNonvacuity.before_InvD,lossPriceEpochs_of_zero ?_⟩
  have hs : strategyOf DepositNonvacuity.before = strat := by decide +kernel
  have hsn : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  intro e
  rw [hs]
  simp [DepositNonvacuity.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
    Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
    ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,hsn,ht,hc,ha,hb]

open Steps.Witness in
theorem lossPriceMint_nonvacuous : ∃ s t v, LossPriceInvD s ∧
    IdleCreditVault.mintStrategyTokens 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    LossPriceInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v,t,h⟩ := ok_of_okB strengthenedMint_succeeds
  have hr := run_success_iff.mp h
  exact ⟨DepositNonvacuity.before,t,v,DepositNonvacuity.before_lossPriceInvD,hr,
    mintStrategyTokens_preserves_lossPriceInvD DepositNonvacuity.before_lossPriceInvD hr⟩

open Steps.Witness in
theorem lossPriceBurn_nonvacuous : ∃ s t v, LossPriceInvD s ∧
    IdleCreditVault.burnStrategyTokens 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    LossPriceInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v,t,h⟩ := ok_of_okB strengthenedBurn_succeeds
  have hr := run_success_iff.mp h
  exact ⟨DepositNonvacuity.before,t,v,DepositNonvacuity.before_lossPriceInvD,hr,
    burnStrategyTokens_preserves_lossPriceInvD DepositNonvacuity.before_lossPriceInvD hr⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Deployment
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open InitializationFrame

theorem run_lossPriceEpochs
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.LossPriceEpochs (t.enterHop owner cdo) := by
  have hi : MapsZero s := ⟨fun k hk => hfresh _, fun c k hk => hfresh _⟩
  have hz := (run_maps cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name s v t hi h).2
  have ha := maps_enter t owner cdo hz
  apply Invariant.lossPriceEpochs_of_zero
  intro e
  exact ha.2 _ (.mapUint 230 e) rfl

namespace Witness
open Initialization.Witness
open ParetoCreditVault.Audit.Common.Exec

theorem after_lossPriceEpochs : Invariant.LossPriceEpochs after := by
  have hs := succeeds_true
  unfold succeeds at hs
  exact resultState_property program fresh (fun t => Invariant.LossPriceEpochs (t.enterHop owner cdo))
    (fun _ _ h => run_lossPriceEpochs cdo strategy underlying aa bb owner manager borrower fund
      6 0 0 100000 "Borrower" (fun _ => rfl) h) hs

theorem after_lossPriceInvD : Invariant.LossPriceInvD after := ⟨after_InvD,after_lossPriceEpochs⟩

theorem loss_clause_frame_support_nonvacuous : ∃ s t,
    Invariant.LossPriceInvD s ∧ Invariant.DeployState t ∧ Invariant.CdoShareFrame s t ∧
    (∀ e : Uint256, t.storageWords (.scoped (Invariant.strategyOf t).toNat (.mapUint 230 e)) =
      s.storageWords (.scoped (Invariant.strategyOf s).toNat (.mapUint 230 e))) ∧
    (s.storageWords (.contractSlot (Invariant.strategyOf s).toNat 216)).val ≤
      (t.storageWords (.contractSlot (Invariant.strategyOf t).toNat 216)).val ∧
    Invariant.LossPriceInvD t := by
  have hf : Invariant.CdoShareFrame after after :=
    ⟨Steps.AddrKeep.refl _,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  exact ⟨after,after,after_lossPriceInvD,after_InvD.1,hf,fun _ => rfl,Nat.le_refl _,
    Invariant.lossPriceInvD_of_cdoShareFrame after_lossPriceInvD after_InvD.1 hf⟩

end Witness
end ParetoCreditVault.Audit.Verity.Source.Deployment
