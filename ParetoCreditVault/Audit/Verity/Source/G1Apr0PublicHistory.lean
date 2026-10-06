import ParetoCreditVault.Audit.Verity.Source.G1Apr0FundsFrames
import ParetoCreditVault.Audit.Verity.Source.G1Apr0StartFrame
import ParetoCreditVault.Audit.Verity.Source.G1Apr0PublicViews
import ParetoCreditVault.Audit.Verity.Source.G1Apr0AccountingFrame
import ParetoCreditVault.Audit.Verity.Source.G1Apr0AdminFrames
import ParetoCreditVault.Audit.Verity.Source.G1Apr0PublicRequest
import ParetoCreditVault.Audit.Verity.Source.G1Apr0ControlHistory
import ParetoCreditVault.Audit.Verity.Source.G1Apr0Claims
import ParetoCreditVault.Audit.Verity.Source.G1Apr0StopSettlement

set_option autoImplicit false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Invariant Apr0Full Cdo Strategy Steps StepsCdo Steps.StopValuesSupport
open ParetoCreditVault.Audit.Common.Exec

/-- Successful generated public calls which leave the tracked user's APR0
receipt untouched. Same-user requests/normal claims and further stops are
not included yet; this is not the complete public-entry history. -/
inductive PublicApr0FrameStep (u : Address) : ContractState → ContractState → Prop where
  | funds {s t} (entry : Apr0FundsEntry) (facts : InvInterface.InvFacts s)
      (call : entry.body s = .success () t) : PublicApr0FrameStep u s t
  | instantFunds {s t} (ctx : Contracts.ExecutableCallContext) (facts : InvInterface.InvFacts s)
      (call : IdleCDOEpochVariant.getInstantWithdrawFunds ctx s = .success () t) : PublicApr0FrameStep u s t
  | start {s t} (ctx : Contracts.ExecutableCallContext)
      (facts : InvInterface.InvFacts s)
      (call : IdleCDOEpochVariant.startEpoch ctx s = .success () t) : PublicApr0FrameStep u s t
  | walletQuery {s t} (user : Address) (result : Bool)
      (call : IdleCDOEpochVariant.isWalletAllowed user s = .success result t) : PublicApr0FrameStep u s t
  | preview {s t} (ctx : Contracts.ExecutableCallContext) (user tr : Address) (result : Uint256)
      (facts : InvInterface.InvFacts s)
      (refinement : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (trancheDistinct : s.thisAddress ≠ tr)
      (call : IdleCDOEpochVariant.maxWithdrawable ctx user tr s = .success result t) : PublicApr0FrameStep u s t
  | accounting {s t} (ctx : Contracts.ExecutableCallContext)
      (facts : InvInterface.InvFacts s)
      (refinement : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (call : IdleCDOEpochVariant.updateAccounting ctx s = .success () t) : PublicApr0FrameStep u s t
  | admin {s t} (entry : Apr0AdminEntry) (call : entry.body s = .success () t) :
      PublicApr0FrameStep u s t
  | control {s t} (entry : EpochControlEntry)
      (call : entry.body s = .success () t) : PublicApr0FrameStep u s t
  | otherClaim {s t} (ctx : Contracts.ExecutableCallContext)
      (facts : InvInterface.InvFacts s) (other : u ≠ s.sender)
      (call : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success () t) :
      PublicApr0FrameStep u s t
  | instantClaim {s t} (ctx : Contracts.ExecutableCallContext)
      (facts : InvInterface.InvFacts s)
      (call : IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success () t) :
      PublicApr0FrameStep u s t

  | otherRequest {s t} (ctx : Contracts.ExecutableCallContext) (amount result : Uint256) (tr : Address)
      (facts : InvInterface.InvFacts s)
      (refinement : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (keyring : s.readAddrSlot keyringSlot = (0 : Address)) (other : u ≠ s.sender)
      (call : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success result t) :
      PublicApr0FrameStep u s t

/-- Rates, the tracked receipt and epoch are derived from generated bodies. -/
theorem public_apr0_step_frames {u : Address} {s t : ContractState}
    (h : PublicApr0FrameStep u s t) :
    (∀ e : Uint256, (strategyView t).readMapUint 220 e = (strategyView s).readMapUint 220 e) ∧
    (∀ offset : Nat, (strategyView t).readMapChain 219 [u.toNat] offset =
      (strategyView s).readMapChain 219 [u.toNat] offset) ∧
    epoch (strategyView t) = epoch (strategyView s) := by
  cases h with
  | funds entry facts call =>
    have hf := public_funds_apr0_frames entry facts call
    exact ⟨hf.1, hf.2.1 u, hf.2.2.1⟩
  | instantFunds ctx facts call =>
    have hf := public_instant_funds_apr0_frames facts call
    exact ⟨hf.1, hf.2.1 u, hf.2.2⟩
  | start ctx facts call =>
    have hf := public_startEpoch_apr0_frames facts call
    exact ⟨hf.1, hf.2.1 u, hf.2.2⟩
  | walletQuery user result call =>
    have hf := public_journal_apr0_frames (public_isWalletAllowed_journal call)
    exact ⟨hf.1, hf.2.1 u, hf.2.2.1⟩
  | preview ctx user tr result facts refinement trancheDistinct call =>
    have hf := public_journal_apr0_frames (public_maxWithdrawable_journal refinement facts.deployment.cdo trancheDistinct call)
    exact ⟨hf.1, hf.2.1 u, hf.2.2.1⟩
  | accounting ctx facts refinement call =>
    have hf := public_updateAccounting_apr0_frames facts refinement call
    exact ⟨hf.1, hf.2.1 u, hf.2.2.1⟩
  | admin entry call =>
    have hf := public_admin_apr0_frames entry call
    exact ⟨hf.1, hf.2.1 u, hf.2.2.1⟩
  | control entry call =>
    have hf := controlFrame_strategy_history (epoch_control_body_frame entry _ () _ trivial call).1
    exact ⟨hf.1, public_control_account_frame entry call u, hf.2⟩
  | otherClaim ctx facts other call =>
    have hf := public_claimWithdraw_history_frame facts call
    exact ⟨hf.1, public_other_claimWithdraw_account_frame facts other call, hf.2.1⟩
  | instantClaim ctx facts call =>
    have hf := public_claimInstant_history_frame facts call
    exact ⟨hf.1, public_claimInstant_apr0_account_frame facts call u, hf.2.1⟩

  | otherRequest ctx amount result tr facts refinement keyring other call =>
    have hf := public_requestWithdraw_history_frame facts refinement keyring call
    exact ⟨hf.1, public_other_requestWithdraw_account_frame facts refinement keyring other call, hf.2.1⟩

/-- Any finite mixture of the included generated public calls. -/
inductive PublicApr0FrameHistory (u : Address) : ContractState → ContractState → Prop where
  | refl (s) : PublicApr0FrameHistory u s s
  | step {s m t} (call : PublicApr0FrameStep u s m)
      (rest : PublicApr0FrameHistory u m t) : PublicApr0FrameHistory u s t

/-- Finite mixed public histories transport the tracked APR0 allocation words. -/
theorem public_apr0_history_frames {u : Address} {s t : ContractState}
    (h : PublicApr0FrameHistory u s t) :
    (∀ e : Uint256, (strategyView t).readMapUint 220 e = (strategyView s).readMapUint 220 e) ∧
    (∀ offset : Nat, (strategyView t).readMapChain 219 [u.toNat] offset =
      (strategyView s).readMapChain 219 [u.toNat] offset) ∧
    epoch (strategyView t) = epoch (strategyView s) := by
  induction h with
  | refl => exact ⟨fun _ => rfl, fun _ => rfl, rfl⟩
  | step call rest ih =>
    have hf := public_apr0_step_frames call
    exact ⟨fun e => (ih.1 e).trans (hf.1 e),
      fun offset => (ih.2.1 offset).trans (hf.2.1 offset), ih.2.2.trans hf.2.2⟩

/-- Actual-stop allocation after any finite mixed history of the included public calls.
No rate/principal/stamp transport premise is supplied; further stops and requests
remain outside this partial history and the main theorem remains separate. -/
theorem public_stop_mixed_history_settlement_under_facts_fresh
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256}
    {s t q settled : ContractState} {u : Address}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0) (hf : Apr0RateFresh s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hpos : 0 < ((strategyView s).readSlot 218).val)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hp : principal (strategyView s) u ≠ 0)
    (hstamp : requestEpoch (strategyView s) u = epoch (strategyView s))
    (hstop : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t)
    (hhistory : PublicApr0FrameHistory u t q)
    (hsettle : IdleCreditVault._settleApr0 u (strategyView q) = .success () settled) :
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
  have hhistory := public_apr0_history_frames hhistory
  have hprincipal : principal (strategyView q) u = principal (strategyView s) u :=
    (hhistory.2.1 0).trans (hwords 0)
  have hrequest : requestEpoch (strategyView q) u = epoch (strategyView s) :=
    (hhistory.2.1 1).trans ((hwords 1).trans hstamp)
  have hep := public_override_nonempty_cash_epoch_nat hi hInterest href hP hM hnd hstop
  have htEpoch : epoch (strategyView t) = strategySlot t (strategyOf s) 216 := by
    simp [epoch, strategyView, hstrategy, ContractState.readSlot, ContractState.storage,
      ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StopValuesSupport.strategySlot]
  have hsEpoch : epoch (strategyView s) = strategySlot s (strategyOf s) 216 := rfl
  have he : ¬ requestEpoch (strategyView q) u ≥ epoch (strategyView q) := by
    intro hge
    have hgeval := hge
    change (epoch (strategyView q)).val ≤ (requestEpoch (strategyView q) u).val at hgeval
    rw [hrequest, hhistory.2.2, htEpoch, hep, ← hsEpoch] at hgeval
    omega
  have hrate : (strategyView q).readMapUint 220 (requestEpoch (strategyView q) u) =
      strategyRate t (strategyOf s) (epoch (strategyView s)) := by
    rw [hrequest, hhistory.1]
    simp [strategyView, hstrategy, ContractState.readMapUint, ContractState.storageMapUint,
      ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      strategyRate, StorageKey.isPlainNonSlot, IdleCreditVault.apr0RateByEpoch]
  exact public_stop_settlement_under_transport hi hInterest hn hf href hpos hM hnd
    hstop hsettle (by rw [hprincipal]; exact hp) he hrate hprincipal


/-- A later actual nonempty cash stop preserves every strictly historical
rate and every APR0 receipt, while advancing the epoch exactly once. -/
theorem public_later_cash_stop_history_frame
    {ctx : Contracts.ExecutableCallContext} {interest e : Uint256} {s t : ContractState}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hP : s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (he : e.val < (epoch (strategyView s)).val)
    (hcall : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t) :
    (strategyView t).readMapUint 220 e = (strategyView s).readMapUint 220 e ∧
    (∀ u : Address, ∀ offset : Nat, (strategyView t).readMapChain 219 [u.toNat] offset =
      (strategyView s).readMapChain 219 [u.toNat] offset) ∧
    (epoch (strategyView t)).val = (epoch (strategyView s)).val + 1 := by
  have hI : StopInv (strategyOf s) (tokenOf s) (aaOf s) s :=
    ⟨deployment_cdoFrm hi.deployment (fun _ => True), hi.deployment.cdo.aa_eq,
      hi.deployment.cdo.ne_aa, hi.deployment.tranche_fresh.2.1⟩
  have hstop : IdleCDOEpochVariant._stopEpoch ctx 0 interest 0 s = .success () t := by
    simpa only [IdleCDOEpochVariant.stopEpoch] using hcall
  have hrel := (stopEpoch_frame ctx (strategyOf s) (tokenOf s) (aaOf s) 0 interest 0)
    s () t hI hstop
  have hs : strategyOf t = strategyOf s := hrel.2.base.strat_eq
  have hne : e ≠ epoch (strategyView s) := by
    intro h; rw [h] at he; exact Nat.lt_irrefl _ he
  have hr := public_override_nonempty_cash_other_rate_frame hi hInterest hn href hP hM hnd hne hcall
  have ha := public_override_nonempty_cash_account_frame hi hInterest href hP hM hnd hcall
  have hep := public_override_nonempty_cash_epoch_nat hi hInterest href hP hM hnd hcall
  refine ⟨?_, ?_, ?_⟩
  · simpa [strategyView, hs, ContractState.enterHop_readMapUint, strategyRate,
      ContractState.readMapUint, ContractState.storageMapUint, IdleCreditVault.apr0RateByEpoch,
      ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot] using hr
  · intro u offset
    simpa [strategyView, hs, strategyAccountWord, ContractState.readMapChain,
      ContractState.storageMapChain, ContractState.enterHop, ContractState.switchSlotWorld,
      ContractState.withStorageWords, StorageKey.isPlainNonSlot] using ha u offset
  · simpa [epoch, strategyView, hs, ContractState.enterHop_readSlot, StopValuesSupport.strategySlot,
      ContractState.readSlot, ContractState.storage, ContractState.enterHop,
      ContractState.switchSlotWorld, ContractState.withStorageWords] using hep

/-- Included public histories may also contain later nonempty cash stops.
Their modes and success premises refer to the original generated public body.
This partial domain still excludes same-user requests and empty/close/default stops. -/
inductive PublicApr0EpochStep (u : Address) : ContractState → ContractState → Prop where
  | framed {s t} (h : PublicApr0FrameStep u s t) : PublicApr0EpochStep u s t
  | cashStop {s t} (ctx : Contracts.ExecutableCallContext) (interest : Uint256)
      (facts : InvInterface.InvFacts s) (large : interest > 1)
      (nondefault : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
      (refinement : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (nonempty : s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot) ≠ 0)
      (cash : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
      (finalNondefault : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
      (call : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t) :
      PublicApr0EpochStep u s t

/-- Strictly historical rates and tracked receipt words survive an included
step; its epoch never decreases. No transport equality is an input. -/
theorem public_apr0_epoch_step_frames {u : Address} {s t : ContractState} {e : Uint256}
    (h : PublicApr0EpochStep u s t) (he : e.val < (epoch (strategyView s)).val) :
    (strategyView t).readMapUint 220 e = (strategyView s).readMapUint 220 e ∧
    (∀ offset : Nat, (strategyView t).readMapChain 219 [u.toNat] offset =
      (strategyView s).readMapChain 219 [u.toNat] offset) ∧
    (epoch (strategyView s)).val ≤ (epoch (strategyView t)).val := by
  cases h with
  | framed h =>
    have hf := public_apr0_step_frames h
    exact ⟨hf.1 e, hf.2.1, by rw [hf.2.2]⟩
  | cashStop ctx interest facts large nondefault refinement nonempty cash finalNondefault call =>
    have hf := public_later_cash_stop_history_frame facts large nondefault refinement
      nonempty cash finalNondefault he call
    exact ⟨hf.1, hf.2.1 u, by rw [hf.2.2]; omega⟩

inductive PublicApr0EpochHistory (u : Address) : ContractState → ContractState → Prop where
  | refl (s) : PublicApr0EpochHistory u s s
  | step {s m t} (call : PublicApr0EpochStep u s m)
      (rest : PublicApr0EpochHistory u m t) : PublicApr0EpochHistory u s t

/-- Induction across actual included public calls, including epoch advances,
keeps the original historical rate and principal stamp. -/
theorem public_apr0_epoch_history_frames {u : Address} {s t : ContractState}
    (h : PublicApr0EpochHistory u s t) {e : Uint256}
    (he : e.val < (epoch (strategyView s)).val) :
    (strategyView t).readMapUint 220 e = (strategyView s).readMapUint 220 e ∧
    (∀ offset : Nat, (strategyView t).readMapChain 219 [u.toNat] offset =
      (strategyView s).readMapChain 219 [u.toNat] offset) ∧
    (epoch (strategyView s)).val ≤ (epoch (strategyView t)).val := by
  induction h with
  | refl => exact ⟨rfl, fun _ => rfl, le_refl _⟩
  | step call rest ih =>
    have hf := public_apr0_epoch_step_frames call he
    have ht := ih (he.trans_le hf.2.2)
    exact ⟨ht.1.trans hf.1, fun offset => (ht.2.1 offset).trans (hf.2.1 offset),
      hf.2.2.trans ht.2.2⟩

/-- Actual-stop allocation survives finite included public histories even when
later nonempty cash stops advance the epoch. Same-user requests and other stop modes
remain uncovered; this theorem is not APR0_1_under_facts_fresh. -/
theorem public_stop_epoch_history_settlement_under_facts_fresh
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256}
    {s t q settled : ContractState} {u : Address}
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
    (hsettle : IdleCreditVault._settleApr0 u (strategyView q) = .success () settled) :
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
  have hprincipal : principal (strategyView q) u = principal (strategyView s) u :=
    (hhistory.2.1 0).trans (hwords 0)
  have hrequest : requestEpoch (strategyView q) u = epoch (strategyView s) :=
    (hhistory.2.1 1).trans ((hwords 1).trans hstamp)
  have he : ¬ requestEpoch (strategyView q) u ≥ epoch (strategyView q) := by
    intro hge
    have hgeval := hge
    change (epoch (strategyView q)).val ≤ (requestEpoch (strategyView q) u).val at hgeval
    rw [hrequest] at hgeval
    have hmono := hhistory.2.2
    omega
  have hrate : (strategyView q).readMapUint 220 (requestEpoch (strategyView q) u) =
      strategyRate t (strategyOf s) (epoch (strategyView s)) := by
    rw [hrequest, hhistory.1]
    simp [strategyView, hstrategy, ContractState.readMapUint, ContractState.storageMapUint,
      ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      strategyRate, StorageKey.isPlainNonSlot, IdleCreditVault.apr0RateByEpoch]
  exact public_stop_settlement_under_transport hi hInterest hn hf href hpos hM hnd
    hstop hsettle (by rw [hprincipal]; exact hp) he hrate hprincipal

/-- Every included public frame step preserves freshness on its generated body. -/
theorem public_apr0_step_fresh {u : Address} {s t : ContractState}
    (h : PublicApr0FrameStep u s t) (hf : Apr0RateFresh s) : Apr0RateFresh t := by
  cases h with
  | funds entry facts call => exact public_funds_preserves_Apr0RateFresh entry facts hf call
  | instantFunds ctx facts call => exact public_instant_funds_preserves_Apr0RateFresh facts hf call
  | start ctx facts call => exact public_startEpoch_preserves_Apr0RateFresh facts hf call
  | walletQuery user result call => exact public_journal_preserves_Apr0RateFresh (public_isWalletAllowed_journal call) hf
  | preview ctx user tr result facts refinement trancheDistinct call =>
    exact public_journal_preserves_Apr0RateFresh (public_maxWithdrawable_journal refinement facts.deployment.cdo trancheDistinct call) hf
  | accounting ctx facts refinement call => exact public_updateAccounting_preserves_Apr0RateFresh facts hf refinement call
  | admin entry call => exact public_admin_preserves_Apr0RateFresh entry hf call
  | control entry call => exact public_control_preserves_Apr0RateFresh entry hf call
  | otherClaim ctx facts other call => exact public_claimWithdraw_preserves_Apr0RateFresh facts hf call
  | instantClaim ctx facts call => exact public_claimInstant_preserves_Apr0RateFresh facts hf call
  | otherRequest ctx amount result tr facts refinement keyring other call =>
    exact public_requestWithdraw_preserves_Apr0RateFresh facts hf refinement keyring call

/-- Freshness survives the included epoch-changing public steps as well. -/
theorem public_apr0_epoch_step_fresh {u : Address} {s t : ContractState}
    (h : PublicApr0EpochStep u s t) (hf : Apr0RateFresh s) : Apr0RateFresh t := by
  cases h with
  | framed h => exact public_apr0_step_fresh h hf
  | cashStop ctx interest facts large nondefault refinement nonempty cash finalNondefault call =>
    exact public_override_nonempty_cash_preserves_Apr0RateFresh facts hf large nondefault
      refinement nonempty cash call

/-- Freshness is established inductively through the actual included history;
no final-state freshness premise is used. -/
theorem public_apr0_epoch_history_fresh {u : Address} {s t : ContractState}
    (h : PublicApr0EpochHistory u s t) (hf : Apr0RateFresh s) : Apr0RateFresh t := by
  induction h with
  | refl => exact hf
  | step call rest ih => exact ih (public_apr0_epoch_step_fresh call hf)

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
