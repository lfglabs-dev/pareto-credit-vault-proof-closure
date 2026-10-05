import ParetoCreditVault.Audit.Verity.Source.G1Apr0CdoRequestPrefix

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Invariant Apr0Full Steps Cdo Strategy

/-- A receipt stamped at the current epoch cannot settle early. -/
theorem current_stamp_settlement_state {s : ContractState} {u : Address}
    (he : requestEpoch s u = epoch s) : apr0SettledState s u = s := by
  unfold apr0SettledState
  change (if principal s u == 0 then s else if requestEpoch s u ≥ epoch s then s else _) = s
  rw [he]
  rw [if_pos (show epoch s ≥ epoch s from by change (epoch s).val ≤ (epoch s).val; omega)]
  split_ifs <;> rfl

/-- A successful repeated public noninstant request at the same epoch does not
add settled principal or interest. Computed request net remains tied to the body. -/
theorem public_cdo_current_request_no_credit {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address} {amount result : Uint256}
    (hw : CdoWired strat tok aa bb s) (href : RefinesPareto ctx s.thisAddress strat tok)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (hnormal : ¬ instantTaken (epochPrelude s strat tok) strat)
    (hi : (s.enterHop s.thisAddress strat).readSlot 231 ≠ 0)
    (hfinal : (s.enterHop s.thisAddress strat).readSlot 225 = 0)
    (hapr : (s.enterHop s.thisAddress strat).readSlot 217 = 0)
    (hnet : reqNet (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr ≠ 0)
    (hend : s.readSlot 290 ≠ 0)
    (hstamp : requestEpoch (s.enterHop s.thisAddress strat) s.sender = epoch (s.enterHop s.thisAddress strat))
    (hrequest : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success result t) :
    (t.enterHop t.thisAddress strat).readMapChain 219 [s.sender.toNat] 2 =
      (s.enterHop s.thisAddress strat).readMapChain 219 [s.sender.toNat] 2 ∧
    (t.enterHop t.thisAddress strat).readMapChain 219 [s.sender.toNat] 3 =
      (s.enterHop s.thisAddress strat).readMapChain 219 [s.sender.toNat] 3 := by
  have hf := public_cdo_apr0_request_credit_word hw href hkey hnormal hi hfinal hapr hnet hend hrequest
  have hs := current_stamp_settlement_state hstamp
  constructor
  · simpa only [hs, ContractState.enterHop_readMapChain] using hf 2 (Or.inl rfl)
  · simpa only [hs, ContractState.enterHop_readMapChain] using hf 3 (Or.inr rfl)

/-- Finite actual public histories permitting repeated same-user requests
while that receipt is current. Other steps use the proved public frame history. -/
inductive PublicApr0CurrentHistory (u : Address) : ContractState → ContractState → Prop where
  | refl (s) : PublicApr0CurrentHistory u s s
  | framed {s m t} (call : PublicApr0FrameStep u s m)
      (rest : PublicApr0CurrentHistory u m t) : PublicApr0CurrentHistory u s t
  | request {s m t} (ctx : Contracts.ExecutableCallContext) (amount result : Uint256) (tr : Address)
      (facts : InvInterface.InvFacts s)
      (refinement : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
      (keyring : s.readAddrSlot keyringSlot = zeroAddress)
      (normal : ¬ instantTaken (epochPrelude s (strategyOf s) (tokenOf s)) (strategyOf s))
      (finalized : (strategyView s).readSlot 225 = 0)
      (apr : (strategyView s).readSlot 217 = 0)
      (net : reqNet (epochPrelude s (strategyOf s) (tokenOf s)) (strategyOf s)
        (reqUnderlyings (epochPrelude s (strategyOf s) (tokenOf s)) tr amount) tr ≠ 0)
      (openEpoch : s.readSlot 290 ≠ 0)
      (sender : s.sender = u)
      (stamp : requestEpoch (strategyView s) u = epoch (strategyView s))
      (call : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success result m)
      (rest : PublicApr0CurrentHistory u m t) : PublicApr0CurrentHistory u s t

/-- Repeated same-epoch requests cannot add old settled credits, even when
interleaved with the included generated public controls, claims and other requests. -/
theorem public_current_history_settled_credit_frame {u : Address} {s t : ContractState}
    (h : PublicApr0CurrentHistory u s t) :
    settledPrincipal (strategyView t) u = settledPrincipal (strategyView s) u ∧
    settledInterest (strategyView t) u = settledInterest (strategyView s) u := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | framed call rest ih =>
    have hf := (public_apr0_step_frames call).2.1
    exact ⟨ih.1.trans (hf 2), ih.2.trans (hf 3)⟩
  | @request s m t ctx amount result tr facts refinement keyring normal finalized apr net openEpoch sender stamp call rest ih =>
    have hstamp : requestEpoch (strategyView s) s.sender = epoch (strategyView s) := by rw [sender]; exact stamp
    have hc := public_cdo_current_request_no_credit facts.deployment.cdo refinement keyring normal
      facts.recovery_initialized finalized apr net openEpoch hstamp call
    have hr := cdo_requestWithdraw_frame refinement facts.deployment.cdo keyring call
    have ha := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 212) (by trivial)
    have hs : strategyOf m = strategyOf s := congrArg wordToAddress (hr _ ha.1 ha.2.1 ha.2.2)
    have hf : settledPrincipal (strategyView m) u = settledPrincipal (strategyView s) u ∧
        settledInterest (strategyView m) u = settledInterest (strategyView s) u := by
      simpa only [strategyView, settledPrincipal, settledInterest, sender, hs] using hc
    exact ⟨ih.1.trans hf.1, ih.2.trans hf.2⟩

/-- Old-stop realized allocation remains valid after the terminal public request
and a finite same-epoch repeated-request history; principal is not credited twice. -/
theorem public_stop_epoch_history_request_current_history_credit
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256}
    {s t q requested final : ContractState} {amount result : Uint256} {tr : Address}
    (hi : InvInterface.InvFacts s) (hInterest : interest > 1)
    (hn : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0) (hf : Apr0RateFresh s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hpos : 0 < ((strategyView s).readSlot 218).val)
    (hM : s.readSlot IdleCDOEpochVariant.isInterestMinted.slot = 0)
    (hnd : t.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hp : principal (strategyView s) q.sender ≠ 0)
    (hstamp : requestEpoch (strategyView s) q.sender = epoch (strategyView s))
    (hstop : IdleCDOEpochVariant.stopEpoch ctx 0 interest s = .success () t)
    (hhistory : PublicApr0EpochHistory q.sender t q)
    (hiq : InvInterface.InvFacts q)
    (hrefq : RefinesPareto ctx q.thisAddress (strategyOf q) (tokenOf q))
    (hkey : q.readAddrSlot keyringSlot = zeroAddress)
    (hnormal : ¬ instantTaken (epochPrelude q (strategyOf q) (tokenOf q)) (strategyOf q))
    (hfinal : (strategyView q).readSlot 225 = 0)
    (hapr : (strategyView q).readSlot 217 = 0)
    (hnet : reqNet (epochPrelude q (strategyOf q) (tokenOf q)) (strategyOf q)
      (reqUnderlyings (epochPrelude q (strategyOf q) (tokenOf q)) tr amount) tr ≠ 0)
    (hend : q.readSlot 290 ≠ 0)
    (hrequest : IdleCDOEpochVariant.requestWithdraw ctx amount tr q = .success result requested)
    (hcurrent : PublicApr0CurrentHistory q.sender requested final) :
    ∃ (v z : ContractState),
      Jrnl (skimState s (tokenOf s)) v ∧
      IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx (strategyOf s) interest v =
        .success ((stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.2,
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).2.1) z ∧
      ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
        (principal (strategyView s) q.sender).val
        ((settledPrincipal (strategyView final) q.sender).val - (settledPrincipal (strategyView q) q.sender).val)
        ((settledInterest (strategyView final) q.sender).val - (settledInterest (strategyView q) q.sender).val)
        ((principal (strategyView s) q.sender).val *
          (stopPrepareApr0HopValues v (strategyOf s) (tokenOf s) interest).1.val /
          epochPrincipalSum (strategyView s) (epoch (strategyView s))) := by
  obtain ⟨v, z, hv, hp, hspec⟩ := public_stop_epoch_history_public_cdo_request_credit
    hi hInterest hn hf href hpos hM hnd hp hstamp hstop hhistory hiq hrefq hkey hnormal hfinal hapr hnet hend hrequest
  have hr := cdo_requestWithdraw_frame hrefq hiq.deployment.cdo hkey hrequest
  have ha := addrKey_request_frame q (strategyOf q) (tokenOf q) tr (.addr 212) (by trivial)
  have hs : strategyOf requested = strategyOf q := congrArg wordToAddress (hr _ ha.1 ha.2.1 ha.2.2)
  have hc := public_current_history_settled_credit_frame hcurrent
  exact ⟨v, z, hv, hp, by
    rw [hc.1, hc.2]
    simpa only [strategyView, hs] using hspec⟩

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
