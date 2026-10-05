import ParetoCreditVault.Audit.Verity.Source.G1Apr0CdoRequestPrefix

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Invariant Apr0Full Steps Cdo Strategy

/-- The original strategy request stamps its new APR0 receipt at the current
strategy epoch whenever the old receipt is not stamped in the future. -/
theorem strategy_withdraw_state_request_stamp (s : ContractState) (amount burn : Uint256)
    (u : Address) (endDate : Uint256)
    (hi : s.readSlot 231 ≠ 0) (hfinal : s.readSlot 225 = 0)
    (hapr : s.readSlot 217 = 0) (hamount : amount ≠ 0) (hend : endDate ≠ 0)
    (hstamp : requestEpoch s u ≤ epoch s) :
    requestEpoch (strategyWithdrawState s amount u burn endDate) u = epoch s := by
  have hinit : requestInitializedState s = s := by simp [requestInitializedState, hi]
  let P := mapState ((strategyMoveState s burn amount u).writeSlot 211
    (EVM.Uint256.add (s.readSlot 211) amount)) 215 u (s.readSlot 216)
  have he : epoch P = epoch s := by
    simp [P, epoch, strategyMoveState, mapState, ContractState.readSlot, ContractState.storage,
      ContractState.writeSlot, ContractState.writeMap, ContractState.withStorageWords]
  have hr : requestEpoch P u = requestEpoch s u := by
    simp [P, requestEpoch, strategyMoveState, mapState, ContractState.readMapChain,
      ContractState.storageMapChain, ContractState.writeSlot, ContractState.writeMap, ContractState.withStorageWords]
  have hp : requestEpoch P u ≤ epoch P := by rw [hr, he]; exact hstamp
  have hs : strategyWithdrawState s amount u burn endDate = apr0RequestState P amount u := by
    simp [strategyWithdrawState, hinit, hamount, hfinal, normalWithdrawState, hapr, hend, P]
  rw [hs, request_epoch_safe P u amount hp, he]

/-- The original CDO normal tail transports the new receipt stamp. -/
theorem cdo_normal_request_stamp (X : ContractState) (strat tr : Address)
    (amt und : Uint256) (hne : X.thisAddress ≠ strat)
    (hi : ((reqPreState X strat und tr).enterHop X.thisAddress strat).readSlot 231 ≠ 0)
    (hfinal : ((reqPreState X strat und tr).enterHop X.thisAddress strat).readSlot 225 = 0)
    (hapr : ((reqPreState X strat und tr).enterHop X.thisAddress strat).readSlot 217 = 0)
    (hnet : reqNet X strat und tr ≠ 0)
    (hend : (reqPreState X strat und tr).readSlot 290 ≠ 0)
    (hstamp : requestEpoch ((reqPreState X strat und tr).enterHop X.thisAddress strat) X.sender ≤
      epoch ((reqPreState X strat und tr).enterHop X.thisAddress strat)) :
    (reqNormalState X strat amt und tr).storageWords
      (.scoped strat.toNat (.mapChain 219 [X.sender.toNat] 1)) =
    epoch ((reqPreState X strat und tr).enterHop X.thisAddress strat) := by
  let P := reqPreState X strat und tr
  let F := fun w : ContractState => strategyWithdrawState w (reqNet X strat und tr) X.sender und
    (w.storageWords (.contractSlot X.thisAddress.toNat 290))
  have hn : strat.toNat ≠ X.thisAddress.toNat := natne hne.symm
  have hhop : (hopEffect P strat F).storageWords (.scoped strat.toNat (.mapChain 219 [X.sender.toNat] 1)) =
      (F (P.enterHop P.thisAddress strat)).readMapChain 219 [X.sender.toNat] 1 := by
    unfold hopEffect
    rw [withJ_storageWords, exit_sw _ _ _ _ _ (by intro _; rfl)]
    simp only [toInner, if_pos rfl]
    rfl
  have hEnd : (P.enterHop P.thisAddress strat).storageWords (.contractSlot X.thisAddress.toNat 290) ≠ 0 := by
    simpa only [P, reqPreState_thisAddress, ContractState.enterHop, ContractState.switchSlotWorld,
      ContractState.withStorageWords, beq_self_eq_true, if_true, ContractState.readSlot, ContractState.storage] using hend
  have hcredit := strategy_withdraw_state_request_stamp (P.enterHop P.thisAddress strat)
    (reqNet X strat und tr) und X.sender
    ((P.enterHop P.thisAddress strat).storageWords (.contractSlot X.thisAddress.toNat 290)) hi hfinal hapr hnet hEnd hstamp
  unfold reqNormalState
  rw [withdrawOps_frame _ _ _ _ _ (by simpa only [hopEffect_thisAddress, reqPreState_thisAddress, OwnAlias] using hn)
    (by rfl) (by simp only [reduceCtorEq, StorageKey.scoped.injEq, and_false, or_false, not_false_eq_true])]
  rw [hhop]
  exact hcredit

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

/-- Final public CDO normal APR0 request records the actual current epoch. -/
theorem public_cdo_apr0_request_stamp {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address} {amount result : Uint256}
    (hw : CdoWired strat tok aa bb s) (href : RefinesPareto ctx s.thisAddress strat tok)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (hnormal : ¬ instantTaken (epochPrelude s strat tok) strat)
    (hi : (s.enterHop s.thisAddress strat).readSlot 231 ≠ 0)
    (hfinal : (s.enterHop s.thisAddress strat).readSlot 225 = 0)
    (hapr : (s.enterHop s.thisAddress strat).readSlot 217 = 0)
    (hnet : reqNet (epochPrelude s strat tok) strat (reqUnderlyings (epochPrelude s strat tok) tr amount) tr ≠ 0)
    (hend : s.readSlot 290 ≠ 0)
    (hrequest : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success result t)
    (hstamp : requestEpoch (s.enterHop s.thisAddress strat) s.sender ≤ epoch (s.enterHop s.thisAddress strat)) :
    t.storageWords (.scoped strat.toNat (.mapChain 219 [s.sender.toNat] 1)) =
      epoch (s.enterHop s.thisAddress strat) := by
  let X := epochPrelude s strat tok
  let und := reqUnderlyings X tr amount
  let P := reqPreState X strat und tr
  have hb : Jrnl P P := Jrnl.refl _
  have hs := cdo_request_prefix_strategy_slot hw hb
  have hf := cdo_request_prefix_apr0_inputs (u := s.sender) hw hb
  have hX := epochPrelude_keep hw
  have hpx : P.thisAddress = X.thisAddress := reqPreState_thisAddress X strat und tr
  have hinit : (P.enterHop X.thisAddress strat).readSlot 231 ≠ 0 := by
    rw [← hpx, hs]; exact hi
  have hfin : (P.enterHop X.thisAddress strat).readSlot 225 = 0 := by
    rw [← hpx, hs]; exact hfinal
  have hap : (P.enterHop X.thisAddress strat).readSlot 217 = 0 := by
    rw [← hpx, hs]; exact hapr
  have hE : P.readSlot 290 ≠ 0 := fun hz => hend ((cdo_request_prefix_endDate hw hb).symm.trans hz)
  have hn : X.thisAddress ≠ strat := by rw [hX.this_eq]; exact hw.ne_strat
  have hpre : requestEpoch (P.enterHop X.thisAddress strat) X.sender ≤ epoch (P.enterHop X.thisAddress strat) := by
    have hpword := hf.1 1
    rw [hpx] at hpword
    have he := hs 216
    rw [hpx] at he
    change (P.enterHop X.thisAddress strat).readMapChain 219 [X.sender.toNat] 1 ≤
      (P.enterHop X.thisAddress strat).readSlot 216
    rw [hX.sender_eq, hpword, he]
    exact hstamp
  have hword := cdo_normal_request_stamp X strat tr (reqAmount X tr amount) und hn hinit hfin hap hnet hE hpre
  obtain ⟨_, _, _, hj, _⟩ := cdo_requestWithdraw_success href hw hkey hrequest
  obtain ⟨ev, ca, re, ht⟩ := hj.exists'
  rw [ht, withJ_storageWords]
  simp only [requestWithdrawState, hnormal, if_false]
  have hsender : X.sender = s.sender := hX.sender_eq
  rw [hsender] at hword
  refine hword.trans ?_
  have he := hs 216
  rw [hpx] at he
  exact he

/-- Actual repeated request history with no per-request stamp premise. -/
inductive PublicApr0RequestHistory (u : Address) : ContractState → ContractState → Prop where
  | refl (s) : PublicApr0RequestHistory u s s
  | framed {s m t} (call : PublicApr0FrameStep u s m)
      (rest : PublicApr0RequestHistory u m t) : PublicApr0RequestHistory u s t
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
      (call : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success result m)
      (rest : PublicApr0RequestHistory u m t) : PublicApr0RequestHistory u s t

/-- Current-stamp classification is derived along the actual history;
no stamp hypothesis is supplied at each repeated request. -/
theorem public_request_history_current {u : Address} {s t : ContractState}
    (h : PublicApr0RequestHistory u s t)
    (hstamp : requestEpoch (strategyView s) u = epoch (strategyView s)) :
    PublicApr0CurrentHistory u s t ∧ requestEpoch (strategyView t) u = epoch (strategyView t) := by
  induction h with
  | refl => exact ⟨.refl _, hstamp⟩
  | framed call rest ih =>
    have hf := public_apr0_step_frames call
    have hm : requestEpoch (strategyView _) u = epoch (strategyView _) := (hf.2.1 1).trans (hstamp.trans hf.2.2.symm)
    have hr := ih hm
    exact ⟨.framed call hr.1, hr.2⟩
  | @request s m t ctx amount result tr facts refinement keyring normal finalized apr net openEpoch sender call rest ih =>
    have hr := public_requestWithdraw_history_frame facts refinement keyring call
    have hframe := cdo_requestWithdraw_frame refinement facts.deployment.cdo keyring call
    have ha := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 212) (by trivial)
    have hs : strategyOf m = strategyOf s := congrArg wordToAddress (hframe _ ha.1 ha.2.1 ha.2.2)
    have hp := public_cdo_apr0_request_stamp facts.deployment.cdo refinement keyring normal
      facts.recovery_initialized finalized apr net openEpoch call (nonfuture_under_facts facts s.sender).1
    have hm : requestEpoch (strategyView m) u = epoch (strategyView m) := by
      change (strategyView m).readMapChain 219 [u.toNat] 1 = epoch (strategyView m)
      simp only [strategyView, ContractState.enterHop_readMapChain, hs]
      rw [← sender, hp]
      simpa only [strategyView, hs] using hr.2.1.symm
    have ht := ih hm
    exact ⟨.request ctx amount result tr facts refinement keyring normal finalized apr net openEpoch sender hstamp call ht.1, ht.2⟩

/-- Allocation through repeated public requests, deriving every current-stamp
premise from the first generated request and the actual included history. -/
theorem public_stop_epoch_history_repeated_request_credit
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
    (hrest : PublicApr0RequestHistory q.sender requested final) :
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
  have hr := public_requestWithdraw_history_frame hiq hrefq hkey hrequest
  have hfreq := cdo_requestWithdraw_frame hrefq hiq.deployment.cdo hkey hrequest
  have ha := addrKey_request_frame q (strategyOf q) (tokenOf q) tr (.addr 212) (by trivial)
  have hs : strategyOf requested = strategyOf q := congrArg wordToAddress (hfreq _ ha.1 ha.2.1 ha.2.2)
  have hpstamp := public_cdo_apr0_request_stamp hiq.deployment.cdo hrefq hkey hnormal
    hiq.recovery_initialized hfinal hapr hnet hend hrequest (nonfuture_under_facts hiq q.sender).1
  have hcurrent : requestEpoch (strategyView requested) q.sender = epoch (strategyView requested) := by
    change (strategyView requested).readMapChain 219 [q.sender.toNat] 1 = epoch (strategyView requested)
    simp only [strategyView, ContractState.enterHop_readMapChain, hs]
    rw [hpstamp]
    simpa only [strategyView, hs] using hr.2.1.symm
  have hhistory' := (public_request_history_current hrest hcurrent).1
  exact public_stop_epoch_history_request_current_history_credit hi hInterest hn hf href hpos hM hnd
    hp hstamp hstop hhistory hiq hrefq hkey hnormal hfinal hapr hnet hend hrequest hhistory'

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
