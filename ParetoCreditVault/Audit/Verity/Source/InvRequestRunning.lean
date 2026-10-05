import ParetoCreditVault.Audit.Verity.Source.InvRequestInstantAccountingDispatch
import ParetoCreditVault.Audit.Verity.Source.InvariantDuringEpoch
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem requestWithdrawState_preserves_paused_nonzero {s : ContractState}
    {strat tok aa bb : Address} (tr : Address) (amount : Uint256)
    (hw : CdoWired strat tok aa bb s) (hp : s.readSlot pausedSlot ≠ 0) :
    (requestWithdrawState s strat tok tr amount).readSlot pausedSlot ≠ 0 := by
  have hu := epochPrelude_preserves_paused_nonzero hw hp
  unfold requestWithdrawState
  dsimp only
  split
  · have hf := reqInstant_frame (strat := strat) (tr := tr) (epochPrelude s strat tok)
      (reqAmount (epochPrelude s strat tok) tr amount) (reqUnderlyings (epochPrelude s strat tok) tr amount)
      (.slot pausedSlot) (by simp [OwnAlias]) (by simp [WfKey])
      (by simp [BurnW,StratReqW,pausedSlot] <;> decide +kernel)
    change (reqInstantState _ _ _ _ _).storageWords (.slot pausedSlot) ≠ 0
    rw [hf]
    exact hu
  · have hf := reqNormal_frame (strat := strat) (tr := tr) (epochPrelude s strat tok)
      (reqAmount (epochPrelude s strat tok) tr amount) (reqUnderlyings (epochPrelude s strat tok) tr amount)
      (.slot pausedSlot) (by simp [OwnAlias]) (by simp [WfKey])
      (by simp [BurnW,StratReqW,pausedSlot] <;> decide +kernel)
    change (reqNormalState _ _ _ _ _).storageWords (.slot pausedSlot) ≠ 0
    rw [hf]
    exact hu

theorem cdo_requestWithdraw_preserves_RunningPaused {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : ClosureInvD s) (hkey : s.readAddrSlot keyringSlot = 0)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : RunningPaused t := by
  have hp := (cdo_requestWithdraw_preserves_phaseLoss href hkey hi h).1
  have hj := (cdo_requestWithdraw_success href hi.1.1.1.1.deployment.cdo hkey h).2.2.2.1
  intro hr
  have hs := hi.1.1.1.2.running_paused (by rw [← hp.running]; exact hr)
  have ht := requestWithdrawState_preserves_paused_nonzero tr amount hi.1.1.1.1.deployment.cdo hs
  have he := congrFun hj.sw (.slot pausedSlot)
  change t.storageWords (.slot pausedSlot) ≠ 0
  rw [he]
  exact ht

theorem cdo_requestWithdraw_preserves_tranches_distinct {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : ClosureInvD s) (hkey : s.readAddrSlot keyringSlot = 0)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : aaOf t ≠ bbOf t := by
  have hf := cdo_requestWithdraw_frame href hi.1.1.1.1.deployment.cdo hkey h
  have ha : aaOf t = aaOf s := by
    have hk := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 214) (by trivial)
    exact congrArg wordToAddress (hf _ hk.1 hk.2.1 hk.2.2)
  have hb : bbOf t = bbOf s := by
    have hk := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 215) (by trivial)
    exact congrArg wordToAddress (hf _ hk.1 hk.2.1 hk.2.2)
  rw [ha,hb]
  exact hi.1.1.1.2.tranches_distinct

namespace InvRequestRunningWitness
open Steps.Witness

theorem public_nonvacuous : ∃ s t v, ClosureInvD s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = 0 ∧ CdoDoesNotRequestItself s ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t ∧
    RunningPaused t ∧ aaOf t ≠ bbOf t := by
  obtain ⟨s,t,v,hi,href,hk,hself,hn,h,_,_,_⟩ := InvRequestWitness.request_phaseLoss_nonvacuous
  exact ⟨s,t,v,hi,href,hk,hself,hn,h,cdo_requestWithdraw_preserves_RunningPaused href hi hk h,
    cdo_requestWithdraw_preserves_tranches_distinct href hi hk h⟩

theorem paused_nonvacuous : ∃ s t v, ClosureInvD s ∧
    CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s ∧ s.readSlot pausedSlot ≠ 0 ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t ∧
    (requestWithdrawState s (strategyOf s) (tokenOf s) aa 1000000000000000000).readSlot pausedSlot ≠ 0 := by
  let s := InvRequestWitness.before
  have hi := InvRequestWitness.before_ClosureInvD
  have hp : s.readSlot pausedSlot ≠ 0 := by decide +kernel
  have hw := hi.1.1.1.1.deployment.cdo
  have hok : okB ((IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa).run s) = true := by decide +kernel
  obtain ⟨v,t,h⟩ := ok_of_okB hok
  exact ⟨s,t,v,hi,hw,hp,by decide +kernel,run_success_iff.mp h,
    requestWithdrawState_preserves_paused_nonzero aa 1000000000000000000 hw hp⟩

end InvRequestRunningWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
