import ParetoCreditVault.Audit.Verity.Source.InvRequestReserve
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The unchanged full candidate survives either tranche selection and either
request dispatch, including requester stamps and zero-amount whole balance.
A-CDO-SELF-1 is the explicit caller/self premise; no intermediate full closure
is assumed by the component composition. -/
theorem cdo_requestWithdraw_preserves_ClosureInvD {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : ClosureInvD s) (hself : CdoDoesNotRequestItself s)
    (hkey : s.readAddrSlot keyringSlot = 0)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : ClosureInvD t := by
  have hdep := cdo_requestWithdraw_preserves_DeployState hi.1.1.1.1 h
  have hp := cdo_requestWithdraw_preserves_prices href hi hkey h
  have hf := cdo_requestWithdraw_preserves_fee href hi.1.1.1.1.deployment.cdo hkey hi.1.1.1.2.fee h
  have ha := cdo_requestWithdraw_preserves_APR0Accounting href hi hkey h
  have hr := cdo_requestWithdraw_preserves_NoOrphanReceipts href hi hself hkey h
  have he := cdo_requestWithdraw_preserves_instantEpochs href hi hkey h
  have hb := cdo_requestWithdraw_preserves_ReserveBound href hi hkey h
  have hs := cdo_requestWithdraw_preserves_stampRange href hi hkey h
  have hu := cdo_requestWithdraw_preserves_RunningPaused href hi hkey h
  have ht := cdo_requestWithdraw_preserves_tranches_distinct href hi hkey h
  have htr := cdo_requestWithdraw_preserves_TrancheConsistency href hi hkey h
  have hphase := cdo_requestWithdraw_preserves_phaseLoss href hkey hi h
  have hinv : InvD t := ⟨hdep,{
    aa := hp.1
    bb := hp.2
    fee := hf
    apr0 := ha.1
    no_orphans := hr.1
    instant_epochs := he
    reserve := hb
    cdo_no_receipts := hr.2
    stamp_range := hs
    closed_pool := ha.2
    running_paused := hu
    tranches_distinct := ht }⟩
  exact ⟨⟨⟨hinv,htr⟩,hphase.2.1⟩,hphase.2.2⟩

namespace InvRequestClosureWitness
open Steps.Witness

theorem public_nonvacuous : ∃ s t v,
    ClosureInvD s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    CdoDoesNotRequestItself s ∧ s.readAddrSlot keyringSlot = 0 ∧
    (1000000000000000000 : Uint256) ≠ 0 ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t ∧
    ClosureInvD t := by
  obtain ⟨s,t,v,hi,href,hkey,hself,hn,h,_,_,_⟩ := InvRequestWitness.request_phaseLoss_nonvacuous
  exact ⟨s,t,v,hi,href,hself,hkey,hn,h,
    cdo_requestWithdraw_preserves_ClosureInvD href hi hself hkey h⟩
end InvRequestClosureWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
