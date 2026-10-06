import ParetoCreditVault.Audit.Verity.Source.G1Apr0PastWitness
import ParetoCreditVault.Audit.Verity.Source.G1Apr0SettlementPrefix

set_option autoImplicit false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Invariant Apr0Full Steps Cdo Strategy
open ParetoCreditVault.Audit.Common.Exec

/-- Recording a new request does not change the old episode's settled words. -/
theorem apr0_request_settled_words (s : ContractState) (amount : Uint256) (u : Address) :
    settledPrincipal (apr0RequestState s amount u) u = settledPrincipal (apr0SettledState s u) u ∧
    settledInterest (apr0RequestState s amount u) u = settledInterest (apr0SettledState s u) u := by
  unfold apr0RequestState
  dsimp only
  split <;> simp [settledPrincipal, settledInterest, ContractState.readMapChain,
    ContractState.storageMapChain, ContractState.writeMapChain, ContractState.writeSlot,
    ContractState.withStorageWords]

/-- The final generated request retains precisely the implicit settlement's
credits, even though it opens a new principal stamped at the current epoch. -/
theorem generated_apr0_request_credit_frame {s t settled : ContractState}
    {amount : Uint256} {u : Address}
    (hrequest : IdleCreditVault._requestWithdrawApr0 amount u s = .success () t)
    (hsettle : IdleCreditVault._settleApr0 u s = .success () settled) :
    settledPrincipal t u = settledPrincipal settled u ∧
    settledInterest t u = settledInterest settled u := by
  rw [requestWithdrawApr0_success amount u hrequest, settleApr0_success u hsettle]
  exact apr0_request_settled_words s amount u

/-- The final actual APR0 request state satisfies the original allocation
predicate for settled-word deltas. Its new open principal is a separate episode. -/
theorem public_stop_epoch_history_apr0_request_credit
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
  obtain ⟨settled, hsettle, v, z, hv, hprepare, hspec, hclear⟩ :=
    public_stop_epoch_history_apr0_request_settlement hi hInterest hn hf href hpos hM hnd
      hp hstamp hstop hhistory hrequest
  have hcredit := generated_apr0_request_credit_frame hrequest hsettle
  exact ⟨v, z, hv, hprepare, by simpa only [hcredit.1, hcredit.2] using hspec⟩

/-- A successful new request settles a past principal first, then records
exactly its own amount at the current epoch. The old episode is not reopened. -/
theorem generated_past_apr0_request_reopens {s t : ContractState}
    {amount : Uint256} {u : Address}
    (hp : principal s u ≠ 0) (he : ¬ requestEpoch s u ≥ epoch s)
    (hrequest : IdleCreditVault._requestWithdrawApr0 amount u s = .success () t) :
    principal t u = amount ∧ requestEpoch t u = epoch s := by
  have hc := settlement_clears s u hp he
  have hepoch : (apr0SettledState s u).readSlot 216 = s.readSlot 216 :=
    apr0SettledState_frame s u (.slot 216) (by simp) (by simp) (by simp) (by simp)
  rw [requestWithdrawApr0_success amount u hrequest]
  change (apr0RequestState s amount u).readMapChain 219 [u.toNat] 0 = amount ∧
    (apr0RequestState s amount u).readMapChain 219 [u.toNat] 1 = s.readSlot 216
  unfold apr0RequestState
  dsimp only
  have hz : (apr0SettledState s u).readMapChain 219 [u.toNat] 0 = 0 := hc.1
  change (apr0SettledState s u).storageWords (.mapChain 219 [u.toNat] 0) = 0 at hz
  change (apr0SettledState s u).storageWords (.slot 216) = s.readSlot 216 at hepoch
  simp [hz, hepoch, ContractState.readMapChain, ContractState.storageMapChain,
    ContractState.writeMapChain, ContractState.writeSlot, ContractState.withStorageWords,
    EVM.Uint256.add, Core.Uint256.add]
  exact ⟨Core.Uint256.ext (Nat.mod_eq_of_lt amount.isLt), by exact hepoch⟩

/-- Successful request credits the old principal exactly once before the
new amount is recorded, with arbitrary prior settled principal. -/
theorem generated_past_apr0_request_principal_delta {s t : ContractState}
    {amount : Uint256} {u : Address} (hi : InvInterface.InvFacts s)
    (hp : principal (strategyView s) u ≠ 0)
    (he : requestEpoch (strategyView s) u ≠ epoch (strategyView s))
    (hrequest : IdleCreditVault._requestWithdrawApr0 amount u (strategyView s) = .success () t) :
    (settledPrincipal t u).val - (settledPrincipal (strategyView s) u).val =
      (principal (strategyView s) u).val := by
  obtain ⟨settled, hsettle⟩ := generated_apr0_request_settlement_prefix hrequest
  have hd := generated_principal_delta hi hp he hsettle
  have hf := generated_apr0_request_credit_frame hrequest hsettle
  rw [hf.1]
  exact hd.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Kernel support witness: old principal50 is credited, prior settled7 is
retained, and the successful original helper records a distinct new amount1. -/
theorem past_apr0_request_credit_nonvacuous :
    ∃ s t : ContractState, InvInterface.InvFacts s ∧
      principal (strategyView s) 8 = 50 ∧ settledPrincipal (strategyView s) 8 = 7 ∧
      IdleCreditVault._requestWithdrawApr0 1 (8 : Address) (strategyView s) = .success () t ∧
      (settledPrincipal t 8).val - (settledPrincipal (strategyView s) 8).val = 50 ∧
      principal t 8 = 1 ∧ requestEpoch t 8 = epoch (strategyView s) := by
  let s := G1Apr0PastWitness.before
  let t := Steps.StopWitness.runStagePost (IdleCreditVault._requestWithdrawApr0 1 (8 : Address)) (strategyView s)
  have hc : IdleCreditVault._requestWithdrawApr0 1 (8 : Address) (strategyView s) = .success () t :=
    Steps.StopWitness.runStage_success (by decide +kernel)
  have hp : principal (strategyView s) 8 ≠ 0 := by decide +kernel
  have he : requestEpoch (strategyView s) 8 ≠ epoch (strategyView s) := by decide +kernel
  have hbefore : InvInterface.InvFacts s := G1Apr0PastWitness.before_facts
  have hd := generated_past_apr0_request_principal_delta hbefore hp he hc
  have hn := generated_past_apr0_request_reopens hp (by decide +kernel) hc
  exact ⟨s, t, hbefore, by decide +kernel, by decide +kernel, hc,
    by simpa only [show principal (strategyView s) 8 = 50 by decide +kernel,
      show (50 : Uint256).val = 50 from by decide +kernel] using hd, hn⟩

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
