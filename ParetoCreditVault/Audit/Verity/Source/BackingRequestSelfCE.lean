import ParetoCreditVault.Audit.Verity.Source.BackingRequestPremiseCE

/-!
`Pending.BackingRequest` request conjuncts are false under `RecoveryOpenOrInstant` alone.
When the CDO is its own requester (`sender = thisAddress`), the non-finalized strategy
request burns `und` from the CDO and mints `net` back to the CDO with a wrapping balance
add (`strategyMoveState`). `BackingInv` does not bound the CDO strategy-token balance by
the supply, so the add wraps and the balance falls below the saved NAV. Here strategy slot
225 is 0, so `RecoveryOpenOrInstant` holds. The missing premise is `CdoDoesNotRequestItself`,
which the claim conjuncts already assume.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingRequestSelfCE
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Invariant
open Cdo Strategy Steps Steps.Witness BackingDefs BackingShardRequest BackingRequestPremiseCE

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def maxWord : Uint256 :=
  115792089237316195423570985008687907853269984665640564039457584007913129639935

def selfBefore : ContractState :=
  let s := Links.writeKey CdoRequestNonvacuity.before (.scoped aa.toNat (.map 0 cdo)) 1000000000000000000
  let s := Links.writeKey s (.scoped strat.toNat (.map 101 cdo)) maxWord
  let s := s.writeSlot 225 (EVM.Uint256.sub maxWord 1000000000)
  { s with sender := cdo }

theorem selfBefore_wiring : DeploymentWiring selfBefore := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem selfBefore_backing : BackingInv selfBefore := by
  constructor
  · decide +kernel
  · decide +kernel
  · unfold SupplyZeroImpliesNavZero; decide +kernel
  · decide +kernel
  · decide +kernel

theorem selfBefore_refines :
    RefinesPareto ctx selfBefore.thisAddress (strategyOf selfBefore) (tokenOf selfBefore) := by
  have hc : selfBefore.thisAddress = cdo := by decide +kernel
  have hs : strategyOf selfBefore = strat := by decide +kernel
  have ht : tokenOf selfBefore = tok := by decide +kernel
  rw [hc, hs, ht]; exact Steps.pareto_refines _ _ _

theorem selfBefore_keyring : selfBefore.readAddrSlot keyringSlot = zeroAddress := by decide +kernel

theorem selfBefore_premise : Pending.RecoveryOpenOrInstant selfBefore := by
  unfold Pending.RecoveryOpenOrInstant
  exact Or.inl (by decide +kernel)

theorem selfBefore_self : ¬ CdoDoesNotRequestItself selfBefore := by
  unfold CdoDoesNotRequestItself
  intro h
  exact h (by decide +kernel)

theorem self_base_obs :
    wordObs (IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa selfBefore) = true := by
  decide +kernel

theorem self_key_obs :
    wordObs (IdleCDOEpochVariantKeyring.requestWithdraw keyCtx 1000000000000000000 aa selfBefore) =
      true := by
  decide +kernel

/-- The base request conjunct of `Pending.BackingRequest` is false. -/
theorem backingRequest_base_self_false : ∃ s t v,
    DeploymentWiring s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    s.readAddrSlot keyringSlot = zeroAddress ∧ Pending.RecoveryOpenOrInstant s ∧ BackingInv s ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t ∧
    ¬ BackingInv t := by
  obtain ⟨v, t, h, hn⟩ := not_backing_of_wordObs self_base_obs
  exact ⟨selfBefore, t, v, selfBefore_wiring, selfBefore_refines, selfBefore_keyring,
    selfBefore_premise, selfBefore_backing, h, hn⟩

/-- The keyring request conjunct of `Pending.BackingRequest` is false. -/
theorem backingRequest_keyring_self_false : ∃ s t v,
    DeploymentWiring s ∧ RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    Pending.RecoveryOpenOrInstant s ∧ BackingInv s ∧
    IdleCDOEpochVariantKeyring.requestWithdraw keyCtx 1000000000000000000 aa s = .success v t ∧
    ¬ BackingInv t := by
  obtain ⟨v, t, h, hn⟩ := not_backing_of_wordObs self_key_obs
  exact ⟨selfBefore, t, v, selfBefore_wiring, selfBefore_refines, selfBefore_premise,
    selfBefore_backing, h, hn⟩

/-- Local copy of the base request conjunct as stated before `CdoDoesNotRequestItself`
was added (integ2 06edfa4e). -/
def BackingRequestBaseNoSelf : Prop :=
  ∀ {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {tr : Address}
    {s t : ContractState} {v : Uint256},
    DeploymentWiring s → RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) →
    s.readAddrSlot keyringSlot = zeroAddress → Pending.RecoveryOpenOrInstant s → BackingInv s →
    IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t → BackingInv t

theorem backingRequest_false : ¬ BackingRequestBaseNoSelf := by
  intro h
  obtain ⟨s, t, v, hD, hr, hk, hp, hb, hs, hn⟩ := backingRequest_base_self_false
  exact hn (h hD hr hk hp hb hs)

end ParetoCreditVault.Audit.Verity.Source.BackingRequestSelfCE
