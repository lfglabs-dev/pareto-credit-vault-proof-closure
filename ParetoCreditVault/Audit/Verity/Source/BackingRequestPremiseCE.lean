import ParetoCreditVault.Audit.Verity.Source.BackingShardRequest

/-!
The approved B3 request premise `Pending.RecoveryOpenOrInstant` reads only the low byte
of strategy slot 225, while the model's strategy `requestWithdraw` branches on the whole
word (`readSlot 225 != 0`). With slot 225 = 256 (low byte zero) and `epochDuration ≠ 0`
the premise holds, the finalized-recovery branch is still taken, and `BackingInv` breaks
on both request planes. Hence the first two conjuncts of `Pending.BackingRequest` are false.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingRequestPremiseCE
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Invariant
open Cdo Strategy Steps Steps.Witness BackingDefs BackingShardRequest

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def wordBefore : ContractState :=
  CdoRequestNonvacuity.before.writeContractSlot strat.toNat 225 256

theorem wordBefore_wiring : DeploymentWiring wordBefore := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem wordBefore_backing : BackingInv wordBefore := by
  constructor
  · decide +kernel
  · decide +kernel
  · unfold SupplyZeroImpliesNavZero; decide +kernel
  · decide +kernel
  · decide +kernel

theorem wordBefore_refines :
    RefinesPareto ctx wordBefore.thisAddress (strategyOf wordBefore) (tokenOf wordBefore) := by
  have hc : wordBefore.thisAddress = cdo := by decide +kernel
  have hs : strategyOf wordBefore = strat := by decide +kernel
  have ht : tokenOf wordBefore = tok := by decide +kernel
  rw [hc, hs, ht]; exact Steps.pareto_refines _ _ _

theorem wordBefore_keyring : wordBefore.readAddrSlot keyringSlot = zeroAddress := by decide +kernel

theorem wordBefore_premise : Pending.RecoveryOpenOrInstant wordBefore := by
  unfold Pending.RecoveryOpenOrInstant
  exact Or.inl (by decide +kernel)

theorem wordBefore_epochDuration : wordBefore.readSlot IdleCDOEpochVariant.epochDuration.slot ≠ 0 := by
  decide +kernel

def wordObs (r : ContractResult Uint256) : Bool :=
  match r with
  | .success _ t => decide (stratBalOf t < navAAOf t + navBBOf t)
  | .revert _ _ => false

theorem not_backing_of_wordObs {r : ContractResult Uint256} (ho : wordObs r = true) :
    ∃ v t, r = .success v t ∧ ¬ BackingInv t := by
  cases r with
  | «revert» _ _ => simp [wordObs] at ho
  | success v t =>
    refine ⟨v, t, rfl, fun hi => ?_⟩
    simp only [wordObs] at ho
    have h1 := of_decide_eq_true ho
    have h2 := hi.backing
    omega

theorem word_base_obs :
    wordObs (IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa wordBefore) = true := by
  decide +kernel

theorem word_key_obs :
    wordObs (IdleCDOEpochVariantKeyring.requestWithdraw keyCtx 1000000000000000000 aa wordBefore) =
      true := by
  decide +kernel

theorem backingRequest_base_false : ¬ Pending.BackingRequest := by
  intro h
  obtain ⟨v, t, hs, hn⟩ := not_backing_of_wordObs word_base_obs
  exact hn (h.1 wordBefore_wiring wordBefore_refines wordBefore_keyring wordBefore_premise
    wordBefore_backing hs)

theorem backingRequest_keyring_false : ¬ Pending.BackingRequest := by
  intro h
  obtain ⟨v, t, hs, hn⟩ := not_backing_of_wordObs word_key_obs
  exact hn (h.2.1 wordBefore_wiring wordBefore_refines wordBefore_premise wordBefore_backing hs)

end ParetoCreditVault.Audit.Verity.Source.BackingRequestPremiseCE
