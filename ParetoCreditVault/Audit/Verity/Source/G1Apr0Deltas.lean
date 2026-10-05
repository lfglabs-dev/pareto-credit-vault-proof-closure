import ParetoCreditVault.Audit.Verity.Source.G1Apr0Fresh

set_option autoImplicit false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Apr0Full Invariant Steps

/-- Modular addition still bounds a natural-number credited delta. -/
theorem evm_add_delta_le (a b : Uint256) :
    (EVM.Uint256.add a b).val - a.val ≤ b.val := by
  have h : (EVM.Uint256.add a b).val ≤ a.val + b.val :=
    Nat.mod_le _ _
  omega

/-- Successful past-epoch settlement, allowing both prior settled words.
The rate equation remains an explicit transport premise here. -/
theorem generated_settlement_realized_deltas {s t : ContractState} {u : Address}
    (bucket net : Uint256) (hpos : 0 < bucket.val)
    (hcall : Strategy.IdleCreditVault._settleApr0 u s = .success () t)
    (hp : principal s u ≠ 0) (he : ¬ requestEpoch s u ≥ epoch s)
    (hrate : s.readMapUint 220 (requestEpoch s u) =
      EVM.Uint256.div (EVM.Uint256.mul net 1000000000000000000) bucket) :
    ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
      (principal s u).val
      ((settledPrincipal t u).val - (settledPrincipal s u).val)
      ((settledInterest t u).val - (settledInterest s u).val)
      ((principal s u).val * net.val / bucket.val) ∧
      principal t u = 0 ∧ requestEpoch t u = 0 := by
  have hsum := APR0Closure.settlement_success_principal_sum hcall u
  have hstate := settleApr0_success u hcall
  have hc : principal t u = 0 ∧ requestEpoch t u = 0 := by
    rw [hstate]
    exact settlement_clears s u hp he
  have hpd : (settledPrincipal t u).val - (settledPrincipal s u).val =
      (principal s u).val := by
    change (principal t u).val + (settledPrincipal t u).val =
      (principal s u).val + (settledPrincipal s u).val at hsum
    rw [hc.1] at hsum
    change 0 + _ = _ at hsum
    omega
  have hi : (settledInterest t u).val - (settledInterest s u).val ≤ (interest s u).val := by
    rw [hstate, settlement_interest s u hp he]
    split
    · exact evm_add_delta_le _ _
    · simp
  have hb : (interest s u).val ≤ (principal s u).val * net.val / bucket.val := by
    unfold interest
    rw [hrate]
    exact evm_proportional_share _ _ _ hpos
  exact ⟨⟨hpd, hi.trans hb⟩, hc⟩

/-- Strongest composed variant here: preparation supplies the actual net and
actual stop bucket. Historical rate/principal transport are still explicit
premises, not claimed consequences of a generated public trace. -/
theorem preparation_settlement_under_transport {s prepared q settled : ContractState}
    {ctx : Contracts.ExecutableCallContext} {interestArg : Uint256}
    {result : Uint256 × Uint256} {u : Address}
    (hi : InvInterface.InvFacts s)
    (hn : s.readSlot Cdo.IdleCDOEpochVariant.defaulted.slot = 0)
    (hf : Apr0RateFresh s)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hpos : 0 < ((strategyView s).readSlot 218).val)
    (hprepare : Strategy.IdleCreditVault.prepareStopEpochWithApr0 ctx interestArg
      (strategyView s) = .success result prepared)
    (hsettle : Strategy.IdleCreditVault._settleApr0 u q = .success () settled)
    (hp : principal q u ≠ 0) (he : ¬ requestEpoch q u ≥ epoch q)
    (hrate : q.readMapUint 220 (requestEpoch q u) =
      prepared.readMapUint 220 (epoch (strategyView s)))
    (hprincipal : principal q u = principal (strategyView s) u) :
    ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
      (principal (strategyView s) u).val
      ((settledPrincipal settled u).val - (settledPrincipal q u).val)
      ((settledInterest settled u).val - (settledInterest q u).val)
      ((principal (strategyView s) u).val *
        (apr0PreparationValues (strategyView s) s.thisAddress
          (strategyOf s) (tokenOf s) interestArg).1.val /
        epochPrincipalSum (strategyView s) (epoch (strategyView s))) ∧
      principal settled u = 0 ∧ requestEpoch settled u = 0 := by
  have hP : (strategyView s).readSlot 218 ≠ 0 := by
    intro hz
    rw [hz] at hpos
    exact Nat.not_lt_zero _ hpos
  have hr := preparation_rate_under_facts_fresh hi hn hf href hP hprepare
  have hd := generated_settlement_realized_deltas ((strategyView s).readSlot 218)
    (apr0PreparationValues (strategyView s) s.thisAddress
      (strategyOf s) (tokenOf s) interestArg).1 hpos hsettle hp he (hrate.trans hr.2)
  simpa only [hprincipal, hr.1] using hd

/-- After successful settlement clears the request, another generated
settlement cannot add principal or interest. This does not cover intervening
public requests/claims; their historical frames remain separate obligations. -/
theorem cleared_settlement_deltas_zero {s t : ContractState} {u : Address}
    (hp : principal s u = 0)
    (hcall : Strategy.IdleCreditVault._settleApr0 u s = .success () t) :
    (settledPrincipal t u).val - (settledPrincipal s u).val = 0 ∧
      (settledInterest t u).val - (settledInterest s u).val = 0 := by
  rw [generated_empty_settlement_no_credit hp hcall]
  exact ⟨Nat.sub_self _, Nat.sub_self _⟩

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
