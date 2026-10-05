import ParetoCreditVault.Audit.Verity.Source.Apr0Full
set_option autoImplicit false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Apr0Full Steps
open scoped BigOperators

/-- Full-domain EVM credits computed with a supplied stored rate, keeping
both multiplications and divisions modular as in the generated settlement. -/
noncomputable def evmCredits (s : ContractState) (e rate : Uint256) : Nat :=
  ∑ a : AddressIndex,
    if requestEpoch s (Core.Address.ofNat a.val) = e then
      (EVM.Uint256.div (EVM.Uint256.mul (principal s (Core.Address.ofNat a.val)) rate)
        1000000000000000000).val else 0

/-- Arbitrary EVM principal distribution: the full-domain total fits the
allocation when the denominator is the actual bucket sum. -/
theorem evm_distribution_bound (s : ContractState) (p net : Uint256)
    (hp : p.val = epochPrincipalSum s (epoch s)) :
    evmCredits s (epoch s)
      (EVM.Uint256.div (EVM.Uint256.mul net 1000000000000000000) p) ≤ net.val := by
  classical
  let C : Uint256 := 1000000000000000000
  let R := EVM.Uint256.div (EVM.Uint256.mul net C) p
  have hc : C.val = 1000000000000000000 := by decide +kernel
  have hr : R.val ≤ net.val * C.val / p.val :=
    (evm_div_value_le _ _).trans (Nat.div_le_div_right (evm_mul_value_le net C))
  have hmono : evmCredits s (epoch s) R ≤
      epochInterestSum s (epoch s) (net.val * C.val / p.val) := by
    apply Finset.sum_le_sum
    intro a _
    split
    · exact (evm_div_value_le _ _).trans
        (Nat.div_le_div_right ((evm_mul_value_le _ _).trans (Nat.mul_le_mul_left _ hr)))
    · simp
  have h := full_domain_rounding s (epoch s) net.val
  simpa only [hc, hp] using hmono.trans (by simpa only [hc, hp] using h)

/-- Per-request fair-share bound with both EVM multiplications retained. -/
theorem evm_proportional_share (userP bucket net : Uint256)
    (hpos : 0 < bucket.val) :
    (EVM.Uint256.div (EVM.Uint256.mul userP
      (EVM.Uint256.div (EVM.Uint256.mul net 1000000000000000000) bucket))
      1000000000000000000).val ≤ userP.val * net.val / bucket.val := by
  let C : Uint256 := 1000000000000000000
  let R := EVM.Uint256.div (EVM.Uint256.mul net C) bucket
  let I := EVM.Uint256.div (EVM.Uint256.mul userP R) C
  have hc : C.val = 1000000000000000000 := by decide +kernel
  have hi : I.val * C.val ≤ userP.val * R.val :=
    (Nat.mul_le_mul_right _ (evm_div_value_le _ _)).trans
      ((Nat.div_mul_le_self _ _).trans (evm_mul_value_le _ _))
  have hr : R.val * bucket.val ≤ net.val * C.val :=
    (Nat.mul_le_mul_right _ (evm_div_value_le _ _)).trans
      ((Nat.div_mul_le_self _ _).trans (evm_mul_value_le _ _))
  have hh : (I.val * bucket.val) * C.val ≤ (userP.val * net.val) * C.val := calc
    (I.val * bucket.val) * C.val = (I.val * C.val) * bucket.val := by ac_rfl
    _ ≤ (userP.val * R.val) * bucket.val := Nat.mul_le_mul_right _ hi
    _ = userP.val * (R.val * bucket.val) := by ac_rfl
    _ ≤ userP.val * (net.val * C.val) := Nat.mul_le_mul_left _ hr
    _ = (userP.val * net.val) * C.val := by ac_rfl
  rw [hc] at hh
  have hmul : I.val * bucket.val ≤ userP.val * net.val := by omega
  exact (Nat.le_div_iff_mul_le hpos).mpr hmul

/-- Exact residue for the full-domain EVM credit total. -/
theorem evm_distribution_residue (s : ContractState) (p net : Uint256)
    (hp : p.val = epochPrincipalSum s (epoch s)) :
    let credited := evmCredits s (epoch s)
      (EVM.Uint256.div (EVM.Uint256.mul net 1000000000000000000) p)
    credited + (net.val - credited) = net.val := by
  exact Nat.add_sub_of_le (evm_distribution_bound s p net hp)

/-- The independent predicate with a genuine proportional realized share.
The historical-rate equality must come from a generated preparation episode;
it is an explicit episode premise here, never inferred from arbitrary storage. -/
theorem generated_settlement_with_realized_share {s t : ContractState} {u : Address}
    (bucket net : Uint256) (hpos : 0 < bucket.val)
    (hcall : Strategy.IdleCreditVault._settleApr0 u s = .success () t)
    (hp : principal s u ≠ 0) (he : ¬ requestEpoch s u ≥ epoch s)
    (hsp : settledPrincipal s u = 0) (hsi : settledInterest s u = 0)
    (hrate : s.readMapUint 220 (requestEpoch s u) =
      EVM.Uint256.div (EVM.Uint256.mul net 1000000000000000000) bucket) :
    ParetoCreditVault.Audit.Spec.Apr0PrincipalInterestOnce
      (principal s u).val (settledPrincipal t u).val (settledInterest t u).val
      ((principal s u).val * net.val / bucket.val) ∧
      principal t u = 0 ∧ requestEpoch t u = 0 := by
  have h := generated_settlement_once s t u hcall hp he hsp hsi
  have hb : (interest s u).val ≤ (principal s u).val * net.val / bucket.val := by
    unfold interest
    rw [hrate]
    exact evm_proportional_share _ _ _ hpos
  refine ⟨⟨h.1.1, h.1.2.trans ?_⟩,h.2⟩
  split
  · exact hb
  · exact Nat.zero_le _

end ParetoCreditVault.Audit.Verity.Source.G1Apr0
