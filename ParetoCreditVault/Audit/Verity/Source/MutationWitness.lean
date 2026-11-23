import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOCreditVault

/-!
Mutation witnesses for the parity gate (brief, deliverable 3): concrete
evaluations of generated bodies whose expected value changes under the two
prescribed mutations.

* M1 (branch flip in `IdleCreditVault._setApr`, `_cdo != zeroAddress` ->
  `_cdo == zeroAddress`) is caught by `Gate1Parity.setApr_rejected_caller`
  (and lemmas 4 and 7), which stop closing.
* M2 (rounding flip in `IdleCDOCreditVault._virtualPriceAux`, L336
  `uint256(int256(_lastTrancheNAV) + _totalTrancheGain) * ONE_TRANCHE_TOKEN /
  trancheSupply`) is caught by `virtualPriceAux_floor_witness` below: the
  witness pins the floored quotient `1090e18 / 26`, so dividing before
  multiplying (or rounding up) changes the word.

The tranche supply is real (Verity PR #2458, runtime-target dispatch):
`_trancheSupply 1` runs `Tokens.IdleCDOTranche.totalSupply` in a view hop at
address 1 and reads that token's own `_totalSupply`, seeded to 26 below (the
word the pre-#2458 adversary stub answered, so the pinned quotient is
unchanged).
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.MutationWitness

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source.Cdo

/-- `oneToken = 1e6`, performance `fee = 10%`, default check on, AA tranche at
address 1 with total supply 26. -/
def probeState : ContractState :=
  let s1 := ContractState.writeSlot Verity.defaultState IdleCDOCreditVault.oneToken.slot 1000000
  let s2 := ContractState.writeSlot s1 IdleCDOCreditVault.fee.slot 10000
  let s3 := ContractState.writeSlot s2 IdleCDOCreditVault.skipDefaultCheck.slot 0
  let s4 := ContractState.writeAddrSlot s3 IdleCDOCreditVault.AATranche.slot (1 : Address)
  -- the AA tranche token's own `_totalSupply` (ERC-20 slot 2, namespaced world)
  ContractState.writeContractSlot s4 (1 : Address).toNat 2 26

/-- NAV 1000 -> 1090 (after performance fees) on a single-class vault (`_lastNAV == _lastTrancheNAV`),
zero management fees: gain 90, new tranche NAV 1090,
AA supply 26, price `floor(1090e18 / 26) = 41923076923076923076`. -/
def virtualPriceAuxProbe : Bool :=
  match IdleCDOCreditVault._virtualPriceAux (1 : Address) 1090 1000 1000 0 probeState with
  | .success (p, g) _ => p == (41923076923076923076 : Uint256) && g == _root_.Verity.Core.Int256.ofInt 90
  | .revert _ _ => false

theorem virtualPriceAux_floor_witness : virtualPriceAuxProbe = true := by decide

end ParetoCreditVault.Audit.Verity.Source.MutationWitness
