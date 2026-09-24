import ParetoCreditVault.Audit.Verity.Source.Links

/-!
Cross-contract witnesses made reachable by the Verity PR #2441 pin
(3e08b8dc, merge of PR #2441): G23 (public getters are call targets), G24 (a hop namespaces
every storage channel, not only `.slot`), G15 (`deferred` link of the cyclic
strategy -> CDO binding).

Before the pin, the strategy's reads of the CDO (`_cdoLastNAVAA`,
`_cdoGetContractValue`, ...) went through an unbound interface answered by the
fixed adversary stub, so `_defaultBBBasis` and `_lossActiveBasis` (LOSS-1,
RECOVERY-1 bases) could not be evaluated faithfully. Here they are evaluated
by the kernel (`decide`) with the faithful responder
`Links.paretoCtxAtStrategy`: every CDO read runs the CDO's own typed storage
read or its generated `getContractValue` in a view hop at the CDO address,
and that `getContractValue` in turn runs the ERC-20 model at `token` and the
strategy's own `balanceOf` at `strategyToken` (a reentrant A -> B -> A hop).

The concrete states also carry decoys that would change the result if a hop
mixed the two contracts' storage (the pre-#2441 G24 behaviour for address
slots and mappings): the strategy's own plain words and address slots with
the same numbers as the CDO fields read here hold different values. Tier T3:
one concrete state each, not a general theorem.

No `sorry`, no `native_decide`, no project axiom (see `Source/Axioms.lean`).
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.HopWitness

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Strategy

/-- Deployment: CDO at 7, strategy (= strategy token) at 3, underlying at 4. -/
abbrev cdoAddr : Address := (7 : Address)
abbrev strategyAddr : Address := (3 : Address)
abbrev tokenAddr : Address := (4 : Address)

abbrev cdoLastNAVAASlot : Nat := Cdo.IdleCDOEpochVariant.lastNAVAA.slot
abbrev cdoLastNAVBBSlot : Nat := Cdo.IdleCDOEpochVariant.lastNAVBB.slot
abbrev cdoSplitSlot : Nat := Cdo.IdleCDOEpochVariant.trancheAPRSplitRatio.slot
abbrev cdoFeeSlot : Nat := Cdo.IdleCDOEpochVariant.fee.slot
abbrev cdoExpectedSlot : Nat := Cdo.IdleCDOEpochVariant.expectedEpochInterest.slot
abbrev cdoPendingFeesSlot : Nat := Cdo.IdleCDOEpochVariant.pendingWithdrawFees.slot
abbrev cdoUnclaimedFeesSlot : Nat := Cdo.IdleCDOEpochVariant.unclaimedFees.slot
abbrev cdoTokenSlot : Nat := Cdo.IdleCDOEpochVariant.token.slot
abbrev cdoStrategyTokenSlot : Nat := Cdo.IdleCDOEpochVariant.strategyToken.slot

example : cdoLastNAVAASlot = 222 ∧ cdoLastNAVBBSlot = 223 ∧ cdoSplitSlot = 218 ∧
    cdoFeeSlot = 227 ∧ cdoExpectedSlot = 289 ∧ cdoPendingFeesSlot = 294 ∧
    cdoUnclaimedFeesSlot = 225 ∧ cdoTokenSlot = 207 ∧ cdoStrategyTokenSlot = 213 := by decide

/-- The strategy executing at `strategyAddr`, bound to the CDO and the
underlying, with the CDO's scalar fields in the CDO's namespaced
`contractSlot` channel and the CDO's two address fields in its namespaced
address channel. Decoys in the strategy's own world: plain words 222, 223,
218, 227, 289, 294 and 225 hold 777777, and the strategy's own address slots
207 and 213 hold address 99. -/
def baseState : ContractState :=
  -- strategy's own world
  let s1 := ContractState.writeAddrSlot Verity.defaultState IdleCreditVault.idleCDO.slot cdoAddr
  let s2 := ContractState.writeAddrSlot s1 IdleCreditVault.token.slot tokenAddr
  let s3 := { s2 with thisAddress := strategyAddr, sender := cdoAddr }
  -- decoys (same numbers, strategy's own channels)
  let d1 := [cdoLastNAVAASlot, cdoLastNAVBBSlot, cdoSplitSlot, cdoFeeSlot, cdoExpectedSlot,
    cdoPendingFeesSlot, cdoUnclaimedFeesSlot].foldl (fun t n => t.writeSlot n 777777) s3
  let d2 := d1.writeAddrSlot cdoTokenSlot (99 : Address)
  let d3 := d2.writeAddrSlot cdoStrategyTokenSlot (99 : Address)
  -- CDO world: scalar fields
  let c1 := d3.writeContractSlot cdoAddr.toNat cdoLastNAVAASlot 600
  let c2 := c1.writeContractSlot cdoAddr.toNat cdoLastNAVBBSlot 400
  let c3 := c2.writeContractSlot cdoAddr.toNat cdoSplitSlot 80000
  let c4 := c3.writeContractSlot cdoAddr.toNat cdoFeeSlot 10000
  let c5 := c4.writeContractSlot cdoAddr.toNat cdoExpectedSlot 50
  let c6 := c5.writeContractSlot cdoAddr.toNat cdoPendingFeesSlot 10
  -- CDO world: address fields
  let a1 := Links.writeScopedAddr c6 cdoAddr cdoTokenSlot tokenAddr
  Links.writeScopedAddr a1 cdoAddr cdoStrategyTokenSlot strategyAddr

/-- Balances of the CDO: 900 strategy tokens (the strategy's own `_balances`,
slot 101, plain channel since the strategy executes) and 100 underlying units
(the ERC-20 model's `_balances`, slot 0, in the token's namespaced world). -/
def balState : ContractState :=
  let b1 := Links.writeKey baseState (.map 101 cdoAddr) 900
  Links.writeKey b1 (.scoped tokenAddr.toNat (.map 0 cdoAddr)) 100

abbrev ctx : Contracts.ExecutableCallContext := Links.paretoCtxAtStrategy balState

/-! ### `_defaultBBBasis` (L744-755, RECOVERY-1 default BB basis) -/

/-- `activeBalance = 1000`, `activeInterest = 100`, CDO `lastNAVAA = 600`,
`lastNAVBB = 400`, split 80%: gross BB basis `1000 * 400 / 1000 = 400`, BB
interest `100 * 20000 / 100000 = 20`, basis `420`. -/
def defaultBBBasisCheck : Bool :=
  match (IdleCreditVault._defaultBBBasis ctx cdoAddr 1000 100).run balState with
  | .success v _ => v == (420 : Uint256)
  | .revert _ _ => false

theorem defaultBBBasis_reads_cdo_generated : defaultBBBasisCheck = true := by decide

/-! ### `_lossActiveBasis` (L468-484, LOSS-1 active basis), not-minted branch -/

/-- `isInterestMinted = 0`: contract value `900 + 100 - 0 = 1000` (the CDO's
generated `getContractValue`, reading the strategy token and the underlying
through nested hops), plus net interest `50 - 10 = 40` gives `1040`; saved
NAV `600 + 400 = 1000`, gain `40`, performance fee `40 * 10000 / 100000 = 4`,
basis `1036`. -/
def lossActiveBasisCheck : Bool :=
  match (IdleCreditVault._lossActiveBasis ctx cdoAddr).run balState with
  | .success v _ => v == (1036 : Uint256)
  | .revert _ _ => false

theorem lossActiveBasis_reads_cdo_generated : lossActiveBasisCheck = true := by decide

end ParetoCreditVault.Audit.Verity.Source.HopWitness
