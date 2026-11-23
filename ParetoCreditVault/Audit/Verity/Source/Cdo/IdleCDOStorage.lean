import Contracts.Common

/-!
Source: `contracts/IdleCDOStorage.sol` (idle-tranches 440fe50), lines 6-153.
CDO chain layout (solc 0.8.10 storage layout, `IdleCDOEpochVariant`): slots
203..285. Every declared slot below is the physical slot of the Solidity
variable. Deviations, all recorded in `audit/source-map.yaml`:

* `bool` variables are stored as 0/1 words (Verity rejects `Bool` storage).
* Packed slots. Verity allows one word-sized field per slot and cannot pack
  `bool`/`address` members (VERITY-GAP), so a packed member at byte offset
  `o > 0` of physical slot `p` is declared at the LOGICAL slot
  `1000000 + p * 1000 + o` (never a real slot of these contracts); the member
  at offset 0 keeps the physical slot. Slot 211 packs `uniswapRouterV2`
  (offset 0) with `allowAAWithdraw` (20), `allowBBWithdraw` (21),
  `revertIfTooLow` (22), `skipDefaultCheck` (23); slot 232 packs
  `directDeposit` (0) and `referral` (1).
* `bytes32 _lastCallerBlock` is declared as a word (Verity rejects `Bytes32`
  storage); it is never read by the analysed contracts.
* `address[] incentiveTokens` is deprecated and unused; declared as a dynamic
  address array at slot 206.
* `uint256[41] __gap` (slots 245..285) is not declarable (`FixedArray Uint256`
  storage unsupported); the slots stay unused.
* The `stkAave`, `AAVE`, `STK_IDLE` address constants are unused by the
  analysed contracts and omitted.
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Cdo

open _root_.Verity hiding pure bind
open _root_.Verity.EVM.Uint256
open _root_.Verity.Stdlib.Math
open Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber

verity_contract IdleCDOStorage where
  storage
    _lastCallerBlock : Uint256 := slot 203
    latestHarvestBlock : Uint256 := slot 204
    weth : Address := slot 205
    incentiveTokens : Array Address := slot 206
    token : Address := slot 207
    guardian : Address := slot 208
    oneToken : Uint256 := slot 209
    rebalancer : Address := slot 210
    uniswapRouterV2 : Address := slot 211
    allowAAWithdraw : Uint256 := slot 1211020
    allowBBWithdraw : Uint256 := slot 1211021
    revertIfTooLow : Uint256 := slot 1211022
    skipDefaultCheck : Uint256 := slot 1211023
    strategy : Address := slot 212
    strategyToken : Address := slot 213
    AATranche : Address := slot 214
    BBTranche : Address := slot 215
    AAStaking : Address := slot 216
    BBStaking : Address := slot 217
    trancheAPRSplitRatio : Uint256 := slot 218
    trancheIdealWeightRatio : Uint256 := slot 219
    priceAA : Uint256 := slot 220
    priceBB : Uint256 := slot 221
    lastNAVAA : Uint256 := slot 222
    lastNAVBB : Uint256 := slot 223
    lastStrategyPrice : Uint256 := slot 224
    unclaimedFees : Uint256 := slot 225
    unlentPerc : Uint256 := slot 226
    fee : Uint256 := slot 227
    feeReceiver : Address := slot 228
    idealRange : Uint256 := slot 229
    releaseBlocksPeriod : Uint256 := slot 230
    harvestedRewards : Uint256 := slot 231
    directDeposit : Uint256 := slot 232
    referral : Address := slot 1232001
    feeSplit : Uint256 := slot 233
    isAYSActive : Uint256 := slot 234
    liquidationTolerance : Uint256 := slot 235
    minAprSplitAYS : Uint256 := slot 236
    maxDecreaseDefault : Uint256 := slot 237
    lossToleranceBps : Uint256 := slot 238
    stkIDLEPerUnderlying : Uint256 := slot 239
    isProgrammableBorrower : Uint256 := slot 240
    managementFee : Uint256 := slot 241
    isBBDepositEnabled : Uint256 := slot 242
    pendingManagementFees : Uint256 := slot 243
    -- Solidity L135: `uint256 public openingUnclaimedFees` (visibility changed from `internal` to `public`)
    openingUnclaimedFees : Uint256 := slot 244

  event_defs
    event Referral(_amount : Uint256, _ref : Address)

  constants
    FULL_ALLOC : Uint256 := 100000
    MAX_FEE : Uint256 := 20000
    ONE_TRANCHE_TOKEN : Uint256 := 1000000000000000000
    AA_RATIO_LIM_UP : Uint256 := 99000
    AA_RATIO_LIM_DOWN : Uint256 := 50000
    MIN_LIQUIDITY : Uint256 := 1000

end ParetoCreditVault.Audit.Verity.Source.Cdo
