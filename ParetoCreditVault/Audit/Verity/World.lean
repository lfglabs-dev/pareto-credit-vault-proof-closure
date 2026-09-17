import ParetoCreditVault.Audit.Common.Calls
import ParetoCreditVault.Audit.Common.Arithmetic

/-!
Logical storage namespaces for the Gate-1 combined accounting world.

Token balances, allowances, CDO storage and strategy storage all live in one
`ContractState`. Slot numbers are source-level lenses, not compiled EVM slots.
Address and epoch keys remain full-width; `(user, epoch)` receipts use the
injective `contractSlot` channel rather than truncating epoch to Address.
-/
namespace ParetoCreditVault.Audit.Verity.World
open _root_.Verity
open ParetoCreditVault.Audit.Common

abbrev TokenId := Nat

def underlyingToken : TokenId := 1
def strategyToken : TokenId := 2
def aaTrancheToken : TokenId := 3
def bbTrancheToken : TokenId := 4

def tokenBalanceSlot (token : TokenId) : Nat := 1000 + token
def tokenAllowanceSlot (token : TokenId) : Nat := 2000 + token
def tokenSupplySlot (token : TokenId) : Nat := 3000 + token

def strategyOwnerSlot : Nat := 10
def strategyIdleCDOSlot : Nat := 11
def strategyManagerSlot : Nat := 12
def strategyBorrowerSlot : Nat := 13
def strategyLastAprSlot : Nat := 14
def strategyUnscaledAprSlot : Nat := 15
def strategyMaxAprSlot : Nat := 16
def strategyPendingWithdrawsSlot : Nat := 17
def strategyPendingInstantWithdrawsSlot : Nat := 18
def strategyTotEpochDepositsSlot : Nat := 19
def strategyCanTransferSlot : Nat := 20
def strategyEpochNumberSlot : Nat := 21
def strategyApr0TotalPrincipalSlot : Nat := 22
def strategyDefaultRecoveryReserveSlot : Nat := 23
def strategyDefaultRecoveryPriceSlot : Nat := 24
def strategyDefaultRecoveryEpochSlot : Nat := 25
def strategyDefaultRecoveryFinalizedSlot : Nat := 26
def strategyDefaultInstantWithdrawsFinalizedSlot : Nat := 27
def strategyDefaultRecoveryInitializedSlot : Nat := 28

def strategyWithdrawsRequestsSlot : Nat := 40
def strategyInstantWithdrawsRequestsSlot : Nat := 41
def strategyLastWithdrawRequestSlot : Nat := 42
def strategyPostDefaultRequestsSlot : Nat := 43
def strategyApr0PrincipalSlot : Nat := 44
def strategyApr0PrincipalEpochSlot : Nat := 45
def strategyApr0SettledPrincipalSlot : Nat := 46
def strategyApr0SettledInterestSlot : Nat := 47
def strategyApr0RateByEpochSlot : Nat := 48
def strategyInstantWithdrawClaimsByEpochSlot : Nat := 49
def strategyLossRecoveryPriceByEpochSlot : Nat := 50

def cdoOwnerSlot : Nat := 110
def cdoManagerSlot : Nat := 111
def cdoTokenSlot : Nat := 112
def cdoStrategySlot : Nat := 113
def cdoStrategyTokenSlot : Nat := 114
def cdoAATrancheSlot : Nat := 115
def cdoBBTrancheSlot : Nat := 116
def cdoFeeReceiverSlot : Nat := 117
def cdoFeeSlot : Nat := 118
def cdoManagementFeeSlot : Nat := 119
def cdoUnclaimedFeesSlot : Nat := 120
def cdoLatestHarvestBlockSlot : Nat := 121
def cdoPriceAASlot : Nat := 122
def cdoPriceBBSlot : Nat := 123
def cdoLastNAVAASlot : Nat := 124
def cdoLastNAVBBSlot : Nat := 125
def cdoTrancheAPRSplitRatioSlot : Nat := 126
def cdoOneTokenSlot : Nat := 127
def cdoSkipDefaultCheckSlot : Nat := 128
def cdoPausedSlot : Nat := 129
def cdoIsAYSActiveSlot : Nat := 130
def cdoMinAprSplitAYSSlot : Nat := 131
def cdoIsEpochRunningSlot : Nat := 132
def cdoAllowAAWithdrawRequestSlot : Nat := 133
def cdoAllowBBWithdrawRequestSlot : Nat := 134
def cdoEpochDurationSlot : Nat := 135
def cdoExpectedEpochInterestSlot : Nat := 136
def cdoEpochEndDateSlot : Nat := 137
def cdoPendingWithdrawFeesSlot : Nat := 138
def cdoAllowInstantWithdrawSlot : Nat := 139
def cdoDisableInstantWithdrawSlot : Nat := 140
def cdoDefaultedSlot : Nat := 141
def cdoBufferPeriodSlot : Nat := 142
def cdoIsInterestMintedSlot : Nat := 143
def cdoIsProgrammableBorrowerSlot : Nat := 144

/-- Bases keep `(user, epoch)` receipt maps injective and off real contract ids. -/
def withdrawsRequestsByEpochBase : Nat := _root_.Verity.Core.Address.modulus
def instantWithdrawsRequestsByEpochBase : Nat := 2 * _root_.Verity.Core.Address.modulus

def userEpochContract (base : Nat) (user : Address) : Nat := base + user.val

def boolWord (b : Bool) : Uint256 := if b then 1 else 0
def wordBool (w : Uint256) : Bool := w.val ≠ 0

def notAllowed : String := "NotAllowed()"
def ownableUnauthorized : String := "Ownable: caller is not the owner"
def erc20FromZero : String := "ERC20: transfer from the zero address"
def erc20ToZero : String := "ERC20: transfer to the zero address"
def erc20ExceedsBalance : String := "ERC20: transfer amount exceeds balance"
def erc20MintZero : String := "ERC20: mint to the zero address"
def erc20BurnZero : String := "ERC20: burn from the zero address"
def erc20BurnExceeds : String := "ERC20: burn amount exceeds balance"
def erc20ApproveFromZero : String := "ERC20: approve from the zero address"
def erc20ApproveToZero : String := "ERC20: approve to the zero address"
def erc20InsufficientAllowance : String := "ERC20: insufficient allowance"
def defaultError : String := "Default()"

def u256 (n : Nat) : Uint256 := _root_.Verity.Core.Uint256.ofNat n
def fullAlloc : Uint256 := u256 100000
def recoveryFull : Uint256 := u256 (10 ^ 18)
def oneTrancheToken : Uint256 := u256 (10 ^ 18)
def yearSeconds : Uint256 := u256 (365 * 24 * 60 * 60)
def managementFeeDivisor : Uint256 := u256 3153600000000
def aaRatioLimUp : Uint256 := u256 99000
def aaRatioLimDown : Uint256 := u256 50000

def uint256Max : Uint256 :=
  _root_.Verity.Core.Uint256.ofNat _root_.Verity.Core.MAX_UINT256

def getBool (slot : Nat) : Contract Bool := do
  let w ← getStorage ⟨slot⟩
  Pure.pure (wordBool w)

def setBool (slot : Nat) (b : Bool) : Contract Unit :=
  setStorage ⟨slot⟩ (boolWord b)

def readEpochMap (slot : Nat) (epoch : Uint256) : Contract Uint256 :=
  getMappingUint ⟨slot⟩ epoch

def writeEpochMap (slot : Nat) (epoch value : Uint256) : Contract Unit :=
  setMappingUint ⟨slot⟩ epoch value

def readUserEpoch (base : Nat) (user : Address) (epoch : Uint256) : Contract Uint256 :=
  fun s => ContractResult.success
    (s.storageWords (StorageKey.contractSlot (userEpochContract base user) epoch.val)) s

def writeUserEpoch (base : Nat) (user : Address) (epoch value : Uint256) : Contract Unit :=
  fun s =>
    ContractResult.success ()
      { s with storageWords := fun key =>
          if key == StorageKey.contractSlot (userEpochContract base user) epoch.val then value
          else s.storageWords key }

def requireNotAllowed (cond : Prop) [Decidable cond] : Contract Unit :=
  fun s => if cond then ContractResult.revert notAllowed s else ContractResult.success () s

theorem writeSlot_readAddrSlot (s : ContractState) (wordSlot : Nat)
    (value : Uint256) (addrSlot : Nat) :
    (s.writeSlot wordSlot value).readAddrSlot addrSlot = s.readAddrSlot addrSlot := by
  simp [ContractState.writeSlot, ContractState.readAddrSlot, ContractState.storageAddr]

theorem writeSlot_sender (s : ContractState) (wordSlot : Nat) (value : Uint256) :
    (s.writeSlot wordSlot value).sender = s.sender := rfl

theorem writeSlot_readSlot_ne (s : ContractState) (wordSlot other : Nat)
    (value : Uint256) (hne : wordSlot ≠ other) :
    (s.writeSlot wordSlot value).readSlot other = s.readSlot other := by
  simp [ContractState.writeSlot, ContractState.readSlot, ContractState.storage]
  intro h
  exact (hne h.symm).elim

end ParetoCreditVault.Audit.Verity.World
