import ParetoCreditVault.Audit.Verity.Source.Initialization
import ParetoCreditVault.Audit.Verity.Source.Invariant

/-!
Deployment closure against the reviewed M4 DeployState. The driver below
composes generated entrypoints through the existing cross-contract hop
semantics; it does not define replacement storage transitions. The owner
configuration transaction is required because initialize does not set idleCDO.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace ParetoCreditVault.Audit.Verity.Source.Deployment
open _root_.Verity
open _root_.Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber
open ParetoCreditVault.Audit.Verity.Source

/-- A fresh global storage world (including every parked contract world). -/
def Fresh (s : ContractState) : Prop := ∀ key, s.storageWords key = 0

/-- Full-address-domain A-TOK-1 follows from zero balances. The supply bound
is the Uint256 bound, with no machine arithmetic or finite-domain truncation. -/
theorem tokenConsistency_of_zero_balances {s : ContractState} {token : Address}
    {balances supply : Nat}
    (h : ∀ u : Address, s.storageWords (.scoped token.toNat (.map balances u)) = 0) :
    Invariant.TokenConsistency s token balances supply := by
  constructor
  · simp [h]
  · exact (s.storageWords (.contractSlot token.toNat supply)).isLt

/-- Deployment transactions in source order. The CDO call uses the generated
child initializer, which dispatches its _additionalInit override exactly once.
The driver executes at the deployer/owner address; callee sender = owner. -/
def run (ctx : ExecutableCallContext) (cdo strategy token owner manager borrower fund : Address)
    (borrowerName : String) (apr limit split : Uint256) : Contract Unit := do
  Contract.hopCall strategy
    (Strategy.IdleCreditVault.«initialize» ctx token owner manager borrower borrowerName apr)
  Contract.hopCall strategy (Strategy.IdleCreditVault.setWhitelistedCDO cdo)
  Contract.hopCall cdo
    (Cdo.IdleCDOEpochVariant.«initialize» ctx limit token fund owner zeroAddress strategy split)

end ParetoCreditVault.Audit.Verity.Source.Deployment
