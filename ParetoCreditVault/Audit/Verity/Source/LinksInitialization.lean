import ParetoCreditVault.Audit.Verity.Source.LinksToken
import ParetoCreditVault.Audit.Verity.Source.Tokens.IdleCDOTranche

/-!
MI deployment responder. The G29 creation boundary executes the existing
GENERATED tranche constructor, never a manually written storage transition.
The two fresh tranche addresses are supplied by the deployment environment
(the EVM CREATE address calculation is outside the pinned DSL). Metadata
strings have the same erased projection as the existing ERC20/tranche models.
Underlying decimals are an immutable deployment-environment input; strategy
metadata returns its generated tokenDecimals word. Approvals execute the
correct generated ERC20 implementation at the runtime target.
-/
namespace ParetoCreditVault.Audit.Verity.Source.Links
open _root_.Verity
open _root_.Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber
open ParetoCreditVault.Audit.Verity.Source

/-- ABI adapter for a generated two-address allowance getter. -/
def twoAddrWordLink (body : Address → Address → Contract Uint256) :
    List Uint256 → Contract (List Uint256)
  | [a, b] => viewLinkWord (body (Core.Address.ofNat a.val) (Core.Address.ofNat b.val)) [a, b]
  | _ => fun s => .revert "abi decode" s

/-- Execute the generated constructor in the new tranche's storage world. -/
def deployTrancheLink (aa bb : Address) : List Uint256 → Contract (List Uint256)
  | [kind] =>
      if kind = 0 then
        _root_.Verity.bind (Contract.hopCall aa Tokens.IdleCDOTranche._constructor) fun _ =>
          _root_.Verity.pure [addressToWord aa]
      else if kind = 1 then
        _root_.Verity.bind (Contract.hopCall bb Tokens.IdleCDOTranche._constructor) fun _ =>
          _root_.Verity.pure [addressToWord bb]
      else fun s => .revert "unknown tranche kind" s
  | _ => fun s => .revert "abi decode" s

/-- All new MI deferred sites, with generated token bodies for approvals. -/
def initializationLinks (cdo strategy token aa bb : Address) (decimals : Uint256) : LinkTable
  | "IDeploymentDecimals.decimals", target =>
      if target = token then some (fun _ => _root_.Verity.pure [decimals])
      else if target = strategy then some (wordFieldLink Strategy.IdleCreditVault.tokenDecimals)
      else none
  | "IDeploymentERC20.allowance", target =>
      if target = token then some (twoAddrWordLink Tokens.ERC20.allowance)
      else if target = strategy then some (twoAddrWordLink Strategy.IdleCreditVault.allowance)
      else none
  | "IDeploymentERC20.approve", target =>
      if target = token then some (addrWordBoolLink Tokens.ERC20.approve)
      else if target = strategy then some (addrWordBoolLink Strategy.IdleCreditVault.approve)
      else none
  | "ITrancheDeployment.deploy", target =>
      if target = cdo then some (deployTrancheLink aa bb) else none
  | _, _ => none

/-- Initialization uses only these deferred sites; operational CDO calls
remain on the existing faithful Links.paretoCtx responder. -/
def initializationCtx (cdo strategy token aa bb : Address) (decimals : Uint256) :
    ExecutableCallContext :=
  ExecutableCallContext.stub.withLinks (initializationLinks cdo strategy token aa bb decimals)

end ParetoCreditVault.Audit.Verity.Source.Links
