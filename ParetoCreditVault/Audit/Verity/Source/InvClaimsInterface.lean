import ParetoCreditVault.Audit.Verity.Source.InvClaimsComponents
import ParetoCreditVault.Audit.Verity.Source.InvLedger
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochClaims
import ParetoCreditVault.Audit.Verity.Source.InvariantEpochKeyring

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsInterface
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Frozen interface field 21 is framed by the public normal claim. -/
theorem cdo_claim_runningEndDate {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {v : Unit} (hi : ClosureInvD s) (hend : RunningEndDate s)
    (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) : RunningEndDate t :=
  cdo_claimWithdrawRequest_preserves_RunningEndDate ctx hi.1.1.1.1.deployment hend h

/-- The active strategy claim frames both lifecycle words in the CDO world. -/
theorem strategy_claim_runningEndDate {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256}
    (hi : ClosureInvD s) (hend : RunningEndDate s)
    (h : IdleCreditVault.claimWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success amount t) :
    RunningEndDate (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf,_⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s)
    ctx user _ amount t (strategyTokenState_enter hi.1.1.1.1) h
  exact RunningEndDate.transport hend
    (strategyToken_exit_callerSlot hi.1.1.1.1 hf _)
    (strategyToken_exit_callerSlot hi.1.1.1.1 hf _)

/-- AA/BB and normal/instant request branches preserve frozen field 21. -/
theorem request_runningEndDate {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256} {tr : Address}
    (hi : ClosureInvD s) (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = 0) (hend : RunningEndDate s)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : RunningEndDate t :=
  requestWithdraw_preserves_RunningEndDate ctx amount tr hi.1.1.1.1.deployment href hkey hend h

/-- The registered keyring entry keeps the same lifecycle words, with arbitrary
allowed/revert oracle answers and no zero-keyring premise. -/
theorem keyring_request_runningEndDate {ctx : Contracts.ExecutableCallContext}
    {allowed : Keyring.Allowed} {fails : Keyring.Reverts}
    {s t : ContractState} {amount v : Uint256} {tr : Address}
    (hi : ClosureInvD s) (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hend : RunningEndDate s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails)
      amount tr s = .success v t) : RunningEndDate t :=
  EpochKeyring.requestWithdraw_preserves_RunningEndDate ctx allowed fails amount tr
    hi.1.1.1.1.deployment href hend h

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsInterface
