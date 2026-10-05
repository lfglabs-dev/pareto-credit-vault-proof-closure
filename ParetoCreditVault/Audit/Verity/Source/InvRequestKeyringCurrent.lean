import ParetoCreditVault.Audit.Verity.Source.InvRequestCurrentDispatch
import ParetoCreditVault.Audit.Verity.Source.KeyringBridgeInvariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsStamp
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The live-keyring view contributes only journal changes; both request
arms preserve current stamps for arbitrary allowed/revert view answers. -/
theorem keyring_request_preserves_StampCurrent {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256} {tr : Address}
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : ClosureInvD s) (hstamp : StampCurrent s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails)
      amount tr s = .success v t) : StampCurrent t := by
  have hw := hi.1.1.1.1.deployment.cdo
  have hj := (KeyringBridge.cdo_requestWithdraw_success ctx allowed fails href hw h).2.2.2.1
  have hp := requestState_preserves_current (tr := tr) (amount := amount)
    hi.1.1.1.1.deployment hstamp
  have hs : strategyOf t = strategyOf s := by
    have hf := Keyring.cdo_requestWithdraw_frame ctx allowed fails href hw h
    have ha := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 212) trivial
    exact congrArg wordToAddress (hf _ ha.1 ha.2.1 ha.2.2)
  unfold StampCurrent
  rw [hs]
  intro u hn hc
  rw [hj.sw] at hn hc ⊢
  exact hp u hn hc

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsStamp
