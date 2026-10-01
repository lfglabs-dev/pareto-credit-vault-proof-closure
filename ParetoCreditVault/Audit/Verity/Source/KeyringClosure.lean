import ParetoCreditVault.Audit.Verity.Source.KeyringDeposit
import ParetoCreditVault.Audit.Verity.Source.KeyringEpochDeposit
import ParetoCreditVault.Audit.Verity.Source.KeyringRequest
import ParetoCreditVault.Audit.Verity.Source.Invariant

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace ParetoCreditVault.Audit.Verity.Source.Keyring
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Invariant
open Cdo Strategy

theorem epochDepositAA_preserves_deployment (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts)
    {s t : ContractState} {amount v : Uint256}
    (hi : DeploymentWiring s)
    (href : Steps.RefinesPareto base s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositAA (context base allowed fails) amount s = .success v t) : DeploymentWiring t := by
  have hj := (epochDepositAA_success base allowed fails href hi.cdo h).2.2.2
  apply deployment_of_keep hi ((epochDepositState_keep amount hi.cdo hi.cdo.ne_aa).of_jrnl hj)
  exact epochDepositAA_frame base allowed fails href hi.cdo h
    (.slot IdleCDOEpochVariant.isProgrammableBorrower.slot)
    (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.EpochDepositW, Steps.DepositW, Steps.AccW, Steps.SkimW]; decide)

theorem epochDepositBB_preserves_deployment (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts)
    {s t : ContractState} {amount v : Uint256}
    (hi : DeploymentWiring s)
    (href : Steps.RefinesPareto base s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositBB (context base allowed fails) amount s = .success v t) : DeploymentWiring t := by
  have hj := (epochDepositBB_success base allowed fails href hi.cdo h).2.2.2.2
  apply deployment_of_keep hi ((epochDepositState_keep amount hi.cdo hi.cdo.ne_bb).of_jrnl hj)
  exact epochDepositBB_frame base allowed fails href hi.cdo h
    (.slot IdleCDOEpochVariant.isProgrammableBorrower.slot)
    (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.EpochDepositW, Steps.DepositW, Steps.AccW, Steps.SkimW]; decide)

theorem depositDuringEpoch_preserves_deployment (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts)
    {s t : ContractState} {amount v : Uint256} {tr : Address}
    (hi : DeploymentWiring s)
    (href : Steps.RefinesPareto base s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (context base allowed fails) amount tr s = .success v t) :
    DeploymentWiring t := by
  obtain ⟨-, htr, -, -, -, hj⟩ := depositDuringEpoch_success base allowed fails href hi.cdo h
  have hne : s.thisAddress ≠ tr := by
    rcases htr with e | e
    · rw [e]; exact hi.cdo.ne_aa
    · rw [e]; exact hi.cdo.ne_bb
  have hk := (ddState_keep amount hi.cdo hne).of_jrnl hj
  apply deployment_of_keep hi hk
  exact depositDuringEpoch_frame base allowed fails href hi.cdo h
    (.slot IdleCDOEpochVariant.isProgrammableBorrower.slot)
    (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.DdW, Steps.DdW1, Steps.AccW, Steps.SkimW]; decide)

theorem cdo_requestWithdraw_preserves_deployment (base : Contracts.ExecutableCallContext)
    (allowed : Allowed) (fails : Reverts)
    {s t : ContractState} {amount v : Uint256} {tr : Address}
    (hi : DeploymentWiring s)
    (href : Steps.RefinesPareto base s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (context base allowed fails) amount tr s = .success v t) : DeploymentWiring t := by
  have hj := (cdo_requestWithdraw_success base allowed fails href hi.cdo h).2.2.2.2.1
  have hframe := cdo_requestWithdraw_frame base allowed fails href hi.cdo h
  have hc := requestWithdrawState_this_sender (tr := tr) hi.cdo amount
  have hk : Steps.AddrKeep s t := by
    constructor
    · rw [hj]; exact hc.1
    · rw [hj]; exact hc.2
    · intro k hka
      obtain ⟨ha, hf, hn⟩ := addrKey_request_frame s (strategyOf s) (tokenOf s) tr k hka
      exact hframe k ha hf hn
  apply deployment_of_keep hi hk
  exact hframe (.slot IdleCDOEpochVariant.isProgrammableBorrower.slot)
    (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.RequestW, Steps.AccW, Steps.SkimW, Steps.BurnW, Steps.StratReqW]; decide)


end ParetoCreditVault.Audit.Verity.Source.Keyring
