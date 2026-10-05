import ParetoCreditVault.Audit.Verity.Source.InvRequestKeyringDeploy
import ParetoCreditVault.Audit.Verity.Source.InvRequestKeyringReserve
import ParetoCreditVault.Audit.Verity.Source.InvRequestKeyringAccounting
import ParetoCreditVault.Audit.Verity.Source.InvRequestKeyringReceipts
import ParetoCreditVault.Audit.Verity.Source.InvRequestKeyringInstant
import ParetoCreditVault.Audit.Verity.Source.InvRequestKeyringPrices
import ParetoCreditVault.Audit.Verity.Source.InvRequestKeyringTranches
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvRequestKeyring
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
/-- Exact full closure for the registered keyring model, with arbitrary view answers. -/
theorem cdo_requestWithdraw_preserves_ClosureInvD {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
    (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : ClosureInvD s) (hself : CdoDoesNotRequestItself s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) : ClosureInvD t := by
  have hdep := cdo_requestWithdraw_preserves_DeployState allowed fails hi.1.1.1.1 h
  have hp := cdo_requestWithdraw_preserves_prices allowed fails href hi h
  have hf := KeyringBridge.cdo_requestWithdraw_preserves_fee allowed fails href hi.1.1.1.1.deployment.cdo hi.1.1.1.2.fee h
  have ha := cdo_requestWithdraw_preserves_APR0Accounting allowed fails href hi h
  have hr := cdo_requestWithdraw_preserves_NoOrphanReceipts allowed fails href hi hself h
  have he := cdo_requestWithdraw_preserves_instantEpochs allowed fails href hi h
  have hb := cdo_requestWithdraw_preserves_ReserveBound allowed fails href hi h
  have hs := cdo_requestWithdraw_preserves_stampRange allowed fails href hi h
  have hu := cdo_requestWithdraw_preserves_RunningPaused href allowed fails hi h
  have ht := cdo_requestWithdraw_preserves_tranches_distinct href allowed fails hi h
  have htr := cdo_requestWithdraw_preserves_TrancheConsistency allowed fails href hi h
  have hphase := cdo_requestWithdraw_preserves_phaseLoss href allowed fails hi h
  have hinv : InvD t := ⟨hdep,{
    aa := hp.1
    bb := hp.2
    fee := hf
    apr0 := ha.1
    no_orphans := hr.1
    instant_epochs := he
    reserve := hb
    cdo_no_receipts := hr.2
    stamp_range := hs
    closed_pool := ha.2
    running_paused := hu
    tranches_distinct := ht }⟩
  exact ⟨⟨⟨hinv,htr⟩,hphase.2.1⟩,hphase.2.2⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvRequestKeyring
