import ParetoCreditVault.Audit.Verity.Source.KeyringClosure
import ParetoCreditVault.Audit.Verity.Source.KeyringBridgeProjections
import ParetoCreditVault.Audit.Verity.Source.Steps.Projections

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace ParetoCreditVault.Audit.Verity.Source.KeyringBridge
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps Invariant

theorem epochDepositAA_preserves_deployment {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {s t : ContractState} {amount v : Uint256}
    (hi : DeploymentWiring s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositAA (Keyring.context ctx allowed fails) amount s = .success v t) : DeploymentWiring t := by
  have hj := (KeyringBridge.epochDepositAA_success ctx allowed fails href hi.cdo h).2.2
  apply deployment_of_keep hi ((epochDepositState_keep amount hi.cdo hi.cdo.ne_aa).of_jrnl hj)
  exact Keyring.epochDepositAA_frame ctx allowed fails href hi.cdo h
    (.slot IdleCDOEpochVariant.isProgrammableBorrower.slot)
    (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.EpochDepositW, Steps.DepositW, Steps.AccW, Steps.SkimW]; decide)

theorem epochDepositBB_preserves_deployment {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {s t : ContractState} {amount v : Uint256}
    (hi : DeploymentWiring s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositBB (Keyring.context ctx allowed fails) amount s = .success v t) : DeploymentWiring t := by
  have hj := (KeyringBridge.epochDepositBB_success ctx allowed fails href hi.cdo h).2.2.2
  apply deployment_of_keep hi ((epochDepositState_keep amount hi.cdo hi.cdo.ne_bb).of_jrnl hj)
  exact Keyring.epochDepositBB_frame ctx allowed fails href hi.cdo h
    (.slot IdleCDOEpochVariant.isProgrammableBorrower.slot)
    (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.EpochDepositW, Steps.DepositW, Steps.AccW, Steps.SkimW]; decide)

theorem depositDuringEpoch_preserves_deployment {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {s t : ContractState} {amount v : Uint256} {tr : Address}
    (hi : DeploymentWiring s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) :
    DeploymentWiring t := by
  obtain ⟨htr, -, -, -, hj⟩ := KeyringBridge.depositDuringEpoch_success ctx allowed fails href hi.cdo h
  have hne : s.thisAddress ≠ tr := by
    rcases htr with e | e
    · rw [e]; exact hi.cdo.ne_aa
    · rw [e]; exact hi.cdo.ne_bb
  have hk := (ddState_keep amount hi.cdo hne).of_jrnl hj
  apply deployment_of_keep hi hk
  exact Keyring.depositDuringEpoch_frame ctx allowed fails href hi.cdo h
    (.slot IdleCDOEpochVariant.isProgrammableBorrower.slot)
    (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.DdW, Steps.DdW1, Steps.AccW, Steps.SkimW]; decide)

theorem cdo_requestWithdraw_preserves_deployment {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {s t : ContractState} {amount v : Uint256} {tr : Address}
    (hi : DeploymentWiring s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) : DeploymentWiring t := by
  have hj := (KeyringBridge.cdo_requestWithdraw_success ctx allowed fails href hi.cdo h).2.2.2.1
  have hframe := Keyring.cdo_requestWithdraw_frame ctx allowed fails href hi.cdo h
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

theorem epochDepositAA_preserves_fee {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} 
    {s t : ContractState} {v : Uint256}
    (href : Steps.RefinesPareto ctx s.thisAddress strat tok)
    (hw : Steps.CdoWired strat tok aa bb s)
    (hfee : FeeBound s)
    (h : IdleCDOEpochVariantKeyring.depositAA (Keyring.context ctx allowed fails) amount s = .success v t) : FeeBound t := by
  have he := Keyring.epochDepositAA_frame ctx allowed fails href hw h
    (.slot IdleCDOEpochVariant.fee.slot) (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.EpochDepositW, Steps.AccW, Steps.SkimW, Steps.BurnW, Steps.StratReqW,
      Steps.DdW1, Steps.DepositW]; decide)
  unfold FeeBound at *
  change (t.storageWords (.slot IdleCDOEpochVariant.fee.slot)).val ≤ _
  rw [he]
  exact hfee

theorem epochDepositBB_preserves_fee {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} 
    {s t : ContractState} {v : Uint256}
    (href : Steps.RefinesPareto ctx s.thisAddress strat tok)
    (hw : Steps.CdoWired strat tok aa bb s)
    (hfee : FeeBound s)
    (h : IdleCDOEpochVariantKeyring.depositBB (Keyring.context ctx allowed fails) amount s = .success v t) : FeeBound t := by
  have he := Keyring.epochDepositBB_frame ctx allowed fails href hw h
    (.slot IdleCDOEpochVariant.fee.slot) (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.EpochDepositW, Steps.AccW, Steps.SkimW, Steps.BurnW, Steps.StratReqW,
      Steps.DdW1, Steps.DepositW]; decide)
  unfold FeeBound at *
  change (t.storageWords (.slot IdleCDOEpochVariant.fee.slot)).val ≤ _
  rw [he]
  exact hfee

theorem cdo_requestWithdraw_preserves_fee {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address}
    {s t : ContractState} {v : Uint256}
    (href : Steps.RefinesPareto ctx s.thisAddress strat tok)
    (hw : Steps.CdoWired strat tok aa bb s)
    (hfee : FeeBound s)
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) : FeeBound t := by
  have he := Keyring.cdo_requestWithdraw_frame ctx allowed fails href hw h
    (.slot IdleCDOEpochVariant.fee.slot) (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.RequestW, Steps.AccW, Steps.SkimW, Steps.BurnW, Steps.StratReqW,
      Steps.DdW1, Steps.DepositW]; decide)
  unfold FeeBound at *
  change (t.storageWords (.slot IdleCDOEpochVariant.fee.slot)).val ≤ _
  rw [he]
  exact hfee

theorem depositDuringEpoch_preserves_fee {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address}
    {s t : ContractState} {v : Uint256}
    (href : Steps.RefinesPareto ctx s.thisAddress strat tok)
    (hw : Steps.CdoWired strat tok aa bb s)
    (hfee : FeeBound s)
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) : FeeBound t := by
  have he := Keyring.depositDuringEpoch_frame ctx allowed fails href hw h
    (.slot IdleCDOEpochVariant.fee.slot) (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.DdW, Steps.AccW, Steps.SkimW, Steps.BurnW, Steps.StratReqW,
      Steps.DdW1, Steps.DepositW]; decide)
  unfold FeeBound at *
  change (t.storageWords (.slot IdleCDOEpochVariant.fee.slot)).val ≤ _
  rw [he]
  exact hfee

theorem epochDepositAA_preserves_receipts {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {s t : ContractState} {amount v : Uint256}
    (hi : Inv s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositAA (Keyring.context ctx allowed fails) amount s = .success v t) : ReceiptAccounting t := by
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress
    (Keyring.epochDepositAA_frame ctx allowed fails href hi.deployment.cdo h (.addr IdleCDOEpochVariant.strategy.slot)
      (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
      (by simp [Steps.EpochDepositW, Steps.DepositW, Steps.AccW, Steps.SkimW, Steps.DdW, Steps.DdW1]))
  apply receiptAccounting_of_frame hi.receipts hs
  intro k hr
  have hk := receiptKey_deposit_frame (strat := strategyOf s) (tok := tokenOf s) (tr := aaOf s) hi.deployment.cdo.ne_strat hr
  exact Keyring.epochDepositAA_frame ctx allowed fails href hi.deployment.cdo h k hk.1 hk.2.1 hk.2.2.1

theorem epochDepositBB_preserves_receipts {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {s t : ContractState} {amount v : Uint256}
    (hi : Inv s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositBB (Keyring.context ctx allowed fails) amount s = .success v t) : ReceiptAccounting t := by
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress
    (Keyring.epochDepositBB_frame ctx allowed fails href hi.deployment.cdo h (.addr IdleCDOEpochVariant.strategy.slot)
      (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
      (by simp [Steps.EpochDepositW, Steps.DepositW, Steps.AccW, Steps.SkimW, Steps.DdW, Steps.DdW1]))
  apply receiptAccounting_of_frame hi.receipts hs
  intro k hr
  have hk := receiptKey_deposit_frame (strat := strategyOf s) (tok := tokenOf s) (tr := bbOf s) hi.deployment.cdo.ne_strat hr
  exact Keyring.epochDepositBB_frame ctx allowed fails href hi.deployment.cdo h k hk.1 hk.2.1 hk.2.2.1

theorem depositDuringEpoch_preserves_receipts {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {s t : ContractState} {amount v : Uint256} {tr : Address}
    (hi : Inv s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) : ReceiptAccounting t := by
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress
    (Keyring.depositDuringEpoch_frame ctx allowed fails href hi.deployment.cdo h (.addr IdleCDOEpochVariant.strategy.slot)
      (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
      (by simp [Steps.EpochDepositW, Steps.DepositW, Steps.AccW, Steps.SkimW, Steps.DdW, Steps.DdW1]))
  apply receiptAccounting_of_frame hi.receipts hs
  intro k hr
  have hk := receiptKey_deposit_frame (strat := strategyOf s) (tok := tokenOf s) (tr := tr) hi.deployment.cdo.ne_strat hr
  exact Keyring.depositDuringEpoch_frame ctx allowed fails href hi.deployment.cdo h k hk.1 hk.2.1 hk.2.2.2

theorem epochDepositAA_preserves_recoveryInitialized {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {s t : ContractState} {amount v : Uint256}
    (hi : DeployState s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositAA (Keyring.context ctx allowed fails) amount s = .success v t) : RecoveryInitialized t := by
  have hj := (KeyringBridge.epochDepositAA_success ctx allowed fails href hi.deployment.cdo h).2.2
  have hk := (epochDepositState_keep amount hi.deployment.cdo hi.deployment.cdo.ne_aa).of_jrnl hj
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr 212) trivial)
  have hf := recoveryKey_deposit_frame (tok := tokenOf s) (tr := aaOf s) hi.deployment.cdo.ne_strat
  exact recoveryInitialized_of_keep hi.initialized hs
    (Keyring.epochDepositAA_frame ctx allowed fails href hi.deployment.cdo h _ hf.1 hf.2.1 hf.2.2.2.1)

theorem epochDepositBB_preserves_recoveryInitialized {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {s t : ContractState} {amount v : Uint256}
    (hi : DeployState s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositBB (Keyring.context ctx allowed fails) amount s = .success v t) : RecoveryInitialized t := by
  have hj := (KeyringBridge.epochDepositBB_success ctx allowed fails href hi.deployment.cdo h).2.2.2
  have hk := (epochDepositState_keep amount hi.deployment.cdo hi.deployment.cdo.ne_bb).of_jrnl hj
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr 212) trivial)
  have hf := recoveryKey_deposit_frame (tok := tokenOf s) (tr := bbOf s) hi.deployment.cdo.ne_strat
  exact recoveryInitialized_of_keep hi.initialized hs
    (Keyring.epochDepositBB_frame ctx allowed fails href hi.deployment.cdo h _ hf.1 hf.2.1 hf.2.2.2.1)

theorem depositDuringEpoch_preserves_recoveryInitialized {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {s t : ContractState} {amount v : Uint256} {tr : Address}
    (hi : DeployState s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s = .success v t) : RecoveryInitialized t := by
  obtain ⟨htr, -, -, -, hj⟩ := KeyringBridge.depositDuringEpoch_success ctx allowed fails href hi.deployment.cdo h
  have hne : s.thisAddress ≠ tr := by
    rcases htr with e | e
    · rw [e]; exact hi.deployment.cdo.ne_aa
    · rw [e]; exact hi.deployment.cdo.ne_bb
  have hk := (ddState_keep amount hi.deployment.cdo hne).of_jrnl hj
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr 212) trivial)
  have hf := recoveryKey_deposit_frame (tok := tokenOf s) (tr := tr) hi.deployment.cdo.ne_strat
  exact recoveryInitialized_of_keep hi.initialized hs
    (Keyring.depositDuringEpoch_frame ctx allowed fails href hi.deployment.cdo h _ hf.1 hf.2.1 hf.2.2.2.2)

theorem cdo_requestWithdraw_preserves_recoveryInitialized {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts)
    {s t : ContractState} {amount v : Uint256} {tr : Address}
    (hi : DeployState s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) : RecoveryInitialized t := by
  have hj := (KeyringBridge.cdo_requestWithdraw_success ctx allowed fails href hi.deployment.cdo h).2.2.2.1
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress
    (Keyring.cdo_requestWithdraw_frame ctx allowed fails href hi.deployment.cdo h (.addr 212)
      (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
      (by simp [Steps.RequestW, Steps.AccW, Steps.SkimW, Steps.BurnW, Steps.StratReqW]))
  unfold RecoveryInitialized
  rw [hs]
  simp only [IdleCreditVault.defaultRecoveryInitialized]
  rw [hj]
  change (Steps.requestWithdrawState s (strategyOf s) (tokenOf s) tr amount).storageWords
    (.contractSlot (strategyOf s).toNat 231) ≠ 0
  exact requestWithdrawState_initialized amount hi.deployment.cdo

theorem cdo_requestWithdraw_preserves_cdoNoReceipts {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts) {amount v : Uint256} {tr : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (hi : Phase4InvD s)
 (hself : CdoDoesNotRequestItself s)
 (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
 CdoNoReceipts t := by
 have hj := (KeyringBridge.cdo_requestWithdraw_success ctx allowed fails href hi.1.deployment.cdo h).2.2.2.1
 have hf := Keyring.cdo_requestWithdraw_frame ctx allowed fails href hi.1.deployment.cdo h
 have hc := requestWithdrawState_this_sender (tr := tr) hi.1.deployment.cdo amount
 have hthis : t.thisAddress = s.thisAddress := by rw [hj]; exact hc.1
 have hst : strategyOf t = strategyOf s := by
   have ha := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 212) (by trivial)
   exact congrArg wordToAddress (hf _ ha.1 ha.2.1 ha.2.2)
 have hn : s.thisAddress ≠ s.sender := Ne.symm hself
 have hnu : s.thisAddress.toNat ≠ s.sender.toNat := Steps.natne hn
 have hns : (strategyOf s).toNat ≠ s.thisAddress.toNat := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have hm (n : Nat) (h209 : n = 209 ∨ n = 210 ∨ n = 227) :
   t.storageWords (.scoped (strategyOf s).toNat (.map n s.thisAddress)) =
   s.storageWords (.scoped (strategyOf s).toNat (.map n s.thisAddress)) := by
   rcases h209 with rfl | rfl | rfl
   all_goals
     exact hf _ (by simp [OwnAlias,hns]) (by simp [WfKey,StorageKey.isPlainNonSlot])
       (by simp [RequestW,AccW,SkimW,BurnW,StratReqW,hn])
 have hp (n : Nat) (h0 : n = 0 ∨ n = 2) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [s.thisAddress.toNat] n)) =
   s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [s.thisAddress.toNat] n)) := by
   rcases h0 with rfl | rfl
   all_goals
     exact hf _ (by simp [OwnAlias,hns]) (by simp [WfKey,StorageKey.isPlainNonSlot])
       (by simp [RequestW,AccW,SkimW,BurnW,StratReqW,hnu])
 unfold CdoNoReceipts receiptShareBasis
 rw [hthis,hst,hm 209 (by simp),hm 210 (by simp),hm 227 (by simp),hp 0 (by simp),hp 2 (by simp)]
 exact hi.2.cdo_no_receipts

theorem cdo_requestWithdraw_preserves_foreign_stampRange {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} (allowed : Keyring.Allowed) (fails : Keyring.Reverts) {amount v : Uint256} {tr u : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (hi : Phase4InvD s) (hu : u ≠ s.sender)
 (h : IdleCDOEpochVariantKeyring.requestWithdraw (Keyring.context ctx allowed fails) amount tr s = .success v t) :
 (t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [u.toNat] 1))).val ≤
   (t.storageWords (.contractSlot (strategyOf t).toNat 216)).val ∧
 (t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [u.toNat] 0)) = 0 →
   t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [u.toNat] 1)) = 0) := by
 have hf := Keyring.cdo_requestWithdraw_frame ctx allowed fails href hi.1.deployment.cdo h
 have hst : strategyOf t = strategyOf s := by
   have ha := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 212) (by trivial)
   exact congrArg wordToAddress (hf _ ha.1 ha.2.1 ha.2.2)
 have hnu := Steps.natne hu
 have hns := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have he : t.storageWords (.contractSlot (strategyOf s).toNat 216) =
   s.storageWords (.contractSlot (strategyOf s).toNat 216) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey])
     (by simp [RequestW,AccW,SkimW,BurnW,StratReqW])
 have hp (n : Nat) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] n)) =
   s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] n)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey,StorageKey.isPlainNonSlot])
     (by simp [RequestW,AccW,SkimW,BurnW,StratReqW,hnu])
 rw [hst,he,hp 0,hp 1]
 exact hi.2.stamp_range u

end ParetoCreditVault.Audit.Verity.Source.KeyringBridge
