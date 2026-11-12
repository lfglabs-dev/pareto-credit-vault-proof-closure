import ParetoCreditVault.Audit.Verity.Source.InvariantAPR0
import ParetoCreditVault.Audit.Verity.Source.Steps.StopFundedWitness
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossBurn
import ParetoCreditVault.Audit.Verity.Source.TokenConsistency
import ParetoCreditVault.Audit.Verity.Source.StepsCdo
import ParetoCreditVault.Audit.Verity.Source.Steps.Deposit
import ParetoCreditVault.Audit.Verity.Source.Steps.Claims
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossCollect
import ParetoCreditVault.Audit.Verity.Source.Price1Proof
import ParetoCreditVault.Audit.Verity.Source.Fidelity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin

/-!
M4 deployment-invariant components. All observations below are observations
of the generated contract state, including the parked tranche/strategy worlds.
Historical candidate obligations are kept separately from the repaired public
entry domain `Phase4InvD`. Collected-instant cash backing remains a named finalization
premise linked to the RECOVERY-1/LOSS-1 ledger obligation.
-/
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy

abbrev strategyOf (s : ContractState) : Address :=
  s.readAddrSlot IdleCDOEpochVariant.strategy.slot
abbrev tokenOf (s : ContractState) : Address :=
  s.readAddrSlot IdleCDOEpochVariant.token.slot
abbrev aaOf (s : ContractState) : Address :=
  s.readAddrSlot IdleCDOEpochVariant.AATranche.slot
abbrev bbOf (s : ContractState) : Address :=
  s.readAddrSlot IdleCDOEpochVariant.BBTranche.slot

def parkedAddr (s : ContractState) (a : Address) (n : Nat) : Address :=
  wordToAddress (s.storageWords (.scoped a.toNat (.addr n)))

/-- Deployment wiring, including tranche minters and both strategy token
fields. The token fields refer to the same underlying token. The excluded
programmable-borrower variant is recorded explicitly. -/
structure DeploymentWiring (s : ContractState) : Prop where
  cdo : Steps.CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s
  strategy_token : parkedAddr s (strategyOf s) IdleCreditVault.token.slot = tokenOf s
  aa_minter : parkedAddr s (aaOf s) Tokens.IdleCDOTranche.minter.slot = s.thisAddress
  bb_minter : parkedAddr s (bbOf s) Tokens.IdleCDOTranche.minter.slot = s.thisAddress
  programmable_zero : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0
  /-- A-DEPLOY-FRESH-ADDR: generated constructor addresses model fresh CREATE worlds. -/
  tranche_fresh : aaOf s ≠ tokenOf s ∧ aaOf s ≠ strategyOf s ∧
    bbOf s ≠ tokenOf s ∧ bbOf s ≠ strategyOf s

/-- A-P1 for a specified tranche: nonempty real token supply and checkpoint
coherence, with natural-number multiplication (no word wraparound). -/
def Checkpoint (s : ContractState) (tr : Address) (price nav : Nat) : Prop :=
  0 < (Price1Proof.supplyOf s tr).val ∧
  (s.readSlot price).val * (Price1Proof.supplyOf s tr).val ≤
    (s.readSlot nav).val * 10 ^ 18

/-- A-P1 for both tranches and the A-P3 bounds consumed by PRICE-1. In
particular this predicate is not asserted on an empty BB tranche. -/
structure PriceConjuncts (s : ContractState) : Prop where
  aa : Checkpoint s (aaOf s) IdleCDOEpochVariant.priceAA.slot IdleCDOEpochVariant.lastNAVAA.slot
  bb : Checkpoint s (bbOf s) IdleCDOEpochVariant.priceBB.slot IdleCDOEpochVariant.lastNAVBB.slot
  fee : (s.readSlot IdleCDOEpochVariant.fee.slot).val ≤ IdleCDOCreditVault.FULL_ALLOC.val
  navBB_int256 : (s.readSlot IdleCDOEpochVariant.lastNAVBB.slot).val < 2 ^ 255

/-- The M3a-2 wiring hypothesis follows directly from deployment wiring. -/
theorem deployment_cdoWired {s : ContractState} (h : DeploymentWiring s) :
    Steps.CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s := h.cdo

/-- Bridge to the M3b per-call CDO frame's invariant. This is only the
frame's state predicate; it is not a composed stopEpoch preservation proof. -/
theorem deployment_cdoFrm {s : ContractState} (h : DeploymentWiring s) (keep : Nat → Prop) :
    (StepsCdo.cdoFrm (strategyOf s) (tokenOf s) keep).I s := by
  refine ⟨h.cdo.strat_eq, h.cdo.tok_eq, h.cdo.ne_strat, h.cdo.ne_tok,
    h.cdo.strat_ne_tok.symm, ?_, h.programmable_zero⟩
  constructor
  · change (parkedAddr s (strategyOf s) IdleCreditVault.token.slot).toNat ≠ s.thisAddress.toNat
    rw [h.strategy_token]
    exact Steps.natne h.cdo.ne_tok.symm
  · change (parkedAddr s (strategyOf s) IdleCreditVault.underlyingToken.slot).toNat ≠ s.thisAddress.toNat
    change (wordToAddress (s.storageWords (.scoped (strategyOf s).toNat (.addr 204)))).toNat ≠ _
    rw [h.cdo.strat_tok]
    exact Steps.natne h.cdo.ne_tok.symm

/-- The checkpoint observes exactly the supply returned by the generated
tranche-supply read, not an adversary word or a CDO-local supply. -/
theorem checkpoint_realSupply {s : ContractState} (h : DeploymentWiring s) :
    IdleCDOEpochVariant._trancheSupply (aaOf s) s =
      .success (Price1Proof.supplyOf s (aaOf s)) {s with returndata := []} := by
  rw [Fidelity.trancheSupply_reads_tranche_totalSupply _ _ h.cdo.ne_aa]
  simp [Price1Proof.supplyOf, h.cdo.ne_aa, Tokens.IdleCDOTranche._totalSupply]

/-- BB twin: the generated read observes the real BB tranche supply. -/
theorem checkpoint_realSupply_BB {s : ContractState} (h : DeploymentWiring s) :
    IdleCDOEpochVariant._trancheSupply (bbOf s) s =
      .success (Price1Proof.supplyOf s (bbOf s)) {s with returndata := []} := by
  rw [Fidelity.trancheSupply_reads_tranche_totalSupply _ _ h.cdo.ne_bb]
  simp [Price1Proof.supplyOf, h.cdo.ne_bb, Tokens.IdleCDOTranche._totalSupply]

/-- Controller's revised A-P1: an empty tranche is allowed. -/
def EmptyOrCheckpoint (s : ContractState) (tr : Address) (price nav : Nat) : Prop :=
  Price1Proof.supplyOf s tr = 0 ∨ Checkpoint s tr price nav

/-- Discharge the state-shape assumptions used by the existing PRICE-1
proof. A-P2 remains a separate observation assumption. -/
theorem priceConjuncts_priceBounds {s : ContractState} (h : PriceConjuncts s) :
    Price1Proof.PriceBounds s :=
  ⟨h.aa.1, h.aa.2, h.fee, h.navBB_int256⟩

/-- Transport deployment wiring using the address frame and the scope word.
The frame covers tranche minters as well as CDO and strategy addresses. -/
theorem deployment_of_keep {s t : ContractState} (h : DeploymentWiring s)
    (hk : Steps.AddrKeep s t)
    (hpb : t.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot =
      s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot) : DeploymentWiring t := by
  have ha (n : Nat) : t.readAddrSlot n = s.readAddrSlot n :=
    congrArg wordToAddress (hk.keys (.addr n) trivial)
  have hp (a : Address) (hne : s.thisAddress ≠ a) (n : Nat) :
      parkedAddr t a n = parkedAddr s a n := by
    unfold parkedAddr
    exact congrArg wordToAddress (hk.keys (.scoped a.toNat (.addr n)) (Steps.natne hne.symm))
  constructor
  · simpa only [strategyOf, tokenOf, aaOf, bbOf, ha] using h.cdo.of_keep hk
  · simpa only [strategyOf, tokenOf, ha, hp _ h.cdo.ne_strat] using h.strategy_token
  · simpa only [aaOf, ha, hp _ h.cdo.ne_aa, hk.this_eq] using h.aa_minter
  · simpa only [bbOf, ha, hp _ h.cdo.ne_bb, hk.this_eq] using h.bb_minter
  · rw [hpb]; exact h.programmable_zero
  · simpa only [aaOf, bbOf, tokenOf, strategyOf, ha] using h.tranche_fresh

/-- Address frame of the merged deposit core, assembled from its subframes. -/
theorem depositCore_keep {strat tok aa bb tr : Address} {s : ContractState} (amount : Uint256)
    (hw : Steps.CdoWired strat tok aa bb s) (htr : s.thisAddress ≠ tr) :
    Steps.AddrKeep s (Steps.depositCore s strat tok tr s.sender amount) := by
  unfold Steps.depositCore
  dsimp only
  have htok : s.readAddrSlot Steps.tokenAddrSlot = tok := hw.tok_eq
  have hk1 := Steps.keep_underlyingsFrom s s.sender s.thisAddress amount
    (fun e => hw.ne_tok (Core.Address.toNat_injective _ _
      (e.trans (congrArg Core.Address.toNat htok))))
  have hk2 := hk1.trans (Steps.keep_mintAtPrice _
    (Steps.depositReceived s tok s.sender amount) s.sender tr
    (by rw [hk1.this_eq]; exact Steps.natne htr))
  have hk3 := hk2.trans (Steps.keep_updateSplit _ (Steps.aaRatioInstant (Steps.mintAtPriceState
    (Steps.underlyingsFromState s s.sender s.thisAddress amount)
    (Steps.depositReceived s tok s.sender amount) s.sender tr)))
  have hw3 := hw.of_keep hk3
  apply hk3.trans
  apply Steps.AddrKeep.hop (Steps.natne hw3.ne_strat)
  apply Steps.keep_strategyDeposit
  have hu : ((Steps.updateSplitState
      (Steps.mintAtPriceState (Steps.underlyingsFromState s s.sender s.thisAddress amount)
        (Steps.depositReceived s tok s.sender amount) s.sender tr)
      (Steps.aaRatioInstant (Steps.mintAtPriceState
        (Steps.underlyingsFromState s s.sender s.thisAddress amount)
        (Steps.depositReceived s tok s.sender amount) s.sender tr))).enterHop s.thisAddress strat).readAddrSlot 204 = tok :=
    hw3.strat_tok
  exact fun e => hw.strat_ne_tok (Core.Address.toNat_injective _ _
    (e.trans (congrArg Core.Address.toNat hu)))

/-- Address frame of the merged deposit post-state. -/
theorem depositState_keep {strat tok aa bb tr : Address} {s : ContractState} (amount : Uint256)
    (hw : Steps.CdoWired strat tok aa bb s) (htr : s.thisAddress ≠ tr) :
    Steps.AddrKeep s (Steps.depositState s strat tok tr amount) := by
  unfold Steps.depositState
  split
  · exact Steps.AddrKeep.refl s
  · have hk := Steps.keep_updateAccounting Steps.sdParent Steps.keep_sdParent s strat tok
    have hc := depositCore_keep amount (hw.of_keep hk) (by rw [hk.this_eq]; exact htr)
    simpa only [hk.sender_eq] using hk.trans hc

/-- Address frame of the merged epochDeposit post-state. -/
theorem epochDepositState_keep {strat tok aa bb tr : Address} {s : ContractState} (amount : Uint256)
    (hw : Steps.CdoWired strat tok aa bb s) (htr : s.thisAddress ≠ tr) :
    Steps.AddrKeep s (Steps.epochDepositState s strat tok tr amount) := by
  unfold Steps.epochDepositState
  split
  · unfold Steps.skimState
    apply Steps.keep_underlyingsTo
    exact fun e => hw.ne_tok (Core.Address.toNat_injective _ _
      (e.trans (congrArg Core.Address.toNat hw.tok_eq)))
  · have hk := Steps.epochPrelude_keep hw
    have hc := depositCore_keep amount (hw.of_keep hk) (by rw [hk.this_eq]; exact htr)
    simpa only [hk.sender_eq] using hk.trans hc

/-- Successful generated IdleCDOCreditVault.depositAA preserves deployment wiring. -/
theorem depositAA_preserves_deployment {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256}
    (hi : DeploymentWiring s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOCreditVault.depositAA ctx amount s = .success v t) : DeploymentWiring t := by
  have hj := (Steps.depositAA_success href hi.cdo h).2
  apply deployment_of_keep hi ((depositState_keep amount hi.cdo hi.cdo.ne_aa).of_jrnl hj)
  exact Steps.depositAA_frame href hi.cdo h
    (.slot IdleCDOEpochVariant.isProgrammableBorrower.slot)
    (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.DepositW, Steps.DepositW, Steps.AccW, Steps.SkimW]; decide)

/-- Successful generated IdleCDOCreditVault.depositBB preserves deployment wiring. -/
theorem depositBB_preserves_deployment {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256}
    (hi : DeploymentWiring s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOCreditVault.depositBB ctx amount s = .success v t) : DeploymentWiring t := by
  have hj := (Steps.depositBB_success href hi.cdo h).2.2
  apply deployment_of_keep hi ((depositState_keep amount hi.cdo hi.cdo.ne_bb).of_jrnl hj)
  exact Steps.depositBB_frame href hi.cdo h
    (.slot IdleCDOEpochVariant.isProgrammableBorrower.slot)
    (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.DepositW, Steps.DepositW, Steps.AccW, Steps.SkimW]; decide)

/-- Successful generated IdleCDOEpochVariant.depositAA preserves deployment wiring. -/
theorem epochDepositAA_preserves_deployment {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256}
    (hi : DeploymentWiring s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot Steps.keyringSlot = (0 : Address))
    (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) : DeploymentWiring t := by
  have hj := (Steps.epochDepositAA_success href hi.cdo hkey h).2.2
  apply deployment_of_keep hi ((epochDepositState_keep amount hi.cdo hi.cdo.ne_aa).of_jrnl hj)
  exact Steps.epochDepositAA_frame href hi.cdo hkey h
    (.slot IdleCDOEpochVariant.isProgrammableBorrower.slot)
    (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.EpochDepositW, Steps.DepositW, Steps.AccW, Steps.SkimW]; decide)

/-- Successful generated IdleCDOEpochVariant.depositBB preserves deployment wiring. -/
theorem epochDepositBB_preserves_deployment {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256}
    (hi : DeploymentWiring s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot Steps.keyringSlot = (0 : Address))
    (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) : DeploymentWiring t := by
  have hj := (Steps.epochDepositBB_success href hi.cdo hkey h).2.2.2
  apply deployment_of_keep hi ((epochDepositState_keep amount hi.cdo hi.cdo.ne_bb).of_jrnl hj)
  exact Steps.epochDepositBB_frame href hi.cdo hkey h
    (.slot IdleCDOEpochVariant.isProgrammableBorrower.slot)
    (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.EpochDepositW, Steps.DepositW, Steps.AccW, Steps.SkimW]; decide)

/-- Address preservation of the merged depositDuringEpoch post-state. -/
theorem ddState_keep {strat tok aa bb tr : Address} {s : ContractState} (amount : Uint256)
    (hw : Steps.CdoWired strat tok aa bb s) (htr : s.thisAddress ≠ tr) :
    Steps.AddrKeep s (Steps.ddState s strat tok tr amount) := by
  unfold Steps.ddState
  split
  · exact Steps.AddrKeep.refl s
  · unfold Steps.ddTailState
    dsimp only
    have hk := Steps.ddX4_keep amount hw htr
      (Steps.ddMinted (Steps.ddReceived s strat tok amount) strat tr amount s.blockTimestamp (Steps.supplyAt s tr))
      (EVM.Uint256.add ((Steps.ddReceived s strat tok amount).readSlot Steps.expectedEpochInterestSlot)
        (Steps.ddInterest (Steps.ddReceived s strat tok amount) strat amount s.blockTimestamp))
    refine hk.trans (Steps.keep_underlyingsTo _ _ _ ?_)
    have hw' := hw.of_keep hk
    exact fun e => hw'.ne_tok (Core.Address.toNat_injective _ _
      (e.trans (congrArg Core.Address.toNat hw'.tok_eq)))

/-- depositDuringEpoch preserves the deployment wiring, including minters.
This theorem deliberately makes no A-P1 preservation claim. -/
theorem depositDuringEpoch_preserves_deployment {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256} {tr : Address}
    (hi : DeploymentWiring s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot Steps.keyringSlot = (0 : Address))
    (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) :
    DeploymentWiring t := by
  obtain ⟨htr, -, -, -, hj⟩ := Steps.depositDuringEpoch_success href hi.cdo hkey h
  have hne : s.thisAddress ≠ tr := by
    rcases htr with e | e
    · rw [e]; exact hi.cdo.ne_aa
    · rw [e]; exact hi.cdo.ne_bb
  have hk := (ddState_keep amount hi.cdo hne).of_jrnl hj
  apply deployment_of_keep hi hk
  exact Steps.depositDuringEpoch_frame href hi.cdo hkey h
    (.slot IdleCDOEpochVariant.isProgrammableBorrower.slot)
    (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.DdW, Steps.DdW1, Steps.AccW, Steps.SkimW]; decide)

/-- The withdrawal-operations summary retains execution identity. -/
theorem withdrawOpsState_this_sender (s : ContractState) (tr : Address) (amount und : Uint256) :
    (Steps.withdrawOpsState s tr amount und).thisAddress = s.thisAddress ∧
    (Steps.withdrawOpsState s tr amount und).sender = s.sender := by
  unfold Steps.withdrawOpsState Steps.updateSplitState Steps.burnSharesState
  dsimp only
  split <;> split <;> constructor <;> rfl

/-- The instant request tail retains execution identity. -/
theorem reqInstantState_this_sender (s : ContractState) (strat tr : Address) (amount und : Uint256) :
    (Steps.reqInstantState s strat amount und tr).thisAddress = s.thisAddress ∧
    (Steps.reqInstantState s strat amount und tr).sender = s.sender := by
  unfold Steps.reqInstantState
  exact withdrawOpsState_this_sender (Steps.hopEffect s strat
    (fun w => Steps.instantRequestState w und s.sender)) tr amount und

/-- The normal request tail retains execution identity. -/
theorem reqNormalState_this_sender (s : ContractState) (strat tr : Address) (amount und : Uint256) :
    (Steps.reqNormalState s strat amount und tr).thisAddress = s.thisAddress ∧
    (Steps.reqNormalState s strat amount und tr).sender = s.sender := by
  unfold Steps.reqNormalState
  exact withdrawOpsState_this_sender (Steps.hopEffect (Steps.reqPreState s strat und tr) strat
    (fun w => Steps.strategyWithdrawState w (Steps.reqNet s strat und tr) s.sender und
      (w.storageWords (.contractSlot s.thisAddress.toNat 290)))) tr amount und

/-- The merged request post-state keeps the executing CDO and sender. -/
theorem requestWithdrawState_this_sender {s : ContractState} {strat tok aa bb tr : Address}
    (hw : Steps.CdoWired strat tok aa bb s) (amount : Uint256) :
    (Steps.requestWithdrawState s strat tok tr amount).thisAddress = s.thisAddress ∧
    (Steps.requestWithdrawState s strat tok tr amount).sender = s.sender := by
  have hk := Steps.epochPrelude_keep hw
  unfold Steps.requestWithdrawState
  dsimp only
  split
  · have hc := reqInstantState_this_sender (Steps.epochPrelude s strat tok) strat tr
      (Steps.reqAmount (Steps.epochPrelude s strat tok) tr amount)
      (Steps.reqUnderlyings (Steps.epochPrelude s strat tok) tr amount)
    exact ⟨hc.1.trans hk.this_eq, hc.2.trans hk.sender_eq⟩
  · have hc := reqNormalState_this_sender (Steps.epochPrelude s strat tok) strat tr
      (Steps.reqAmount (Steps.epochPrelude s strat tok) tr amount)
      (Steps.reqUnderlyings (Steps.epochPrelude s strat tok) tr amount)
    exact ⟨hc.1.trans hk.this_eq, hc.2.trans hk.sender_eq⟩

/-- Address keys are well formed and outside the request write set. -/
theorem addrKey_request_frame (s : ContractState) (strat tok tr : Address) (k : StorageKey)
    (hk : Steps.IsAddrKey s.thisAddress.toNat k) :
    ¬ Steps.OwnAlias s.thisAddress.toNat k ∧ Steps.WfKey k ∧
      ¬ Steps.RequestW s strat tok tr k := by
  cases k <;> simp [Steps.IsAddrKey] at hk
  · simp [Steps.OwnAlias, Steps.WfKey, StorageKey.isPlainNonSlot, Steps.RequestW, Steps.AccW,
      Steps.SkimW, Steps.BurnW, Steps.StratReqW]
  · rename_i c k'
    cases k' <;> simp_all [Steps.IsAddrKey, Steps.OwnAlias, Steps.WfKey, StorageKey.isPlainNonSlot,
      Steps.RequestW, Steps.AccW, Steps.SkimW, Steps.BurnW, Steps.StratReqW]

set_option maxHeartbeats 1600000 in
/-- CDO requestWithdraw preserves the deployment wiring, using its merged
success/write-set summary. G28 restricts the coverage to generated successes. -/
theorem cdo_requestWithdraw_preserves_deployment {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256} {tr : Address}
    (hi : DeploymentWiring s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot Steps.keyringSlot = (0 : Address))
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : DeploymentWiring t := by
  have hj := (Steps.cdo_requestWithdraw_success href hi.cdo hkey h).2.2.2.1
  have hframe := Steps.cdo_requestWithdraw_frame href hi.cdo hkey h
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

/-- The A-P3 performance-fee bound, separated from the checkpoint predicates. -/
def FeeBound (s : ContractState) : Prop :=
  (s.readSlot IdleCDOEpochVariant.fee.slot).val ≤ IdleCDOCreditVault.FULL_ALLOC.val

/-- Successful generated `IdleCDOCreditVault.depositAA` preserves the A-P3 fee bound. -/
theorem depositAA_preserves_fee {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} 
    {s t : ContractState} {v : Uint256}
    (href : Steps.RefinesPareto ctx s.thisAddress strat tok)
    (hw : Steps.CdoWired strat tok aa bb s)
    (hfee : FeeBound s)
    (h : IdleCDOCreditVault.depositAA ctx amount s = .success v t) : FeeBound t := by
  have he := Steps.depositAA_frame href hw h
    (.slot IdleCDOEpochVariant.fee.slot) (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.DepositW, Steps.AccW, Steps.SkimW, Steps.BurnW, Steps.StratReqW,
      Steps.DdW1, Steps.DepositW]; decide)
  unfold FeeBound at *
  change (t.storageWords (.slot IdleCDOEpochVariant.fee.slot)).val ≤ _
  rw [he]
  exact hfee

/-- Successful generated `IdleCDOCreditVault.depositBB` preserves the A-P3 fee bound. -/
theorem depositBB_preserves_fee {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} 
    {s t : ContractState} {v : Uint256}
    (href : Steps.RefinesPareto ctx s.thisAddress strat tok)
    (hw : Steps.CdoWired strat tok aa bb s)
    (hfee : FeeBound s)
    (h : IdleCDOCreditVault.depositBB ctx amount s = .success v t) : FeeBound t := by
  have he := Steps.depositBB_frame href hw h
    (.slot IdleCDOEpochVariant.fee.slot) (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.DepositW, Steps.AccW, Steps.SkimW, Steps.BurnW, Steps.StratReqW,
      Steps.DdW1, Steps.DepositW]; decide)
  unfold FeeBound at *
  change (t.storageWords (.slot IdleCDOEpochVariant.fee.slot)).val ≤ _
  rw [he]
  exact hfee

/-- Successful generated `IdleCDOEpochVariant.depositAA` preserves the A-P3 fee bound. -/
theorem epochDepositAA_preserves_fee {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} 
    {s t : ContractState} {v : Uint256}
    (href : Steps.RefinesPareto ctx s.thisAddress strat tok)
    (hw : Steps.CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot Steps.keyringSlot = (0 : Address))
    (hfee : FeeBound s)
    (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) : FeeBound t := by
  have he := Steps.epochDepositAA_frame href hw hkey h
    (.slot IdleCDOEpochVariant.fee.slot) (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.EpochDepositW, Steps.AccW, Steps.SkimW, Steps.BurnW, Steps.StratReqW,
      Steps.DdW1, Steps.DepositW]; decide)
  unfold FeeBound at *
  change (t.storageWords (.slot IdleCDOEpochVariant.fee.slot)).val ≤ _
  rw [he]
  exact hfee

/-- Successful generated `IdleCDOEpochVariant.depositBB` preserves the A-P3 fee bound. -/
theorem epochDepositBB_preserves_fee {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} 
    {s t : ContractState} {v : Uint256}
    (href : Steps.RefinesPareto ctx s.thisAddress strat tok)
    (hw : Steps.CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot Steps.keyringSlot = (0 : Address))
    (hfee : FeeBound s)
    (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) : FeeBound t := by
  have he := Steps.epochDepositBB_frame href hw hkey h
    (.slot IdleCDOEpochVariant.fee.slot) (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.EpochDepositW, Steps.AccW, Steps.SkimW, Steps.BurnW, Steps.StratReqW,
      Steps.DdW1, Steps.DepositW]; decide)
  unfold FeeBound at *
  change (t.storageWords (.slot IdleCDOEpochVariant.fee.slot)).val ≤ _
  rw [he]
  exact hfee

/-- Successful generated `IdleCDOEpochVariant.requestWithdraw` preserves the A-P3 fee bound. -/
theorem cdo_requestWithdraw_preserves_fee {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address}
    {s t : ContractState} {v : Uint256}
    (href : Steps.RefinesPareto ctx s.thisAddress strat tok)
    (hw : Steps.CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot Steps.keyringSlot = (0 : Address))
    (hfee : FeeBound s)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : FeeBound t := by
  have he := Steps.cdo_requestWithdraw_frame href hw hkey h
    (.slot IdleCDOEpochVariant.fee.slot) (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.RequestW, Steps.AccW, Steps.SkimW, Steps.BurnW, Steps.StratReqW,
      Steps.DdW1, Steps.DepositW]; decide)
  unfold FeeBound at *
  change (t.storageWords (.slot IdleCDOEpochVariant.fee.slot)).val ≤ _
  rw [he]
  exact hfee

/-- Successful generated `IdleCDOEpochVariant.depositDuringEpoch` preserves the A-P3 fee bound. -/
theorem depositDuringEpoch_preserves_fee {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {tr : Address}
    {s t : ContractState} {v : Uint256}
    (href : Steps.RefinesPareto ctx s.thisAddress strat tok)
    (hw : Steps.CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot Steps.keyringSlot = (0 : Address))
    (hfee : FeeBound s)
    (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) : FeeBound t := by
  have he := Steps.depositDuringEpoch_frame href hw hkey h
    (.slot IdleCDOEpochVariant.fee.slot) (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
    (by simp [Steps.DdW, Steps.AccW, Steps.SkimW, Steps.BurnW, Steps.StratReqW,
      Steps.DdW1, Steps.DepositW]; decide)
  unfold FeeBound at *
  change (t.storageWords (.slot IdleCDOEpochVariant.fee.slot)).val ≤ _
  rw [he]
  exact hfee

/-- Strategy requests frame every parked contract scalar: in particular
CDO prices/fee/NAV and real tranche supplies. Receipt accounting lives in
the active strategy world and is not claimed by these frame corollaries. -/
theorem requestInstantWithdraw_parked_word (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) (user a : Address) (n : Nat)
    {s t : ContractState} {v : Unit}
    (h : (IdleCreditVault.requestInstantWithdraw ctx amount user).run s = .success v t) :
    t.storageWords (.contractSlot a.toNat n) = s.storageWords (.contractSlot a.toNat n) := by
  exact Steps.requestInstantWithdraw_frame ctx amount user h _ (by simp [Steps.InstantRequestWrites])

/-- Strategy instant requests preserve all parked deployment-address words. -/
theorem requestInstantWithdraw_parked_addr (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) (user a : Address) (n : Nat)
    {s t : ContractState} {v : Unit}
    (h : (IdleCreditVault.requestInstantWithdraw ctx amount user).run s = .success v t) :
    parkedAddr t a n = parkedAddr s a n := by
  unfold parkedAddr
  apply congrArg wordToAddress
  exact Steps.requestInstantWithdraw_frame ctx amount user h _ (by simp [Steps.InstantRequestWrites])

/-- The normal strategy request also frames all parked CDO/tranche scalars. -/
theorem strategy_requestWithdraw_parked_word {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : Steps.RefinesPareto ctx cdo strat tok)
    (amount : Uint256) (user : Address) (principal : Uint256) (a : Address) (n : Nat)
    {s t : ContractState} {v : Unit}
    (hcaller : s.sender = cdo) (hne : s.thisAddress ≠ cdo)
    (h : (IdleCreditVault.requestWithdraw ctx amount user principal).run s = .success v t) :
    t.storageWords (.contractSlot a.toNat n) = s.storageWords (.contractSlot a.toNat n) := by
  exact Steps.strategy_requestWithdraw_frame href amount user principal hcaller hne h _
    (by simp [Steps.StrategyRequestWrites])

/-- The normal strategy request preserves every parked address word. -/
theorem strategy_requestWithdraw_parked_addr {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : Steps.RefinesPareto ctx cdo strat tok)
    (amount : Uint256) (user : Address) (principal : Uint256) (a : Address) (n : Nat)
    {s t : ContractState} {v : Unit}
    (hcaller : s.sender = cdo) (hne : s.thisAddress ≠ cdo)
    (h : (IdleCreditVault.requestWithdraw ctx amount user principal).run s = .success v t) :
    parkedAddr t a n = parkedAddr s a n := by
  unfold parkedAddr
  apply congrArg wordToAddress
  exact Steps.strategy_requestWithdraw_frame href amount user principal hcaller hne h _
    (by simp [Steps.StrategyRequestWrites])

/-! CE-4 witness: the deposit receives interest-bearing shares against a
checkpoint whose expected-interest word is zero. This uses the merged
post-state summary and kernel evaluation, never a replacement program. -/
namespace CE4
open Steps Steps.Witness

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def before : ContractState :=
  let s := epochDD.writeContractSlot aa.toNat 2 1000000000000000000000
  let s := s.writeContractSlot strat.toNat IdleCreditVault.lastApr.slot 10000000000000000000
  let s := s.writeContractSlot strat.toNat IdleCreditVault.unscaledApr.slot 10000000000000000000
  Links.writeScopedAddr s strat IdleCreditVault.token.slot tok

theorem before_wired : CdoWired strat tok aa bb before :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem before_deployment : DeploymentWiring before :=
  ⟨before_wired, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem before_checkpoint : Checkpoint before aa priceAASlot lastNAVAASlot := by
  unfold Checkpoint
  decide +kernel

def succeeds : Bool := okB ((IdleCDOEpochVariant.depositDuringEpoch ctx 1000000 aa).run before)

theorem succeeds_true : succeeds = true := by decide +kernel

theorem summary_breaks_checkpoint :
    ¬ Checkpoint (ddState before strat tok aa 1000000) aa priceAASlot lastNAVAASlot := by
  unfold Checkpoint
  decide +kernel

theorem summary_nonempty_and_inequality_violation :
    0 < (Price1Proof.supplyOf (ddState before strat tok aa 1000000) aa).val ∧
    ((ddState before strat tok aa 1000000).readSlot lastNAVAASlot).val * 10 ^ 18 <
      ((ddState before strat tok aa 1000000).readSlot priceAASlot).val *
        (Price1Proof.supplyOf (ddState before strat tok aa 1000000) aa).val := by
  decide +kernel

end CE4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Kernel witness of a successful generated depositDuringEpoch that starts
with A-P1 and ends without A-P1, under the merged summary's actual wiring
and refinement hypotheses. -/
theorem depositDuringEpoch_can_break_AP1 :
    ∃ s t v, Steps.RefinesPareto Steps.Witness.ctx s.thisAddress Steps.Witness.strat Steps.Witness.tok ∧
      Steps.CdoWired Steps.Witness.strat Steps.Witness.tok Steps.Witness.aa Steps.Witness.bb s ∧
      DeploymentWiring s ∧
      Checkpoint s Steps.Witness.aa Steps.priceAASlot Steps.lastNAVAASlot ∧
      IdleCDOEpochVariant.depositDuringEpoch Steps.Witness.ctx 1000000 Steps.Witness.aa s = .success v t ∧
      0 < (Price1Proof.supplyOf t Steps.Witness.aa).val ∧
      (t.readSlot Steps.lastNAVAASlot).val * 10 ^ 18 <
        (t.readSlot Steps.priceAASlot).val * (Price1Proof.supplyOf t Steps.Witness.aa).val ∧
      ¬ Checkpoint t Steps.Witness.aa Steps.priceAASlot Steps.lastNAVAASlot := by
  obtain ⟨v, t, hrun⟩ := Steps.Witness.ok_of_okB CE4.succeeds_true
  have h := ParetoCreditVault.Audit.Common.Exec.run_success_iff.mp hrun
  have href := Steps.pareto_refines Steps.Witness.cdo Steps.Witness.strat Steps.Witness.tok
  have hkey : CE4.before.readAddrSlot Steps.keyringSlot = (0 : Address) := by decide +kernel
  have hJ := (Steps.depositDuringEpoch_success href CE4.before_wired hkey h).2.2.2.2
  refine ⟨CE4.before, t, v, href, CE4.before_wired, CE4.before_deployment, CE4.before_checkpoint,
    h, ?_, ?_, ?_⟩
  · rw [hJ]; exact CE4.summary_nonempty_and_inequality_violation.1
  · rw [hJ]; exact CE4.summary_nonempty_and_inequality_violation.2
  · intro hc
    apply CE4.summary_breaks_checkpoint
    rw [hJ] at hc
    exact hc

/-! Nonemptiness obstruction for the literal A-P1 predicate. A successful
withdrawal can burn the last tranche share; coherence and nonemptiness are
therefore different preservation obligations. -/
namespace EmptyAA
open Steps Steps.Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def before : ContractState :=
  let s := epochDD.writeContractSlot aa.toNat 2 1000000000000000000000
  Links.writeKey s (.scoped aa.toNat (.map 0 user)) 1000000000000000000000

theorem before_wired : CdoWired strat tok aa bb before :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem before_checkpoint : Checkpoint before aa priceAASlot lastNAVAASlot := by
  unfold Checkpoint
  decide +kernel

def succeeds : Bool := okB ((IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000000 aa).run before)
theorem succeeds_true : succeeds = true := by decide +kernel

theorem summary_empty :
    (Price1Proof.supplyOf (requestWithdrawState before strat tok aa 1000000000000000000000) aa).val = 0 := by
  decide +kernel
end EmptyAA

/-- A successful generated withdrawal may empty a previously coherent AA
tranche. The nonemptiness half of A-P1 cannot be an unconditional invariant. -/
theorem requestWithdraw_can_empty_AA :
    ∃ s t v, Checkpoint s Steps.Witness.aa Steps.priceAASlot Steps.lastNAVAASlot ∧
      Steps.RefinesPareto Steps.Witness.ctx s.thisAddress Steps.Witness.strat Steps.Witness.tok ∧
      Steps.CdoWired Steps.Witness.strat Steps.Witness.tok Steps.Witness.aa Steps.Witness.bb s ∧
      IdleCDOEpochVariant.requestWithdraw Steps.Witness.ctx 1000000000000000000000 Steps.Witness.aa s = .success v t ∧
      (Price1Proof.supplyOf t Steps.Witness.aa).val = 0 := by
  obtain ⟨v, t, hrun⟩ := Steps.Witness.ok_of_okB EmptyAA.succeeds_true
  have h := ParetoCreditVault.Audit.Common.Exec.run_success_iff.mp hrun
  have href := Steps.pareto_refines Steps.Witness.cdo Steps.Witness.strat Steps.Witness.tok
  have hkey : EmptyAA.before.readAddrSlot Steps.keyringSlot = (0 : Address) := by decide +kernel
  have hj := (Steps.cdo_requestWithdraw_success href EmptyAA.before_wired hkey h).2.2.2.1
  refine ⟨EmptyAA.before, t, v, EmptyAA.before_checkpoint, href, EmptyAA.before_wired, h, ?_⟩
  rw [hj]
  exact EmptyAA.summary_empty

/-- Recovery reserve coverage by the strategy's real underlying ERC-20 balance. -/
def ReserveBound (s : ContractState) : Prop :=
  (s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.defaultRecoveryReserve.slot)).val ≤
    (s.storageWords (.scoped (tokenOf s).toNat (.map Tokens.ERC20._balances.slot (strategyOf s)))).val

/-- No outstanding amount in any generated strategy receipt channel. -/
def ReceiptWordsZero (s : ContractState) : Prop :=
  (∀ u : Address,
    s.storageWords (.scoped (strategyOf s).toNat (.map 209 u)) = 0 ∧
    s.storageWords (.scoped (strategyOf s).toNat (.map 210 u)) = 0 ∧
    s.storageWords (.scoped (strategyOf s).toNat (.map 227 u)) = 0 ∧
    s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 0)) = 0 ∧
    s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 2)) = 0 ∧
    s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 3)) = 0) ∧
  (∀ (u : Address) (e : Uint256),
    s.storageWords (.scoped (strategyOf s).toNat (.mapChain 226 [u.toNat, e.val] 0)) = 0 ∧
    s.storageWords (.scoped (strategyOf s).toNat (.mapChain 228 [u.toNat, e.val] 0)) = 0) ∧
  (∀ e : Uint256, s.storageWords (.scoped (strategyOf s).toNat (.mapUint 229 e)) = 0)

/-! Bucket accounting is about the stored receipt ledger, not an invented
allocation of partial funding to whole receipts. Normal aggregate slot 209
and normal epoch slot 226 describe the normal channel; APR-zero principal
is in the separate 219/218 channel. Instant epoch total 229 matches 228.
All sums are in Nat over the complete finite address/epoch domains, so
there is no hidden requester list or modular arithmetic in these identities.
Funded normal claims clear 209 without clearing historical 226: preservation
through that entry is intentionally outside part 2, and this ledger predicate
must be revisited with M3c rather than described as a reachability theorem. -/
open scoped BigOperators

def normalReceipt (s : ContractState) (u : Address) (e : Uint256) : Uint256 :=
  s.storageWords (.scoped (strategyOf s).toNat (.mapChain 226 [u.toNat, e.val] 0))

def instantReceipt (s : ContractState) (u : Address) (e : Uint256) : Uint256 :=
  s.storageWords (.scoped (strategyOf s).toNat (.mapChain 228 [u.toNat, e.val] 0))

def normalEpochBucket (s : ContractState) (e : Uint256) : Nat :=
  ∑ u : Fin (2 ^ 160), (normalReceipt s (Core.Address.ofNat u.val) e).val

def instantEpochBucket (s : ContractState) (e : Uint256) : Nat :=
  ∑ u : Fin (2 ^ 160), (instantReceipt s (Core.Address.ofNat u.val) e).val

structure ReceiptAccounting (s : ContractState) : Prop where
  normal : ∀ u : Address,
    (s.storageWords (.scoped (strategyOf s).toNat (.map 209 u))).val =
      ∑ e : Fin (2 ^ 256), (normalReceipt s u (Core.Uint256.ofNat e.val)).val
  instant : ∀ e : Uint256,
    (s.storageWords (.scoped (strategyOf s).toNat (.mapUint 229 e))).val =
      instantEpochBucket s e
  apr0 : (s.storageWords (.contractSlot (strategyOf s).toNat 218)).val =
    ∑ u : Fin (2 ^ 160),
      (s.storageWords (.scoped (strategyOf s).toNat
        (.mapChain 219 [(Core.Address.ofNat u.val).toNat] 0))).val

/-- Full part-2 candidate, with the controller's empty-tranche correction
and epoch-ledger alternative to the impossible whole-unfunded-receipt sums.
This is a state predicate, not a claim that initialization or all entries
establish/preserve it. -/
structure Inv (s : ContractState) : Prop where
  deployment : DeploymentWiring s
  aa : EmptyOrCheckpoint s (aaOf s) IdleCDOEpochVariant.priceAA.slot IdleCDOEpochVariant.lastNAVAA.slot
  bb : EmptyOrCheckpoint s (bbOf s) IdleCDOEpochVariant.priceBB.slot IdleCDOEpochVariant.lastNAVBB.slot
  fee : FeeBound s
  receipts : ReceiptAccounting s
  reserve : ReserveBound s

/-- The exact preservation target requested for mid-epoch deposits. -/
structure InvWithoutCheckpoint (s : ContractState) : Prop where
  deployment : DeploymentWiring s
  fee : FeeBound s
  receipts : ReceiptAccounting s
  reserve : ReserveBound s

theorem inv_withoutCheckpoint {s : ContractState} (h : Inv s) : InvWithoutCheckpoint s :=
  ⟨h.deployment, h.fee, h.receipts, h.reserve⟩

/-- Full-candidate bridge to the merged CDO summaries. -/
theorem inv_cdoWired {s : ContractState} (h : Inv s) :
    Steps.CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) s := h.deployment.cdo

theorem inv_cdoFrm {s : ContractState} (h : Inv s) (keep : Nat → Prop) :
    (StepsCdo.cdoFrm (strategyOf s) (tokenOf s) keep).I s :=
  deployment_cdoFrm h.deployment keep

/-- On PRICE-1's nonempty AA domain, revised A-P1 discharges the old strict
checkpoint hypothesis. The separate int256 BB bound is still A-P3. -/
theorem inv_priceBounds {s : ContractState} (h : Inv s)
    (hAA : 0 < (Price1Proof.supplyOf s (aaOf s)).val)
    (hBB : (s.readSlot IdleCDOEpochVariant.lastNAVBB.slot).val < 2 ^ 255) :
    Price1Proof.PriceBounds s := by
  rcases h.aa with hz | hc
  · rw [hz] at hAA
    change 0 < 0 at hAA
    exact False.elim (Nat.lt_irrefl 0 hAA)
  · exact ⟨hAA, hc.2, h.fee, hBB⟩

/-- Zero receipts discharge every finite sum without enumerating addresses. -/
theorem receiptAccounting_of_zero {s : ContractState} (h : ReceiptWordsZero s)
    (hp : s.storageWords (.contractSlot (strategyOf s).toNat 218) = 0) :
    ReceiptAccounting s := by
  constructor
  · intro u
    rw [(h.1 u).1]
    change 0 = _
    symm
    apply Finset.sum_eq_zero
    intro e _
    rw [normalReceipt, (h.2.1 u (Core.Uint256.ofNat e.val)).1]
    rfl
  · intro e
    rw [h.2.2 e]
    change 0 = _
    symm
    apply Finset.sum_eq_zero
    intro u _
    rw [instantReceipt, (h.2.1 (Core.Address.ofNat u.val) e).2]
    rfl
  · rw [hp]
    change 0 = _
    symm
    apply Finset.sum_eq_zero
    intro u _
    rw [(h.1 (Core.Address.ofNat u.val)).2.2.2.1]
    rfl

/-- Precisely the strategy storage channels used by the bucket identities. -/
def ReceiptKey (strat : Address) (k : StorageKey) : Prop :=
  k = .contractSlot strat.toNat 218 ∨
  (∃ u : Address, k = .scoped strat.toNat (.map 209 u)) ∨
  (∃ (u : Address) (e : Uint256), k = .scoped strat.toNat (.mapChain 226 [u.toNat, e.val] 0)) ∨
  (∃ (u : Address) (e : Uint256), k = .scoped strat.toNat (.mapChain 228 [u.toNat, e.val] 0)) ∨
  (∃ e : Uint256, k = .scoped strat.toNat (.mapUint 229 e)) ∨
  (∃ u : Address, k = .scoped strat.toNat (.mapChain 219 [u.toNat] 0))

/-- Transport the entire bucket predicate through a summary's storage frame. -/
theorem receiptAccounting_of_frame {s t : ContractState} (h : ReceiptAccounting s)
    (hs : strategyOf t = strategyOf s)
    (hf : ∀ k, ReceiptKey (strategyOf s) k → t.storageWords k = s.storageWords k) :
    ReceiptAccounting t := by
  have h209 (u : Address) := hf (.scoped (strategyOf s).toNat (.map 209 u))
    (Or.inr (Or.inl ⟨u, rfl⟩))
  have h226 (u : Address) (e : Uint256) := hf
    (.scoped (strategyOf s).toNat (.mapChain 226 [u.toNat, e.val] 0))
    (Or.inr (Or.inr (Or.inl ⟨u, e, rfl⟩)))
  have h228 (u : Address) (e : Uint256) := hf
    (.scoped (strategyOf s).toNat (.mapChain 228 [u.toNat, e.val] 0))
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, e, rfl⟩))))
  have h229 (e : Uint256) := hf (.scoped (strategyOf s).toNat (.mapUint 229 e))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, rfl⟩)))))
  have h219 (u : Address) := hf (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 0))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, rfl⟩)))))
  constructor
  · intro u
    simpa only [normalReceipt, hs, h209, h226] using h.normal u
  · intro e
    simpa only [instantEpochBucket, instantReceipt, hs, h229, h228] using h.instant e
  · simpa only [hs, hf _ (Or.inl rfl), h219] using h.apr0

/-- The ledger predicate ignores execution journals and depends only on storage. -/
theorem receiptAccounting_of_storage {s t : ContractState} (h : ReceiptAccounting s)
    (he : t.storageWords = s.storageWords) : ReceiptAccounting t := by
  apply receiptAccounting_of_frame h
  · exact congrArg wordToAddress (congrFun he (.addr IdleCDOEpochVariant.strategy.slot))
  · intro k _
    exact congrFun he k

/-- Deposit and mid-epoch write sets are disjoint from the receipt ledger. -/
theorem receiptKey_deposit_frame {s : ContractState} {strat tok tr : Address} {k : StorageKey}
    (hne : s.thisAddress ≠ strat) (hk : ReceiptKey strat k) :
    ¬ Steps.OwnAlias s.thisAddress.toNat k ∧ Steps.WfKey k ∧
      ¬ Steps.EpochDepositW s strat tok tr k ∧ ¬ Steps.DdW s strat tok tr k := by
  rcases hk with rfl | ⟨u, rfl⟩ | ⟨u, e, rfl⟩ | ⟨u, e, rfl⟩ | ⟨e, rfl⟩ | ⟨u, rfl⟩
  all_goals simp [Steps.OwnAlias, Steps.WfKey, StorageKey.isPlainNonSlot,
    Steps.EpochDepositW, Steps.DepositW, Steps.AccW, Steps.SkimW,
    Steps.DdW, Steps.DdW1, Steps.natne hne.symm]

namespace CE4
open Steps Steps.Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hstrategy : strategyOf before = strat := before_wired.strat_eq
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  unfold ReceiptWordsZero
  rw [hstrategy]
  simp [before, epochDD, epochBase, cdoBase, Links.writeKey,
    Links.writeScopedAddr, ContractState.writeContractSlot, ContractState.writeSlot,
    ContractState.writeAddrSlot, ContractState.withStorageWords, Verity.defaultState,
    hs, ht, hc, ha, hb]

/-- CE-4 now satisfies every component of the full candidate. BB is empty,
which satisfies revised A-P1; both token fields and tranche minters are wired. -/
theorem before_inv : Inv before := by
  constructor
  · exact before_deployment
  · exact Or.inr before_checkpoint
  · exact Or.inl (by decide +kernel)
  · unfold FeeBound; decide +kernel
  · exact receiptAccounting_of_zero before_receipts_zero (by decide +kernel)
  · unfold ReserveBound; decide +kernel

end CE4

/-- The complete epoch receipt ledger is preserved by this generated deposit. -/
theorem depositAA_preserves_receipts {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256}
    (hi : Inv s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOCreditVault.depositAA ctx amount s = .success v t) : ReceiptAccounting t := by
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress
    (Steps.depositAA_frame href hi.deployment.cdo h (.addr IdleCDOEpochVariant.strategy.slot)
      (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
      (by simp [Steps.EpochDepositW, Steps.DepositW, Steps.AccW, Steps.SkimW, Steps.DdW, Steps.DdW1]))
  apply receiptAccounting_of_frame hi.receipts hs
  intro k hr
  have hk := receiptKey_deposit_frame (strat := strategyOf s) (tok := tokenOf s) (tr := aaOf s) hi.deployment.cdo.ne_strat hr
  exact Steps.depositAA_frame href hi.deployment.cdo h k hk.1 hk.2.1 (fun he => hk.2.2.1 (Or.inl he))

/-- The complete epoch receipt ledger is preserved by this generated deposit. -/
theorem depositBB_preserves_receipts {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256}
    (hi : Inv s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOCreditVault.depositBB ctx amount s = .success v t) : ReceiptAccounting t := by
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress
    (Steps.depositBB_frame href hi.deployment.cdo h (.addr IdleCDOEpochVariant.strategy.slot)
      (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
      (by simp [Steps.EpochDepositW, Steps.DepositW, Steps.AccW, Steps.SkimW, Steps.DdW, Steps.DdW1]))
  apply receiptAccounting_of_frame hi.receipts hs
  intro k hr
  have hk := receiptKey_deposit_frame (strat := strategyOf s) (tok := tokenOf s) (tr := bbOf s) hi.deployment.cdo.ne_strat hr
  exact Steps.depositBB_frame href hi.deployment.cdo h k hk.1 hk.2.1 (fun he => hk.2.2.1 (Or.inl he))

/-- The complete epoch receipt ledger is preserved by this generated deposit. -/
theorem epochDepositAA_preserves_receipts {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256}
    (hi : Inv s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot Steps.keyringSlot = (0 : Address))
    (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) : ReceiptAccounting t := by
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress
    (Steps.epochDepositAA_frame href hi.deployment.cdo hkey h (.addr IdleCDOEpochVariant.strategy.slot)
      (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
      (by simp [Steps.EpochDepositW, Steps.DepositW, Steps.AccW, Steps.SkimW, Steps.DdW, Steps.DdW1]))
  apply receiptAccounting_of_frame hi.receipts hs
  intro k hr
  have hk := receiptKey_deposit_frame (strat := strategyOf s) (tok := tokenOf s) (tr := aaOf s) hi.deployment.cdo.ne_strat hr
  exact Steps.epochDepositAA_frame href hi.deployment.cdo hkey h k hk.1 hk.2.1 hk.2.2.1

/-- The complete epoch receipt ledger is preserved by this generated deposit. -/
theorem epochDepositBB_preserves_receipts {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256}
    (hi : Inv s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot Steps.keyringSlot = (0 : Address))
    (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) : ReceiptAccounting t := by
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress
    (Steps.epochDepositBB_frame href hi.deployment.cdo hkey h (.addr IdleCDOEpochVariant.strategy.slot)
      (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
      (by simp [Steps.EpochDepositW, Steps.DepositW, Steps.AccW, Steps.SkimW, Steps.DdW, Steps.DdW1]))
  apply receiptAccounting_of_frame hi.receipts hs
  intro k hr
  have hk := receiptKey_deposit_frame (strat := strategyOf s) (tok := tokenOf s) (tr := bbOf s) hi.deployment.cdo.ne_strat hr
  exact Steps.epochDepositBB_frame href hi.deployment.cdo hkey h k hk.1 hk.2.1 hk.2.2.1

/-- The complete epoch receipt ledger is preserved by this generated deposit. -/
theorem depositDuringEpoch_preserves_receipts {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256} {tr : Address}
    (hi : Inv s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot Steps.keyringSlot = (0 : Address))
    (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) : ReceiptAccounting t := by
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress
    (Steps.depositDuringEpoch_frame href hi.deployment.cdo hkey h (.addr IdleCDOEpochVariant.strategy.slot)
      (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
      (by simp [Steps.EpochDepositW, Steps.DepositW, Steps.AccW, Steps.SkimW, Steps.DdW, Steps.DdW1]))
  apply receiptAccounting_of_frame hi.receipts hs
  intro k hr
  have hk := receiptKey_deposit_frame (strat := strategyOf s) (tok := tokenOf s) (tr := tr) hi.deployment.cdo.ne_strat hr
  exact Steps.depositDuringEpoch_frame href hi.deployment.cdo hkey h k hk.1 hk.2.1 hk.2.2.2

/-! The reserve bound alone does not protect against an underlying-token
transferFrom authorized by the strategy to the CDO. This arbitrary-state
witness makes no deployment-reachability or Solidity exploit claim. -/
namespace ReserveCE
open Steps Steps.Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def before : ContractState :=
  let s := { CE4.before with sender := strat }
  let s := Links.writeScopedAddr s strat IdleCreditVault.token.slot tok
  let s := s.writeContractSlot strat.toNat IdleCreditVault.defaultRecoveryInitialized.slot 1
  let s := s.writeContractSlot bb.toNat 2 1000000000000000000
  let s := Links.writeKey s (.scoped bb.toNat (.map 0 user)) 1000000000000000000
  let s := Links.writeKey s (.scoped aa.toNat (.map 0 user)) 1000000000000000000000
  let s := s.writeSlot lastNAVBBSlot 1000000
  let s := Links.writeKey s (.scoped strat.toNat (.map 101 cdo)) 1001000000
  let s := s.writeContractSlot strat.toNat 103 1001000000
  let s := Links.writeKey s (.scoped tok.toNat (.map 0 strat)) 2000000
  let s := s.writeContractSlot tok.toNat 2 102000000
  let s := Links.writeKey s (.scoped tok.toNat (.map2 1 strat cdo)) 1000000
  s.writeContractSlot strat.toNat IdleCreditVault.defaultRecoveryReserve.slot 1500000

theorem before_wired : CdoWired strat tok aa bb before :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem before_deployment : DeploymentWiring before :=
  ⟨before_wired, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem before_prices : PriceConjuncts before := by
  constructor
  · unfold Checkpoint
    decide +kernel
  · unfold Checkpoint
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem before_reserve : ReserveBound before := by
  unfold ReserveBound
  decide +kernel

theorem before_pending_zero :
    before.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot) = 0 ∧
    before.storageWords (.contractSlot strat.toNat IdleCreditVault.pendingInstantWithdraws.slot) = 0 := by
  decide +kernel

/-- Every receipt amount channel is zero in this witness pre-state. -/
theorem before_receipts_zero : ReceiptWordsZero before := by
  have hstrategy : strategyOf before = strat := before_wired.strat_eq
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  unfold ReceiptWordsZero
  rw [hstrategy]
  simp [before, CE4.before, epochDD, epochBase, cdoBase, Links.writeKey,
    Links.writeScopedAddr, ContractState.writeContractSlot, ContractState.writeSlot,
    ContractState.writeAddrSlot, ContractState.withStorageWords, Verity.defaultState,
    hs, ht, hc, ha, hb]

/-- The reserve witness satisfies the entire part-2 candidate. -/
theorem before_inv : Inv before := by
  constructor
  · exact before_deployment
  · exact Or.inr before_prices.aa
  · exact Or.inr before_prices.bb
  · exact before_prices.fee
  · exact receiptAccounting_of_zero before_receipts_zero (by decide +kernel)
  · exact before_reserve

def succeeds : Bool := okB ((IdleCDOEpochVariant.depositDuringEpoch ctx 1000000 aa).run before)
theorem succeeds_true : succeeds = true := by decide +kernel

theorem summary_breaks_reserve : ¬ ReserveBound (ddState before strat tok aa 1000000) := by
  unfold ReserveBound
  decide +kernel
end ReserveCE

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Kernel witness: the requested reserve bound, deployment wiring, price
conjuncts and zero pending totals do not prevent a successful generated
mid-epoch deposit from spending strategy funds covered by its reserve. The
caller is the strategy and it has approved the CDO; reachability of that
caller/approval configuration is not asserted. -/
theorem depositDuringEpoch_can_break_reserveBound :
    ∃ s t v, DeploymentWiring s ∧ PriceConjuncts s ∧ ReserveBound s ∧ ReceiptWordsZero s ∧
      s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.pendingWithdraws.slot) = 0 ∧
      s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.pendingInstantWithdraws.slot) = 0 ∧
      Steps.RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      IdleCDOEpochVariant.depositDuringEpoch Steps.Witness.ctx 1000000 Steps.Witness.aa s = .success v t ∧
      ¬ ReserveBound t := by
  obtain ⟨v, t, hrun⟩ := Steps.Witness.ok_of_okB ReserveCE.succeeds_true
  have h := ParetoCreditVault.Audit.Common.Exec.run_success_iff.mp hrun
  have href := Steps.pareto_refines Steps.Witness.cdo Steps.Witness.strat Steps.Witness.tok
  have hkey : ReserveCE.before.readAddrSlot Steps.keyringSlot = (0 : Address) := by decide +kernel
  have hj := (Steps.depositDuringEpoch_success href ReserveCE.before_wired hkey h).2.2.2.2
  refine ⟨ReserveCE.before, t, v, ReserveCE.before_deployment, ReserveCE.before_prices,
    ReserveCE.before_reserve, ReserveCE.before_receipts_zero, ReserveCE.before_pending_zero.1, ReserveCE.before_pending_zero.2,
    href, h, ?_⟩
  intro hb
  apply ReserveCE.summary_breaks_reserve
  rw [hj] at hb
  exact hb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The reserve obstruction survives every conjunct of the full candidate.
Thus even the requested mid-epoch target with A-P1 removed is false. -/
theorem depositDuringEpoch_can_break_InvWithoutCheckpoint :
    ∃ s t v, Inv s ∧
      Steps.RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      s.readAddrSlot Steps.keyringSlot = (0 : Address) ∧
      IdleCDOEpochVariant.depositDuringEpoch Steps.Witness.ctx 1000000 Steps.Witness.aa s = .success v t ∧
      ¬ InvWithoutCheckpoint t := by
  obtain ⟨v, t, hrun⟩ := Steps.Witness.ok_of_okB ReserveCE.succeeds_true
  have h := ParetoCreditVault.Audit.Common.Exec.run_success_iff.mp hrun
  have href := Steps.pareto_refines Steps.Witness.cdo Steps.Witness.strat Steps.Witness.tok
  have hkey : ReserveCE.before.readAddrSlot Steps.keyringSlot = (0 : Address) := by decide +kernel
  have hj := (Steps.depositDuringEpoch_success href ReserveCE.before_wired hkey h).2.2.2.2
  refine ⟨ReserveCE.before, t, v, ReserveCE.before_inv, href, hkey, h, ?_⟩
  intro ht
  apply ReserveCE.summary_breaks_reserve
  have hb := ht.reserve
  rw [hj] at hb
  exact hb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- CE-4 starts in full `Inv`, succeeds, and violates revised A-P1 rather
than just its old nonemptiness requirement. -/
theorem depositDuringEpoch_can_break_Inv :
    ∃ s t v, Inv s ∧
      Steps.RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      s.readAddrSlot Steps.keyringSlot = (0 : Address) ∧
      IdleCDOEpochVariant.depositDuringEpoch Steps.Witness.ctx 1000000 Steps.Witness.aa s = .success v t ∧
      ¬ Inv t := by
  obtain ⟨v, t, hrun⟩ := Steps.Witness.ok_of_okB CE4.succeeds_true
  have h := ParetoCreditVault.Audit.Common.Exec.run_success_iff.mp hrun
  have href := Steps.pareto_refines Steps.Witness.cdo Steps.Witness.strat Steps.Witness.tok
  have hkey : CE4.before.readAddrSlot Steps.keyringSlot = (0 : Address) := by decide +kernel
  have hj := (Steps.depositDuringEpoch_success href CE4.before_wired hkey h).2.2.2.2
  have hn : ¬ EmptyOrCheckpoint (Steps.ddState CE4.before Steps.Witness.strat Steps.Witness.tok
      Steps.Witness.aa 1000000)
      (aaOf (Steps.ddState CE4.before Steps.Witness.strat Steps.Witness.tok Steps.Witness.aa 1000000))
      IdleCDOEpochVariant.priceAA.slot IdleCDOEpochVariant.lastNAVAA.slot := by
    unfold EmptyOrCheckpoint Checkpoint
    decide +kernel
  refine ⟨CE4.before, t, v, CE4.before_inv, href, hkey, h, ?_⟩
  intro ht
  apply hn
  have ha := ht.aa
  rw [hj] at ha
  exact ha

/-! A second all-state obstruction: ERC-20 uses unchecked balance addition.
The listed candidate does not assert total token-balance conservation. This
witness is deliberately not a reachable-token-state / Solidity exploit claim. -/
namespace TokenOverflowCE
open Steps Steps.Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def before : ContractState :=
  let s := epochDD.writeContractSlot aa.toNat 2 1000000000000000000000
  let s := Links.writeScopedAddr s strat IdleCreditVault.token.slot tok
  let s := Links.writeKey s (.scoped tok.toNat (.map 0 strat)) Tokens.ERC20.MAX_UINT256
  s.writeContractSlot strat.toNat IdleCreditVault.defaultRecoveryReserve.slot Tokens.ERC20.MAX_UINT256

theorem before_wired : CdoWired strat tok aa bb before :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hstrategy : strategyOf before = strat := before_wired.strat_eq
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  unfold ReceiptWordsZero
  rw [hstrategy]
  simp [before, epochDD, epochBase, cdoBase, Links.writeKey,
    Links.writeScopedAddr, ContractState.writeContractSlot, ContractState.writeSlot,
    ContractState.writeAddrSlot, ContractState.withStorageWords, Verity.defaultState,
    hs, ht, hc, ha, hb]

theorem before_inv : Inv before := by
  constructor
  · exact ⟨before_wired, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · apply Or.inr; unfold Checkpoint; decide +kernel
  · apply Or.inl; decide +kernel
  · unfold FeeBound; decide +kernel
  · exact receiptAccounting_of_zero before_receipts_zero (by decide +kernel)
  · unfold ReserveBound; decide +kernel

theorem all_deposits_succeed :
    okB ((IdleCDOCreditVault.depositAA ctx 1000000).run before) = true ∧
    okB ((IdleCDOCreditVault.depositBB ctx 1000000).run before) = true ∧
    okB ((IdleCDOEpochVariant.depositAA ctx 1000000).run before) = true ∧
    okB ((IdleCDOEpochVariant.depositBB ctx 1000000).run before) = true := by
  decide +kernel

theorem all_summaries_break_reserve :
    ¬ ReserveBound (depositState before strat tok aa 1000000) ∧
    ¬ ReserveBound (depositState before strat tok bb 1000000) ∧
    ¬ ReserveBound (epochDepositState before strat tok aa 1000000) ∧
    ¬ ReserveBound (epochDepositState before strat tok bb 1000000) := by
  unfold ReserveBound
  decide +kernel

end TokenOverflowCE

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Full preservation fails on all candidate states: unchecked underlying
balance addition can wrap. The witness does not assert token reachability. -/
theorem depositAA_can_break_Inv :
    ∃ s t v, Inv s ∧
      Steps.RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      s.readAddrSlot Steps.keyringSlot = (0 : Address) ∧
      IdleCDOCreditVault.depositAA Steps.Witness.ctx 1000000 s = .success v t ∧ ¬ Inv t := by
  obtain ⟨v, t, hrun⟩ := Steps.Witness.ok_of_okB (TokenOverflowCE.all_deposits_succeed.1)
  have h := ParetoCreditVault.Audit.Common.Exec.run_success_iff.mp hrun
  have href := Steps.pareto_refines Steps.Witness.cdo Steps.Witness.strat Steps.Witness.tok
  have hkey : TokenOverflowCE.before.readAddrSlot Steps.keyringSlot = (0 : Address) := by decide +kernel
  have hj := (Steps.depositAA_success href TokenOverflowCE.before_wired h).2
  refine ⟨TokenOverflowCE.before, t, v, TokenOverflowCE.before_inv, href, hkey, h, ?_⟩
  intro ht
  apply TokenOverflowCE.all_summaries_break_reserve.1
  have hb := ht.reserve
  rw [hj] at hb
  exact hb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Full preservation fails on all candidate states: unchecked underlying
balance addition can wrap. The witness does not assert token reachability. -/
theorem depositBB_can_break_Inv :
    ∃ s t v, Inv s ∧
      Steps.RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      s.readAddrSlot Steps.keyringSlot = (0 : Address) ∧
      IdleCDOCreditVault.depositBB Steps.Witness.ctx 1000000 s = .success v t ∧ ¬ Inv t := by
  obtain ⟨v, t, hrun⟩ := Steps.Witness.ok_of_okB (TokenOverflowCE.all_deposits_succeed.2.1)
  have h := ParetoCreditVault.Audit.Common.Exec.run_success_iff.mp hrun
  have href := Steps.pareto_refines Steps.Witness.cdo Steps.Witness.strat Steps.Witness.tok
  have hkey : TokenOverflowCE.before.readAddrSlot Steps.keyringSlot = (0 : Address) := by decide +kernel
  have hj := (Steps.depositBB_success href TokenOverflowCE.before_wired h).2.2
  refine ⟨TokenOverflowCE.before, t, v, TokenOverflowCE.before_inv, href, hkey, h, ?_⟩
  intro ht
  apply TokenOverflowCE.all_summaries_break_reserve.2.1
  have hb := ht.reserve
  rw [hj] at hb
  exact hb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Full preservation fails on all candidate states: unchecked underlying
balance addition can wrap. The witness does not assert token reachability. -/
theorem epochDepositAA_can_break_Inv :
    ∃ s t v, Inv s ∧
      Steps.RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      s.readAddrSlot Steps.keyringSlot = (0 : Address) ∧
      IdleCDOEpochVariant.depositAA Steps.Witness.ctx 1000000 s = .success v t ∧ ¬ Inv t := by
  obtain ⟨v, t, hrun⟩ := Steps.Witness.ok_of_okB (TokenOverflowCE.all_deposits_succeed.2.2.1)
  have h := ParetoCreditVault.Audit.Common.Exec.run_success_iff.mp hrun
  have href := Steps.pareto_refines Steps.Witness.cdo Steps.Witness.strat Steps.Witness.tok
  have hkey : TokenOverflowCE.before.readAddrSlot Steps.keyringSlot = (0 : Address) := by decide +kernel
  have hj := (Steps.epochDepositAA_success href TokenOverflowCE.before_wired hkey h).2.2
  refine ⟨TokenOverflowCE.before, t, v, TokenOverflowCE.before_inv, href, hkey, h, ?_⟩
  intro ht
  apply TokenOverflowCE.all_summaries_break_reserve.2.2.1
  have hb := ht.reserve
  rw [hj] at hb
  exact hb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Full preservation fails on all candidate states: unchecked underlying
balance addition can wrap. The witness does not assert token reachability. -/
theorem epochDepositBB_can_break_Inv :
    ∃ s t v, Inv s ∧
      Steps.RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      s.readAddrSlot Steps.keyringSlot = (0 : Address) ∧
      IdleCDOEpochVariant.depositBB Steps.Witness.ctx 1000000 s = .success v t ∧ ¬ Inv t := by
  obtain ⟨v, t, hrun⟩ := Steps.Witness.ok_of_okB (TokenOverflowCE.all_deposits_succeed.2.2.2)
  have h := ParetoCreditVault.Audit.Common.Exec.run_success_iff.mp hrun
  have href := Steps.pareto_refines Steps.Witness.cdo Steps.Witness.strat Steps.Witness.tok
  have hkey : TokenOverflowCE.before.readAddrSlot Steps.keyringSlot = (0 : Address) := by decide +kernel
  have hj := (Steps.epochDepositBB_success href TokenOverflowCE.before_wired hkey h).2.2.2
  refine ⟨TokenOverflowCE.before, t, v, TokenOverflowCE.before_inv, href, hkey, h, ?_⟩
  intro ht
  apply TokenOverflowCE.all_summaries_break_reserve.2.2.2
  have hb := ht.reserve
  rw [hj] at hb
  exact hb

/-! The generated lazy-recovery path inside requests can erase aggregate
APR-zero principal in legacy states accepted by the listed candidate. This
uses the existing request programs, not a newly introduced initializer. -/
namespace RequestResetCE
open Steps Steps.Witness
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def before : ContractState :=
  let s := CE4.before.writeContractSlot strat.toNat 218 200
  let s := s.writeContractSlot strat.toNat 211 200
  (Links.writeKey s (.scoped strat.toNat (.mapChain 219 [user.toNat] 0)) 200).writeSlot IdleCDOEpochVariant.epochEndDate.slot 0

abbrev requester : Fin (2 ^ 160) := ⟨9, by decide +kernel⟩

theorem address_index (u : Fin (2 ^ 160)) :
    Core.Address.ofNat u.val = user ↔ u = requester := by
  constructor
  · intro h
    apply Fin.ext
    have hv := congrArg Core.Address.toNat h
    change u.val % (2 ^ 160) = 9 at hv
    rw [Nat.mod_eq_of_lt u.isLt] at hv
    exact hv
  · intro h
    subst u
    decide +kernel

theorem before_receipts : ReceiptAccounting before := by
  have hstrategy : strategyOf before = strat := by decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  have hu : user.toNat = 9 := by decide +kernel
  constructor
  · intro u
    unfold normalReceipt
    rw [hstrategy]
    simp [before, CE4.before, epochDD, epochBase, cdoBase,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, hstrategy, hs, ht, hc, ha, hb, hu]
  · intro e
    unfold instantEpochBucket instantReceipt
    rw [hstrategy]
    simp [before, CE4.before, epochDD, epochBase, cdoBase,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, hstrategy, hs, ht, hc, ha, hb, hu]
  · rw [hstrategy]
    have h218 : before.storageWords (.contractSlot strat.toNat 218) = 200 := by decide +kernel
    rw [h218]
    have hp (u : Fin (2 ^ 160)) :
        before.storageWords (.scoped strat.toNat (.mapChain 219 [(Core.Address.ofNat u.val).toNat] 0)) =
          (if Core.Address.ofNat u.val = user then 200 else 0) := by
      change (if _ then (200 : Uint256) else 0) = _
      have hmod : u.val % Core.Address.modulus = u.val := Nat.mod_eq_of_lt u.isLt
      have he : Core.Address.ofNat u.val = user ↔ u.val = 9 := by
        constructor
        · intro h
          have hv := congrArg Core.Address.toNat h
          change u.val % Core.Address.modulus = 9 at hv
          rwa [hmod] at hv
        · intro h
          apply Core.Address.toNat_injective
          simpa [Core.Address.toNat_ofNat, h, hu] using (show (9 : Nat) % Core.Address.modulus = 9 from by decide +kernel)
      split <;> simp_all [he]
    simp_rw [hp, address_index]
    simp

theorem before_wired : CdoWired strat tok aa bb before :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem before_inv : Inv before := by
  constructor
  · exact ⟨before_wired, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · apply Or.inr; unfold Checkpoint; decide +kernel
  · apply Or.inl; decide +kernel
  · unfold FeeBound; decide +kernel
  · exact before_receipts
  · unfold ReserveBound; decide +kernel

def active := before.enterHop cdo strat

def instant := (IdleCreditVault.requestInstantWithdraw ctx 0 user).run active
def normal := (IdleCreditVault.requestWithdraw ctx 0 user 0).run active
def cdoRequest := (IdleCDOEpochVariant.requestWithdraw ctx 0 aa).run before

theorem all_succeed : okB instant = true ∧ okB normal = true ∧ okB cdoRequest = true := by decide +kernel

def postInstant := before.exitHop (instantRequestState active 0 user) cdo strat
def postNormal := before.exitHop (strategyWithdrawState active 0 user 0 0) cdo strat
def postCdo := requestWithdrawState before strat tok aa 0

theorem all_totals_zero :
    postInstant.storageWords (.contractSlot (strategyOf postInstant).toNat 218) = 0 ∧
    postNormal.storageWords (.contractSlot (strategyOf postNormal).toNat 218) = 0 ∧
    postCdo.storageWords (.contractSlot (strategyOf postCdo).toNat 218) = 0 := by decide +kernel

theorem all_principals_200 :
    postInstant.storageWords (.scoped (strategyOf postInstant).toNat (.mapChain 219 [user.toNat] 0)) = 200 ∧
    postNormal.storageWords (.scoped (strategyOf postNormal).toNat (.mapChain 219 [user.toNat] 0)) = 200 ∧
    postCdo.storageWords (.scoped (strategyOf postCdo).toNat (.mapChain 219 [user.toNat] 0)) = 200 := by decide +kernel

theorem total_ge_user {s : ContractState} (h : ReceiptAccounting s) (u : Fin (2 ^ 160)) :
    (s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [(Core.Address.ofNat u.val).toNat] 0))).val ≤
      (s.storageWords (.contractSlot (strategyOf s).toNat 218)).val := by
  rw [h.apr0]
  exact Finset.single_le_sum
    (s := (Finset.univ : Finset (Fin (2 ^ 160))))
    (f := fun v : Fin (2 ^ 160) =>
      (s.storageWords (.scoped (strategyOf s).toNat
        (.mapChain 219 [(Core.Address.ofNat v.val).toNat] 0))).val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)

theorem ledger_impossible {s : ContractState}
    (hzero : s.storageWords (.contractSlot (strategyOf s).toNat 218) = 0)
    (hprincipal : s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [user.toNat] 0)) = 200) :
    ¬ ReceiptAccounting s := by
  intro h
  have hb := total_ge_user h requester
  change (s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [user.toNat] 0))).val ≤ _ at hb
  rw [hzero, hprincipal] at hb
  change 200 ≤ 0 at hb
  omega

theorem all_summaries_break_ledger :
    ¬ ReceiptAccounting postInstant ∧ ¬ ReceiptAccounting postNormal ∧ ¬ ReceiptAccounting postCdo :=
  ⟨ledger_impossible all_totals_zero.1 all_principals_200.1,
   ledger_impossible all_totals_zero.2.1 all_principals_200.2.1,
   ledger_impossible all_totals_zero.2.2 all_principals_200.2.2⟩

end RequestResetCE

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- An authorized generated strategy request can break the full CDO-view
candidate through the pre-existing lazy recovery reset on a legacy state. -/
theorem strategy_requestInstantWithdraw_can_break_Inv :
    ∃ s t v, Inv s ∧
      Steps.RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      (IdleCreditVault.requestInstantWithdraw Steps.Witness.ctx 0 Steps.Witness.user).run
        (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
      ¬ Inv (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v, t, hrun⟩ := Steps.Witness.ok_of_okB (RequestResetCE.all_succeed.1)
  have href := Steps.pareto_refines Steps.Witness.cdo Steps.Witness.strat Steps.Witness.tok
  have hj := Steps.requestInstantWithdraw_success Steps.Witness.ctx 0 Steps.Witness.user hrun
  have hs : (RequestResetCE.before.exitHop t Steps.Witness.cdo Steps.Witness.strat).storageWords =
      RequestResetCE.postInstant.storageWords := by
    rw [hj]
    rfl
  refine ⟨RequestResetCE.before, t, v, RequestResetCE.before_inv, href, hrun, ?_⟩
  intro ht
  apply RequestResetCE.all_summaries_break_ledger.1
  exact receiptAccounting_of_storage ht.receipts hs.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- An authorized generated strategy request can break the full CDO-view
candidate through the pre-existing lazy recovery reset on a legacy state. -/
theorem strategy_requestWithdraw_can_break_Inv :
    ∃ s t v, Inv s ∧
      Steps.RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      (IdleCreditVault.requestWithdraw Steps.Witness.ctx 0 Steps.Witness.user 0).run
        (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
      ¬ Inv (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v, t, hrun⟩ := Steps.Witness.ok_of_okB (RequestResetCE.all_succeed.2.1)
  have href := Steps.pareto_refines Steps.Witness.cdo Steps.Witness.strat Steps.Witness.tok
  have hj := Steps.strategy_requestWithdraw_success href 0 Steps.Witness.user 0
    (s := RequestResetCE.active) (by decide +kernel) (by decide +kernel) hrun
  have hs : (RequestResetCE.before.exitHop t Steps.Witness.cdo Steps.Witness.strat).storageWords =
      RequestResetCE.postNormal.storageWords := by
    rw [hj]
    rfl
  refine ⟨RequestResetCE.before, t, v, RequestResetCE.before_inv, href, hrun, ?_⟩
  intro ht
  apply RequestResetCE.all_summaries_break_ledger.2.1
  exact receiptAccounting_of_storage ht.receipts hs.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The merged CDO summary transports the same legacy aggregate reset. -/
theorem cdo_requestWithdraw_can_break_Inv :
    ∃ s t v, Inv s ∧
      Steps.RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      s.readAddrSlot Steps.keyringSlot = (0 : Address) ∧
      IdleCDOEpochVariant.requestWithdraw Steps.Witness.ctx 0 Steps.Witness.aa s = .success v t ∧ ¬ Inv t := by
  obtain ⟨v, t, hrun⟩ := Steps.Witness.ok_of_okB RequestResetCE.all_succeed.2.2
  have h := ParetoCreditVault.Audit.Common.Exec.run_success_iff.mp hrun
  have href := Steps.pareto_refines Steps.Witness.cdo Steps.Witness.strat Steps.Witness.tok
  have hkey : RequestResetCE.before.readAddrSlot Steps.keyringSlot = (0 : Address) := by decide +kernel
  have hj := (Steps.cdo_requestWithdraw_success href RequestResetCE.before_wired hkey h).2.2.2.1
  have hs : t.storageWords = RequestResetCE.postCdo.storageWords := hj.sw
  refine ⟨RequestResetCE.before, t, v, RequestResetCE.before_inv, href, hkey, h, ?_⟩
  intro ht
  apply RequestResetCE.all_summaries_break_ledger.2.2
  exact receiptAccounting_of_storage ht.receipts hs.symm

namespace FundingCE
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps.Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def before : ContractState :=
  let s := { Verity.defaultState with thisAddress := strat, sender := cdo }
  let s := s.writeAddrSlot IdleCreditVault.idleCDO.slot cdo
  let s := s.writeAddrSlot IdleCreditVault.underlyingToken.slot tok
  let s := s.writeSlot IdleCreditVault.pendingInstantWithdraws.slot 200
  let s := s.writeMap 210 user 200
  let s := s.writeMapChain 228 [user.toNat, 0] 0 200
  let s := s.writeMapUint 229 0 200
  let s := Links.writeKey s (.scoped tok.toNat (.map 0 cdo)) 200
  Links.writeKey s (.scoped tok.toNat (.map2 1 cdo strat)) 200

def result := (IdleCreditVault.collectInstantWithdrawFunds ctx 100).run before

def after : ContractState := match result with
  | .success _ t => t
  | .revert _ _ => before

theorem succeeds_true : okB result = true := by decide +kernel

theorem succeeds : result = .success () after := by
  obtain ⟨v, t, h⟩ := ok_of_okB succeeds_true
  cases v
  simp [after, h]

theorem pending : after.readSlot 212 = 100 := by decide +kernel

theorem receipt : after.readMapChain 228 [user.toNat, 0] 0 = 200 := by decide +kernel

theorem only_receipt (u : Address) (e : Uint256) :
    after.readMapChain 228 [u.toNat, e.val] 0 = (if u = user ∧ e = 0 then 200 else 0) := by
  have he : e.val = 0 ↔ e = 0 := ⟨fun h => Core.Uint256.ext h, fun h => congrArg Core.Uint256.val h⟩
  change (if _ then (200 : Uint256) else 0) = _
  split <;> simp_all [he]

open scoped BigOperators

noncomputable def wholeUnfundedSum (s : ContractState)
    (P : ContractState → Address → Uint256 → Prop) : Nat := by
  classical
  exact ∑ u : Fin (2 ^ 160), ∑ e : Fin (2 ^ 256),
    if P s (Core.Address.ofNat u.val) (Core.Uint256.ofNat e.val) then
      (s.readMapChain 228 [(Core.Address.ofNat u.val).toNat, e.val] 0).val else 0

/-- Even a predicate inspecting the entire state cannot represent a partially
funded receipt by choosing its whole amount or omitting it. -/
theorem no_whole_unfunded_predicate (P : ContractState → Address → Uint256 → Prop) :
    wholeUnfundedSum after P ≠ (after.readSlot 212).val := by
  classical
  intro he
  have hd : 200 ∣ wholeUnfundedSum after P := by
    unfold wholeUnfundedSum
    apply Finset.dvd_sum
    intro u _
    apply Finset.dvd_sum
    intro e _
    have he : (Core.Uint256.ofNat e.val).val = e.val := Nat.mod_eq_of_lt e.isLt
    rw [← he, only_receipt]
    split
    · split <;> decide +kernel
    · decide +kernel
  rw [he, pending] at hd
  have hn : ¬ (200 ∣ (100 : Nat)) := by decide +kernel
  exact hn hd

end FundingCE

section DeploymentClosure
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- A-TOK-1 for one generated ERC-20 world. The balance sum is in Nat
and ranges over the full address domain. Slots are parameters because the
underlying and strategy token inherit different generated ERC-20 layouts. -/
abbrev TokenConsistency := ParetoCreditVault.Audit.Verity.Source.TokenConsistency

set_option maxRecDepth 8192 in
/-- Each individual balance is covered by total supply under A-TOK-1. -/
theorem tokenConsistency_balance_le_supply {s : ContractState} {token : Address}
    {balancesSlot supplySlot : Nat} (h : TokenConsistency s token balancesSlot supplySlot)
    (u : Fin (2 ^ 160)) :
    (s.storageWords (.scoped token.toNat
      (.map balancesSlot (Core.Address.ofNat u.val)))).val ≤
      (s.storageWords (.contractSlot token.toNat supplySlot)).val := by
  apply le_trans _ h.balances_le_supply
  exact Finset.single_le_sum
    (s := (Finset.univ : Finset (Fin (2 ^ 160))))
    (f := fun v : Fin (2 ^ 160) =>
      (s.storageWords (.scoped token.toNat
        (.map balancesSlot (Core.Address.ofNat v.val)))).val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The original CE-4 pre-state lacks underlying total supply. It cannot
satisfy A-TOK-1 without repairing the witness's token bookkeeping. -/
theorem CE4.before_not_tokenConsistency :
    ¬ TokenConsistency CE4.before Steps.Witness.tok
      Tokens.ERC20._balances.slot Tokens.ERC20._totalSupply.slot := by
  intro h
  have hb := tokenConsistency_balance_le_supply h RequestResetCE.requester
  have hbal : (CE4.before.storageWords (.scoped Steps.Witness.tok.toNat
      (.map Tokens.ERC20._balances.slot
        (Core.Address.ofNat RequestResetCE.requester.val)))).val = 100000000 := by decide +kernel
  have hsupply : (CE4.before.storageWords (.contractSlot Steps.Witness.tok.toNat
      Tokens.ERC20._totalSupply.slot)).val = 0 := by decide +kernel
  rw [hbal, hsupply] at hb
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- A-TOK-1 excludes the ordinary-deposit overflow obstruction of part 2. -/
theorem TokenOverflowCE.before_not_tokenConsistency :
    ¬ TokenConsistency TokenOverflowCE.before Steps.Witness.tok
      Tokens.ERC20._balances.slot Tokens.ERC20._totalSupply.slot := by
  intro h
  have hb := tokenConsistency_balance_le_supply h
    (⟨Steps.Witness.strat.toNat, by decide +kernel⟩ : Fin (2 ^ 160))
  have hbal : (TokenOverflowCE.before.storageWords (.scoped Steps.Witness.tok.toNat
      (.map Tokens.ERC20._balances.slot
        (Core.Address.ofNat Steps.Witness.strat.toNat)))).val = 2 ^ 256 - 1 := by decide +kernel
  have hsupply : (TokenOverflowCE.before.storageWords (.contractSlot Steps.Witness.tok.toNat
      Tokens.ERC20._totalSupply.slot)).val = 0 := by decide +kernel
  rw [hbal, hsupply] at hb
  omega

/-- The deployment recovery flag, set by strategy initialize and never
cleared by any audited entry point. Upgraded legacy proxies with a false
flag are outside A-DEPLOY-1; that scope choice awaits client confirmation. -/
def RecoveryInitialized (s : ContractState) : Prop :=
  s.storageWords (.contractSlot (strategyOf s).toNat
    IdleCreditVault.defaultRecoveryInitialized.slot) ≠ 0

set_option maxRecDepth 8192 in
/-- A token world with one nonzero holder satisfies A-TOK-1 when supply
covers that balance. The domain remains the full address space. -/
theorem tokenConsistency_of_single_balance {s : ContractState} {token : Address}
    {balancesSlot supplySlot : Nat} (holder : Fin (2 ^ 160)) (amount : Nat)
    (hb : ∀ u : Fin (2 ^ 160),
      (s.storageWords (.scoped token.toNat
        (.map balancesSlot (Core.Address.ofNat u.val)))).val =
        if u = holder then amount else 0)
    (hs : amount ≤ (s.storageWords (.contractSlot token.toNat supplySlot)).val) :
    TokenConsistency s token balancesSlot supplySlot := by
  constructor
  · simp_rw [hb]
    simpa using hs
  · exact (s.storageWords (.contractSlot token.toNat supplySlot)).isLt

namespace CE4Deployed
open Steps Steps.Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- CE-4 with coherent underlying supply and the two unlimited approvals
set by the CDO deployment. The strategy's reverse approval remains zero.
The original part-2 state is retained as historical evidence. -/
def before : ContractState :=
  let s := CE4.before.writeContractSlot tok.toNat Tokens.ERC20._totalSupply.slot 100000000
  let s := Links.writeKey s (.scoped tok.toNat (.map2 Tokens.ERC20._allowances.slot cdo strat))
    Tokens.ERC20.MAX_UINT256
  let s := Links.writeKey s (.scoped strat.toNat (.map2 ERC20Upgradeable._allowances.slot cdo strat))
    ERC20Upgradeable.MAX_UINT256
  s.writeContractSlot strat.toNat IdleCreditVault.defaultRecoveryInitialized.slot 1

abbrev cdoIndex : Fin (2 ^ 160) := ⟨7, by decide +kernel⟩

theorem address_cdo_index (u : Fin (2 ^ 160)) :
    Core.Address.ofNat u.val = cdo ↔ u = cdoIndex := by
  constructor
  · intro h
    apply Fin.ext
    have hv := congrArg Core.Address.toNat h
    change u.val % (2 ^ 160) = 7 at hv
    rw [Nat.mod_eq_of_lt u.isLt] at hv
    exact hv
  · intro h
    subst u
    decide +kernel

theorem underlying_consistent :
    TokenConsistency before tok Tokens.ERC20._balances.slot Tokens.ERC20._totalSupply.slot := by
  apply tokenConsistency_of_single_balance RequestResetCE.requester 100000000
  · intro u
    have hi := RequestResetCE.address_index u
    have hv : (100000000 : Uint256).val = 100000000 := by decide +kernel
    have hs : strat.toNat = 3 := by decide +kernel
    have ht : tok.toNat = 4 := by decide +kernel
    have hc : cdo.toNat = 7 := by decide +kernel
    have ha : aa.toNat = 1 := by decide +kernel
    have hbb : bb.toNat = 2 := by decide +kernel
    simp [before, CE4.before, epochDD, epochBase, cdoBase,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, Tokens.ERC20._balances, Tokens.ERC20._totalSupply,
      Tokens.ERC20._allowances, ERC20Upgradeable._allowances, IdleCreditVault.defaultRecoveryInitialized,
      hs, ht, hc, ha, hbb, hi, hv]
  · decide +kernel

theorem strategy_consistent :
    TokenConsistency before strat ERC20Upgradeable._balances.slot ERC20Upgradeable._totalSupply.slot := by
  apply tokenConsistency_of_single_balance cdoIndex 1000000000
  · intro u
    have hi := address_cdo_index u
    have hv : (1000000000 : Uint256).val = 1000000000 := by decide +kernel
    have hs : strat.toNat = 3 := by decide +kernel
    have ht : tok.toNat = 4 := by decide +kernel
    have hc : cdo.toNat = 7 := by decide +kernel
    have ha : aa.toNat = 1 := by decide +kernel
    have hbb : bb.toNat = 2 := by decide +kernel
    simp [before, CE4.before, epochDD, epochBase, cdoBase,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ERC20Upgradeable._balances,
      Tokens.ERC20._allowances, ERC20Upgradeable._allowances, IdleCreditVault.defaultRecoveryInitialized,
      hs, ht, hc, ha, hbb, hi, hv]
  · decide +kernel

theorem before_wired : CdoWired strat tok aa bb before :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem before_deployment : DeploymentWiring before :=
  ⟨before_wired, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem before_checkpoint : Checkpoint before aa priceAASlot lastNAVAASlot := by
  unfold Checkpoint
  decide +kernel

theorem before_recoveryInitialized : RecoveryInitialized before := by
  unfold RecoveryInitialized
  decide +kernel

theorem deployment_allowances :
    before.storageWords (.scoped tok.toNat (.map2 Tokens.ERC20._allowances.slot cdo strat)) =
      Tokens.ERC20.MAX_UINT256 ∧
    before.storageWords (.scoped strat.toNat (.map2 ERC20Upgradeable._allowances.slot cdo strat)) =
      ERC20Upgradeable.MAX_UINT256 ∧
    before.storageWords (.scoped tok.toNat (.map2 Tokens.ERC20._allowances.slot strat cdo)) = 0 := by
  decide +kernel

def succeeds : Bool := okB ((IdleCDOEpochVariant.depositDuringEpoch ctx 1000000 aa).run before)

theorem succeeds_true : succeeds = true := by decide +kernel

theorem summary_violation :
    0 < (Price1Proof.supplyOf (ddState before strat tok aa 1000000) aa).val ∧
    ((ddState before strat tok aa 1000000).readSlot lastNAVAASlot).val * 10 ^ 18 <
      ((ddState before strat tok aa 1000000).readSlot priceAASlot).val *
        (Price1Proof.supplyOf (ddState before strat tok aa 1000000) aa).val := by
  decide +kernel

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hstrategy : strategyOf before = strat := before_wired.strat_eq
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  unfold ReceiptWordsZero
  rw [hstrategy]
  simp [before, CE4.before, epochDD, epochBase, cdoBase, Links.writeKey,
    Links.writeScopedAddr, ContractState.writeContractSlot, ContractState.writeSlot,
    ContractState.writeAddrSlot, ContractState.withStorageWords, Verity.defaultState,
    hs, ht, hc, ha, hb]

theorem before_inv : Inv before := by
  constructor
  · exact before_deployment
  · exact Or.inr before_checkpoint
  · exact Or.inl (by decide +kernel)
  · unfold FeeBound; decide +kernel
  · exact receiptAccounting_of_zero before_receipts_zero (by decide +kernel)
  · unfold ReserveBound; decide +kernel

end CE4Deployed

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- CE-4 survives coherent underlying/strategy token accounting, initialized
recovery, and the exact unlimited approvals set by CDO deployment. -/
theorem depositDuringEpoch_can_break_AP1_with_consistent_tokens :
    ∃ s t v, Inv s ∧
      TokenConsistency s (tokenOf s) Tokens.ERC20._balances.slot Tokens.ERC20._totalSupply.slot ∧
      TokenConsistency s (strategyOf s) ERC20Upgradeable._balances.slot ERC20Upgradeable._totalSupply.slot ∧
      RecoveryInitialized s ∧
      Steps.RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      s.readAddrSlot Steps.keyringSlot = (0 : Address) ∧
      IdleCDOEpochVariant.depositDuringEpoch Steps.Witness.ctx 1000000 Steps.Witness.aa s = .success v t ∧
      0 < (Price1Proof.supplyOf t Steps.Witness.aa).val ∧
      (t.readSlot Steps.lastNAVAASlot).val * 10 ^ 18 <
        (t.readSlot Steps.priceAASlot).val * (Price1Proof.supplyOf t Steps.Witness.aa).val := by
  obtain ⟨v, t, hrun⟩ := Steps.Witness.ok_of_okB CE4Deployed.succeeds_true
  have h := ParetoCreditVault.Audit.Common.Exec.run_success_iff.mp hrun
  have href := Steps.pareto_refines Steps.Witness.cdo Steps.Witness.strat Steps.Witness.tok
  have hkey : CE4Deployed.before.readAddrSlot Steps.keyringSlot = (0 : Address) := by decide +kernel
  have hJ := (Steps.depositDuringEpoch_success href CE4Deployed.before_wired hkey h).2.2.2.2
  refine ⟨CE4Deployed.before, t, v, CE4Deployed.before_inv,
    CE4Deployed.underlying_consistent, CE4Deployed.strategy_consistent,
    CE4Deployed.before_recoveryInitialized, href, hkey, h, ?_, ?_⟩
  · rw [hJ]; exact CE4Deployed.summary_violation.1
  · rw [hJ]; exact CE4Deployed.summary_violation.2

/-- Strategy shares backing currently claimable principal. Historical epoch
buckets 226/228 are excluded: ordinary funded claims leave those words in
storage. Settled interest is excluded because it is paid without burning
shares; the burn basis is normal + instant + post-default + APR0 principal
(open and settled), as in the generated claim paths. -/
def receiptShareBasis (s : ContractState) (u : Address) : Nat :=
  (s.storageWords (.scoped (strategyOf s).toNat (.map 209 u))).val +
  (s.storageWords (.scoped (strategyOf s).toNat (.map 210 u))).val +
  (s.storageWords (.scoped (strategyOf s).toNat (.map 227 u))).val +
  (s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 0))).val +
  (s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 2))).val

/-- No current claim lacks the strategy shares required by its burn path. -/
def NoOrphanReceipts (s : ContractState) : Prop :=
  ∀ u : Address, receiptShareBasis s u ≤
    (s.storageWords (.scoped (strategyOf s).toNat (.map ERC20Upgradeable._balances.slot u))).val

/-- The CDO approves both the underlying and strategy token to the strategy
for MAX_UINT256 during deployment. The strategy does not approve the CDO to
spend its underlying. No depositor's allowance is constrained. -/
structure DeploymentAllowances (s : ContractState) : Prop where
  underlying_to_strategy :
    s.storageWords (.scoped (tokenOf s).toNat
      (.map2 Tokens.ERC20._allowances.slot s.thisAddress (strategyOf s))) = Tokens.ERC20.MAX_UINT256
  shares_to_strategy :
    s.storageWords (.scoped (strategyOf s).toNat
      (.map2 ERC20Upgradeable._allowances.slot s.thisAddress (strategyOf s))) = ERC20Upgradeable.MAX_UINT256
  no_reverse_underlying :
    s.storageWords (.scoped (tokenOf s).toNat
      (.map2 Tokens.ERC20._allowances.slot (strategyOf s) s.thisAddress)) = 0

/-- A-DEPLOY-1: deployment wiring, coherent token worlds, initialized
recovery, and deployed approvals. APR0 accounting and receipt backing are
code invariants in CandidateInv', not deployment assumptions. The configured strategy
CDO gate does not restrict a user's caller address at the CDO. Initialization
is deliberately deferred to its own transcription mission. -/
structure DeployState (s : ContractState) : Prop where
  deployment : DeploymentWiring s
  underlying : TokenConsistency s (tokenOf s)
    Tokens.ERC20._balances.slot Tokens.ERC20._totalSupply.slot
  strategy : TokenConsistency s (strategyOf s)
    ERC20Upgradeable._balances.slot ERC20Upgradeable._totalSupply.slot
  initialized : RecoveryInitialized s
  allowances : DeploymentAllowances s

set_option maxRecDepth 8192 in
theorem noOrphanReceipts_of_zero {s : ContractState} (h : ReceiptWordsZero s) : NoOrphanReceipts s := by
  intro u
  obtain ⟨hn, hi, hp, ha, hs, _⟩ := h.1 u
  unfold receiptShareBasis
  rw [hn, hi, hp, ha, hs]
  change 0 ≤ _
  exact Nat.zero_le _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem CE4Deployed.before_deployState : DeployState CE4Deployed.before := by
  refine ⟨CE4Deployed.before_deployment, CE4Deployed.underlying_consistent,
    CE4Deployed.strategy_consistent, ?_, ?_⟩
  · exact CE4Deployed.before_recoveryInitialized
  · constructor <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem TokenOverflowCE.before_not_deployState : ¬ DeployState TokenOverflowCE.before := by
  intro h
  exact TokenOverflowCE.before_not_tokenConsistency h.underlying

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ReserveCE.before_not_deployState : ¬ DeployState ReserveCE.before := by
  intro h
  have hz := h.allowances.no_reverse_underlying
  have hp : ReserveCE.before.storageWords (.scoped (tokenOf ReserveCE.before).toNat
      (.map2 Tokens.ERC20._allowances.slot (strategyOf ReserveCE.before) ReserveCE.before.thisAddress)) =
      1000000 := by decide +kernel
  rw [hp] at hz
  have hn : (1000000 : Uint256) ≠ 0 := by decide +kernel
  exact hn hz

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem RequestResetCE.before_not_deployState : ¬ DeployState RequestResetCE.before := by
  intro h
  have hz : RequestResetCE.before.storageWords
      (.contractSlot (strategyOf RequestResetCE.before).toNat
        IdleCreditVault.defaultRecoveryInitialized.slot) = 0 := by decide +kernel
  exact h.initialized hz

namespace TerminalStateWitness
open Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- A defaulted CE-4 deployment used as a positive terminal-state witness.
Finalization closing the epoch is expected behavior, not a counterexample. -/
def before : ContractState :=
  (CE4Deployed.before.writeAddrSlot IdleCDOEpochVariant._owner.slot user).writeSlot
    IdleCDOEpochVariant.defaulted.slot 1

def result := (IdleCDOEpochVariant.finalizeDefault ctx 0 (0 : Address)).run before

def after : ContractState := match result with
  | .success _ t => t
  | .revert _ t => t

theorem succeeds_true : okB result = true := by decide +kernel

theorem succeeds : result = .success () after := by
  obtain ⟨v, t, h⟩ := ok_of_okB succeeds_true
  cases v
  simp [after, h]

theorem before_recovery : RecoveryInitialized before := by
  unfold RecoveryInitialized
  decide +kernel

theorem after_initialized_closed :
    after.storageWords (.contractSlot strat.toNat IdleCreditVault.defaultRecoveryInitialized.slot) = 1 ∧
    after.readSlot IdleCDOEpochVariant.epochEndDate.slot = 0 ∧ strategyOf after = strat := by
  decide +kernel

theorem after_recoveryInitialized : RecoveryInitialized after := by
  unfold RecoveryInitialized
  rw [after_initialized_closed.2.2, after_initialized_closed.1]
  decide +kernel

theorem parked_words (a : Nat) (k : StorageKey) :
    before.storageWords (.scoped a k) = CE4Deployed.before.storageWords (.scoped a k) := by
  simp [before, ContractState.writeSlot, ContractState.writeAddrSlot]

theorem before_deployment : DeploymentWiring before := by
  constructor
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem underlying_consistent :
    TokenConsistency before tok Tokens.ERC20._balances.slot Tokens.ERC20._totalSupply.slot := by
  constructor
  · have hSupply : before.storageWords (.contractSlot tok.toNat Tokens.ERC20._totalSupply.slot) =
        CE4Deployed.before.storageWords (.contractSlot tok.toNat Tokens.ERC20._totalSupply.slot) := by decide +kernel
    simpa only [parked_words, hSupply] using CE4Deployed.underlying_consistent.balances_le_supply
  · exact (before.storageWords (.contractSlot tok.toNat Tokens.ERC20._totalSupply.slot)).isLt

theorem strategy_consistent :
    TokenConsistency before strat ERC20Upgradeable._balances.slot ERC20Upgradeable._totalSupply.slot := by
  constructor
  · have hSupply : before.storageWords (.contractSlot strat.toNat ERC20Upgradeable._totalSupply.slot) =
        CE4Deployed.before.storageWords (.contractSlot strat.toNat ERC20Upgradeable._totalSupply.slot) := by decide +kernel
    simpa only [parked_words, hSupply] using CE4Deployed.strategy_consistent.balances_le_supply
  · exact (before.storageWords (.contractSlot strat.toNat ERC20Upgradeable._totalSupply.slot)).isLt

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hn : strategyOf before = strat := by decide +kernel
  have ho : strategyOf CE4Deployed.before = strat := CE4Deployed.before_wired.strat_eq
  simpa only [ReceiptWordsZero, hn, ho, parked_words] using CE4Deployed.before_receipts_zero

theorem before_deployState : DeployState before := by
  refine ⟨before_deployment, underlying_consistent, strategy_consistent, ?_, ?_⟩
  · exact before_recovery
  · constructor <;> decide +kernel

theorem before_inv : Inv before := by
  constructor
  · exact before_deployment
  · right; unfold Checkpoint; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · exact receiptAccounting_of_zero before_receipts_zero (by decide +kernel)
  · unfold ReserveBound; decide +kernel

end TerminalStateWitness

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
/-- CE-4 remains a genuine A-P1 counterexample under A-DEPLOY-1. -/
theorem depositDuringEpoch_can_break_AP1_under_DeployState :
    ∃ s t v, DeployState s ∧ Inv s ∧
      Steps.RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
      s.readAddrSlot Steps.keyringSlot = (0 : Address) ∧
      IdleCDOEpochVariant.depositDuringEpoch Steps.Witness.ctx 1000000 Steps.Witness.aa s = .success v t ∧
      0 < (Price1Proof.supplyOf t Steps.Witness.aa).val ∧
      (t.readSlot Steps.lastNAVAASlot).val * 10 ^ 18 <
        (t.readSlot Steps.priceAASlot).val * (Price1Proof.supplyOf t Steps.Witness.aa).val := by
  obtain ⟨v, t, hrun⟩ := Steps.Witness.ok_of_okB CE4Deployed.succeeds_true
  have h := ParetoCreditVault.Audit.Common.Exec.run_success_iff.mp hrun
  have href := Steps.pareto_refines Steps.Witness.cdo Steps.Witness.strat Steps.Witness.tok
  have hkey : CE4Deployed.before.readAddrSlot Steps.keyringSlot = (0 : Address) := by decide +kernel
  have hJ := (Steps.depositDuringEpoch_success href CE4Deployed.before_wired hkey h).2.2.2.2
  refine ⟨CE4Deployed.before, t, v, CE4Deployed.before_deployState, CE4Deployed.before_inv,
    href, hkey, h, ?_, ?_⟩
  · rw [hJ]; exact CE4Deployed.summary_violation.1
  · rw [hJ]; exact CE4Deployed.summary_violation.2

/-- Per-user APR0 principal in the current strategy epoch. Older principal
remains in 219 until lazy settlement; it is not part of the open bucket. -/
def openAPR0Principal (s : ContractState) (u : Address) : Nat :=
  if s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 1)) =
      s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.epochNumber.slot)
  then (s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 0))).val
  else 0

def OpenAPR0Accounting (s : ContractState) : Prop :=
  (s.storageWords (.contractSlot (strategyOf s).toNat IdleCreditVault.apr0TotalPrincipal.slot)).val =
    ∑ u : Fin (2 ^ 160), openAPR0Principal s (Core.Address.ofNat u.val)

/-- Revised code invariant, separate from deployment assumptions. The
instant field is an epoch-bucket identity, not a selection of whole unfunded
receipts. Pending-funding identities and their preservation remain separate
closure obligations while the transition lemmas are assembled. -/
structure InvBeforeRepair (s : ContractState) : Prop where
  aa : EmptyOrCheckpoint s (aaOf s) IdleCDOEpochVariant.priceAA.slot IdleCDOEpochVariant.lastNAVAA.slot
  bb : EmptyOrCheckpoint s (bbOf s) IdleCDOEpochVariant.priceBB.slot IdleCDOEpochVariant.lastNAVBB.slot
  fee : FeeBound s
  apr0 : OpenAPR0Accounting s
  no_orphans : NoOrphanReceipts s
  instant_epochs : ∀ e : Uint256,
    (s.storageWords (.scoped (strategyOf s).toNat (.mapUint 229 e))).val = instantEpochBucket s e
  reserve : ReserveBound s

/-- The CDO never receives any burn-backed receipt in the source call graph. -/
def CdoNoReceipts (s : ContractState) : Prop := receiptShareBasis s s.thisAddress = 0

structure CandidateInv' (s : ContractState) : Prop extends InvBeforeRepair s where
  cdo_no_receipts : CdoNoReceipts s

def CandidateInvD (s : ContractState) : Prop := DeployState s ∧ CandidateInv' s

/-- Historical predicate retained solely to label the unreachable alias witness. -/
def CandidateInvDBeforeRepair (s : ContractState) : Prop := DeployState s ∧ InvBeforeRepair s

set_option maxRecDepth 8192 in
theorem cdoNoReceipts_of_zero {s : ContractState} (h : ReceiptWordsZero s) : CdoNoReceipts s := by
  obtain ⟨hn, hi, hp, ha, hs, _⟩ := h.1 s.thisAddress
  unfold CdoNoReceipts receiptShareBasis
  rw [hn, hi, hp, ha, hs]
  rfl

set_option maxRecDepth 8192 in
theorem openAPR0Accounting_of_zero {s : ContractState} (h : ReceiptWordsZero s)
    (ht : s.storageWords (.contractSlot (strategyOf s).toNat 218) = 0) : OpenAPR0Accounting s := by
  have hp (u : Address) := (h.1 u).2.2.2.1
  unfold OpenAPR0Accounting openAPR0Principal
  simp only [IdleCreditVault.apr0TotalPrincipal, ht, hp]
  simp

/-- M4-5(i): source APR0 stamps are current or older; clearing principal
also clears the stamp. Words are compared as natural numbers. -/
def APR0StampRange (s : ContractState) : Prop := ∀ u : Address,
  (s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 1))).val ≤
    (s.storageWords (.contractSlot (strategyOf s).toNat 216)).val ∧
  (s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 0)) = 0 →
    s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 1)) = 0)

/-- M4-5(ii): default preparation may clear the aggregate without advancing
its epoch. The surviving open user principal bounds the default aggregate. -/
def PhaseAPR0Accounting (s : ContractState) : Prop :=
  (s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 → OpenAPR0Accounting s) ∧
  (s.readSlot IdleCDOEpochVariant.defaulted.slot ≠ 0 →
    (s.storageWords (.contractSlot (strategyOf s).toNat 218)).val ≤
      ∑ u : Fin (2 ^ 160), openAPR0Principal s (Core.Address.ofNat u.val))

/-- M4-5(iii): successful non-default closure clears the aggregate and
advances the strategy epoch, leaving no current-epoch principal. -/
def ClosedPoolAPR0 (s : ContractState) : Prop :=
  s.readSlot IdleCDOEpochVariant.epochEndDate.slot = 0 →
  s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 →
  s.storageWords (.contractSlot (strategyOf s).toNat 218) = 0 ∧
    (∑ u : Fin (2 ^ 160), openAPR0Principal s (Core.Address.ofNat u.val)) = 0

/-- M4-5(iv): cash already collected for the current instant bucket remains
backed while that bucket has pending funding. The full funded-unclaimed cash
ledger is a separate RECOVERY-1/LOSS-1 obligation. -/
def CollectedInstantReserveBacking (s : ContractState) : Prop :=
  let pending := (s.storageWords (.contractSlot (strategyOf s).toNat 212)).val
  let bucket := (s.storageWords (.scoped (strategyOf s).toNat
    (.mapUint 229 (s.storageWords (.contractSlot (strategyOf s).toNat 216))))).val
  pending ≠ 0 → pending ≤ bucket ∧
    (s.storageWords (.contractSlot (strategyOf s).toNat 222)).val + (bucket - pending) ≤
      (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val

/-- A stronger pre-default identity entails both phase arms. -/
theorem phaseAPR0Accounting_of_identity {s : ContractState} (h : OpenAPR0Accounting s) :
    PhaseAPR0Accounting s := by
  constructor
  · intro _; exact h
  · intro _; exact le_of_eq h

/-- Zero receipt principal establishes the closed-pool clause regardless of
which epoch the fresh strategy observes. -/
theorem closedPoolAPR0_of_zero {s : ContractState} (hr : ReceiptWordsZero s)
    (ht : s.storageWords (.contractSlot (strategyOf s).toNat 218) = 0) :
    ClosedPoolAPR0 s := by
  intro _ _
  refine ⟨ht, ?_⟩
  have h := openAPR0Accounting_of_zero hr ht
  rw [OpenAPR0Accounting, IdleCreditVault.apr0TotalPrincipal, ht] at h
  exact h.symm

/-- Zero stamps establish both stamp-range arms without any epoch premise. -/
theorem apr0StampRange_of_zero_stamps {s : ContractState}
    (hz : ∀ u : Address,
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 1)) = 0) :
    APR0StampRange s := by
  intro u
  rw [hz u]
  exact ⟨Nat.zero_le _, fun _ => rfl⟩

/-- A fresh strategy has no pending instant funding. -/
theorem collectedInstantReserveBacking_of_zero_pending {s : ContractState}
    (hz : s.storageWords (.contractSlot (strategyOf s).toNat 212) = 0) :
    CollectedInstantReserveBacking s := by
  simp [CollectedInstantReserveBacking, hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem CE4Deployed.before_inv' : CandidateInv' CE4Deployed.before := by
  refine ⟨?_, cdoNoReceipts_of_zero CE4Deployed.before_receipts_zero⟩
  exact ⟨CE4Deployed.before_inv.aa, CE4Deployed.before_inv.bb, CE4Deployed.before_inv.fee,
    openAPR0Accounting_of_zero CE4Deployed.before_receipts_zero (by decide +kernel),
    noOrphanReceipts_of_zero CE4Deployed.before_receipts_zero,
    CE4Deployed.before_inv.receipts.instant, CE4Deployed.before_inv.reserve⟩

theorem CE4Deployed.before_CandidateInvD : CandidateInvD CE4Deployed.before :=
  ⟨CE4Deployed.before_deployState, CE4Deployed.before_inv'⟩

/-- Kernel-backed non-vacuity of the current CandidateInvD candidate, including
the full-domain token sums and revised APR0 sum. Pending-funding identities
and complete entry-point preservation are still proof obligations. -/
theorem invD_nonvacuous : ∃ s : ContractState, CandidateInvD s :=
  ⟨CE4Deployed.before, CE4Deployed.before_CandidateInvD⟩

/-- Transport the initialized flag together with the strategy address. -/
theorem recoveryInitialized_of_keep {s t : ContractState}
    (hi : RecoveryInitialized s) (hs : strategyOf t = strategyOf s)
    (hf : t.storageWords (.contractSlot (strategyOf s).toNat 231) =
      s.storageWords (.contractSlot (strategyOf s).toNat 231)) : RecoveryInitialized t := by
  unfold RecoveryInitialized at *
  simp only [IdleCreditVault.defaultRecoveryInitialized] at *
  rw [hs, hf]
  exact hi

/-- The recovery flag key is outside all deposit write sets. -/
theorem recoveryKey_deposit_frame {s : ContractState} {strat tok tr : Address}
    (hne : s.thisAddress ≠ strat) :
    ¬ Steps.OwnAlias s.thisAddress.toNat (.contractSlot strat.toNat 231) ∧
    Steps.WfKey (.contractSlot strat.toNat 231) ∧
    ¬ Steps.DepositW s strat tok tr (.contractSlot strat.toNat 231) ∧
    ¬ Steps.EpochDepositW s strat tok tr (.contractSlot strat.toNat 231) ∧
    ¬ Steps.DdW s strat tok tr (.contractSlot strat.toNat 231) := by
  have hn := Steps.natne hne
  simp [Steps.OwnAlias, Steps.WfKey, Steps.DepositW, Steps.EpochDepositW,
    Steps.DdW, Steps.DdW1, Steps.AccW, Steps.SkimW, hne.symm]

/-- Universal flag preservation by CreditVault depositAA. -/
theorem depositAA_preserves_recoveryInitialized {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256}
    (hi : DeployState s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOCreditVault.depositAA ctx amount s = .success v t) : RecoveryInitialized t := by
  have hj := (Steps.depositAA_success href hi.deployment.cdo h).2
  have hk := (depositState_keep amount hi.deployment.cdo hi.deployment.cdo.ne_aa).of_jrnl hj
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr 212) trivial)
  have hf := recoveryKey_deposit_frame (tok := tokenOf s) (tr := aaOf s) hi.deployment.cdo.ne_strat
  exact recoveryInitialized_of_keep hi.initialized hs
    (Steps.depositAA_frame href hi.deployment.cdo h _ hf.1 hf.2.1 hf.2.2.1)

/-- Universal flag preservation by CreditVault depositBB. -/
theorem depositBB_preserves_recoveryInitialized {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256}
    (hi : DeployState s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOCreditVault.depositBB ctx amount s = .success v t) : RecoveryInitialized t := by
  have hj := (Steps.depositBB_success href hi.deployment.cdo h).2.2
  have hk := (depositState_keep amount hi.deployment.cdo hi.deployment.cdo.ne_bb).of_jrnl hj
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr 212) trivial)
  have hf := recoveryKey_deposit_frame (tok := tokenOf s) (tr := bbOf s) hi.deployment.cdo.ne_strat
  exact recoveryInitialized_of_keep hi.initialized hs
    (Steps.depositBB_frame href hi.deployment.cdo h _ hf.1 hf.2.1 hf.2.2.1)

/-- Universal flag preservation by EpochVariant depositAA (A-M3a-1). -/
theorem epochDepositAA_preserves_recoveryInitialized {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256}
    (hi : DeployState s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot Steps.keyringSlot = (0 : Address))
    (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) : RecoveryInitialized t := by
  have hj := (Steps.epochDepositAA_success href hi.deployment.cdo hkey h).2.2
  have hk := (epochDepositState_keep amount hi.deployment.cdo hi.deployment.cdo.ne_aa).of_jrnl hj
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr 212) trivial)
  have hf := recoveryKey_deposit_frame (tok := tokenOf s) (tr := aaOf s) hi.deployment.cdo.ne_strat
  exact recoveryInitialized_of_keep hi.initialized hs
    (Steps.epochDepositAA_frame href hi.deployment.cdo hkey h _ hf.1 hf.2.1 hf.2.2.2.1)

/-- Universal flag preservation by EpochVariant depositBB (A-M3a-1). -/
theorem epochDepositBB_preserves_recoveryInitialized {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256}
    (hi : DeployState s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot Steps.keyringSlot = (0 : Address))
    (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) : RecoveryInitialized t := by
  have hj := (Steps.epochDepositBB_success href hi.deployment.cdo hkey h).2.2.2
  have hk := (epochDepositState_keep amount hi.deployment.cdo hi.deployment.cdo.ne_bb).of_jrnl hj
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr 212) trivial)
  have hf := recoveryKey_deposit_frame (tok := tokenOf s) (tr := bbOf s) hi.deployment.cdo.ne_strat
  exact recoveryInitialized_of_keep hi.initialized hs
    (Steps.epochDepositBB_frame href hi.deployment.cdo hkey h _ hf.1 hf.2.1 hf.2.2.2.1)

/-- Universal flag preservation by depositDuringEpoch (A-M3a-1). -/
theorem depositDuringEpoch_preserves_recoveryInitialized {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256} {tr : Address}
    (hi : DeployState s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot Steps.keyringSlot = (0 : Address))
    (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) : RecoveryInitialized t := by
  obtain ⟨htr, -, -, -, hj⟩ := Steps.depositDuringEpoch_success href hi.deployment.cdo hkey h
  have hne : s.thisAddress ≠ tr := by
    rcases htr with e | e
    · rw [e]; exact hi.deployment.cdo.ne_aa
    · rw [e]; exact hi.deployment.cdo.ne_bb
  have hk := (ddState_keep amount hi.deployment.cdo hne).of_jrnl hj
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr 212) trivial)
  have hf := recoveryKey_deposit_frame (tok := tokenOf s) (tr := tr) hi.deployment.cdo.ne_strat
  exact recoveryInitialized_of_keep hi.initialized hs
    (Steps.depositDuringEpoch_frame href hi.deployment.cdo hkey h _ hf.1 hf.2.1 hf.2.2.2.2)

/-- Initialized request summaries take the identity initialization branch. -/
theorem requestInitializedState_eq_self {s : ContractState} (hi : s.readSlot 231 ≠ 0) :
    Steps.requestInitializedState s = s := by
  simp [Steps.requestInitializedState, hi]

/-- Two named holders, summed over the complete address domain. -/
theorem tokenConsistency_of_two_balances {s : ContractState} {token : Address}
    {balancesSlot supplySlot : Nat} (first second : Fin (2 ^ 160)) (a b : Nat)
    (hb : ∀ u : Fin (2 ^ 160),
      (s.storageWords (.scoped token.toNat
        (.map balancesSlot (Core.Address.ofNat u.val)))).val =
        (if u = first then a else 0) + (if u = second then b else 0))
    (hs : a + b ≤ (s.storageWords (.contractSlot token.toNat supplySlot)).val) :
    TokenConsistency s token balancesSlot supplySlot := by
  constructor
  · simp_rw [hb]
    simpa [Finset.sum_add_distrib] using hs
  · exact (s.storageWords (.contractSlot token.toNat supplySlot)).isLt

namespace LegacyReset
open Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- The reviewer's coherent legacy reset state: principal and pending 200,
backed by 200 user strategy shares; both token worlds conserve supply.
Only the recovery flag differs from initialized deployment scope. -/
def before : ContractState :=
  let s := CE4Deployed.before.writeContractSlot strat.toNat 231 0
  let s := s.writeContractSlot strat.toNat 218 200
  let s := s.writeContractSlot strat.toNat 211 200
  let s := Links.writeKey s (.scoped strat.toNat (.mapChain 219 [user.toNat] 0)) 200
  let s := Links.writeKey s (.scoped strat.toNat (.map 101 user)) 200
  let s := Links.writeKey s (.scoped strat.toNat (.map 101 cdo)) 999999800
  s.writeSlot IdleCDOEpochVariant.epochEndDate.slot 0

def result := (IdleCDOEpochVariant.requestWithdraw ctx 0 aa).run before

def after : ContractState := match result with
  | .success _ t => t
  | .revert _ t => t

theorem succeeds_true : okB result = true := by decide +kernel

theorem succeeds : ∃ v, result = .success v after := by
  obtain ⟨v, t, h⟩ := ok_of_okB succeeds_true
  exact ⟨v, by simp [after, h]⟩

theorem reset_observations :
    before.storageWords (.contractSlot strat.toNat 218) = 200 ∧
    before.storageWords (.contractSlot strat.toNat 211) = 200 ∧
    before.storageWords (.scoped strat.toNat (.mapChain 219 [user.toNat] 0)) = 200 ∧
    before.storageWords (.scoped strat.toNat (.map 101 user)) = 200 ∧
    before.readSlot IdleCDOEpochVariant.epochEndDate.slot = 0 ∧
    after.storageWords (.contractSlot strat.toNat 218) = 0 ∧
    after.storageWords (.scoped strat.toNat (.mapChain 219 [user.toNat] 0)) = 200 := by
  decide +kernel

theorem before_deployment : DeploymentWiring before := by
  constructor
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem before_allowances : DeploymentAllowances before := by
  constructor <;> decide +kernel

theorem underlying_words (k : StorageKey) :
    before.storageWords (.scoped tok.toNat k) = CE4Deployed.before.storageWords (.scoped tok.toNat k) := by
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  simp [before, Links.writeKey, ContractState.writeContractSlot, ContractState.writeSlot, hs, ht]

theorem underlying_consistent :
    TokenConsistency before tok Tokens.ERC20._balances.slot Tokens.ERC20._totalSupply.slot := by
  constructor
  · have hp : before.storageWords (.contractSlot tok.toNat 2) =
        CE4Deployed.before.storageWords (.contractSlot tok.toNat 2) := by decide +kernel
    simpa only [underlying_words, Tokens.ERC20._totalSupply, hp] using
      CE4Deployed.underlying_consistent.balances_le_supply
  · exact (before.storageWords (.contractSlot tok.toNat Tokens.ERC20._totalSupply.slot)).isLt

theorem strategy_consistent :
    TokenConsistency before strat ERC20Upgradeable._balances.slot ERC20Upgradeable._totalSupply.slot := by
  apply tokenConsistency_of_two_balances CE4Deployed.cdoIndex RequestResetCE.requester 999999800 200
  · intro u
    have hfirst := CE4Deployed.address_cdo_index u
    have hsecond := RequestResetCE.address_index u
    have hs : strat.toNat = 3 := by decide +kernel
    have ht : tok.toNat = 4 := by decide +kernel
    have hc : cdo.toNat = 7 := by decide +kernel
    have ha : aa.toNat = 1 := by decide +kernel
    have hbb : bb.toNat = 2 := by decide +kernel
    by_cases hf : u = CE4Deployed.cdoIndex
    · subst u; decide +kernel
    · by_cases hu : u = RequestResetCE.requester
      · subst u; decide +kernel
      · simp [before, CE4Deployed.before, CE4.before, epochDD, epochBase, cdoBase,
          Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
          ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
          Verity.defaultState, ERC20Upgradeable._balances, hfirst, hsecond, hf, hu,
          hs, ht, hc, ha, hbb]
  · decide +kernel

theorem before_no_orphans : NoOrphanReceipts before := by
  intro u
  have hstrategy : strategyOf before = strat := by decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hbb : bb.toNat = 2 := by decide +kernel
  have hu : user.toNat = 9 := by decide +kernel
  unfold receiptShareBasis
  rw [hstrategy]
  by_cases huser : u = user
  · subst u; decide +kernel
  · have hnu : u.toNat ≠ 9 := by
      intro he
      exact huser (Core.Address.toNat_injective _ _ (he.trans hu.symm))
    simp [before, CE4Deployed.before, CE4.before, epochDD, epochBase, cdoBase,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, hs, ht, hc, ha, hbb, hu, hnu, huser]

theorem before_not_deployState : ¬ DeployState before := by
  intro hi
  have hz : before.storageWords (.contractSlot (strategyOf before).toNat
      IdleCreditVault.defaultRecoveryInitialized.slot) = 0 := by decide +kernel
  exact hi.initialized hz

/-- Every other A-DEPLOY-1 component and the receipt backing condition hold;
the initialized flag alone excludes this coherent reset class. -/
theorem excluded_only_by_flag :
    DeploymentWiring before ∧
    TokenConsistency before (tokenOf before) Tokens.ERC20._balances.slot Tokens.ERC20._totalSupply.slot ∧
    TokenConsistency before (strategyOf before) ERC20Upgradeable._balances.slot ERC20Upgradeable._totalSupply.slot ∧
    DeploymentAllowances before ∧ NoOrphanReceipts before ∧ ¬ RecoveryInitialized before := by
  refine ⟨before_deployment, underlying_consistent, strategy_consistent,
    before_allowances, before_no_orphans, ?_⟩
  unfold RecoveryInitialized
  have hz : before.storageWords (.contractSlot (strategyOf before).toNat
      IdleCreditVault.defaultRecoveryInitialized.slot) = 0 := by decide +kernel
  exact fun h => h hz

end LegacyReset

/-- Lazy initialization leaves a nonzero recovery flag on every path. -/
theorem requestInitializedState_flag (s : ContractState) :
    (Steps.requestInitializedState s).readSlot 231 ≠ 0 := by
  unfold Steps.requestInitializedState
  split
  · simpa using ‹(s.readSlot 231 != 0) = true›
  · split <;> simpa [ContractState.readSlot, ContractState.storage, ContractState.writeSlot] using
      (show (1 : Uint256) ≠ 0 from by decide +kernel)

/-- The instant-request tail never clears the initialized flag. -/
theorem instantRequestState_flag (s : ContractState) (amount : Uint256) (user : Address) :
    (Steps.instantRequestState s amount user).readSlot 231 ≠ 0 := by
  simpa [Steps.instantRequestState, ParetoCreditVault.Audit.Common.Exec.mapState, ContractState.readSlot,
    ContractState.storage, ContractState.writeSlot, ContractState.writeMap,
    ContractState.writeMapChain, ContractState.writeMapUint] using requestInitializedState_flag s

theorem apr0SettledState_flag_eq (s : ContractState) (user : Address) :
    (Steps.apr0SettledState s user).readSlot 231 = s.readSlot 231 := by
  unfold Steps.apr0SettledState
  dsimp only
  split_ifs <;> rfl

theorem apr0RequestState_flag_eq (s : ContractState) (amount : Uint256) (user : Address) :
    (Steps.apr0RequestState s amount user).readSlot 231 = s.readSlot 231 := by
  unfold Steps.apr0RequestState
  dsimp only
  rw [ContractState.readSlot_writeSlot_other _ (by decide)]
  split_ifs <;> simpa using apr0SettledState_flag_eq s user

theorem normalWithdrawState_flag_eq (s : ContractState) (amount : Uint256) (user : Address)
    (principal endDate : Uint256) :
    (Steps.normalWithdrawState s amount user principal endDate).readSlot 231 = s.readSlot 231 := by
  unfold Steps.normalWithdrawState
  dsimp only
  split_ifs
  all_goals try simp only [apr0RequestState_flag_eq, ParetoCreditVault.Audit.Common.Exec.mapState_readSlot]
  all_goals try unfold Steps.strategyMoveState
  all_goals try simp only [ParetoCreditVault.Audit.Common.Exec.mapState_readSlot]
  all_goals try rw [ContractState.readSlot_writeSlot_other _ (by decide)]
  all_goals rfl

/-- All branches of the normal-request tail retain initialized recovery. -/
theorem strategyWithdrawState_flag (s : ContractState) (amount : Uint256) (user : Address)
    (principal endDate : Uint256) :
    (Steps.strategyWithdrawState s amount user principal endDate).readSlot 231 ≠ 0 := by
  have hf := requestInitializedState_flag s
  unfold Steps.strategyWithdrawState
  dsimp only
  split
  · exact hf
  · split
    · simpa [Steps.strategyMoveState, ParetoCreditVault.Audit.Common.Exec.mapState,
        ContractState.readSlot, ContractState.storage, ContractState.writeSlot,
        ContractState.writeMap] using hf
    · rw [normalWithdrawState_flag_eq]
      exact hf

/-- Universally quantified flag preservation by the generated strategy
instant request. The state is in active strategy coordinates. -/
theorem requestInstantWithdraw_preserves_initialized (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) (user : Address) {s t : ContractState} {v : Unit}
    (h : (IdleCreditVault.requestInstantWithdraw ctx amount user).run s = .success v t) :
    t.readSlot 231 ≠ 0 := by
  rw [Steps.requestInstantWithdraw_success ctx amount user h]
  exact instantRequestState_flag s amount user

/-- Universally quantified flag preservation by the generated normal
strategy request, with its actual observation; no oracle premise added. -/
theorem strategy_requestWithdraw_preserves_initialized (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) (user : Address) (principal : Uint256)
    {s t : ContractState} {v : Unit}
    (h : (IdleCreditVault.requestWithdraw ctx amount user principal).run s = .success v t) :
    t.readSlot 231 ≠ 0 := by
  obtain ⟨_, endDate, _, hj⟩ := Steps.strategy_requestWithdraw_execution ctx amount user principal h
  rw [hj]
  exact strategyWithdrawState_flag s amount user principal endDate

/-- Commit a request's nonzero flag from active strategy coordinates. -/
theorem requestHop_initialized {s : ContractState} {strat : Address}
    (f : ContractState → ContractState) (hf : ∀ u, (f u).readSlot 231 ≠ 0) :
    (Steps.hopEffect s strat f).storageWords (.contractSlot strat.toNat 231) ≠ 0 := by
  unfold Steps.hopEffect
  simp only [Steps.withJ_storageWords]
  rw [Steps.exit_sw s (f (s.enterHop s.thisAddress strat)) s.thisAddress strat
    (.contractSlot strat.toNat 231) trivial]
  simpa [Steps.toInner, ContractState.readSlot, ContractState.storage] using
    hf (s.enterHop s.thisAddress strat)

/-- The post-request tranche burn and split update preserve the flag key. -/
theorem withdrawOps_initialized {s : ContractState} {strat tr : Address} (amount und : Uint256)
    (hne : s.thisAddress ≠ strat)
    (hi : s.storageWords (.contractSlot strat.toNat 231) ≠ 0) :
    (Steps.withdrawOpsState s tr amount und).storageWords (.contractSlot strat.toNat 231) ≠ 0 := by
  rw [Steps.withdrawOps_frame s tr amount und (.contractSlot strat.toNat 231)
    (by simpa [Steps.OwnAlias] using hne.symm) (by simp [Steps.WfKey])
    (by simp)]
  exact hi

/-- Both CDO request tails preserve recovery initialization. -/
theorem requestWithdrawState_initialized {s : ContractState} {strat tok aa bb tr : Address}
    (amount : Uint256) (hw : Steps.CdoWired strat tok aa bb s) :
    (Steps.requestWithdrawState s strat tok tr amount).storageWords (.contractSlot strat.toNat 231) ≠ 0 := by
  have hk := Steps.epochPrelude_keep hw
  unfold Steps.requestWithdrawState
  dsimp only
  split
  · unfold Steps.reqInstantState
    apply withdrawOps_initialized
    · simpa only [Steps.hopEffect_thisAddress, hk.this_eq] using hw.ne_strat
    · apply requestHop_initialized
      intro u
      exact instantRequestState_flag u _ _
  · unfold Steps.reqNormalState
    apply withdrawOps_initialized
    · simpa only [Steps.hopEffect_thisAddress, Steps.reqPreState_thisAddress, hk.this_eq] using hw.ne_strat
    · apply requestHop_initialized
      intro u
      exact strategyWithdrawState_flag u _ _ _ _

set_option maxHeartbeats 4000000 in
/-- Universal recovery-flag preservation by CDO requestWithdraw. A-M3a-1
and G28 are the same restrictions as the merged generated-success summary. -/
theorem cdo_requestWithdraw_preserves_recoveryInitialized {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256} {tr : Address}
    (hi : DeployState s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot Steps.keyringSlot = (0 : Address))
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : RecoveryInitialized t := by
  have hj := (Steps.cdo_requestWithdraw_success href hi.deployment.cdo hkey h).2.2.2.1
  have hs : strategyOf t = strategyOf s := congrArg wordToAddress
    (Steps.cdo_requestWithdraw_frame href hi.deployment.cdo hkey h (.addr 212)
      (by simp [Steps.OwnAlias]) (by simp [Steps.WfKey])
      (by simp [Steps.RequestW, Steps.AccW, Steps.SkimW, Steps.BurnW, Steps.StratReqW]))
  unfold RecoveryInitialized
  rw [hs]
  simp only [IdleCreditVault.defaultRecoveryInitialized]
  rw [hj]
  change (Steps.requestWithdrawState s (strategyOf s) (tokenOf s) tr amount).storageWords
    (.contractSlot (strategyOf s).toNat 231) ≠ 0
  exact requestWithdrawState_initialized amount hi.deployment.cdo

namespace LegacyReset
open Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem before_open_principal (u : Fin (2 ^ 160)) :
    openAPR0Principal before (Core.Address.ofNat u.val) =
      if u = RequestResetCE.requester then 200 else 0 := by
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hbb : bb.toNat = 2 := by decide +kernel
  have hu : user.toNat = 9 := by decide +kernel
  have hstrategy : strategyOf before = strat := by decide +kernel
  have hi := RequestResetCE.address_index u
  have hmod : u.val % Core.Address.modulus = u.val := Nat.mod_eq_of_lt u.isLt
  have he : (Core.Address.ofNat u.val).toNat = user.toNat ↔ u = RequestResetCE.requester := by
    constructor
    · intro h
      exact hi.mp (Core.Address.toNat_injective _ _ h)
    · intro h
      exact congrArg Core.Address.toNat (hi.mpr h)
  unfold openAPR0Principal
  rw [hstrategy]
  by_cases huser : u = RequestResetCE.requester
  · subst u; decide +kernel
  · have hnu : u.val ≠ 9 := by
      intro hv
      apply huser
      apply Fin.ext
      exact hv
    simp [before, CE4Deployed.before, CE4.before, epochDD, epochBase, cdoBase,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, IdleCreditVault.epochNumber, IdleCreditVault.defaultRecoveryInitialized,
      IdleCreditVault.unscaledApr, IdleCreditVault.lastApr, hs, ht, hc, ha, hbb, hu,
      Core.Address.toNat_ofNat, hmod, hnu, huser]

theorem before_apr0 : OpenAPR0Accounting before := by
  unfold OpenAPR0Accounting
  have ht : before.storageWords (.contractSlot (strategyOf before).toNat
      IdleCreditVault.apr0TotalPrincipal.slot) = 200 := by decide +kernel
  rw [ht]
  simp_rw [before_open_principal]
  simp
  decide +kernel

/-- The corrected open-bucket identity holds before the legacy call;
coherent APR0 accounting is not what excludes the reset state. -/
theorem before_invBeforeRepair : InvBeforeRepair before := by
  refine ⟨?_, ?_, ?_, before_apr0, before_no_orphans, ?_, ?_⟩
  · right; unfold Checkpoint; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · intro e
    have hs : strat.toNat = 3 := by decide +kernel
    have ht : tok.toNat = 4 := by decide +kernel
    have hc : cdo.toNat = 7 := by decide +kernel
    have ha : aa.toNat = 1 := by decide +kernel
    have hb : bb.toNat = 2 := by decide +kernel
    have hstrategy : strategyOf before = strat := by decide +kernel
    unfold instantEpochBucket instantReceipt
    rw [hstrategy]
    simp [before, CE4Deployed.before, CE4.before, epochDD, epochBase, cdoBase,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, hs, ht, hc, ha, hb]
  · unfold ReserveBound; decide +kernel


theorem before_inv' : CandidateInv' before := by
  refine ⟨before_invBeforeRepair, ?_⟩
  unfold CdoNoReceipts receiptShareBasis
  decide +kernel

end LegacyReset

/-- A normal generated claim preserves the initialized recovery word. -/
theorem claimWithdrawRequest_preserves_initialized {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {amount : Uint256}
    (hi : s.readSlot 231 ≠ 0)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) :
    t.readSlot 231 ≠ 0 := by
  have he := Steps.claimWithdrawRequest_frame hSU h (.slot 231) (Or.inl rfl)
    (by simp [Steps.FundedKey]) (by simp [Steps.PostDefaultKey])
    (fun e => by simp [Steps.DefaultedKey]) (fun e => by simp [Steps.LossAdjustedKey])
  change t.storageWords (.slot 231) ≠ 0
  rw [he]
  exact hi

/-- A generated instant claim preserves the initialized recovery word. -/
theorem claimInstantWithdrawRequest_preserves_initialized {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user : Address} {v : Unit}
    (hi : s.readSlot 231 ≠ 0)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = .success v t) :
    t.readSlot 231 ≠ 0 := by
  have he := Steps.claimInstantWithdrawRequest_frame hSU h (.slot 231) (Or.inl rfl)
    (fun e => by simp [Steps.DefaultInstantKey])
  change t.storageWords (.slot 231) ≠ 0
  rw [he]
  exact hi

/-- Recovery initialization in M3c has a nonzero flag in every successful
branch, including migration of legacy state. -/
theorem recoveryInitializedWords_flag (s : ContractState) :
    Steps.recoveryInitializedWords s (.slot 231) ≠ 0 := by
  unfold Steps.recoveryInitializedWords
  by_cases hi : s.readSlot 231 ≠ 0
  · rw [if_pos hi]
    exact hi
  · rw [if_neg hi]
    simpa using (show (1 : Uint256) ≠ 0 from by decide +kernel)

/-- The complete strategy default-finalization summary retains a nonzero
flag. Closing an epoch has no bearing on this deployment component. -/
theorem recoveryFinalPost_initialized {s t : ContractState} {source : Address}
    {recovered nav : Uint256} (hp : Steps.RecoveryFinalPost s t source recovered nav) :
    t.readSlot 231 ≠ 0 := by
  have he := (Steps.recoveryFinalPost_accounting hp).2 (.slot 231) (Or.inl rfl)
  change t.storageWords (.slot 231) ≠ 0
  rw [he]
  simpa [Steps.finalRecoveryWords, Steps.recoverySnapshot, ContractState.readSlot,
    ContractState.storage] using recoveryInitializedWords_flag s

/-- Universal flag preservation by generated finalizeDefaultRecovery. -/
theorem finalizeDefaultRecovery_preserves_initialized {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {source : Address} {recovered nav : Uint256}
    (href : Steps.RefinesPareto ctx (s.readAddrSlot 205) s.thisAddress (s.readAddrSlot 204))
    (hne : s.thisAddress ≠ s.readAddrSlot 205)
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered source s = .success nav t) :
    t.readSlot 231 ≠ 0 :=
  recoveryFinalPost_initialized (Steps.finalizeDefaultRecovery_success href hne hSU h)


/-- A full-domain balance replacement changes the sum by exactly its delta,
stated without natural-number subtraction. -/
theorem balanceSum_update_delta {N : Nat} (f : Fin N → Nat) (i : Fin N) (v : Nat) :
    (∑ u, Function.update f i v u) + f i = (∑ u, f u) + v := by
  classical
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  have hs := Finset.sum_sdiff (s₁ := {i}) (s₂ := Finset.univ) (f := f) (by simp)
  simp only [Finset.sum_singleton] at hs
  omega

/-- Moving an amount within the full balance domain preserves its sum,
including a transfer to the same address. -/
theorem balanceSum_move {N : Nat} (f : Fin N → Nat) (src dst : Fin N) (amount : Nat)
    (hb : amount ≤ f src) :
    let debited := Function.update f src (f src - amount)
    ∑ u, Function.update debited dst (debited dst + amount) u = ∑ u, f u := by
  dsimp only
  have h1 := balanceSum_update_delta f src (f src - amount)
  have h2 := balanceSum_update_delta (Function.update f src (f src - amount)) dst
    (Function.update f src (f src - amount) dst + amount)
  omega

/-- Forced accounting only changes CDO words in its declared write set. -/
theorem forcedAccountingState_flag_word (s : ContractState) (strat tok : Address) :
    (Steps.forcedAccountingState s strat tok).storageWords (.contractSlot strat.toNat 231) =
      s.storageWords (.contractSlot strat.toNat 231) := by
  unfold Steps.forcedAccountingState
  dsimp only
  split
  · rw [Steps.updateAccounting_sw Steps.sdEpoch Steps.sdEpoch_sw _ strat tok
      (.contractSlot strat.toNat 231) (by simp [Steps.AccW])]
    rfl
  · rw [ContractState.storageWords_writeSlot, if_neg (by simp)]
    rw [Steps.updateAccounting_sw Steps.sdEpoch Steps.sdEpoch_sw _ strat tok
      (.contractSlot strat.toNat 231) (by simp [Steps.AccW])]
    rfl

/-- The final zero-APR hop preserves the strategy recovery flag. -/
theorem defaultAprState_flag_word {s : ContractState} {strat : Address} (hne : s.thisAddress ≠ strat) :
    (Steps.defaultAprState s strat).storageWords (.contractSlot strat.toNat 231) =
      s.storageWords (.contractSlot strat.toNat 231) := by
  unfold Steps.defaultAprState
  apply Steps.hopEffect_sw (.contractSlot strat.toNat 231)
    (by simpa [Steps.OwnAlias] using hne.symm) trivial
  simp [Steps.toInner, ContractState.writeSlot, IdleCreditVault.unscaledApr, IdleCreditVault.lastApr]

/-- The CDO finalizer's complete merged summary has a nonzero recovery flag. -/
theorem cdoFinalizePost_initialized {s t : ContractState} {strat tok : Address}
    {amount : Uint256} {source : Address} (hne : s.thisAddress ≠ strat)
    (hp : Steps.CdoFinalizePost s t strat tok amount source) :
    t.storageWords (.contractSlot strat.toNat 231) ≠ 0 := by
  obtain ⟨a,d,z,bb,hA,hD,hR,hB,hT⟩ := hp
  have hathis : a.thisAddress = s.thisAddress := by rw [hA]
  have hdthis : d.thisAddress = s.thisAddress := by
    rw [hD]
    exact (Steps.skimState_this a tok).trans hathis
  have hmne : (d.exitHop z d.thisAddress strat).thisAddress ≠ strat := by
    simpa only [ContractState.exitHop,ContractState.withStorageWords,hdthis] using hne
  have hqne : (Steps.defaultEpochTail (Steps.forcedAccountingState
      (Steps.defaultAccountingSeed (d.exitHop z d.thisAddress strat) strat bb) strat tok)).thisAddress ≠ strat := by
    simpa only [Steps.defaultEpochTail, ContractState.writeSlot,
      Steps.forcedAccountingState_this, Steps.defaultAccountingSeed] using hmne
  rw [hT.sw, defaultAprState_flag_word hqne]
  simp only [Steps.defaultEpochTail, ContractState.writeSlot]
  rw [forcedAccountingState_flag_word]
  simp only [Steps.defaultAccountingSeed, ContractState.writeSlot]
  rw [Steps.exit_sw d z d.thisAddress strat (.contractSlot strat.toNat 231) trivial]
  simpa [Steps.toInner, ContractState.readSlot, ContractState.storage] using recoveryFinalPost_initialized hR

set_option maxHeartbeats 4000000 in
/-- Universal recovery-flag preservation by the generated CDO finalizer.
Terminal epochEndDate = 0 is permitted by the corrected DeployState. -/
theorem finalizeDefault_preserves_recoveryInitialized {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount : Uint256} {source : Address} {v : Unit}
    (hi : DeployState s)
    (href : Steps.RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success v t) : RecoveryInitialized t := by
  have hI := deployment_cdoFrm hi.deployment (fun _ => True)
  have hp := Steps.finalizeDefault_success href hI hi.deployment.cdo h
  have hT := (Steps.hoare_result (Steps.finalizeDefault_frame (strategyOf s) (tokenOf s) ctx amount source) h hI).2
  unfold RecoveryInitialized
  change t.storageWords (.contractSlot (t.readAddrSlot StepsCdo.strategySlot).toNat 231) ≠ 0
  rw [hT.strat_eq]
  exact cdoFinalizePost_initialized hi.deployment.cdo.ne_strat hp

open ParetoCreditVault.Audit.Common.Exec

theorem safeAdd_lt {a b v : Uint256} (h : Stdlib.Math.safeAdd a b = some v) :
    a.val + b.val < Core.Uint256.modulus := by
  unfold Stdlib.Math.safeAdd at h
  dsimp only at h
  split at h
  · contradiction
  · have hm : Stdlib.Math.MAX_UINT256 + 1 = Core.Uint256.modulus := by decide +kernel
    change ¬ a.val + b.val > Stdlib.Math.MAX_UINT256 at ‹¬ _›
    omega

theorem strategy_mint_checked {a : Address} {amount : Uint256} {s t : ContractState} {v : Unit}
    (h : IdleCreditVault._mint a amount s = .success v t) :
    (s.readSlot 103).val + amount.val < Core.Uint256.modulus := by
  simp only [IdleCreditVault._mint, IdleCreditVault._beforeTokenTransfer,
    IdleCreditVault._afterTokenTransfer, Contracts.emit, bind_assoc_c, pure_bind_c] at h
  peel authorized s1 hAuth
  obtain ⟨_, rfl⟩ := require_inv hAuth
  peel supply s2 hSupply
  obtain ⟨rfl, rfl⟩ := getStorage_inv hSupply
  peel newSupply s3 hAdd
  obtain ⟨hAdd, rfl⟩ := addU_success.mp hAdd
  exact safeAdd_lt hAdd

/-- A-TOK-1 observed in active token coordinates during a generated hop. -/
structure ActiveTokenConsistency (s : ContractState) (balancesSlot supplySlot : Nat) : Prop where
  balances_le_supply :
    (∑ u : Fin (2 ^ 160), (s.readMap balancesSlot (Core.Address.ofNat u.val)).val) ≤
      (s.readSlot supplySlot).val
  supply_lt_word : (s.readSlot supplySlot).val < 2 ^ 256

def addressIndex (a : Address) : Fin (2 ^ 160) := ⟨a.toNat, a.isLt⟩

theorem address_of_index (a : Address) : Core.Address.ofNat (addressIndex a).val = a := by
  apply Core.Address.ext
  exact Nat.mod_eq_of_lt a.isLt

theorem address_eq_index (u : Fin (2 ^ 160)) (a : Address) :
    Core.Address.ofNat u.val = a ↔ u = addressIndex a := by
  constructor
  · intro h
    apply Fin.ext
    have hv := congrArg Core.Address.toNat h
    change u.val % (2 ^ 160) = a.toNat at hv
    rw [Nat.mod_eq_of_lt u.isLt] at hv
    exact hv
  · intro h
    subst u
    exact address_of_index a

theorem active_balance_le_supply {s : ContractState} {balancesSlot supplySlot : Nat}
    (hi : ActiveTokenConsistency s balancesSlot supplySlot) (a : Address) :
    (s.readMap balancesSlot a).val ≤ (s.readSlot supplySlot).val := by
  have hs := Finset.single_le_sum (s := Finset.univ)
    (f := fun u : Fin (2 ^ 160) => (s.readMap balancesSlot (Core.Address.ofNat u.val)).val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (addressIndex a))
  simpa only [address_of_index] using hs.trans hi.balances_le_supply

theorem strategyMint_balances {s : ContractState} {a : Address} {amount : Uint256}
    (hi : ActiveTokenConsistency s 101 103)
    (hm : (s.readSlot 103).val + amount.val < Core.Uint256.modulus)
    (u : Fin (2 ^ 160)) :
    ((Steps.strategyMint s a amount).readMap 101 (Core.Address.ofNat u.val)).val =
      Function.update (fun v : Fin (2 ^ 160) => (s.readMap 101 (Core.Address.ofNat v.val)).val)
        (addressIndex a) ((s.readMap 101 a).val + amount.val) u := by
  have hn : (s.readMap 101 a).val + amount.val < Core.Uint256.modulus := by
    have hb := active_balance_le_supply hi a
    omega
  by_cases hu : u = addressIndex a
  · subst u
    simp [Steps.strategyMint, mapState, ContractState.readMap, ContractState.storageMap,
      ContractState.writeSlot, ContractState.writeMap, address_of_index]
    exact Core.Uint256.addNoWrap hn
  · have haddr : Core.Address.ofNat u.val ≠ a := fun h => hu ((address_eq_index u a).mp h)
    simp [Steps.strategyMint, mapState, ContractState.readMap, ContractState.storageMap,
      ContractState.writeSlot, ContractState.writeMap, Function.update_of_ne hu, haddr]

theorem strategy_mint_preserves_activeTokenConsistency {s t : ContractState}
    {a : Address} {amount : Uint256} {v : Unit}
    (hi : ActiveTokenConsistency s 101 103)
    (h : IdleCreditVault._mint a amount s = .success v t) : ActiveTokenConsistency t 101 103 := by
  have hm := strategy_mint_checked h
  have hj := Steps.strategy_mint_success h
  rw [hj]
  constructor
  · change (∑ u : Fin (2 ^ 160),
      ((Steps.strategyMint s a amount).readMap 101 (Core.Address.ofNat u.val)).val) ≤
      ((Steps.strategyMint s a amount).readSlot 103).val
    have hSupply : ((Steps.strategyMint s a amount).readSlot 103).val =
        (s.readSlot 103).val + amount.val := by
      simpa [Steps.strategyMint, ContractState.readSlot_writeSlot_same] using Core.Uint256.addNoWrap hm
    rw [hSupply]
    simp_rw [strategyMint_balances hi hm]
    have hs := balanceSum_update_delta
      (fun u : Fin (2 ^ 160) => (s.readMap 101 (Core.Address.ofNat u.val)).val)
      (addressIndex a) ((s.readMap 101 a).val + amount.val)
    simp only [address_of_index] at hs
    have hb := hi.balances_le_supply
    omega
  · exact ((Steps.strategyMint s a amount).readSlot 103).isLt

/-- The generated sequential transfer map conserves the full Nat balance
sum under A-TOK-1 and its actual source-balance guard. No recipient bound
is assumed: it follows from the finite-domain sum budget. -/
theorem xferMap_balanceSum (m : Address → Uint256) (src dst : Address) (amount : Uint256)
    (supply : Nat) (hi : (∑ u : Fin (2 ^ 160), (m (Core.Address.ofNat u.val)).val) ≤ supply)
    (hS : supply < Core.Uint256.modulus) (hb : amount.val ≤ (m src).val) :
    (∑ u : Fin (2 ^ 160), (ClaimCore.xferMap m src dst amount (Core.Address.ofNat u.val)).val) =
      ∑ u : Fin (2 ^ 160), (m (Core.Address.ofNat u.val)).val := by
  let f : Fin (2 ^ 160) → Nat := fun u => (m (Core.Address.ofNat u.val)).val
  let debited := Function.update f (addressIndex src) (f (addressIndex src) - amount.val)
  have hb' : amount.val ≤ f (addressIndex src) := by simpa [f, address_of_index] using hb
  have hs := balanceSum_update_delta f (addressIndex src) (f (addressIndex src) - amount.val)
  have hsum : (∑ u, debited u) + amount.val = ∑ u, f u := by
    dsimp only [debited]
    omega
  have hdst := Finset.single_le_sum (s := Finset.univ) (f := debited)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (addressIndex dst))
  have hwrap : debited (addressIndex dst) + amount.val < Core.Uint256.modulus := by
    change (∑ u, f u) ≤ supply at hi
    omega
  have hdebit : (if dst = src then EVM.Uint256.sub (m src) amount else m dst).val =
      debited (addressIndex dst) := by
    by_cases hd : dst = src
    · subst dst
      simpa [debited, f, address_of_index] using Core.Uint256.subNoWrap hb
    · have hidx : addressIndex dst ≠ addressIndex src := by
        intro he
        apply hd
        have hv := congrArg (fun u : Fin (2 ^ 160) => Core.Address.ofNat u.val) he
        simpa only [address_of_index] using hv
      simp [hd, debited, Function.update_of_ne hidx, f, address_of_index]
  have hpost (u : Fin (2 ^ 160)) :
      (ClaimCore.xferMap m src dst amount (Core.Address.ofNat u.val)).val =
        Function.update debited (addressIndex dst) (debited (addressIndex dst) + amount.val) u := by
    by_cases hd : u = addressIndex dst
    · subst u
      have hw := Core.Uint256.addNoWrap
        (a := if dst = src then EVM.Uint256.sub (m src) amount else m dst) (b := amount)
        (by rw [hdebit]; exact hwrap)
      rw [hdebit] at hw
      simpa [address_of_index, ClaimCore.xferMap, Function.update] using hw
    · have hda : Core.Address.ofNat u.val ≠ dst := fun h => hd ((address_eq_index u dst).mp h)
      by_cases hf : u = addressIndex src
      · subst u
        have hsd : src ≠ dst := by simpa only [address_of_index] using hda
        simpa [ClaimCore.xferMap, address_of_index, hsd, debited, Function.update_of_ne hd, f] using
          Core.Uint256.subNoWrap hb
      · have hfa : Core.Address.ofNat u.val ≠ src := fun h => hf ((address_eq_index u src).mp h)
        simp [ClaimCore.xferMap, hda, hfa, Function.update_of_ne hd,
          debited, Function.update_of_ne hf, f]
  simp_rw [hpost]
  exact balanceSum_move f (addressIndex src) (addressIndex dst) amount.val hb'

/-- Active underlying-token A-TOK-1 is preserved by every successful
ERC20.transfer on the generated standard token model. -/
theorem erc20_transfer_preserves_activeTokenConsistency {s t : ContractState}
    {dst : Address} {amount : Uint256} {v : Bool}
    (hi : ActiveTokenConsistency s 0 2)
    (h : Tokens.ERC20.transfer dst amount s = .success v t) : ActiveTokenConsistency t 0 2 := by
  obtain ⟨hb, _, _, _, _, _, hk, _, hbal⟩ := ClaimCore.erc20_transfer_spec h
  have hs : t.readSlot 2 = s.readSlot 2 := hk (.slot 2) ⟨fun _ => by simp, fun _ _ => by simp⟩
  constructor
  · change (∑ u : Fin (2 ^ 160), (t.storageWords (.map 0 (Core.Address.ofNat u.val))).val) ≤ _
    simp_rw [hbal]
    rw [xferMap_balanceSum (ClaimCore.tbal s) s.sender dst amount (s.readSlot 2).val
      hi.balances_le_supply hi.supply_lt_word (by simpa only [Core.Uint256.le_def] using hb)]
    rw [hs]
    exact hi.balances_le_supply
  · exact (t.readSlot 2).isLt

/-- Active underlying-token A-TOK-1 is preserved by every successful
ERC20.transferFrom, with its actual balance and allowance guards. -/
theorem erc20_transferFrom_preserves_activeTokenConsistency {s t : ContractState}
    {src dst : Address} {amount : Uint256} {v : Bool}
    (hi : ActiveTokenConsistency s 0 2)
    (h : Tokens.ERC20.transferFrom src dst amount s = .success v t) : ActiveTokenConsistency t 0 2 := by
  obtain ⟨hb, _, _, _, _, _, _, hk, _, hbal⟩ := ClaimCore.erc20_transferFrom_spec h
  have hs : t.readSlot 2 = s.readSlot 2 := hk (.slot 2) ⟨fun _ => by simp, fun _ _ => by simp⟩
  constructor
  · change (∑ u : Fin (2 ^ 160), (t.storageWords (.map 0 (Core.Address.ofNat u.val))).val) ≤ _
    simp_rw [hbal]
    rw [xferMap_balanceSum (ClaimCore.tbal s) src dst amount (s.readSlot 2).val
      hi.balances_le_supply hi.supply_lt_word (by simpa only [Core.Uint256.le_def] using hb)]
    rw [hs]
    exact hi.balances_le_supply
  · exact (t.readSlot 2).isLt

/-- Successful transferFrom preserves every pre-existing zero or unlimited
allowance. In the zero case an alias with the spent allowance forces amount
zero by the generated guard; address separation is not assumed. -/
theorem erc20_transferFrom_preserves_extreme_allowance {s t : ContractState}
    {src dst owner spender : Address} {amount value : Uint256} {v : Bool}
    (hext : value = 0 ∨ value = Tokens.ERC20.MAX_UINT256)
    (hi : ClaimCore.tallow s owner spender = value)
    (h : Tokens.ERC20.transferFrom src dst amount s = .success v t) :
    ClaimCore.tallow t owner spender = value := by
  have hp := ClaimCore.erc20_transferFrom_spec h
  rw [hp.2.2.2.2.2.2.2.2.1 owner spender]
  split
  · rename_i hw
    obtain ⟨rfl, rfl, hne⟩ := hw
    rcases hext with hz | hmax
    · have ha := hp.2.2.2.2.1 hne
      have hamt : amount = 0 := Core.Uint256.ext (by
        rw [hi, hz] at ha
        change amount.val ≤ 0 at ha
        have hzval : (0 : Uint256).val = 0 := by decide +kernel
        rw [hzval]
        omega)
      subst amount
      rw [hi, hz]
      rfl
    · exact False.elim (hne (hi.trans hmax))
  · exact hi


/-- Every generated strategy burn preserves A-TOK-1. The source balance
guard comes from success; aggregate consistency supplies the supply bound. -/
theorem strategy_burn_preserves_activeTokenConsistency {s t : ContractState}
    {user : Address} {amount : Uint256} {v : Unit}
    (hi : ActiveTokenConsistency s 101 103)
    (h : IdleCreditVault._burn user amount s = .success v t) : ActiveTokenConsistency t 101 103 := by
  obtain ⟨_, hb, _, _, hk⟩ := Steps.strategyBurn_success h
  have hbNat : amount.val ≤ (s.readMap 101 user).val := by
    simpa only [Core.Uint256.le_def] using hb
  have hsNat : amount.val ≤ (s.readSlot 103).val := hbNat.trans (active_balance_le_supply hi user)
  have hSupply : (t.readSlot 103).val = (s.readSlot 103).val - amount.val := by
    change (t.storageWords (.slot 103)).val = _
    rw [hk]
    simpa using Core.Uint256.subNoWrap hsNat
  have hbal (u : Fin (2 ^ 160)) :
      (t.readMap 101 (Core.Address.ofNat u.val)).val =
        Function.update (fun a : Fin (2 ^ 160) => (s.readMap 101 (Core.Address.ofNat a.val)).val)
          (addressIndex user) ((s.readMap 101 user).val - amount.val) u := by
    change (t.storageWords (.map 101 (Core.Address.ofNat u.val))).val = _
    rw [hk]
    by_cases hu : u = addressIndex user
    · subst u
      simpa [Function.update, address_of_index] using Core.Uint256.subNoWrap hbNat
    · have haddr : Core.Address.ofNat u.val ≠ user := fun h => hu ((address_eq_index u user).mp h)
      simp [haddr, Function.update_of_ne hu]
      rfl
  constructor
  · rw [hSupply]
    simp_rw [hbal]
    have hs := balanceSum_update_delta
      (fun u : Fin (2 ^ 160) => (s.readMap 101 (Core.Address.ofNat u.val)).val)
      (addressIndex user) ((s.readMap 101 user).val - amount.val)
    simp only [address_of_index] at hs
    have hbudget := hi.balances_le_supply
    omega
  · exact (t.readSlot 103).isLt

theorem tokenConsistency_enterHop {s : ContractState} {caller target : Address}
    {balancesSlot supplySlot : Nat} (hi : TokenConsistency s target balancesSlot supplySlot) :
    ActiveTokenConsistency (s.enterHop caller target) balancesSlot supplySlot := by
  constructor
  · change (∑ u : Fin (2 ^ 160),
        ((s.enterHop caller target).storageWords (.map balancesSlot (Core.Address.ofNat u.val))).val) ≤
      ((s.enterHop caller target).storageWords (.slot supplySlot)).val
    have hbal (u : Fin (2 ^ 160)) := ClaimCore.enterHop_plainNonSlot s caller target
      (.map balancesSlot (Core.Address.ofNat u.val)) rfl
    simp_rw [hbal]
    rw [ClaimCore.enterHop_slot]
    exact hi.balances_le_supply
  · exact ((s.enterHop caller target).readSlot supplySlot).isLt

theorem tokenConsistency_exitHop {s t : ContractState} {caller target : Address}
    {balancesSlot supplySlot : Nat} (hne : caller.toNat ≠ target.toNat)
    (hi : ActiveTokenConsistency t balancesSlot supplySlot) :
    TokenConsistency (s.exitHop t caller target) target balancesSlot supplySlot := by
  constructor
  · have hbal (u : Fin (2 ^ 160)) := ClaimCore.exitHop_scoped_callee s t caller target hne
      (.map balancesSlot (Core.Address.ofNat u.val)) rfl
    simp_rw [hbal]
    rw [ClaimCore.exitHop_contractSlot_callee s t caller target hne]
    exact hi.balances_le_supply
  · exact ((s.exitHop t caller target).storageWords (.contractSlot target.toNat supplySlot)).isLt

/-- Commit an actual successful callee conservation result back into its
parked token world. This transports A-TOK-1 across the generated hop. -/
theorem hopCall_preserves_tokenConsistency {α : Type} {s t : ContractState}
    {target : Address} {balancesSlot supplySlot : Nat} {body : Contract α} {v : α}
    (hne : s.thisAddress.toNat ≠ target.toNat)
    (hi : TokenConsistency s target balancesSlot supplySlot)
    (hbody : ∀ a b w, ActiveTokenConsistency a balancesSlot supplySlot →
      body a = .success w b → ActiveTokenConsistency b balancesSlot supplySlot)
    (h : Contract.hopCall target body s = .success v t) :
    TokenConsistency t target balancesSlot supplySlot := by
  obtain ⟨b, hb, rfl⟩ := (hopCall_success (ClaimCore.ne_of_toNat_ne hne)).mp h
  exact tokenConsistency_exitHop hne (hbody _ _ _ (tokenConsistency_enterHop hi) hb)

/-- A standard-token transfer hop conserves its parked full-domain sum. -/
theorem tokenHop_xfer_preserves_tokenConsistency {s t : ContractState}
    {token src dst : Address} {amount : Uint256} {allow' : Address → Address → Uint256}
    (hi : TokenConsistency s token 0 2)
    (hb : amount ≤ ClaimCore.ubal s token src)
    (hh : ClaimCore.TokenHop s t token
      (ClaimCore.xferMap (ClaimCore.ubal s token) src dst amount) allow') :
    TokenConsistency t token 0 2 := by
  constructor
  · change (∑ u : Fin (2 ^ 160), (ClaimCore.ubal t token (Core.Address.ofNat u.val)).val) ≤ _
    simp_rw [hh.hbal]
    rw [xferMap_balanceSum (ClaimCore.ubal s token) src dst amount
      (s.storageWords (.contractSlot token.toNat 2)).val hi.balances_le_supply
      hi.supply_lt_word (by simpa only [Core.Uint256.le_def] using hb)]
    rw [hh.htc]
    exact hi.balances_le_supply
  · exact (t.storageWords (.contractSlot token.toNat 2)).isLt

theorem safeTransfer_preserves_tokenConsistency {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {token dst : Address} {amount : Uint256} {v : Unit}
    (hne : s.thisAddress.toNat ≠ token.toNat) (hi : TokenConsistency s token 0 2)
    (h : IdleCreditVault._safeTransfer ctx token dst amount s = .success v t) :
    TokenConsistency t token 0 2 := by
  obtain ⟨hb, _, hh⟩ := ClaimCore.safeTransfer_spec hne h
  exact tokenHop_xfer_preserves_tokenConsistency hi hb hh

theorem safeTransferFrom_preserves_tokenConsistency {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {token src dst : Address} {amount : Uint256} {v : Unit}
    (hne : s.thisAddress.toNat ≠ token.toNat) (hi : TokenConsistency s token 0 2)
    (h : IdleCreditVault._safeTransferFrom ctx token src dst amount s = .success v t) :
    TokenConsistency t token 0 2 := by
  obtain ⟨hb, _, _, _, hh⟩ := ClaimCore.safeTransferFrom_spec hne h
  exact tokenHop_xfer_preserves_tokenConsistency hi hb hh

theorem tokenHop_preserves_activeTokenConsistency {s t : ContractState}
    {token : Address} {bal' : Address → Uint256} {allow' : Address → Address → Uint256}
    {balancesSlot supplySlot : Nat} (hi : ActiveTokenConsistency s balancesSlot supplySlot)
    (hh : ClaimCore.TokenHop s t token bal' allow') :
    ActiveTokenConsistency t balancesSlot supplySlot := by
  constructor
  · change (∑ u : Fin (2 ^ 160), (t.storageWords (.map balancesSlot (Core.Address.ofNat u.val))).val) ≤ _
    have hbal (u : Fin (2 ^ 160)) := hh.hplain (.map balancesSlot (Core.Address.ofNat u.val)) rfl
    simp_rw [hbal]
    rw [show t.readSlot supplySlot = s.readSlot supplySlot from hh.hslot supplySlot]
    exact hi.balances_le_supply
  · exact (t.readSlot supplySlot).isLt


theorem extreme_allowance_after_spend (allowance : Address → Address → Uint256)
    (src spender owner target : Address) (amount value : Uint256)
    (hext : value = 0 ∨ value = Tokens.ERC20.MAX_UINT256)
    (hi : allowance owner target = value)
    (hg : allowance src spender ≠ Tokens.ERC20.MAX_UINT256 → amount ≤ allowance src spender) :
    (if owner = src ∧ target = spender ∧ allowance src spender ≠ Tokens.ERC20.MAX_UINT256
      then EVM.Uint256.sub (allowance src spender) amount else allowance owner target) = value := by
  split
  · rename_i hw
    obtain ⟨rfl, rfl, hne⟩ := hw
    rcases hext with hz | hmax
    · have ha := hg hne
      have hamt : amount = 0 := Core.Uint256.ext (by
        rw [hi, hz] at ha
        change amount.val ≤ 0 at ha
        have hzval : (0 : Uint256).val = 0 := by decide +kernel
        rw [hzval]
        omega)
      subst amount
      rw [hi, hz]
      rfl
    · exact False.elim (hne (hi.trans hmax))
  · exact hi

theorem safeTransfer_preserves_allowance {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {token dst owner spender : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress.toNat ≠ token.toNat)
    (h : IdleCreditVault._safeTransfer ctx token dst amount s = .success v t) :
    ClaimCore.uallow t token owner spender = ClaimCore.uallow s token owner spender := by
  exact (ClaimCore.safeTransfer_spec hne h).2.2.hallow owner spender

theorem safeTransferFrom_preserves_extreme_allowance {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {token src dst owner spender : Address}
    {amount value : Uint256} {v : Unit}
    (hne : s.thisAddress.toNat ≠ token.toNat)
    (hext : value = 0 ∨ value = Tokens.ERC20.MAX_UINT256)
    (hi : ClaimCore.uallow s token owner spender = value)
    (h : IdleCreditVault._safeTransferFrom ctx token src dst amount s = .success v t) :
    ClaimCore.uallow t token owner spender = value := by
  obtain ⟨_, _, _, hg, hh⟩ := ClaimCore.safeTransferFrom_spec hne h
  rw [hh.hallow]
  exact extreme_allowance_after_spend _ _ _ _ _ _ _ hext hi hg


theorem activeTokenConsistency_of_storage {s t : ContractState} {b n : Nat}
    (hi : ActiveTokenConsistency s b n)
    (hslot : t.readSlot n = s.readSlot n)
    (hbal : ∀ a, t.readMap b a = s.readMap b a) : ActiveTokenConsistency t b n := by
  constructor
  · simp_rw [hbal]
    rw [hslot]
    exact hi.balances_le_supply
  · exact (t.readSlot n).isLt

def activeStrategyTokenFrm : Frm where
  R := fun _ _ => True
  I := fun s => ActiveTokenConsistency s 101 103
  refl := fun _ => trivial
  trans := fun _ _ => trivial

theorem activeStrategyTokenFrm_writeSlot (n : Nat) (v : Uint256) (hne : n ≠ 103) :
    ∀ s, activeStrategyTokenFrm.I s → activeStrategyTokenFrm.R s (s.writeSlot n v) ∧
      activeStrategyTokenFrm.I (s.writeSlot n v) := by
  intro s hi
  refine ⟨trivial, activeTokenConsistency_of_storage hi ?_ ?_⟩
  · exact ContractState.readSlot_writeSlot_other s (Ne.symm hne) v
  · intro a
    simp [ContractState.readMap, ContractState.storageMap, ContractState.writeSlot]

theorem activeStrategyTokenFrm_mapState (n : Nat) (a : Address) (v : Uint256) (hne : n ≠ 101) :
    ∀ s, activeStrategyTokenFrm.I s → activeStrategyTokenFrm.R s (mapState s n a v) ∧
      activeStrategyTokenFrm.I (mapState s n a v) := by
  intro s hi
  refine ⟨trivial, activeTokenConsistency_of_storage hi (mapState_readSlot s n a v 103) ?_⟩
  intro u
  simp [ContractState.readMap, ContractState.storageMap, mapState, ContractState.writeMap, Ne.symm hne]

theorem activeStrategyTokenFrm_writeMapChain :
    ∀ s n ks o w, activeStrategyTokenFrm.I s →
      activeStrategyTokenFrm.R s (s.writeMapChain n ks o w) ∧
      activeStrategyTokenFrm.I (s.writeMapChain n ks o w) := by
  intro s n ks o w hi
  refine ⟨trivial, activeTokenConsistency_of_storage hi ?_ ?_⟩
  · simp [ContractState.readSlot, ContractState.storage, ContractState.writeMapChain]
  · intro a; simp [ContractState.readMap, ContractState.storageMap, ContractState.writeMapChain]

theorem activeStrategyTokenFrm_writeMapUint (n : Nat) (k v : Uint256) :
    ∀ s, activeStrategyTokenFrm.I s → activeStrategyTokenFrm.R s (s.writeMapUint n k v) ∧
      activeStrategyTokenFrm.I (s.writeMapUint n k v) := by
  intro s hi
  refine ⟨trivial, activeTokenConsistency_of_storage hi ?_ ?_⟩
  · simp [ContractState.readSlot, ContractState.storage, ContractState.writeMapUint]
  · intro a; simp [ContractState.readMap, ContractState.storageMap, ContractState.writeMapUint]

theorem activeStrategyTokenFrm_withCallsRd :
    ∀ s c r, activeStrategyTokenFrm.I s → activeStrategyTokenFrm.R s (withCallsRd s c r) ∧
      activeStrategyTokenFrm.I (withCallsRd s c r) := by
  intro s c r hi
  exact ⟨trivial, activeTokenConsistency_of_storage hi rfl (fun _ => rfl)⟩

theorem activeStrategyTokenFrm_mint (a : Address) (amount : Uint256) :
    Hoare activeStrategyTokenFrm (IdleCreditVault._mint a amount) := by
  intro s v t hi h
  exact ⟨trivial, strategy_mint_preserves_activeTokenConsistency hi h⟩

theorem activeStrategyTokenFrm_burn (a : Address) (amount : Uint256) :
    Hoare activeStrategyTokenFrm (IdleCreditVault._burn a amount) := by
  intro s v t hi h
  exact ⟨trivial, strategy_burn_preserves_activeTokenConsistency hi h⟩

theorem strategy_requestInstantWithdraw_preserves_activeTokenConsistency (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (user : Address) :
    Hoare activeStrategyTokenFrm (IdleCreditVault.requestInstantWithdraw ctx amount user) := by
  simp only [IdleCreditVault.requestInstantWithdraw, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._ensureDefaultRecoveryInitialized, IdleCreditVault._cdoEpochEndDate,
    IdleCreditVault._cdoDefaulted]
  repeat' (first | exact activeStrategyTokenFrm_mint _ _ | exact activeStrategyTokenFrm_burn _ _ | hoare_step)
  all_goals first
    | exact activeStrategyTokenFrm_writeSlot _ _ (by decide +kernel)
    | exact activeStrategyTokenFrm_mapState _ _ _ (by decide +kernel)
    | exact activeStrategyTokenFrm_writeMapChain
    | exact activeStrategyTokenFrm_writeMapUint _ _ _
    | exact activeStrategyTokenFrm_withCallsRd

theorem strategy_requestWithdraw_preserves_activeTokenConsistency (ctx : Contracts.ExecutableCallContext) (amount principal : Uint256) (user : Address) :
    Hoare activeStrategyTokenFrm (IdleCreditVault.requestWithdraw ctx amount user principal) := by
  simp -zeta only [IdleCreditVault.requestWithdraw, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._ensureDefaultRecoveryInitialized, IdleCreditVault._cdoEpochEndDate,
    IdleCreditVault._cdoDefaulted, IdleCreditVault._hasWithdrawRequest,
    IdleCreditVault._requestWithdrawApr0, IdleCreditVault._settleApr0,
    IdleCreditVault.structMember, IdleCreditVault.setStructMember]
  repeat' (first | apply_assumption | exact activeStrategyTokenFrm_mint _ _ |
    exact activeStrategyTokenFrm_burn _ _ | hoare_jp | hoare_step)
  all_goals first
    | exact activeStrategyTokenFrm_writeSlot _ _ (by decide +kernel)
    | exact activeStrategyTokenFrm_mapState _ _ _ (by decide +kernel)
    | exact activeStrategyTokenFrm_writeMapChain
    | exact activeStrategyTokenFrm_writeMapUint _ _ _
    | exact activeStrategyTokenFrm_withCallsRd


/-- Strategy requests modify own scalar/receipt/balance words, preserving
parked worlds, address wiring and allowance words. -/
def StrategyRequestProtected : StorageKey → Prop
  | .contractSlot _ _ => True
  | .scoped _ _ => True
  | .addr _ => True
  | .map2 _ _ _ => True
  | _ => False

structure StrategyRequestFrame (s t : ContractState) : Prop where
  this_eq : t.thisAddress = s.thisAddress
  sender_eq : t.sender = s.sender
  keys : ∀ k, StrategyRequestProtected k → t.storageWords k = s.storageWords k

def strategyRequestFrm : Frm where
  R := StrategyRequestFrame
  I := fun _ => True
  refl := fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩
  trans := fun h1 h2 => ⟨h2.this_eq.trans h1.this_eq, h2.sender_eq.trans h1.sender_eq,
    fun k hk => (h2.keys k hk).trans (h1.keys k hk)⟩

set_option hygiene false in
macro "strategyRequestFrame_side" : tactic => `(tactic|
  (all_goals (intros; refine ⟨⟨rfl, rfl, fun k hk => ?_⟩, trivial⟩)
   all_goals (cases k <;> simp [StrategyRequestProtected] at hk <;>
     simp [ContractState.writeSlot, ContractState.writeMap, ContractState.writeMapUint,
       ContractState.writeMapChain, mapState, withEvent, withCallsRd])))

theorem strategy_requestInstantWithdraw_protected (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) (user : Address) :
    Hoare strategyRequestFrm (IdleCreditVault.requestInstantWithdraw ctx amount user) := by
  simp only [IdleCreditVault.requestInstantWithdraw, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._ensureDefaultRecoveryInitialized, IdleCreditVault._cdoEpochEndDate,
    IdleCreditVault._cdoDefaulted, IdleCreditVault._burn, IdleCreditVault._mint,
    IdleCreditVault._beforeTokenTransfer, IdleCreditVault._afterTokenTransfer]
  repeat' hoare_step
  strategyRequestFrame_side

theorem strategy_requestWithdraw_protected (ctx : Contracts.ExecutableCallContext)
    (amount principal : Uint256) (user : Address) :
    Hoare strategyRequestFrm (IdleCreditVault.requestWithdraw ctx amount user principal) := by
  simp -zeta only [IdleCreditVault.requestWithdraw, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._ensureDefaultRecoveryInitialized, IdleCreditVault._cdoEpochEndDate,
    IdleCreditVault._cdoDefaulted, IdleCreditVault._hasWithdrawRequest,
    IdleCreditVault._requestWithdrawApr0, IdleCreditVault._settleApr0,
    IdleCreditVault.structMember, IdleCreditVault.setStructMember,
    IdleCreditVault._burn, IdleCreditVault._mint,
    IdleCreditVault._beforeTokenTransfer, IdleCreditVault._afterTokenTransfer]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  strategyRequestFrame_side

theorem strategyRequestFrame_ownWorld {s t : ContractState} (h : StrategyRequestFrame s t) :
    ClaimCore.OwnWorld s t := ⟨fun c n => h.keys (.contractSlot c n) trivial,
      fun c k => h.keys (.scoped c k) trivial⟩

theorem strategyRequestFrame_addrKeep {s t : ContractState} (h : StrategyRequestFrame s t) :
    Steps.AddrKeep s t := by
  refine ⟨h.this_eq, h.sender_eq, fun k hk => h.keys k ?_⟩
  cases k <;> simp [Steps.IsAddrKey] at hk <;> simp [StrategyRequestProtected]

/-- The complete corrected deployment predicate survives any request with
its actual token-conservation, flag and generated storage-frame results. -/
theorem deployState_of_strategyRequest_exit {s t : ContractState}
    (hi : DeployState s)
    (hf : StrategyRequestFrame (s.enterHop s.thisAddress (strategyOf s)) t)
    (ht : ActiveTokenConsistency t 101 103) (hflag : t.readSlot 231 ≠ 0) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  let e := s.exitHop t s.thisAddress (strategyOf s)
  have hne := Steps.natne hi.deployment.cdo.ne_strat
  have hw := strategyRequestFrame_ownWorld hf
  have hcdo (k : StorageKey) (hp : k.isPlainNonSlot = true) : e.storageWords k = s.storageWords k :=
    ClaimCore.exitHop_plainNonSlot s t _ _ hne hw k hp
  have hslot (n : Nat) : e.readSlot n = s.readSlot n :=
    ClaimCore.exitHop_slot s t _ _ hne hw n
  have hst : strategyOf e = strategyOf s := congrArg wordToAddress (hcdo (.addr 212) rfl)
  have htok : tokenOf e = tokenOf s := congrArg wordToAddress (hcdo (.addr IdleCDOEpochVariant.token.slot) rfl)
  have ha : Steps.AddrKeep s e := by
    have hh := Steps.AddrKeep.hop (f := fun _ => t) hne (strategyRequestFrame_addrKeep hf)
    exact ⟨rfl, rfl, hh.keys⟩
  refine ⟨deployment_of_keep hi.deployment ha (hslot _), ?_, ?_, ?_, ?_⟩
  · rw [htok]
    have hct (n : Nat) := ClaimCore.exitHop_contractSlot_other s t s.thisAddress (strategyOf s)
      hne hw (tokenOf s).toNat (Steps.natne hi.deployment.cdo.ne_tok.symm)
      (Steps.natne hi.deployment.cdo.strat_ne_tok.symm) n
    have hcb (a : Address) := ClaimCore.exitHop_scoped_other s t s.thisAddress (strategyOf s)
      hne hw (tokenOf s).toNat (Steps.natne hi.deployment.cdo.ne_tok.symm)
      (Steps.natne hi.deployment.cdo.strat_ne_tok.symm) (.map 0 a)
    constructor
    · change (∑ u : Fin (2 ^ 160), (e.storageWords (.scoped (tokenOf s).toNat
        (.map 0 (Core.Address.ofNat u.val)))).val) ≤
        (e.storageWords (.contractSlot (tokenOf s).toNat 2)).val
      have hbal (u : Fin (2 ^ 160)) : e.storageWords (.scoped (tokenOf s).toNat
          (.map 0 (Core.Address.ofNat u.val))) = s.storageWords (.scoped (tokenOf s).toNat
          (.map 0 (Core.Address.ofNat u.val))) := hcb (Core.Address.ofNat u.val)
      simp_rw [hbal]
      rw [hct 2]
      exact hi.underlying.balances_le_supply
    · exact (e.storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
  · rw [hst]
    exact tokenConsistency_exitHop hne ht
  · unfold RecoveryInitialized
    rw [hst, ClaimCore.exitHop_contractSlot_callee s t _ _ hne]
    exact hflag
  · have hethis : e.thisAddress = s.thisAddress := rfl
    constructor
    · rw [htok, hst, hethis]
      rw [ClaimCore.exitHop_scoped_other s t _ _ hne hw (tokenOf s).toNat
        (Steps.natne hi.deployment.cdo.ne_tok.symm)
        (Steps.natne hi.deployment.cdo.strat_ne_tok.symm)]
      exact hi.allowances.underlying_to_strategy
    · rw [hst, hethis, ClaimCore.exitHop_scoped_callee s t _ _ hne _ rfl]
      rw [hf.keys (.map2 ERC20Upgradeable._allowances.slot s.thisAddress (strategyOf s)) trivial,
        ClaimCore.enterHop_plainNonSlot s s.thisAddress (strategyOf s)
          (.map2 ERC20Upgradeable._allowances.slot s.thisAddress (strategyOf s)) rfl]
      exact hi.allowances.shares_to_strategy
    · rw [htok, hst, hethis]
      rw [ClaimCore.exitHop_scoped_other s t _ _ hne hw (tokenOf s).toNat
        (Steps.natne hi.deployment.cdo.ne_tok.symm)
        (Steps.natne hi.deployment.cdo.strat_ne_tok.symm)]
      exact hi.allowances.no_reverse_underlying

theorem strategy_requestInstantWithdraw_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {user : Address} {v : Unit}
    (hi : DeployState s)
    (h : IdleCreditVault.requestInstantWithdraw ctx amount user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  have ht := (strategy_requestInstantWithdraw_preserves_activeTokenConsistency ctx amount user)
    _ _ _ (tokenConsistency_enterHop hi.strategy) h
  have hf := (strategy_requestInstantWithdraw_protected ctx amount user) _ _ _ trivial h
  exact deployState_of_strategyRequest_exit hi hf.1 ht.2
    (requestInstantWithdraw_preserves_initialized ctx amount user (run_success_iff.mpr h))

theorem strategy_requestWithdraw_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount principal : Uint256} {user : Address} {v : Unit}
    (hi : DeployState s)
    (h : IdleCreditVault.requestWithdraw ctx amount user principal
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  have ht := (strategy_requestWithdraw_preserves_activeTokenConsistency ctx amount principal user)
    _ _ _ (tokenConsistency_enterHop hi.strategy) h
  have hf := (strategy_requestWithdraw_protected ctx amount principal user) _ _ _ trivial h
  exact deployState_of_strategyRequest_exit hi hf.1 ht.2
    (strategy_requestWithdraw_preserves_initialized ctx amount user principal (run_success_iff.mpr h))


namespace ReceiptAlias
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Invariant Steps Steps.Witness
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def before : ContractState :=
  let s := Links.writeKey CE4Deployed.before (.scoped strat.toNat (.map 210 cdo)) 1000000000
  let s := Links.writeKey s (.scoped strat.toNat (.mapChain 228 [cdo.toNat, 0] 0)) 1000000000
  let s := Links.writeKey s (.scoped strat.toNat (.mapUint 229 0)) 1000000000
  s.writeContractSlot strat.toNat 212 1000000000

def secondRun := (IdleCreditVault.requestInstantWithdraw ctx 1000000000 cdo).run
  (before.enterHop cdo strat)
def secondActive : ContractState := match secondRun with
  | .success _ t => t
  | .revert _ t => t
def after := before.exitHop secondActive cdo strat

theorem second_succeeds : okB secondRun = true := by decide +kernel

theorem observations :
    receiptShareBasis before cdo = 1000000000 ∧
    before.storageWords (.scoped strat.toNat (.map 101 cdo)) = 1000000000 ∧
    receiptShareBasis after cdo = 2000000000 ∧
    after.storageWords (.scoped strat.toNat (.map 101 cdo)) = 1000000000 := by decide +kernel

theorem after_no_orphans_fails : ¬ NoOrphanReceipts after := by
  intro h
  have hc := h cdo
  rw [observations.2.2.1] at hc
  have hs : strategyOf after = strat := by decide +kernel
  rw [hs] at hc
  change 2000000000 ≤ (after.storageWords (.scoped strat.toNat (.map 101 cdo))).val at hc
  rw [observations.2.2.2] at hc
  change 2000000000 ≤ 1000000000 at hc
  omega
theorem before_deployState : DeployState before := by
  constructor
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · have hb (a : Address) : before.storageWords (.scoped tok.toNat (.map 0 a)) =
        CE4Deployed.before.storageWords (.scoped tok.toNat (.map 0 a)) := by
      have hs : strat.toNat = 3 := by decide +kernel
      have ht : tok.toNat = 4 := by decide +kernel
      simp [before, Links.writeKey, ContractState.writeContractSlot, hs, ht]
    have ht : before.storageWords (.contractSlot tok.toNat 2) =
      CE4Deployed.before.storageWords (.contractSlot tok.toNat 2) := by decide +kernel
    constructor
    · change (∑ u : Fin (2 ^ 160), (before.storageWords (.scoped tok.toNat
        (.map 0 (Core.Address.ofNat u.val)))).val) ≤ (before.storageWords (.contractSlot tok.toNat 2)).val
      simp_rw [hb]; rw [ht]
      exact CE4Deployed.underlying_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
  · have hb (a : Address) : before.storageWords (.scoped strat.toNat (.map 101 a)) =
        CE4Deployed.before.storageWords (.scoped strat.toNat (.map 101 a)) := by
      have hs : strat.toNat = 3 := by decide +kernel
      simp [before, Links.writeKey, ContractState.writeContractSlot, hs]
    have ht : before.storageWords (.contractSlot strat.toNat 103) =
      CE4Deployed.before.storageWords (.contractSlot strat.toNat 103) := by decide +kernel
    constructor
    · change (∑ u : Fin (2 ^ 160), (before.storageWords (.scoped strat.toNat
        (.map 101 (Core.Address.ofNat u.val)))).val) ≤ (before.storageWords (.contractSlot strat.toNat 103)).val
      simp_rw [hb]; rw [ht]
      exact CE4Deployed.strategy_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_no_orphans : NoOrphanReceipts before := by
  intro u
  have hst : strategyOf before = strat := by decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hbb : bb.toNat = 2 := by decide +kernel
  unfold receiptShareBasis
  rw [hst]
  by_cases hu : u = cdo
  · subst u; decide +kernel
  · simp [before, CE4Deployed.before, CE4.before, epochDD, epochBase, cdoBase,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, hs, ht, hc, ha, hbb, hu]

theorem before_open_principal (u : Address) : openAPR0Principal before u = 0 := by
  have hst : strategyOf before = strat := by decide +kernel
  have hz : before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
    have hs : strat.toNat = 3 := by decide +kernel
    have ht : tok.toNat = 4 := by decide +kernel
    have hc : cdo.toNat = 7 := by decide +kernel
    have ha : aa.toNat = 1 := by decide +kernel
    have hbb : bb.toNat = 2 := by decide +kernel
    simp [before, CE4Deployed.before, CE4.before, epochDD, epochBase, cdoBase,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, hs, ht, hc, ha, hbb]
  unfold openAPR0Principal
  rw [hst]
  split <;> simp [hz]

theorem before_instant_epochs : ∀ e : Uint256,
    (before.storageWords (.scoped (strategyOf before).toNat (.mapUint 229 e))).val = instantEpochBucket before e := by
  intro e
  have hst : strategyOf before = strat := by decide +kernel
  have hb (u : Fin (2 ^ 160)) : (before.storageWords (.scoped strat.toNat
      (.mapChain 228 [(Core.Address.ofNat u.val).toNat, e.val] 0))).val =
      if e = 0 ∧ u = CE4Deployed.cdoIndex then 1000000000 else 0 := by
    have hs : strat.toNat = 3 := by decide +kernel
    have ht : tok.toNat = 4 := by decide +kernel
    have hc : cdo.toNat = 7 := by decide +kernel
    have ha : aa.toNat = 1 := by decide +kernel
    have hbb : bb.toNat = 2 := by decide +kernel
    have hi := CE4Deployed.address_cdo_index u
    have he : e.val = 0 ↔ e = 0 := by
      have hz : (0 : Uint256).val = 0 := by decide +kernel
      constructor
      · intro h; exact Core.Uint256.ext (h.trans hz.symm)
      · intro h; rw [h]; exact hz
    have hec : (Core.Address.ofNat u.val).toNat = cdo.toNat ↔ Core.Address.ofNat u.val = cdo :=
      ⟨Core.Address.toNat_injective _ _, congrArg Core.Address.toNat⟩
    have hidx : u.val % Core.Address.modulus = 7 ↔ u = CE4Deployed.cdoIndex := by
      change (Core.Address.ofNat u.val).toNat = cdo.toNat ↔ _
      exact hec.trans hi
    have hv : (1000000000 : Uint256).val = 1000000000 := by decide +kernel
    simp [before, CE4Deployed.before, CE4.before, epochDD, epochBase, cdoBase,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, hs, ht, hc, ha, hbb, hidx, he, hv, and_comm]
  unfold instantEpochBucket instantReceipt
  rw [hst]
  simp_rw [hb]
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hbb : bb.toNat = 2 := by decide +kernel
  have hv : (1000000000 : Uint256).val = 1000000000 := by decide +kernel
  by_cases he : e = 0
  · subst e
    simp [before, CE4Deployed.before, CE4.before, epochDD, epochBase, cdoBase,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, hs, ht, hc, ha, hbb, hv]
  · simp [before, CE4Deployed.before, CE4.before, epochDD, epochBase, cdoBase,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, hs, ht, hc, ha, hbb, he]

theorem before_invBeforeRepair : InvBeforeRepair before := by
  refine ⟨?_, ?_, ?_, ?_, before_no_orphans, before_instant_epochs, ?_⟩
  · right; unfold Checkpoint; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · unfold OpenAPR0Accounting
    simp_rw [before_open_principal]
    simp only [Finset.sum_const_zero]
    decide +kernel
  · unfold ReserveBound; decide +kernel

theorem before_CandidateInvDBeforeRepair : CandidateInvDBeforeRepair before := ⟨before_deployState, before_invBeforeRepair⟩

/-- Successful execution of the generated public strategy entry, with
its configured CDO authorization, not an assumed summary transition. -/
theorem succeeds : ∃ v, secondRun = .success v secondActive := by
  obtain ⟨v, t, h⟩ := ok_of_okB second_succeeds
  refine ⟨v, ?_⟩
  unfold secondActive
  rw [h]

theorem actual_success : ∃ v, IdleCreditVault.requestInstantWithdraw ctx 1000000000 cdo
    (before.enterHop before.thisAddress (strategyOf before)) = .success v secondActive := by
  obtain ⟨v, h⟩ := succeeds
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  refine ⟨v, ?_⟩
  rw [hc, hs]
  exact run_success_iff.mp h

theorem after_deployState : DeployState after := by
  obtain ⟨v, h⟩ := actual_success
  have hi := strategy_requestInstantWithdraw_preserves_DeployState before_deployState h
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  simpa only [after, hc, hs] using hi

theorem after_not_CandidateInvDBeforeRepair : ¬ CandidateInvDBeforeRepair after := fun hi => after_no_orphans_fails hi.2.no_orphans

theorem before_not_CdoNoReceipts : ¬ CdoNoReceipts before := by
  intro h
  have hc : before.thisAddress = cdo := by decide +kernel
  unfold CdoNoReceipts at h
  rw [hc, observations.1] at h
  contradiction

theorem before_not_CandidateInvD : ¬ CandidateInvD before := fun h => before_not_CdoNoReceipts h.2.cdo_no_receipts

end ReceiptAlias

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy
/-- Historical all-state preservation is false for CandidateInvDBeforeRepair.
The repaired CandidateInvD excludes this pre-state through CdoNoReceipts.
The receipt recipient aliases the CDO share holder: burn/mint returns its
shares, while the existing receipt is incremented. This theorem asserts an
all-state code-invariant obstruction, not an end-user exploit or deployment
reachability of the entire pre-state. -/
theorem strategy_requestInstantWithdraw_can_break_CandidateInvDBeforeRepair :
    ∃ s t v, CandidateInvDBeforeRepair s ∧
      IdleCreditVault.requestInstantWithdraw Steps.Witness.ctx 1000000000 Steps.Witness.cdo
        (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
      DeployState (s.exitHop t s.thisAddress (strategyOf s)) ∧
      ¬ CandidateInvDBeforeRepair (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v, h⟩ := ReceiptAlias.actual_success
  have hc : ReceiptAlias.before.thisAddress = Steps.Witness.cdo := by decide +kernel
  have hs : strategyOf ReceiptAlias.before = Steps.Witness.strat := by decide +kernel
  refine ⟨ReceiptAlias.before, ReceiptAlias.secondActive, v, ReceiptAlias.before_CandidateInvDBeforeRepair,
    h, ?_, ?_⟩
  · simpa only [ReceiptAlias.after, hc, hs] using ReceiptAlias.after_deployState
  · simpa only [ReceiptAlias.after, hc, hs] using ReceiptAlias.after_not_CandidateInvDBeforeRepair

/-- Token calls preserve all deployed address words, including a tranche
address that happens to alias the underlying token. -/
theorem tokenHop_addrKeep {s t : ContractState} {u : Address}
    {bal' : Address → Uint256} {allow' : Address → Address → Uint256}
    (hh : ClaimCore.TokenHop s t u bal' allow') : Steps.AddrKeep s t := by
  refine ⟨hh.hthis, hh.hsender, fun k hk => ?_⟩
  cases k with
  | addr n => exact hh.hplain (.addr n) rfl
  | «scoped» c k =>
    cases k <;> simp only [Steps.IsAddrKey] at hk
    rename_i n
    by_cases hu : c = u.toNat
    · subst c
      exact hh.htk (.addr n) rfl ⟨fun _ => by simp, fun _ _ => by simp⟩
    · exact hh.hok c (.addr n) hk hu
  | _ => simp [Steps.IsAddrKey] at hk

/-- Assemble the deployment predicate after a faithful underlying-token hop.
The balance and allowance postconditions are discharged by actual generated
helper success in the public helper lemmas below. -/
theorem deployState_of_underlyingHop {s t : ContractState}
    {bal' : Address → Uint256} {allow' : Address → Address → Uint256}
    (hi : DeployState s)
    (hh : ClaimCore.TokenHop s t (tokenOf s) bal' allow')
    (ht : TokenConsistency t (tokenOf s) 0 2)
    (hfwd : ClaimCore.uallow t (tokenOf s) s.thisAddress (strategyOf s) = Tokens.ERC20.MAX_UINT256)
    (hrev : ClaimCore.uallow t (tokenOf s) (strategyOf s) s.thisAddress = 0) : DeployState t := by
  have ha := tokenHop_addrKeep hh
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hh.hplain (.addr 212) rfl)
  have htok : tokenOf t = tokenOf s := congrArg wordToAddress
    (hh.hplain (.addr IdleCDOEpochVariant.token.slot) rfl)
  have hct (n : Nat) := hh.hoc (strategyOf s).toNat n
    (Steps.natne hi.deployment.cdo.ne_strat.symm) (Steps.natne hi.deployment.cdo.strat_ne_tok)
  have hcb (k : StorageKey) := hh.hok (strategyOf s).toNat k
    (Steps.natne hi.deployment.cdo.ne_strat.symm) (Steps.natne hi.deployment.cdo.strat_ne_tok)
  refine ⟨deployment_of_keep hi.deployment ha (hh.hslot _), ?_, ?_, ?_, ?_⟩
  · rw [htok]
    exact ht
  · rw [hst]
    constructor
    · have hb (u : Fin (2 ^ 160)) := hcb (.map ERC20Upgradeable._balances.slot (Core.Address.ofNat u.val))
      simp_rw [hb]
      rw [hct]
      exact hi.strategy.balances_le_supply
    · exact (t.storageWords (.contractSlot (strategyOf s).toNat ERC20Upgradeable._totalSupply.slot)).isLt
  · unfold RecoveryInitialized
    rw [hst, hct]
    exact hi.initialized
  · constructor
    · simpa only [htok, hst, hh.hthis, Tokens.ERC20._allowances, ClaimCore.uallow] using hfwd
    · rw [hst, hh.hthis, hcb]
      exact hi.allowances.shares_to_strategy
    · simpa only [htok, hst, hh.hthis, Tokens.ERC20._allowances, ClaimCore.uallow] using hrev

/-- Every successful CDO SafeERC20 transfer preserves the entire corrected
deployment predicate. Token separation comes from deployment wiring. -/
theorem cdo_safeTransfer_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {dst : Address} {amount : Uint256} {v : Unit}
    (hi : DeployState s)
    (h : IdleCDOCreditVault._safeTransfer ctx (tokenOf s) dst amount s = .success v t) : DeployState t := by
  have hs : IdleCreditVault._safeTransfer ctx (tokenOf s) dst amount s = .success v t := by
    simpa only [IdleCDOCreditVault._safeTransfer, IdleCreditVault._safeTransfer] using h
  have hne := Steps.natne hi.deployment.cdo.ne_tok
  obtain ⟨_, _, hh⟩ := ClaimCore.safeTransfer_spec hne hs
  apply deployState_of_underlyingHop hi hh (safeTransfer_preserves_tokenConsistency hne hi.underlying hs)
  · rw [safeTransfer_preserves_allowance hne hs]
    exact hi.allowances.underlying_to_strategy
  · rw [safeTransfer_preserves_allowance hne hs]
    exact hi.allowances.no_reverse_underlying

/-- Every successful CDO SafeERC20 transferFrom preserves both full-domain
token worlds and the deployed MAX/MAX/zero allowances, even if caller roles
alias an allowance owner or spender. -/
theorem cdo_safeTransferFrom_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {src dst : Address} {amount : Uint256} {v : Unit}
    (hi : DeployState s)
    (h : IdleCDOCreditVault._safeTransferFrom ctx (tokenOf s) src dst amount s = .success v t) : DeployState t := by
  have hs : IdleCreditVault._safeTransferFrom ctx (tokenOf s) src dst amount s = .success v t := by
    simpa only [IdleCDOCreditVault._safeTransferFrom, IdleCreditVault._safeTransferFrom] using h
  have hne := Steps.natne hi.deployment.cdo.ne_tok
  obtain ⟨_, _, _, _, hh⟩ := ClaimCore.safeTransferFrom_spec hne hs
  apply deployState_of_underlyingHop hi hh (safeTransferFrom_preserves_tokenConsistency hne hi.underlying hs)
  · exact safeTransferFrom_preserves_extreme_allowance hne (Or.inr rfl)
      hi.allowances.underlying_to_strategy hs
  · exact safeTransferFrom_preserves_extreme_allowance hne (Or.inl rfl)
      hi.allowances.no_reverse_underlying hs


/-- A CDO transition which leaves parked token/storage worlds and deployed
address words unchanged preserves every corrected deployment component. -/
theorem deployState_of_parkedKeep {s t : ContractState} (hi : DeployState s)
    (ha : Steps.AddrKeep s t)
    (hp : t.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot =
      s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot)
    (hc : ∀ c n, t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n))
    (hk : ∀ c k, t.storageWords (.scoped c k) = s.storageWords (.scoped c k)) : DeployState t := by
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (ha.keys (.addr 212) trivial)
  have htok : tokenOf t = tokenOf s := congrArg wordToAddress
    (ha.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
  refine ⟨deployment_of_keep hi.deployment ha hp, ?_, ?_, ?_, ?_⟩
  · rw [htok]
    constructor
    · simp_rw [hk]; rw [hc]; exact hi.underlying.balances_le_supply
    · exact (t.storageWords (.contractSlot (tokenOf s).toNat Tokens.ERC20._totalSupply.slot)).isLt
  · rw [hst]
    constructor
    · simp_rw [hk]; rw [hc]; exact hi.strategy.balances_le_supply
    · exact (t.storageWords (.contractSlot (strategyOf s).toNat ERC20Upgradeable._totalSupply.slot)).isLt
  · unfold RecoveryInitialized
    rw [hst, hc]
    exact hi.initialized
  · constructor
    · rw [htok, hst, ha.this_eq, hk]
      exact hi.allowances.underlying_to_strategy
    · rw [hst, ha.this_eq, hk]
      exact hi.allowances.shares_to_strategy
    · rw [htok, hst, ha.this_eq, hk]
      exact hi.allowances.no_reverse_underlying

/-- Fixed address parameters allow Hoare composition through address reads
without assuming a token/strategy configuration of intermediate states. -/
def cdoDeployFrm (tok strat : Address) : Frm where
  R := Steps.AddrKeep
  I := fun s => DeployState s ∧ tokenOf s = tok ∧ strategyOf s = strat
  refl := Steps.AddrKeep.refl
  trans := Steps.AddrKeep.trans

theorem cdoDeployFrm_of {tok strat : Address} {s t : ContractState}
    (hi : (cdoDeployFrm tok strat).I s) (ha : Steps.AddrKeep s t) (hd : DeployState t) :
    (cdoDeployFrm tok strat).R s t ∧ (cdoDeployFrm tok strat).I t := by
  refine ⟨ha, hd, ?_, ?_⟩
  · exact (congrArg wordToAddress (ha.keys (.addr IdleCDOEpochVariant.token.slot) trivial)).trans hi.2.1
  · exact (congrArg wordToAddress (ha.keys (.addr 212) trivial)).trans hi.2.2

theorem cdoDeployFrm_writeSlot (tok strat : Address) (n : Nat) (v : Uint256)
    (hn : n ≠ IdleCDOEpochVariant.isProgrammableBorrower.slot) :
    ∀ s, (cdoDeployFrm tok strat).I s → (cdoDeployFrm tok strat).R s (s.writeSlot n v) ∧
      (cdoDeployFrm tok strat).I (s.writeSlot n v) := by
  intro s hi
  have ha := Steps.AddrKeep.writeSlot s n v
  apply cdoDeployFrm_of hi ha
  apply deployState_of_parkedKeep hi.1 ha
  · exact ContractState.readSlot_writeSlot_other s (Ne.symm hn) v
  · intro c m; simp [ContractState.writeSlot]
  · intro c k; simp [ContractState.writeSlot]

theorem cdoDeployFrm_mapState (tok strat : Address) (n : Nat) (a : Address) (v : Uint256) :
    ∀ s, (cdoDeployFrm tok strat).I s → (cdoDeployFrm tok strat).R s (mapState s n a v) ∧
      (cdoDeployFrm tok strat).I (mapState s n a v) := by
  intro s hi
  have ha := Steps.AddrKeep.mapState s n a v
  apply cdoDeployFrm_of hi ha
  apply deployState_of_parkedKeep hi.1 ha
  · exact mapState_readSlot s n a v _
  · intro c m; simp [mapState, ContractState.writeMap]
  · intro c k; simp [mapState, ContractState.writeMap]

theorem cdoDeployFrm_withCallsRd (tok strat : Address) :
    ∀ s c r, (cdoDeployFrm tok strat).I s → (cdoDeployFrm tok strat).R s (withCallsRd s c r) ∧
      (cdoDeployFrm tok strat).I (withCallsRd s c r) := by
  intro s c r hi
  have ha : Steps.AddrKeep s (withCallsRd s c r) := ⟨rfl, rfl, fun _ _ => rfl⟩
  exact cdoDeployFrm_of hi ha (deployState_of_parkedKeep hi.1 ha rfl (fun _ _ => rfl) (fun _ _ => rfl))

theorem cdoDeployFrm_withEvent (tok strat : Address) :
    ∀ s e, (cdoDeployFrm tok strat).I s → (cdoDeployFrm tok strat).R s (withEvent s e) ∧
      (cdoDeployFrm tok strat).I (withEvent s e) := by
  intro s e hi
  have ha : Steps.AddrKeep s (withEvent s e) := ⟨rfl, rfl, fun _ _ => rfl⟩
  exact cdoDeployFrm_of hi ha (deployState_of_parkedKeep hi.1 ha rfl (fun _ _ => rfl) (fun _ _ => rfl))

theorem cdoDeployFrm_viewRet (tok strat : Address) :
    ∀ s t, (cdoDeployFrm tok strat).I s → (cdoDeployFrm tok strat).R s (viewRet s t) ∧
      (cdoDeployFrm tok strat).I (viewRet s t) := by
  intro s t hi
  have ha : Steps.AddrKeep s (viewRet s t) := ⟨rfl, rfl, fun _ _ => rfl⟩
  exact cdoDeployFrm_of hi ha (deployState_of_parkedKeep hi.1 ha rfl (fun _ _ => rfl) (fun _ _ => rfl))

theorem cdoDeployFrm_mulI (tok strat : Address) (a b : Core.Int256) :
    Hoare (cdoDeployFrm tok strat) (Stdlib.Math.mulPanic a b : Contract Core.Int256) :=
  Hoare.stateless (fun _ _ _ h => (mulI_success.mp h).2)

theorem cdoDeployFrm_divI (tok strat : Address) (a b : Core.Int256) :
    Hoare (cdoDeployFrm tok strat) (Stdlib.Math.divPanic a b : Contract Core.Int256) :=
  Hoare.stateless (fun _ _ _ h => (divI_success h).2.2.2)

theorem cdoDeployFrm_safeTransfer (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._safeTransfer ctx tok dst amount) := by
  intro s v t hi h
  rw [← hi.2.1] at h
  have hs : IdleCreditVault._safeTransfer ctx (tokenOf s) dst amount s = .success v t := by
    simpa only [IdleCDOCreditVault._safeTransfer, IdleCreditVault._safeTransfer] using h
  have hh := (ClaimCore.safeTransfer_spec (Steps.natne hi.1.deployment.cdo.ne_tok) hs).2.2
  exact cdoDeployFrm_of hi (tokenHop_addrKeep hh) (cdo_safeTransfer_preserves_DeployState hi.1 h)

theorem cdoDeployFrm_safeTransferFrom (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (src dst : Address) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._safeTransferFrom ctx tok src dst amount) := by
  intro s v t hi h
  rw [← hi.2.1] at h
  have hs : IdleCreditVault._safeTransferFrom ctx (tokenOf s) src dst amount s = .success v t := by
    simpa only [IdleCDOCreditVault._safeTransferFrom, IdleCreditVault._safeTransferFrom] using h
  have hh := (ClaimCore.safeTransferFrom_spec (Steps.natne hi.1.deployment.cdo.ne_tok) hs).2.2.2.2
  exact cdoDeployFrm_of hi (tokenHop_addrKeep hh) (cdo_safeTransferFrom_preserves_DeployState hi.1 h)

theorem cdoDeployFrm_transferUnderlyingsFrom (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (src dst : Address) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._transferUnderlyingsFrom ctx src dst amount) := by
  simp only [IdleCDOCreditVault._transferUnderlyingsFrom]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := ha
  have hat : a = tok := he.trans hi.2.1
  rw [hat]
  exact cdoDeployFrm_safeTransferFrom _ _ _ _ _ _

theorem cdoDeployFrm_transferUnderlyings (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._transferUnderlyings ctx dst amount) := by
  simp only [IdleCDOCreditVault._transferUnderlyings]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := ha
  have hat : a = tok := he.trans hi.2.1
  rw [hat]
  exact cdoDeployFrm_safeTransfer _ _ _ _ _


/-- Management accrual mutates only CDO accounting scalars. All token
worlds, approvals and recovery initialization remain deployed. -/
theorem cdoDeployFrm_accrueManagementFee (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._accrueManagementFee ctx) := by
  simp -zeta only [IdleCDOCreditVault._accrueManagementFee,
    IdleCDOCreditVault._managedContractValue, IdleCDOCreditVault._contractTokenBalance,
    IdleCDOCreditVault._calculateManagementFee, IdleCDOCreditVault._strategyEpochNumber]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact cdoDeployFrm_writeSlot _ _ _ _ (by decide +kernel)
    | exact cdoDeployFrm_withCallsRd _ _
    | exact cdoDeployFrm_viewRet _ _

theorem cdoDeployFrm_getContractValue (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault.getContractValue ctx) := by
  simp only [IdleCDOCreditVault.getContractValue, IdleCDOCreditVault._erc20BalanceOf]
  repeat' hoare_step
  all_goals exact cdoDeployFrm_withCallsRd _ _

theorem cdoDeployFrm_virtualPriceAux (tok strat tr : Address)
    (nav lastNav lastTrancheNav split : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._virtualPriceAux tr nav lastNav lastTrancheNav split) := by
  simp -zeta only [IdleCDOCreditVault._virtualPriceAux, IdleCDOCreditVault._trancheSupply,
    IdleCDOCreditVault._tranchePrice, IdleCDOCreditVault._performanceFee]
  repeat' (first | exact cdoDeployFrm_mulI _ _ _ _ | exact cdoDeployFrm_divI _ _ _ _ | apply_assumption | hoare_jp | hoare_step)
  all_goals first | exact cdoDeployFrm_withCallsRd _ _ | exact cdoDeployFrm_viewRet _ _

theorem cdoDeployFrm_updateAccounting (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._updateAccounting ctx) := by
  simp -zeta only [IdleCDOCreditVault._updateAccounting, IdleCDOCreditVault._emergencyShutdown]
  repeat' (first
    | exact cdoDeployFrm_accrueManagementFee _ _ _
    | exact cdoDeployFrm_getContractValue _ _ _
    | exact cdoDeployFrm_virtualPriceAux _ _ _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals exact cdoDeployFrm_writeSlot _ _ _ _ (by decide +kernel)

theorem cdoDeployFrm_forceUpdateAccounting (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._forceUpdateAccounting ctx) := by
  simp -zeta only [IdleCDOCreditVault._forceUpdateAccounting]
  repeat' (first | exact cdoDeployFrm_updateAccounting _ _ _ | apply_assumption | hoare_jp | hoare_step)
  all_goals exact cdoDeployFrm_writeSlot _ _ _ _ (by decide +kernel)



/-- A coordinate adapter for deployment token obligations while the strategy
is active. Its fixed addresses are supplied by the input deployment wiring. -/
structure StrategyTokenState (cdo strat tok : Address) (s : ContractState) : Prop where
  active : ActiveTokenConsistency s 101 103
  underlying : TokenConsistency s tok 0 2
  shares : s.storageWords (.map2 102 cdo strat) = ERC20Upgradeable.MAX_UINT256
  forward : ClaimCore.uallow s tok cdo strat = Tokens.ERC20.MAX_UINT256
  reverse : ClaimCore.uallow s tok strat cdo = 0
  initialized : s.readSlot 231 ≠ 0
  this_eq : s.thisAddress = strat
  sender_eq : s.sender = cdo
  cdo_eq : s.readAddrSlot 205 = cdo
  token_eq : s.readAddrSlot 201 = tok
  underlying_eq : s.readAddrSlot 204 = tok
  ne_token : strat.toNat ≠ tok.toNat

structure StrategyTokenFrame (strat tok : Address) (s t : ContractState) : Prop where
  addr : Steps.AddrKeep s t
  parked : KeyAgree (fun c => c = strat.toNat ∨ c = tok.toNat) s t
  allowances : ∀ a b, t.storageWords (.map2 102 a b) = s.storageWords (.map2 102 a b)

def strategyTokenFrm (cdo strat tok : Address) : Frm where
  R := StrategyTokenFrame strat tok
  I := StrategyTokenState cdo strat tok
  refl := fun s => ⟨Steps.AddrKeep.refl s, keyAgree_refl _ s, fun _ _ => rfl⟩
  trans := fun h1 h2 => ⟨h1.addr.trans h2.addr, keyAgree_trans h1.parked h2.parked,
    fun a b => (h2.allowances a b).trans (h1.allowances a b)⟩

theorem strategyTokenFrm_of {cdo strat tok : Address} {s t : ContractState}
    (hi : StrategyTokenState cdo strat tok s) (hf : StrategyTokenFrame strat tok s t)
    (ha : ActiveTokenConsistency t 101 103) (hu : TokenConsistency t tok 0 2)
    (hforward : ClaimCore.uallow t tok cdo strat = Tokens.ERC20.MAX_UINT256)
    (hreverse : ClaimCore.uallow t tok strat cdo = 0) (hflag : t.readSlot 231 ≠ 0) :
    (strategyTokenFrm cdo strat tok).R s t ∧ (strategyTokenFrm cdo strat tok).I t := by
  refine ⟨hf, ha, hu, ?_, hforward, hreverse, hflag, ?_, ?_, ?_, ?_, ?_, hi.ne_token⟩
  · rw [hf.allowances]; exact hi.shares
  · exact hf.addr.this_eq.trans hi.this_eq
  · exact hf.addr.sender_eq.trans hi.sender_eq
  · exact (congrArg wordToAddress (hf.addr.keys (.addr 205) trivial)).trans hi.cdo_eq
  · exact (congrArg wordToAddress (hf.addr.keys (.addr 201) trivial)).trans hi.token_eq
  · exact (congrArg wordToAddress (hf.addr.keys (.addr 204) trivial)).trans hi.underlying_eq

theorem strategyTokenFrm_of_storage {cdo strat tok : Address} {s t : ContractState}
    (hi : StrategyTokenState cdo strat tok s) (hw : t.storageWords = s.storageWords)
    (ht : t.thisAddress = s.thisAddress) (hs : t.sender = s.sender) :
    (strategyTokenFrm cdo strat tok).R s t ∧ (strategyTokenFrm cdo strat tok).I t := by
  have hf : StrategyTokenFrame strat tok s t :=
    ⟨⟨ht, hs, fun _ _ => by rw [hw]⟩, keyAgree_of_storageWords hw, fun _ _ => by rw [hw]⟩
  apply strategyTokenFrm_of hi hf
  · exact activeTokenConsistency_of_storage hi.active (congrFun hw (.slot 103))
      (fun a => congrFun hw (.map 101 a))
  · constructor
    · rw [hw]; exact hi.underlying.balances_le_supply
    · exact (t.storageWords (.contractSlot tok.toNat 2)).isLt
  · change t.storageWords (.scoped tok.toNat (.map2 1 cdo strat)) = _
    rw [hw]; exact hi.forward
  · change t.storageWords (.scoped tok.toNat (.map2 1 strat cdo)) = _
    rw [hw]; exact hi.reverse
  · change t.storageWords (.slot 231) ≠ 0
    rw [hw]; exact hi.initialized

theorem strategyTokenFrm_withCallsRd (cdo strat tok : Address) :
    ∀ s c r, (strategyTokenFrm cdo strat tok).I s →
      (strategyTokenFrm cdo strat tok).R s (withCallsRd s c r) ∧
      (strategyTokenFrm cdo strat tok).I (withCallsRd s c r) := by
  intro s c r hi
  exact strategyTokenFrm_of_storage hi rfl rfl rfl

theorem strategyTokenFrm_withEvent (cdo strat tok : Address) :
    ∀ s e, (strategyTokenFrm cdo strat tok).I s →
      (strategyTokenFrm cdo strat tok).R s (withEvent s e) ∧
      (strategyTokenFrm cdo strat tok).I (withEvent s e) := by
  intro s e hi
  exact strategyTokenFrm_of_storage hi rfl rfl rfl

theorem strategyTokenFrm_viewRet (cdo strat tok : Address) :
    ∀ s t, (strategyTokenFrm cdo strat tok).I s →
      (strategyTokenFrm cdo strat tok).R s (viewRet s t) ∧
      (strategyTokenFrm cdo strat tok).I (viewRet s t) := by
  intro s t hi
  exact strategyTokenFrm_of_storage hi rfl rfl rfl

theorem tokenHop_keyAgree {s t : ContractState} {tok : Address}
    {bal' : Address → Uint256} {allow' : Address → Address → Uint256}
    (hh : ClaimCore.TokenHop s t tok bal' allow') :
    KeyAgree (fun c => c = s.thisAddress.toNat ∨ c = tok.toNat) s t := by
  intro k hk
  cases k <;> simp only [Fixed, not_or] at hk
  all_goals first
    | exact hh.hoc _ _ hk.1 hk.2
    | exact hh.hok _ _ hk.1 hk.2

theorem strategyTokenFrm_of_tokenHop {cdo strat tok : Address} {s t : ContractState}
    {bal' : Address → Uint256} {allow' : Address → Address → Uint256}
    (hi : StrategyTokenState cdo strat tok s) (hh : ClaimCore.TokenHop s t tok bal' allow')
    (hu : TokenConsistency t tok 0 2)
    (hforward : ClaimCore.uallow t tok cdo strat = Tokens.ERC20.MAX_UINT256)
    (hreverse : ClaimCore.uallow t tok strat cdo = 0) :
    (strategyTokenFrm cdo strat tok).R s t ∧ (strategyTokenFrm cdo strat tok).I t := by
  have hp := tokenHop_keyAgree hh
  rw [hi.this_eq] at hp
  have hf : StrategyTokenFrame strat tok s t :=
    ⟨tokenHop_addrKeep hh, hp, fun a b => hh.hplain (.map2 102 a b) rfl⟩
  apply strategyTokenFrm_of hi hf (tokenHop_preserves_activeTokenConsistency hi.active hh) hu hforward hreverse
  · rw [show t.readSlot 231 = s.readSlot 231 from hh.hslot 231]
    exact hi.initialized

theorem strategyTokenFrm_safeTransfer (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._safeTransfer ctx tok dst amount) := by
  intro s v t hi h
  have hne : s.thisAddress.toNat ≠ tok.toNat := by rw [hi.this_eq]; exact hi.ne_token
  have hh := (ClaimCore.safeTransfer_spec hne h).2.2
  apply strategyTokenFrm_of_tokenHop hi hh (safeTransfer_preserves_tokenConsistency hne hi.underlying h)
  · rw [safeTransfer_preserves_allowance hne h]; exact hi.forward
  · rw [safeTransfer_preserves_allowance hne h]; exact hi.reverse

theorem strategyTokenFrm_safeTransferFrom (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext)
    (src dst : Address) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._safeTransferFrom ctx tok src dst amount) := by
  intro s v t hi h
  have hne : s.thisAddress.toNat ≠ tok.toNat := by rw [hi.this_eq]; exact hi.ne_token
  have hh := (ClaimCore.safeTransferFrom_spec hne h).2.2.2.2
  apply strategyTokenFrm_of_tokenHop hi hh (safeTransferFrom_preserves_tokenConsistency hne hi.underlying h)
  · exact safeTransferFrom_preserves_extreme_allowance hne (Or.inr rfl) hi.forward h
  · exact safeTransferFrom_preserves_extreme_allowance hne (Or.inl rfl) hi.reverse h


theorem strategyTokenFrame_of_protected {strat tok : Address} {s t : ContractState}
    (hf : StrategyRequestFrame s t) : StrategyTokenFrame strat tok s t := by
  refine ⟨strategyRequestFrame_addrKeep hf, ?_, fun a b => hf.keys (.map2 102 a b) trivial⟩
  intro k hk
  cases k <;> simp only [Fixed] at hk
  all_goals exact hf.keys _ trivial

theorem strategyTokenFrm_of_ownFrame {cdo strat tok : Address} {s t : ContractState}
    (hi : StrategyTokenState cdo strat tok s) (hf : StrategyTokenFrame strat tok s t)
    (ha : ActiveTokenConsistency t 101 103) (hflag : t.readSlot 231 ≠ 0)
    (hc : ∀ c n, t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n))
    (hk : ∀ c k, t.storageWords (.scoped c k) = s.storageWords (.scoped c k)) :
    (strategyTokenFrm cdo strat tok).R s t ∧ (strategyTokenFrm cdo strat tok).I t := by
  apply strategyTokenFrm_of hi hf ha _ _ _ hflag
  · constructor
    · simp_rw [hk]; rw [hc]; exact hi.underlying.balances_le_supply
    · exact (t.storageWords (.contractSlot tok.toNat 2)).isLt
  · change t.storageWords (.scoped tok.toNat (.map2 1 cdo strat)) = _
    rw [hk]; exact hi.forward
  · change t.storageWords (.scoped tok.toNat (.map2 1 strat cdo)) = _
    rw [hk]; exact hi.reverse

theorem strategyTokenFrm_of_tokenEffect {cdo strat tok : Address} {s t : ContractState}
    (hi : StrategyTokenState cdo strat tok s)
    (ht : t.thisAddress = s.thisAddress) (hs : t.sender = s.sender)
    (ha : ActiveTokenConsistency t 101 103)
    (hk : ∀ k, k ≠ .slot 103 → (∀ a, k ≠ .map 101 a) → t.storageWords k = s.storageWords k) :
    (strategyTokenFrm cdo strat tok).R s t ∧ (strategyTokenFrm cdo strat tok).I t := by
  have hf : StrategyRequestFrame s t := by
    refine ⟨ht, hs, fun k hprot => ?_⟩
    apply hk
    · cases k <;> simp [StrategyRequestProtected] at hprot <;> simp
    · intro a; cases k <;> simp [StrategyRequestProtected] at hprot <;> simp
  apply strategyTokenFrm_of_ownFrame hi (strategyTokenFrame_of_protected hf) ha
  · change t.storageWords (.slot 231) ≠ 0
    rw [hk (.slot 231) (by simp) (fun _ => by simp)]
    exact hi.initialized
  · intro c n; exact hf.keys (.contractSlot c n) trivial
  · intro c k; exact hf.keys (.scoped c k) trivial

theorem strategyTokenFrm_mint (cdo strat tok user : Address) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._mint user amount) := by
  intro s v t hi h
  obtain ⟨_, ht, hs, hk⟩ := Steps.strategyMint_success h
  apply strategyTokenFrm_of_tokenEffect hi ht hs (strategy_mint_preserves_activeTokenConsistency hi.active h)
  intro k hslot hmap
  rw [hk]
  simp [hslot, hmap user]

theorem strategyTokenFrm_burn (cdo strat tok user : Address) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._burn user amount) := by
  intro s v t hi h
  obtain ⟨_, _, ht, hs, hk⟩ := Steps.strategyBurn_success h
  apply strategyTokenFrm_of_tokenEffect hi ht hs (strategy_burn_preserves_activeTokenConsistency hi.active h)
  intro k hslot hmap
  rw [hk]
  simp [hslot, hmap user]

theorem strategyTokenFrm_ensureInitialized (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._ensureDefaultRecoveryInitialized ctx) := by
  intro s v t hi h
  obtain ⟨hk, ht, hs⟩ := Steps._ensureDefaultRecoveryInitialized_success h
  apply strategyTokenFrm_of_storage hi _ ht hs
  funext k
  rw [hk]
  simp [Steps.recoveryInitializedWords, hi.initialized]

theorem strategyTokenFrm_writeSlot (cdo strat tok : Address) (n : Nat) (v : Uint256)
    (hn : n ≠ 103) (hflag : n ≠ 231) :
    ∀ s, (strategyTokenFrm cdo strat tok).I s → (strategyTokenFrm cdo strat tok).R s (s.writeSlot n v) ∧
      (strategyTokenFrm cdo strat tok).I (s.writeSlot n v) := by
  intro s hi
  have hf : StrategyRequestFrame s (s.writeSlot n v) := by
    refine ⟨rfl, rfl, fun k hk => ?_⟩
    cases k <;> simp [StrategyRequestProtected] at hk <;> simp [ContractState.writeSlot]
  apply strategyTokenFrm_of_ownFrame hi (strategyTokenFrame_of_protected hf)
  · exact activeTokenConsistency_of_storage hi.active
      (ContractState.readSlot_writeSlot_other s (Ne.symm hn) v)
      (fun a => by simp [ContractState.readMap, ContractState.storageMap, ContractState.writeSlot])
  · rw [ContractState.readSlot_writeSlot_other s (Ne.symm hflag) v]
    exact hi.initialized
  · intro c m; exact hf.keys (.contractSlot c m) trivial
  · intro c k; exact hf.keys (.scoped c k) trivial

theorem strategyTokenFrm_mapState (cdo strat tok : Address) (n : Nat) (a : Address) (v : Uint256)
    (hn : n ≠ 101) :
    ∀ s, (strategyTokenFrm cdo strat tok).I s → (strategyTokenFrm cdo strat tok).R s (mapState s n a v) ∧
      (strategyTokenFrm cdo strat tok).I (mapState s n a v) := by
  intro s hi
  have hf : StrategyRequestFrame s (mapState s n a v) := by
    refine ⟨rfl, rfl, fun k hk => ?_⟩
    cases k <;> simp [StrategyRequestProtected] at hk <;> simp [mapState, ContractState.writeMap]
  apply strategyTokenFrm_of_ownFrame hi (strategyTokenFrame_of_protected hf)
  · exact activeTokenConsistency_of_storage hi.active (mapState_readSlot s n a v 103)
      (fun u => by simp [ContractState.readMap, ContractState.storageMap, mapState, ContractState.writeMap, Ne.symm hn])
  · rw [mapState_readSlot]; exact hi.initialized
  · intro c m; exact hf.keys (.contractSlot c m) trivial
  · intro c k; exact hf.keys (.scoped c k) trivial

theorem strategyTokenFrm_writeMapChain (cdo strat tok : Address) :
    ∀ s n ks o v, (strategyTokenFrm cdo strat tok).I s →
      (strategyTokenFrm cdo strat tok).R s (s.writeMapChain n ks o v) ∧
      (strategyTokenFrm cdo strat tok).I (s.writeMapChain n ks o v) := by
  intro s n ks o v hi
  have hf : StrategyRequestFrame s (s.writeMapChain n ks o v) := by
    refine ⟨rfl, rfl, fun k hk => ?_⟩
    cases k <;> simp [StrategyRequestProtected] at hk <;> simp [ContractState.writeMapChain]
  apply strategyTokenFrm_of_ownFrame hi (strategyTokenFrame_of_protected hf)
  · apply activeTokenConsistency_of_storage hi.active
    · simp [ContractState.readSlot, ContractState.storage, ContractState.writeMapChain]
    · intro a; simp [ContractState.readMap, ContractState.storageMap, ContractState.writeMapChain]
  · simpa only [show (s.writeMapChain n ks o v).readSlot 231 = s.readSlot 231 from by
      simp [ContractState.readSlot, ContractState.storage, ContractState.writeMapChain]] using hi.initialized
  · intro c m; exact hf.keys (.contractSlot c m) trivial
  · intro c k; exact hf.keys (.scoped c k) trivial

theorem strategyTokenFrm_writeMapUint (cdo strat tok : Address) (n : Nat) (k v : Uint256) :
    ∀ s, (strategyTokenFrm cdo strat tok).I s →
      (strategyTokenFrm cdo strat tok).R s (s.writeMapUint n k v) ∧
      (strategyTokenFrm cdo strat tok).I (s.writeMapUint n k v) := by
  intro s hi
  have hf : StrategyRequestFrame s (s.writeMapUint n k v) := by
    refine ⟨rfl, rfl, fun key hk => ?_⟩
    cases key <;> simp [StrategyRequestProtected] at hk <;> simp [ContractState.writeMapUint]
  apply strategyTokenFrm_of_ownFrame hi (strategyTokenFrame_of_protected hf)
  · apply activeTokenConsistency_of_storage hi.active
    · simp [ContractState.readSlot, ContractState.storage, ContractState.writeMapUint]
    · intro a; simp [ContractState.readMap, ContractState.storageMap, ContractState.writeMapUint]
  · simpa only [show (s.writeMapUint n k v).readSlot 231 = s.readSlot 231 from by
      simp [ContractState.readSlot, ContractState.storage, ContractState.writeMapUint]] using hi.initialized
  · intro c m; exact hf.keys (.contractSlot c m) trivial
  · intro c key; exact hf.keys (.scoped c key) trivial


theorem enterHop_contractSlot_other (s : ContractState) (caller callee : Address)
    (c n : Nat) (hc : c ≠ caller.toNat) (_hd : c ≠ callee.toNat) :
    (s.enterHop caller callee).storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
  simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords, hc]

theorem enterHop_scoped_other (s : ContractState) (caller callee : Address)
    (c : Nat) (k : StorageKey) (hc : c ≠ caller.toNat) (_hd : c ≠ callee.toNat) :
    (s.enterHop caller callee).storageWords (.scoped c k) = s.storageWords (.scoped c k) := by
  simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords, hc]

theorem exitHop_contractSlot_other_word (s t : ContractState) (caller callee : Address)
    (c n : Nat) (_hc : c ≠ caller.toNat) (hd : c ≠ callee.toNat) :
    (s.exitHop t caller callee).storageWords (.contractSlot c n) = t.storageWords (.contractSlot c n) := by
  simp [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords, hd]

theorem exitHop_scoped_other_word (s t : ContractState) (caller callee : Address)
    (c : Nat) (k : StorageKey) (_hc : c ≠ caller.toNat) (hd : c ≠ callee.toNat) :
    (s.exitHop t caller callee).storageWords (.scoped c k) = t.storageWords (.scoped c k) := by
  simp [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords, hd]

theorem tokenConsistency_enterHop_other {s : ContractState} {caller callee tok : Address}
    {balancesSlot supplySlot : Nat}
    (hc : tok.toNat ≠ caller.toNat) (hd : tok.toNat ≠ callee.toNat)
    (hi : TokenConsistency s tok balancesSlot supplySlot) :
    TokenConsistency (s.enterHop caller callee) tok balancesSlot supplySlot := by
  constructor
  · have hb (u : Fin (2 ^ 160)) := enterHop_scoped_other s caller callee tok.toNat
      (.map balancesSlot (Core.Address.ofNat u.val)) hc hd
    simp_rw [hb]
    rw [enterHop_contractSlot_other s caller callee tok.toNat supplySlot hc hd]
    exact hi.balances_le_supply
  · exact ((s.enterHop caller callee).storageWords (.contractSlot tok.toNat supplySlot)).isLt

/-- No additional state assumption: deployment wiring and the generated
enterHop operation establish the strategy coordinate adapter. -/
theorem strategyTokenState_enter {s : ContractState} (hi : DeployState s) :
    StrategyTokenState s.thisAddress (strategyOf s) (tokenOf s)
      (s.enterHop s.thisAddress (strategyOf s)) := by
  have huc := Steps.natne hi.deployment.cdo.ne_tok.symm
  have hus := Steps.natne hi.deployment.cdo.strat_ne_tok.symm
  refine ⟨tokenConsistency_enterHop hi.strategy,
    tokenConsistency_enterHop_other huc hus hi.underlying, ?_, ?_, ?_, ?_, rfl, rfl,
    ?_, ?_, ?_, Steps.natne hi.deployment.cdo.strat_ne_tok⟩
  · rw [ClaimCore.enterHop_plainNonSlot s s.thisAddress (strategyOf s) (.map2 102 s.thisAddress (strategyOf s)) rfl]
    exact hi.allowances.shares_to_strategy
  · change (s.enterHop s.thisAddress (strategyOf s)).storageWords
      (.scoped (tokenOf s).toNat (.map2 1 s.thisAddress (strategyOf s))) = _
    rw [enterHop_scoped_other s _ _ _ _ huc hus]
    exact hi.allowances.underlying_to_strategy
  · change (s.enterHop s.thisAddress (strategyOf s)).storageWords
      (.scoped (tokenOf s).toNat (.map2 1 (strategyOf s) s.thisAddress)) = _
    rw [enterHop_scoped_other s _ _ _ _ huc hus]
    exact hi.allowances.no_reverse_underlying
  · change (s.enterHop s.thisAddress (strategyOf s)).storageWords (.slot 231) ≠ 0
    rw [ClaimCore.enterHop_slot]
    exact hi.initialized
  · exact hi.deployment.cdo.strat_cdo
  · exact hi.deployment.strategy_token
  · exact hi.deployment.cdo.strat_tok

theorem strategyToken_exit_callerSlot {s t : ContractState}
    (hi : DeployState s)
    (hf : StrategyTokenFrame (strategyOf s) (tokenOf s)
      (s.enterHop s.thisAddress (strategyOf s)) t) (n : Nat) :
    (s.exitHop t s.thisAddress (strategyOf s)).readSlot n = s.readSlot n := by
  have he := hf.parked (.contractSlot s.thisAddress.toNat n)
    (by simpa only [Fixed, not_or] using
      And.intro (Steps.natne hi.deployment.cdo.ne_strat) (Steps.natne hi.deployment.cdo.ne_tok))
  change (s.exitHop t s.thisAddress (strategyOf s)).storageWords (.slot n) = s.storageWords (.slot n)
  simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords] at he ⊢
  rw [he]
  simp [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords]

/-- Restore the caller's world after any composed strategy body preserving
its coordinate adapter and frame. The public lemmas supply these from the
actual generated execution; they are not deployment assumptions. -/
theorem deployState_of_strategyToken_exit {s t : ContractState}
    (hi : DeployState s)
    (hf : StrategyTokenFrame (strategyOf s) (tokenOf s)
      (s.enterHop s.thisAddress (strategyOf s)) t)
    (ht : StrategyTokenState s.thisAddress (strategyOf s) (tokenOf s) t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  let e := s.exitHop t s.thisAddress (strategyOf s)
  have hne := Steps.natne hi.deployment.cdo.ne_strat
  have huc := Steps.natne hi.deployment.cdo.ne_tok.symm
  have hus := Steps.natne hi.deployment.cdo.strat_ne_tok.symm
  have ha : Steps.AddrKeep s e := by
    have hh := Steps.AddrKeep.hop (f := fun _ => t) hne hf.addr
    exact ⟨rfl, rfl, hh.keys⟩
  have hst : strategyOf e = strategyOf s := congrArg wordToAddress (ha.keys (.addr 212) trivial)
  have htok : tokenOf e = tokenOf s := congrArg wordToAddress
    (ha.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
  have hct (n : Nat) := exitHop_contractSlot_other_word s t s.thisAddress (strategyOf s) (tokenOf s).toNat n huc hus
  have hcb (k : StorageKey) := exitHop_scoped_other_word s t s.thisAddress (strategyOf s) (tokenOf s).toNat k huc hus
  refine ⟨deployment_of_keep hi.deployment ha (strategyToken_exit_callerSlot hi hf _), ?_, ?_, ?_, ?_⟩
  · rw [htok]
    constructor
    · have hb (u : Fin (2 ^ 160)) : e.storageWords (.scoped (tokenOf s).toNat
          (.map 0 (Core.Address.ofNat u.val))) = t.storageWords (.scoped (tokenOf s).toNat
          (.map 0 (Core.Address.ofNat u.val))) := hcb (.map 0 (Core.Address.ofNat u.val))
      change (∑ u : Fin (2 ^ 160), (e.storageWords (.scoped (tokenOf s).toNat
        (.map 0 (Core.Address.ofNat u.val)))).val) ≤ (e.storageWords (.contractSlot (tokenOf s).toNat 2)).val
      simp_rw [hb]
      rw [hct 2]
      exact ht.underlying.balances_le_supply
    · exact (e.storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
  · rw [hst]; exact tokenConsistency_exitHop hne ht.active
  · unfold RecoveryInitialized
    rw [hst]
    change e.storageWords (.contractSlot (strategyOf s).toNat 231) ≠ 0
    rw [ClaimCore.exitHop_contractSlot_callee s t _ _ hne]
    exact ht.initialized
  · constructor
    · rw [htok, hst, ha.this_eq]
      change e.storageWords (.scoped (tokenOf s).toNat (.map2 1 s.thisAddress (strategyOf s))) = _
      rw [hcb]; exact ht.forward
    · rw [hst, ha.this_eq]
      change e.storageWords (.scoped (strategyOf s).toNat (.map2 102 s.thisAddress (strategyOf s))) = _
      rw [ClaimCore.exitHop_scoped_callee s t _ _ hne _ rfl]
      exact ht.shares
    · rw [htok, hst, ha.this_eq]
      change e.storageWords (.scoped (tokenOf s).toNat (.map2 1 (strategyOf s) s.thisAddress)) = _
      rw [hcb]; exact ht.reverse


theorem strategyTokenFrm_safeTransferFrom_read (cdo strat tok token src dst : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, StrategyTokenState cdo strat tok s ∧ token = s.readAddrSlot 204) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._safeTransferFrom ctx token src dst amount) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans hi.underlying_eq]
  exact strategyTokenFrm_safeTransferFrom _ _ _ _ _ _ _

theorem strategyTokenFrm_safeTransfer_read (cdo strat tok token dst : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, StrategyTokenState cdo strat tok s ∧ token = s.readAddrSlot 204) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._safeTransfer ctx token dst amount) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans hi.underlying_eq]
  exact strategyTokenFrm_safeTransfer _ _ _ _ _ _

theorem strategyTokenFrm_deposit (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) : Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.deposit ctx amount) := by
  simp only [IdleCreditVault.deposit, IdleCreditVault._onlyIdleCDO, IdleCreditVault._cdoIsEpochRunning]
  repeat' (first
    | exact strategyTokenFrm_mint _ _ _ _ _
    | (apply strategyTokenFrm_safeTransferFrom_read; assumption)
    | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact strategyTokenFrm_withCallsRd _ _ _

theorem strategyTokenFrm_mintStrategyTokens (cdo strat tok : Address) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.mintStrategyTokens amount) := by
  simp only [IdleCreditVault.mintStrategyTokens, IdleCreditVault._onlyIdleCDO]
  repeat' (first | exact strategyTokenFrm_mint _ _ _ _ _ | hoare_step)

theorem strategyTokenFrm_burnStrategyTokens (cdo strat tok : Address) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.burnStrategyTokens amount) := by
  simp only [IdleCreditVault.burnStrategyTokens, IdleCreditVault._onlyIdleCDO]
  repeat' (first | exact strategyTokenFrm_burn _ _ _ _ _ | hoare_step)

/-- A successful generated strategy deposit preserves the complete deployment
predicate, including both token worlds and deployed allowances. -/
theorem strategy_deposit_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} (hi : DeployState s)
    (h : IdleCreditVault.deposit ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_deposit s.thisAddress (strategyOf s) (tokenOf s) ctx amount
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht

theorem mintStrategyTokens_preserves_DeployState {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : DeployState s)
    (h : IdleCreditVault.mintStrategyTokens amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_mintStrategyTokens s.thisAddress (strategyOf s) (tokenOf s) amount
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht

theorem burnStrategyTokens_preserves_DeployState {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : DeployState s)
    (h : IdleCreditVault.burnStrategyTokens amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_burnStrategyTokens s.thisAddress (strategyOf s) (tokenOf s) amount
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht



set_option maxRecDepth 65536

theorem strategyTokenFrm_transferFundedClaim (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._transferFundedClaim ctx user amount) := by
  simp -zeta only [IdleCreditVault._transferFundedClaim, IdleCreditVault._erc20BalanceOf]
  repeat' (first
    | (apply strategyTokenFrm_safeTransfer_read; assumption)
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_viewRet _ _ _

theorem strategyTokenFrm_transferDefaultRecovery (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._transferDefaultRecovery ctx user amount) := by
  simp -zeta only [IdleCreditVault._transferDefaultRecovery]
  repeat' (first
    | (apply strategyTokenFrm_safeTransfer_read; assumption)
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem strategyTokenFrm_settleApr0 (cdo strat tok : Address) (user : Address) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._settleApr0 user) := by
  simp -zeta only [IdleCreditVault._settleApr0, IdleCreditVault.structMember, IdleCreditVault.setStructMember]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeMapChain _ _ _

theorem strategyTokenFrm_withdrawClaimAmountsForEpoch (cdo strat tok : Address) (user : Address) (epoch : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._withdrawClaimAmountsForEpoch user epoch) := by
  simp -zeta only [IdleCreditVault._withdrawClaimAmountsForEpoch, IdleCreditVault.structMember]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)

theorem strategyTokenFrm_clearWithdrawClaimForEpoch (cdo strat tok : Address) (user : Address) (epoch : Uint256) (clearing : Bool) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._clearWithdrawClaimForEpoch user epoch clearing) := by
  simp -zeta only [IdleCreditVault._clearWithdrawClaimForEpoch, IdleCreditVault.structMember, IdleCreditVault.setStructMember]
  repeat' (first
    | exact strategyTokenFrm_withdrawClaimAmountsForEpoch _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact strategyTokenFrm_mapState _ _ _ _ _ _ (by decide +kernel)
    | exact strategyTokenFrm_writeMapChain _ _ _

theorem strategyTokenFrm_claimPostDefaultWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._claimPostDefaultWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault._claimPostDefaultWithdrawRequest]
  repeat' (first
    | exact strategyTokenFrm_transferDefaultRecovery _ _ _ _ _ _
    | exact strategyTokenFrm_burn _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_mapState _ _ _ _ _ _ (by decide +kernel)

theorem strategyTokenFrm_claimDefaultedWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._claimDefaultedWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault._claimDefaultedWithdrawRequest]
  repeat' (first
    | exact strategyTokenFrm_transferDefaultRecovery _ _ _ _ _ _
    | exact strategyTokenFrm_clearWithdrawClaimForEpoch _ _ _ _ _ _
    | exact strategyTokenFrm_burn _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem strategyTokenFrm_claimLossAdjustedWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._claimLossAdjustedWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault._claimLossAdjustedWithdrawRequest]
  repeat' (first
    | exact strategyTokenFrm_transferFundedClaim _ _ _ _ _ _
    | exact strategyTokenFrm_clearWithdrawClaimForEpoch _ _ _ _ _ _
    | exact strategyTokenFrm_burn _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)

theorem strategyTokenFrm_claimFundedWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._claimFundedWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault._claimFundedWithdrawRequest, IdleCreditVault._cdoEpochEndDate, IdleCreditVault.structMember, IdleCreditVault.setStructMember]
  repeat' (first
    | exact strategyTokenFrm_transferFundedClaim _ _ _ _ _ _
    | exact strategyTokenFrm_settleApr0 _ _ _ _
    | exact strategyTokenFrm_burn _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_mapState _ _ _ _ _ _ (by decide +kernel)
    | exact strategyTokenFrm_writeMapChain _ _ _
    | exact strategyTokenFrm_withCallsRd _ _ _

theorem strategyTokenFrm_claimDefaultedInstantWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._claimDefaultedInstantWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault._claimDefaultedInstantWithdrawRequest]
  repeat' (first
    | exact strategyTokenFrm_transferDefaultRecovery _ _ _ _ _ _
    | exact strategyTokenFrm_burn _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact strategyTokenFrm_mapState _ _ _ _ _ _ (by decide +kernel)
    | exact strategyTokenFrm_writeMapChain _ _ _
    | exact strategyTokenFrm_writeMapUint _ _ _ _ _ _

theorem strategyTokenFrm_claimWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.claimWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault.claimWithdrawRequest, IdleCreditVault._onlyIdleCDO]
  repeat' (first
    | exact strategyTokenFrm_claimPostDefaultWithdrawRequest _ _ _ _ _
    | exact strategyTokenFrm_claimDefaultedWithdrawRequest _ _ _ _ _
    | exact strategyTokenFrm_claimLossAdjustedWithdrawRequest _ _ _ _ _
    | exact strategyTokenFrm_claimFundedWithdrawRequest _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)

theorem strategyTokenFrm_claimInstantWithdrawRequest (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (user : Address) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.claimInstantWithdrawRequest ctx user) := by
  simp -zeta only [IdleCreditVault.claimInstantWithdrawRequest, IdleCreditVault._onlyIdleCDO]
  repeat' (first
    | exact strategyTokenFrm_transferFundedClaim _ _ _ _ _ _
    | exact strategyTokenFrm_claimDefaultedInstantWithdrawRequest _ _ _ _ _
    | exact strategyTokenFrm_burn _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_mapState _ _ _ _ _ _ (by decide +kernel)

theorem strategyTokenFrm_collectInstantWithdrawFunds (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.collectInstantWithdrawFunds ctx amount) := by
  simp -zeta only [IdleCreditVault.collectInstantWithdrawFunds, IdleCreditVault._onlyIdleCDO]
  repeat' (first
    | (apply strategyTokenFrm_safeTransferFrom_read; assumption)
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)


theorem strategy_claimWithdrawRequest_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Uint256} (hi : DeployState s)
    (h : IdleCreditVault.claimWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht

theorem strategy_claimInstantWithdrawRequest_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Unit} (hi : DeployState s)
    (h : IdleCreditVault.claimInstantWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_claimInstantWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht

theorem strategy_collectInstantWithdrawFunds_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit} (hi : DeployState s)
    (h : IdleCreditVault.collectInstantWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_collectInstantWithdrawFunds s.thisAddress (strategyOf s) (tokenOf s) ctx amount
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht


/-- Compose an actual generated strategy-body Hoare proof into the CDO frame.
The coordinate adapter is established from the incoming deployment predicate. -/
theorem cdoDeployFrm_strategyHop {α : Type} (tok strat : Address) (body : Contract α)
    (hb : ∀ cdo, Hoare (strategyTokenFrm cdo strat tok) body) :
    Hoare (cdoDeployFrm tok strat) (Contract.hopCall strat body) := by
  intro s v t hi h
  have hne : s.thisAddress ≠ strat := by rw [← hi.2.2]; exact hi.1.deployment.cdo.ne_strat
  obtain ⟨u, hu, rfl⟩ := (hopCall_success hne).mp h
  have hs : StrategyTokenState s.thisAddress strat tok (s.enterHop s.thisAddress strat) := by
    simpa only [hi.2.1, hi.2.2] using strategyTokenState_enter hi.1
  obtain ⟨hf, ht⟩ := hb s.thisAddress _ _ _ hs hu
  have ha : Steps.AddrKeep s (s.exitHop u s.thisAddress strat) := by
    have hh := Steps.AddrKeep.hop (f := fun _ => u) (Steps.natne hne) hf.addr
    exact ⟨rfl, rfl, hh.keys⟩
  apply cdoDeployFrm_of hi ha
  rw [← hi.2.2]
  apply deployState_of_strategyToken_exit hi.1
  · simpa only [strategyTokenFrm, hi.2.1, hi.2.2] using hf
  · simpa only [strategyTokenFrm, hi.2.1, hi.2.2] using ht


theorem cdoDeployFrm_claimWithdrawRequest (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant.claimWithdrawRequest ctx) := by
  simp -zeta only [IdleCDOEpochVariant.claimWithdrawRequest, IdleCDOEpochVariant._strategyClaimWithdrawRequest]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := (by assumption : ∃ s,
    (cdoDeployFrm tok strat).I s ∧ _ = s.readAddrSlot 212)
  rw [he, show s.readAddrSlot 212 = strat from hi.2.2]
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_claimWithdrawRequest cdo strat tok ctx _)

/-- Every successful generated CDO claimWithdrawRequest preserves all deployment components. -/
theorem cdo_claimWithdrawRequest_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : DeployState s)
    (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) : DeployState t := by
  exact (cdoDeployFrm_claimWithdrawRequest (tokenOf s) (strategyOf s) ctx _ _ _ ⟨hi, rfl, rfl⟩ h).2.1

theorem cdoDeployFrm_claimInstantWithdrawRequest (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant.claimInstantWithdrawRequest ctx) := by
  simp -zeta only [IdleCDOEpochVariant.claimInstantWithdrawRequest, IdleCDOEpochVariant._strategyClaimInstantWithdrawRequest,
    IdleCDOEpochVariant._checkNotAllowed]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := (by assumption : ∃ s,
    (cdoDeployFrm tok strat).I s ∧ _ = s.readAddrSlot 212)
  rw [he, show s.readAddrSlot 212 = strat from hi.2.2]
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_claimInstantWithdrawRequest cdo strat tok ctx _)

/-- Every successful generated CDO claimInstantWithdrawRequest preserves all deployment components. -/
theorem cdo_claimInstantWithdrawRequest_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : DeployState s)
    (h : IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t) : DeployState t := by
  exact (cdoDeployFrm_claimInstantWithdrawRequest (tokenOf s) (strategyOf s) ctx _ _ _ ⟨hi, rfl, rfl⟩ h).2.1


theorem strategyTokenFrm_safeTransfer_read_token (cdo strat tok token dst : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, StrategyTokenState cdo strat tok s ∧ token = s.readAddrSlot 201) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._safeTransfer ctx token dst amount) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans hi.token_eq]
  exact strategyTokenFrm_safeTransfer _ _ _ _ _ _

theorem strategyTokenFrm_defaultPrefundedInstantReserve (cdo strat tok : Address)  :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._defaultPrefundedInstantReserve) := by
  simp -zeta only [IdleCreditVault._defaultPrefundedInstantReserve]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)

theorem strategyTokenFrm_defaultActiveInterestBasis (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (cdoAddr : Address) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._defaultActiveInterestBasis ctx cdoAddr) := by
  simp -zeta only [IdleCreditVault._defaultActiveInterestBasis, IdleCreditVault._cdoExpectedEpochInterest, IdleCreditVault._cdoPendingWithdrawFees, IdleCreditVault._cdoFee]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_withCallsRd _ _ _

theorem strategyTokenFrm_defaultBBBasis (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (cdoAddr : Address) (activeBalance activeInterest : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._defaultBBBasis ctx cdoAddr activeBalance activeInterest) := by
  simp -zeta only [IdleCreditVault._defaultBBBasis, IdleCreditVault._cdoLastNAVAA, IdleCreditVault._cdoLastNAVBB, IdleCreditVault._cdoTrancheAPRSplitRatio]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_withCallsRd _ _ _

theorem strategyTokenFrm_defaultPendingClaimBasis (cdo strat tok : Address)  :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.defaultPendingClaimBasis) := by
  simp -zeta only [IdleCreditVault.defaultPendingClaimBasis]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)

theorem strategyTokenFrm_finalizeDefaultRecovery (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (recovered : Uint256) (src : Address) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.finalizeDefaultRecovery ctx recovered src) := by
  simp -zeta only [IdleCreditVault.finalizeDefaultRecovery, IdleCreditVault._onlyIdleCDO, IdleCreditVault._cdoDefaulted]
  repeat' (first
    | exact strategyTokenFrm_ensureInitialized _ _ _ _
    | exact strategyTokenFrm_defaultPrefundedInstantReserve _ _ _
    | exact strategyTokenFrm_defaultActiveInterestBasis _ _ _ _ _
    | exact strategyTokenFrm_defaultBBBasis _ _ _ _ _ _ _
    | exact strategyTokenFrm_defaultPendingClaimBasis _ _ _
    | exact strategyTokenFrm_mint _ _ _ _ _
    | exact strategyTokenFrm_burn _ _ _ _ _
    | (apply strategyTokenFrm_safeTransferFrom_read; assumption)
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact strategyTokenFrm_withCallsRd _ _ _

theorem strategyTokenFrm_reserveDefaultRecovery (cdo strat tok : Address) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.reserveDefaultRecovery amount) := by
  simp -zeta only [IdleCreditVault.reserveDefaultRecovery, IdleCreditVault._onlyIdleCDO]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem strategyTokenFrm_prepareStopEpochWithApr0Resolved (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (interest : Uint256) (isProg : Bool) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.prepareStopEpochWithApr0Resolved ctx interest isProg) := by
  simp -zeta only [IdleCreditVault.prepareStopEpochWithApr0Resolved, IdleCreditVault._onlyIdleCDO, IdleCreditVault._cdoPendingWithdrawFees, IdleCreditVault._cdoGetContractValue, IdleCreditVault._cdoExpectedEpochInterest, IdleCreditVault._cdoFee]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact strategyTokenFrm_writeMapUint _ _ _ _ _ _
    | exact strategyTokenFrm_withCallsRd _ _ _

theorem strategyTokenFrm_prepareStopEpochWithApr0 (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (interest : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.prepareStopEpochWithApr0 ctx interest) := by
  simpa only [IdleCreditVault.prepareStopEpochWithApr0] using
    strategyTokenFrm_prepareStopEpochWithApr0Resolved cdo strat tok ctx interest false

theorem strategyTokenFrm_sendInterestAndDeposits (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.sendInterestAndDeposits ctx amount) := by
  simp -zeta only [IdleCreditVault.sendInterestAndDeposits, IdleCreditVault._onlyIdleCDO]
  repeat' (first
    | (apply strategyTokenFrm_safeTransfer_read_token; assumption)
    | apply_assumption | hoare_jp | hoare_step)

theorem strategyTokenFrm_setApr (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (apr : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault._setApr ctx apr) := by
  simp -zeta only [IdleCreditVault._setApr, IdleCreditVault._cdoIsEpochRunning]
  repeat' (first
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact strategyTokenFrm_withCallsRd _ _ _

theorem strategyTokenFrm_setAprs (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (unscaled apr : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.setAprs ctx unscaled apr) := by
  simp -zeta only [IdleCreditVault.setAprs]
  repeat' (first
    | exact strategyTokenFrm_setApr _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)


theorem strategyTokenFrm_setAprsWithBuffer (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (unscaled duration buffer : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.setAprsWithBuffer ctx unscaled duration buffer) := by
  simp -zeta only [IdleCreditVault.setAprsWithBuffer]
  repeat' (first
    | exact strategyTokenFrm_setApr _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)



theorem strategy_finalizeDefaultRecovery_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {recovered : Uint256} {src : Address} {v : Uint256} (hi : DeployState s)
    (h : IdleCreditVault.finalizeDefaultRecovery ctx recovered src (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_finalizeDefaultRecovery s.thisAddress (strategyOf s) (tokenOf s) ctx recovered src
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht

theorem strategy_reserveDefaultRecovery_preserves_DeployState {s t : ContractState}
    {amount : Uint256} {v : Unit} (hi : DeployState s)
    (h : IdleCreditVault.reserveDefaultRecovery amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_reserveDefaultRecovery s.thisAddress (strategyOf s) (tokenOf s) amount
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht

theorem strategy_prepareStopEpochWithApr0_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {interest : Uint256} {v : Uint256 × Uint256} (hi : DeployState s)
    (h : IdleCreditVault.prepareStopEpochWithApr0 ctx interest (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_prepareStopEpochWithApr0 s.thisAddress (strategyOf s) (tokenOf s) ctx interest
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht

theorem strategy_sendInterestAndDeposits_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit} (hi : DeployState s)
    (h : IdleCreditVault.sendInterestAndDeposits ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_sendInterestAndDeposits s.thisAddress (strategyOf s) (tokenOf s) ctx amount
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht


theorem strategyTokenFrm_lossRecoveryFinishCps (cdo strat tok : Address) (price : Uint256) (k : Unit → Contract Unit) (hk : Hoare (strategyTokenFrm cdo strat tok) (k ())) :
    Hoare (strategyTokenFrm cdo strat tok) (Steps.lossRecoveryFinishCps price k) := by
  simp -zeta only [Steps.lossRecoveryFinishCps]
  repeat' (first
    | exact hk
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    | exact strategyTokenFrm_writeMapUint _ _ _ _ _ _

theorem strategyTokenFrm_lossRecoveryCalcScaledCps (cdo strat tok : Address) (amount scale basis : Uint256) (k : Unit → Contract Unit) (hk : Hoare (strategyTokenFrm cdo strat tok) (k ())) :
    Hoare (strategyTokenFrm cdo strat tok) (Steps.lossRecoveryCalcScaledCps amount scale basis k) := by
  simp -zeta only [Steps.lossRecoveryCalcScaledCps]
  repeat' (first
    | exact strategyTokenFrm_lossRecoveryFinishCps _ _ _ _ _ hk
    | apply_assumption | hoare_jp | hoare_step)

theorem strategyTokenFrm_lossRecoveryCalcCps (cdo strat tok : Address) (amount basis : Uint256) (k : Unit → Contract Unit) (hk : Hoare (strategyTokenFrm cdo strat tok) (k ())) :
    Hoare (strategyTokenFrm cdo strat tok) (Steps.lossRecoveryCalcCps amount basis k) := by
  simp -zeta only [Steps.lossRecoveryCalcCps]
  exact strategyTokenFrm_lossRecoveryCalcScaledCps _ _ _ _ _ _ _ hk

theorem strategyTokenFrm_lossInitializedGuard (cdo strat tok : Address) (body : Contract Unit) (hb : Hoare (strategyTokenFrm cdo strat tok) body) :
    Hoare (strategyTokenFrm cdo strat tok) (Steps.lossInitializedGuard body) := by
  simp -zeta only [Steps.lossInitializedGuard]
  repeat' (first
    | exact hb
    | apply_assumption | hoare_jp | hoare_step)

theorem strategyTokenFrm_lossCollectPartialCps (cdo strat tok : Address) (amount basis : Uint256) (k : Unit → Contract Unit) (hk : Hoare (strategyTokenFrm cdo strat tok) (k ())) :
    Hoare (strategyTokenFrm cdo strat tok) (Steps.lossCollectPartialCps amount basis k) := by
  simp -zeta only [Steps.lossCollectPartialCps]
  apply strategyTokenFrm_lossInitializedGuard
  exact strategyTokenFrm_lossRecoveryCalcCps _ _ _ _ _ _ hk

theorem strategyTokenFrm_lossCollectRestCps (cdo strat tok : Address) (amount basis : Uint256) (k : Unit → Contract Unit) (hk : Hoare (strategyTokenFrm cdo strat tok) (k ())) :
    Hoare (strategyTokenFrm cdo strat tok) (Steps.lossCollectRestCps amount basis k) := by
  simp -zeta only [Steps.lossCollectRestCps]
  repeat' (first
    | exact hk
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact strategyTokenFrm_writeSlot _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem strategyTokenFrm_lossCollectBasisCps (cdo strat tok : Address) (amount basis : Uint256) (k : Unit → Contract Unit) (hk : Hoare (strategyTokenFrm cdo strat tok) (k ())) :
    Hoare (strategyTokenFrm cdo strat tok) (Steps.lossCollectBasisCps amount basis k) := by
  simp -zeta only [Steps.lossCollectBasisCps]
  repeat' (first
    | exact strategyTokenFrm_lossCollectPartialCps _ _ _ _ _ _ hk
    | exact strategyTokenFrm_lossCollectRestCps _ _ _ _ _ _ hk
    | apply_assumption | hoare_jp | hoare_step)

theorem strategyTokenFrm_lossCollectTransfer (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (Steps.lossCollectTransfer ctx amount) := by
  simp -zeta only [Steps.lossCollectTransfer]
  repeat' (first
    | (apply strategyTokenFrm_safeTransferFrom_read; assumption)
    | apply_assumption | hoare_jp | hoare_step)

theorem strategyTokenFrm_collectWithdrawFunds (cdo strat tok : Address) (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) :
    Hoare (strategyTokenFrm cdo strat tok) (IdleCreditVault.collectWithdrawFunds ctx amount) := by
  rw [Steps.lossCollect_cps_segments]
  simp only [IdleCreditVault._onlyIdleCDO]
  repeat' hoare_step
  apply strategyTokenFrm_lossCollectBasisCps
  exact strategyTokenFrm_lossCollectTransfer _ _ _ _ _


theorem strategy_collectWithdrawFunds_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit} (hi : DeployState s)
    (h : IdleCreditVault.collectWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨hf, ht⟩ := strategyTokenFrm_collectWithdrawFunds s.thisAddress (strategyOf s) (tokenOf s) ctx amount
    _ _ _ (strategyTokenState_enter hi) h
  exact deployState_of_strategyToken_exit hi hf ht



theorem cdoDeployFrm_epoch_accrueManagementFee (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._accrueManagementFee ctx) := by
  simp -zeta only [IdleCDOEpochVariant._accrueManagementFee,
    IdleCDOEpochVariant._managedContractValue, IdleCDOEpochVariant._contractTokenBalance,
    IdleCDOEpochVariant._calculateManagementFee, IdleCDOEpochVariant._strategyEpochNumber]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact cdoDeployFrm_writeSlot _ _ _ _ (by decide +kernel)
    | exact cdoDeployFrm_withCallsRd _ _
    | exact cdoDeployFrm_viewRet _ _

theorem cdoDeployFrm_epoch_getContractValue (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant.getContractValue ctx) := by
  simp only [IdleCDOEpochVariant.getContractValue, IdleCDOEpochVariant._erc20BalanceOf]
  repeat' hoare_step
  all_goals exact cdoDeployFrm_withCallsRd _ _

theorem cdoDeployFrm_epoch_virtualPriceAux (tok strat tr : Address)
    (nav lastNav lastTrancheNav split : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._virtualPriceAux tr nav lastNav lastTrancheNav split) := by
  simp -zeta only [IdleCDOEpochVariant._virtualPriceAux, IdleCDOEpochVariant._trancheSupply,
    IdleCDOEpochVariant._tranchePrice, IdleCDOEpochVariant._performanceFee]
  repeat' (first | exact cdoDeployFrm_mulI _ _ _ _ | exact cdoDeployFrm_divI _ _ _ _ | apply_assumption | hoare_jp | hoare_step)
  all_goals first | exact cdoDeployFrm_withCallsRd _ _ | exact cdoDeployFrm_viewRet _ _

theorem cdoDeployFrm_epoch_updateAccounting (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._updateAccounting ctx) := by
  simp -zeta only [IdleCDOEpochVariant._updateAccounting, IdleCDOEpochVariant._emergencyShutdown,
    IdleCDOEpochVariant.paused, IdleCDOEpochVariant._pause]
  repeat' (first
    | exact cdoDeployFrm_epoch_accrueManagementFee _ _ _
    | exact cdoDeployFrm_epoch_getContractValue _ _ _
    | exact cdoDeployFrm_epoch_virtualPriceAux _ _ _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact cdoDeployFrm_writeSlot _ _ _ _ (by decide +kernel)
    | exact cdoDeployFrm_withEvent _ _

theorem cdoDeployFrm_epoch_forceUpdateAccounting (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._forceUpdateAccounting ctx) := by
  simp -zeta only [IdleCDOEpochVariant._forceUpdateAccounting]
  repeat' (first | exact cdoDeployFrm_epoch_updateAccounting _ _ _ | apply_assumption | hoare_jp | hoare_step)
  all_goals exact cdoDeployFrm_writeSlot _ _ _ _ (by decide +kernel)

theorem cdoDeployFrm_epoch_setScaledApr (tok strat : Address) (ctx : Contracts.ExecutableCallContext) (apr : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._setScaledApr ctx apr) := by
  simp only [IdleCDOEpochVariant._setScaledApr, IdleCDOEpochVariant._strategySetAprsWithBuffer]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := (by assumption : ∃ s,
    (cdoDeployFrm tok strat).I s ∧ _ = s.readAddrSlot 212)
  rw [he, show s.readAddrSlot 212 = strat from hi.2.2]
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_setAprsWithBuffer cdo strat tok ctx _ _ _)

theorem cdoDeployFrm_epoch_safeTransfer (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._safeTransfer ctx tok dst amount) := by
  intro s v t hi h
  have hb : IdleCDOCreditVault._safeTransfer ctx tok dst amount s = .success v t := by
    simpa only [IdleCDOEpochVariant._safeTransfer, IdleCDOCreditVault._safeTransfer] using h
  exact cdoDeployFrm_safeTransfer _ _ _ _ _ _ _ _ hi hb

theorem cdoDeployFrm_epoch_transferUnderlyings (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._transferUnderlyings ctx dst amount) := by
  simp only [IdleCDOEpochVariant._transferUnderlyings]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := ha
  have hat : a = tok := he.trans hi.2.1
  rw [hat]
  exact cdoDeployFrm_epoch_safeTransfer _ _ _ _ _

theorem cdoDeployFrm_epoch_skimDonatedAssets (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._skimDonatedAssets ctx) := by
  simp only [IdleCDOEpochVariant._skimDonatedAssets, IdleCDOEpochVariant._contractTokenBalance]
  repeat' (first | exact cdoDeployFrm_epoch_transferUnderlyings _ _ _ _ _ | hoare_step)
  all_goals exact cdoDeployFrm_withCallsRd _ _


theorem cdoDeployFrm_epoch_finalizeDefaultRecovery_read (tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (recovered : Uint256) (src : Address)
    (hread : ∃ s, (cdoDeployFrm tok strat).I s ∧ target = s.readAddrSlot 212) :
    Hoare (cdoDeployFrm tok strat)
      (Contract.hopCall target (IdleCreditVault.finalizeDefaultRecovery ctx recovered src)) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans (show s.readAddrSlot 212 = strat from hi.2.2)]
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_finalizeDefaultRecovery cdo strat tok ctx recovered src)

theorem cdoDeployFrm_finalizeDefault (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (recovered : Uint256) (src : Address) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant.finalizeDefault ctx recovered src) := by
  simp -zeta only [IdleCDOEpochVariant.finalizeDefault, IdleCDOEpochVariant._checkOnlyOwnerOrManager,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._strategyManager, IdleCDOEpochVariant.owner, IdleCDOEpochVariant._strategyFinalizeDefaultRecovery,
    IdleCDOEpochVariant._contractTokenBalance]
  repeat' (first
    | exact cdoDeployFrm_epoch_skimDonatedAssets _ _ _
    | exact cdoDeployFrm_epoch_forceUpdateAccounting _ _ _
    | exact cdoDeployFrm_epoch_setScaledApr _ _ _ _
    | (apply cdoDeployFrm_epoch_finalizeDefaultRecovery_read; assumption)
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact cdoDeployFrm_writeSlot _ _ _ _ (by decide +kernel)
    | exact cdoDeployFrm_withCallsRd _ _
    | exact cdoDeployFrm_viewRet _ _

theorem cdo_finalizeDefault_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {recovered : Uint256} {src : Address} {v : Unit}
    (hi : DeployState s)
    (h : IdleCDOEpochVariant.finalizeDefault ctx recovered src s = .success v t) : DeployState t := by
  exact (cdoDeployFrm_finalizeDefault (tokenOf s) (strategyOf s) ctx recovered src
    _ _ _ ⟨hi, rfl, rfl⟩ h).2.1


/-! Full deployment preservation through actual tranche mints and CDO deposits. -/
open scoped BigOperators

theorem safeAdd_value {a b v : Uint256} (h : Stdlib.Math.safeAdd a b = some v) :
    v = EVM.Uint256.add a b := by
  apply Core.Uint256.ext
  exact (safeAddU_some h).1.trans (Core.Uint256.addNoWrap (safeAdd_lt h)).symm

theorem erc20_mint_success {a : Address} {amount : Uint256} {s t : ContractState} {v : Unit}
    (h : Tokens.ERC20._mint a amount s = .success v t) :
    t = { Steps.erc20Mint s a amount with events := t.events, calls := t.calls, returndata := t.returndata } := by
  simp only [Tokens.ERC20._mint, Tokens.ERC20._beforeTokenTransfer, Tokens.ERC20._afterTokenTransfer,
    Contracts.emit, bind_assoc_c, pure_bind_c] at h
  request_run
  all_goals have hv := safeAdd_value (by assumption)
  all_goals simp_all [Steps.erc20Mint, Tokens.ERC20._totalSupply, Tokens.ERC20._balances, mapState, ContractState.writeSlot, ContractState.writeMap]
  all_goals simp [withEvent]

theorem erc20_mint_checked {a : Address} {amount : Uint256} {s t : ContractState} {v : Unit}
    (h : Tokens.ERC20._mint a amount s = .success v t) :
    (s.readSlot 2).val + amount.val < Core.Uint256.modulus := by
  simp only [Tokens.ERC20._mint, Tokens.ERC20._beforeTokenTransfer,
    Tokens.ERC20._afterTokenTransfer, Contracts.emit, bind_assoc_c, pure_bind_c] at h
  peel authorized s1 hAuth
  obtain ⟨_, rfl⟩ := require_inv hAuth
  peel supply s2 hSupply
  obtain ⟨rfl, rfl⟩ := getStorage_inv hSupply
  peel newSupply s3 hAdd
  obtain ⟨hAdd, rfl⟩ := addU_success.mp hAdd
  exact safeAdd_lt hAdd

theorem erc20Mint_balances {s : ContractState} {a : Address} {amount : Uint256}
    (hi : ActiveTokenConsistency s 0 2)
    (hm : (s.readSlot 2).val + amount.val < Core.Uint256.modulus)
    (u : Fin (2 ^ 160)) :
    ((Steps.erc20Mint s a amount).readMap 0 (Core.Address.ofNat u.val)).val =
      Function.update (fun v : Fin (2 ^ 160) => (s.readMap 0 (Core.Address.ofNat v.val)).val)
        (addressIndex a) ((s.readMap 0 a).val + amount.val) u := by
  have hn : (s.readMap 0 a).val + amount.val < Core.Uint256.modulus := by
    have hb := active_balance_le_supply hi a
    omega
  by_cases hu : u = addressIndex a
  · subst u
    simp [Steps.erc20Mint, mapState, ContractState.readMap, ContractState.storageMap,
      ContractState.writeSlot, ContractState.writeMap, address_of_index]
    exact Core.Uint256.addNoWrap hn
  · have haddr : Core.Address.ofNat u.val ≠ a := fun h => hu ((address_eq_index u a).mp h)
    simp [Steps.erc20Mint, mapState, ContractState.readMap, ContractState.storageMap,
      ContractState.writeSlot, ContractState.writeMap, Function.update_of_ne hu, haddr]

theorem erc20_mint_preserves_activeTokenConsistency {s t : ContractState}
    {a : Address} {amount : Uint256} {v : Unit}
    (hi : ActiveTokenConsistency s 0 2)
    (h : Tokens.ERC20._mint a amount s = .success v t) : ActiveTokenConsistency t 0 2 := by
  have hm := erc20_mint_checked h
  have hj := erc20_mint_success h
  rw [hj]
  constructor
  · change (∑ u : Fin (2 ^ 160),
      ((Steps.erc20Mint s a amount).readMap 0 (Core.Address.ofNat u.val)).val) ≤
      ((Steps.erc20Mint s a amount).readSlot 2).val
    have hSupply : ((Steps.erc20Mint s a amount).readSlot 2).val =
        (s.readSlot 2).val + amount.val := by
      simpa [Steps.erc20Mint, ContractState.readSlot_writeSlot_same] using Core.Uint256.addNoWrap hm
    rw [hSupply]
    simp_rw [erc20Mint_balances hi hm]
    have hs := balanceSum_update_delta
      (fun u : Fin (2 ^ 160) => (s.readMap 0 (Core.Address.ofNat u.val)).val)
      (addressIndex a) ((s.readMap 0 a).val + amount.val)
    simp only [address_of_index] at hs
    have hb := hi.balances_le_supply
    omega
  · exact ((Steps.erc20Mint s a amount).readSlot 2).isLt

def activeUnderlyingTokenFrm : Frm where
  R := fun _ _ => True
  I := fun s => ActiveTokenConsistency s 0 2
  refl := fun _ => trivial
  trans := fun _ _ => trivial

theorem activeUnderlyingTokenFrm_tranche_mint_internal (a : Address) (amount : Uint256) :
    Hoare activeUnderlyingTokenFrm (Tokens.IdleCDOTranche._mint a amount) := by
  intro s v t hi h
  have hb : Tokens.ERC20._mint a amount s = .success v t := by
    simpa only [Tokens.ERC20._mint, Tokens.IdleCDOTranche._mint,
      Tokens.ERC20._beforeTokenTransfer, Tokens.ERC20._afterTokenTransfer,
      Tokens.IdleCDOTranche._beforeTokenTransfer, Tokens.IdleCDOTranche._afterTokenTransfer,
      Tokens.ERC20._balances, Tokens.ERC20._totalSupply,
      Tokens.IdleCDOTranche._balances, Tokens.IdleCDOTranche._totalSupply] using h
  exact ⟨trivial, erc20_mint_preserves_activeTokenConsistency hi hb⟩

theorem activeUnderlyingTokenFrm_tranche_mint (a : Address) (amount : Uint256) :
    Hoare activeUnderlyingTokenFrm (Tokens.IdleCDOTranche.mint a amount) := by
  simp only [Tokens.IdleCDOTranche.mint]
  repeat' (first
    | exact activeUnderlyingTokenFrm_tranche_mint_internal _ _
    | apply_assumption | hoare_jp | hoare_step)

theorem tranche_mint_preserves_activeTokenConsistency {s t : ContractState}
    {a : Address} {amount : Uint256} {v : Unit} (hi : ActiveTokenConsistency s 0 2)
    (h : Tokens.IdleCDOTranche.mint a amount s = .success v t) : ActiveTokenConsistency t 0 2 :=
  (activeUnderlyingTokenFrm_tranche_mint a amount s v t hi h).2

theorem tranche_mint_hop_preserves_underlyingTokenConsistency {s t : ContractState}
    {tok a : Address} {amount : Uint256} {v : Unit}
    (hne : s.thisAddress.toNat ≠ tok.toNat) (hi : TokenConsistency s tok 0 2)
    (h : Contract.hopCall tok (Tokens.IdleCDOTranche.mint a amount) s = .success v t) :
    TokenConsistency t tok 0 2 := by
  exact hopCall_preserves_tokenConsistency hne hi
    (fun _ _ _ hp hb => tranche_mint_preserves_activeTokenConsistency hp hb) h

theorem tranche_mint_hop_protected {s t : ContractState} {tr dst : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount) s = .success v t)
    (k : StorageKey) (ha : ¬ Steps.OwnAlias s.thisAddress.toNat k)
    (hp : Steps.HopKey tr.toNat k)
    (hslot : Steps.toInner s.thisAddress.toNat tr.toNat k ≠ .slot 2)
    (huser : Steps.toInner s.thisAddress.toNat tr.toNat k ≠ .map 0 dst)
    (hsink : Steps.toInner s.thisAddress.toNat tr.toNat k ≠ .map 0 Tokens.IdleCDOTranche.LIQUIDITY_SINK) :
    t.storageWords k = s.storageWords k := by
  have hj := Steps.hopCall_effect' (f := fun w => Steps.trancheMintState w dst amount) hne (fun _ _ hb => Steps.tranche_mint_success hb) h
  rw [hj.sw]
  exact Steps.hopEffect_sw k ha hp (Steps.trancheMintState_sw _ _ _ _ hslot huser hsink)

theorem tranche_mint_hop_rootSlot {s t : ContractState} {tr dst : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount) s = .success v t) (n : Nat) :
    t.readSlot n = s.readSlot n := by
  apply tranche_mint_hop_protected hne h (.slot n)
  all_goals simp [Steps.OwnAlias, Steps.HopKey, Steps.toInner]

theorem tranche_mint_hop_contractSlot {s t : ContractState} {tr dst other : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (ho : s.thisAddress ≠ other)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount) s = .success v t)
    (n : Nat) (hn : n ≠ 2 ∨ other ≠ tr) :
    t.storageWords (.contractSlot other.toNat n) = s.storageWords (.contractSlot other.toNat n) := by
  have hnat : other.toNat ≠ s.thisAddress.toNat := Steps.natne ho.symm
  apply tranche_mint_hop_protected hne h (.contractSlot other.toNat n)
  · simpa [Steps.OwnAlias] using hnat
  · trivial
  all_goals by_cases hc : other.toNat = tr.toNat
  all_goals simp only [Steps.toInner, hc, if_true, if_false]
  all_goals first
    | (simp; done)
    | (rcases hn with hn | hn
       · simpa using hn
       · exact False.elim (hn (Core.Address.toNat_injective _ _ hc)))

theorem tranche_mint_hop_map {s t : ContractState} {tr dst other : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (ho : s.thisAddress ≠ other)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount) s = .success v t)
    (n : Nat) (u : Address) (hn : n ≠ 0 ∨ other ≠ tr) :
    t.storageWords (.scoped other.toNat (.map n u)) = s.storageWords (.scoped other.toNat (.map n u)) := by
  have hnat : other.toNat ≠ s.thisAddress.toNat := Steps.natne ho.symm
  apply tranche_mint_hop_protected hne h (.scoped other.toNat (.map n u))
  · simpa [Steps.OwnAlias] using hnat
  · intro _; rfl
  all_goals by_cases hc : other.toNat = tr.toNat
  all_goals simp only [Steps.toInner, hc, if_true, if_false]
  all_goals first
    | (simp; done)
    | (rcases hn with hn | hn
       · simp [hn]
       · exact False.elim (hn (Core.Address.toNat_injective _ _ hc)))

theorem tranche_mint_hop_map2 {s t : ContractState} {tr dst other : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (ho : s.thisAddress ≠ other)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount) s = .success v t)
    (n : Nat) (a b : Address) :
    t.storageWords (.scoped other.toNat (.map2 n a b)) = s.storageWords (.scoped other.toNat (.map2 n a b)) := by
  have hnat : other.toNat ≠ s.thisAddress.toNat := Steps.natne ho.symm
  apply tranche_mint_hop_protected hne h (.scoped other.toNat (.map2 n a b))
  · simpa [Steps.OwnAlias] using hnat
  · intro _; rfl
  all_goals by_cases hc : other.toNat = tr.toNat <;> simp [Steps.toInner, hc]

theorem tranche_mint_hop_addrKeep {s t : ContractState} {tr dst : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount) s = .success v t) :
    Steps.AddrKeep s t := by
  have hj := Steps.hopCall_effect' (f := fun w => Steps.trancheMintState w dst amount) hne (fun _ _ hb => Steps.tranche_mint_success hb) h
  exact Steps.AddrKeep.of_jrnl
    (Steps.AddrKeep.hop (Steps.natne hne) (Steps.keep_trancheMint _ _ _)) hj

/-- Every successful generated tranche mint preserves deployment obligations.
A tranche may coincide with the underlying or strategy token. -/
theorem tranche_mint_hop_preserves_DeployState {s t : ContractState} {tr dst : Address}
    {amount : Uint256} {v : Unit} (hi : DeployState s) (hne : s.thisAddress ≠ tr)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount) s = .success v t) :
    DeployState t := by
  have ha := tranche_mint_hop_addrKeep hne h
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (ha.keys (.addr 212) trivial)
  have ht : tokenOf t = tokenOf s := congrArg wordToAddress (ha.keys (.addr 207) trivial)
  have hsupply := tranche_mint_hop_contractSlot hne hi.deployment.cdo.ne_strat h 103 (Or.inl (by decide +kernel))
  have hbal (u : Fin (2 ^ 160)) := tranche_mint_hop_map hne hi.deployment.cdo.ne_strat h 101
    (Core.Address.ofNat u.val) (Or.inl (by decide +kernel))
  refine ⟨deployment_of_keep hi.deployment ha (tranche_mint_hop_rootSlot hne h _), ?_, ?_, ?_, ?_⟩
  · rw [ht]
    by_cases htr : tr = tokenOf s
    · subst tr
      exact tranche_mint_hop_preserves_underlyingTokenConsistency (Steps.natne hi.deployment.cdo.ne_tok) hi.underlying h
    · constructor
      · have hm (u : Fin (2 ^ 160)) := tranche_mint_hop_map hne hi.deployment.cdo.ne_tok h 0
          (Core.Address.ofNat u.val) (Or.inr (Ne.symm htr))
        change (∑ u : Fin (2 ^ 160), (t.storageWords (.scoped (tokenOf s).toNat
          (.map 0 (Core.Address.ofNat u.val)))).val) ≤ (t.storageWords (.contractSlot (tokenOf s).toNat 2)).val
        simp_rw [hm]
        rw [tranche_mint_hop_contractSlot hne hi.deployment.cdo.ne_tok h 2 (Or.inr (Ne.symm htr))]
        exact hi.underlying.balances_le_supply
      · exact (t.storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
  · rw [hst]
    constructor
    · change (∑ u : Fin (2 ^ 160), (t.storageWords (.scoped (strategyOf s).toNat
        (.map 101 (Core.Address.ofNat u.val)))).val) ≤ (t.storageWords (.contractSlot (strategyOf s).toNat 103)).val
      simp_rw [hbal]
      rw [hsupply]
      exact hi.strategy.balances_le_supply
    · exact (t.storageWords (.contractSlot (strategyOf s).toNat 103)).isLt
  · unfold RecoveryInitialized
    rw [hst]
    change t.storageWords (.contractSlot (strategyOf s).toNat 231) ≠ 0
    rw [tranche_mint_hop_contractSlot hne hi.deployment.cdo.ne_strat h 231 (Or.inl (by decide +kernel))]
    exact hi.initialized
  · constructor
    · rw [ht, hst, ha.this_eq, tranche_mint_hop_map2 hne hi.deployment.cdo.ne_tok h]
      exact hi.allowances.underlying_to_strategy
    · rw [hst, ha.this_eq, tranche_mint_hop_map2 hne hi.deployment.cdo.ne_strat h]
      exact hi.allowances.shares_to_strategy
    · rw [ht, hst, ha.this_eq, tranche_mint_hop_map2 hne hi.deployment.cdo.ne_tok h]
      exact hi.allowances.no_reverse_underlying

/-- Bind the caller address during Hoare composition. This is established
from each public call's input, rather than a deployment-domain restriction. -/
def cdoFixedDeployFrm (cdo tok strat : Address) : Frm where
  R := Steps.AddrKeep
  I := fun s => (cdoDeployFrm tok strat).I s ∧ s.thisAddress = cdo
  refl := Steps.AddrKeep.refl
  trans := Steps.AddrKeep.trans

theorem cdoFixedDeployFrm_of {cdo tok strat : Address} {s t : ContractState}
    (hi : (cdoFixedDeployFrm cdo tok strat).I s) (ha : Steps.AddrKeep s t)
    (hd : DeployState t) :
    (cdoFixedDeployFrm cdo tok strat).R s t ∧ (cdoFixedDeployFrm cdo tok strat).I t := by
  exact ⟨ha, (cdoDeployFrm_of hi.1 ha hd).2, ha.this_eq.trans hi.2⟩

theorem cdoFixedDeployFrm_lift {α : Type} (cdo tok strat : Address) (body : Contract α)
    (hb : Hoare (cdoDeployFrm tok strat) body) :
    Hoare (cdoFixedDeployFrm cdo tok strat) body := by
  intro s v t hi h
  obtain ⟨ha, hd⟩ := hb _ _ _ hi.1 h
  exact ⟨ha, hd, ha.this_eq.trans hi.2⟩

theorem cdoFixedDeployFrm_writeSlot (cdo tok strat : Address) (n : Nat) (v : Uint256)
    (hn : n ≠ IdleCDOEpochVariant.isProgrammableBorrower.slot) :
    ∀ s, (cdoFixedDeployFrm cdo tok strat).I s →
      (cdoFixedDeployFrm cdo tok strat).R s (s.writeSlot n v) ∧
      (cdoFixedDeployFrm cdo tok strat).I (s.writeSlot n v) := by
  intro s hi
  obtain ⟨ha, hd⟩ := cdoDeployFrm_writeSlot tok strat n v hn s hi.1
  exact ⟨ha, hd, ha.this_eq.trans hi.2⟩

theorem cdoFixedDeployFrm_withCallsRd (cdo tok strat : Address) :
    ∀ s c r, (cdoFixedDeployFrm cdo tok strat).I s →
      (cdoFixedDeployFrm cdo tok strat).R s (withCallsRd s c r) ∧
      (cdoFixedDeployFrm cdo tok strat).I (withCallsRd s c r) := by
  intro s c r hi
  obtain ⟨ha, hd⟩ := cdoDeployFrm_withCallsRd tok strat s c r hi.1
  exact ⟨ha, hd, ha.this_eq.trans hi.2⟩

theorem cdoFixedDeployFrm_viewRet (cdo tok strat : Address) :
    ∀ s t, (cdoFixedDeployFrm cdo tok strat).I s →
      (cdoFixedDeployFrm cdo tok strat).R s (viewRet s t) ∧
      (cdoFixedDeployFrm cdo tok strat).I (viewRet s t) := by
  intro s t hi
  obtain ⟨ha, hd⟩ := cdoDeployFrm_viewRet tok strat s t hi.1
  exact ⟨ha, hd, ha.this_eq.trans hi.2⟩

theorem cdoFixedDeployFrm_trancheMint (cdo tok strat tr dst : Address) (amount : Uint256)
    (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount)) := by
  intro s v t hi h
  have hst : s.thisAddress ≠ tr := by rw [hi.2]; exact hne
  exact cdoFixedDeployFrm_of hi (tranche_mint_hop_addrKeep hst h)
    (tranche_mint_hop_preserves_DeployState hi.1.1 hst h)

theorem cdoFixedDeployFrm_mintShares (cdo tok strat tr dst : Address)
    (ctx : Contracts.ExecutableCallContext) (shares underlyings : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOCreditVault._mintShares ctx tr dst shares underlyings) := by
  simp -zeta only [IdleCDOCreditVault._mintShares, IdleCDOCreditVault._trancheMint]
  refine Hoare.bind' (cdoFixedDeployFrm_trancheMint cdo tok strat tr dst shares hne) (fun _ => ?_)
  repeat' (first | with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_writeSlot _ _ _ _ _ (by decide +kernel)

theorem cdoFixedDeployFrm_mintSharesAtCurrPrice (cdo tok strat tr dst : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOCreditVault._mintSharesAtCurrPrice ctx amount dst tr) := by
  simp -zeta only [IdleCDOCreditVault._mintSharesAtCurrPrice, IdleCDOCreditVault._lastSavedNAV, IdleCDOCreditVault._trancheSupply]
  repeat' (first | with_reducible exact cdoFixedDeployFrm_mintShares _ _ _ _ _ _ _ _ hne | apply_assumption | hoare_jp | with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_viewRet _ _ _

theorem cdoDeployFrm_instantBalance (tok strat tr : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._virtualBalance ctx tr true) := by
  simp -zeta only [IdleCDOCreditVault._virtualBalance, ↓reduceIte, IdleCDOCreditVault._trancheSupply,
    IdleCDOCreditVault._tranchePrice]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals first | exact cdoDeployFrm_withCallsRd _ _ | exact cdoDeployFrm_viewRet _ _

theorem cdoDeployFrm_getAARatio_instant (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._getAARatio ctx true) := by
  simp -zeta only [IdleCDOCreditVault._getAARatio, ↓reduceIte]
  repeat' (first | with_reducible exact cdoDeployFrm_instantBalance _ _ _ _ | apply_assumption | hoare_jp | hoare_step)

theorem cdoDeployFrm_updateSplitRatio (tok strat : Address) (ratio : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._updateSplitRatio ratio) := by
  simp -zeta only [IdleCDOCreditVault._updateSplitRatio]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals exact cdoDeployFrm_writeSlot _ _ _ _ (by decide +kernel)

theorem cdoFixedDeployFrm_strategyDeposit_read (cdo tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot 212) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOCreditVault._strategyDeposit ctx target amount) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans (show s.readAddrSlot 212 = strat from hi.1.2.2)]
  apply cdoFixedDeployFrm_lift
  simp only [IdleCDOCreditVault._strategyDeposit]
  repeat' (with_reducible hoare_step)
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_deposit cdo strat tok ctx amount)

theorem cdoDeployFrm_guarded (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) : Hoare (cdoDeployFrm tok strat) (IdleCDOCreditVault._guarded ctx amount) := by
  simp -zeta only [IdleCDOCreditVault._guarded]
  repeat' (first | with_reducible exact cdoDeployFrm_getContractValue _ _ _ | with_reducible hoare_step)

theorem cdoFixedDeployFrm_deposit (cdo tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOCreditVault._deposit ctx amount tr) := by
  simp -zeta only [IdleCDOCreditVault._deposit,
    IdleCDOCreditVault._contractTokenBalance]
  repeat' (first
    | with_reducible exact cdoFixedDeployFrm_mintSharesAtCurrPrice _ _ _ _ _ _ _ hne
    | with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_guarded _ _ _ _)
    | with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_updateAccounting _ _ _)
    | with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_transferUnderlyingsFrom _ _ _ _ _ _)
    | with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_getAARatio_instant _ _ _)
    | with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_updateSplitRatio _ _ _)
    | (with_reducible apply cdoFixedDeployFrm_strategyDeposit_read; simpa only [IdleCDOCreditVault.strategy] using ha)
    | with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_withCallsRd _ _ _

theorem cdoFixedDeployFrm_depositAA (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOCreditVault.depositAA ctx amount) := by
  simp only [IdleCDOCreditVault.depositAA]
  repeat' (with_reducible hoare_step)
  obtain ⟨s, hi, he⟩ := ha
  apply cdoFixedDeployFrm_deposit
  rw [← hi.2, he]
  exact hi.1.1.deployment.cdo.ne_aa

theorem cdoFixedDeployFrm_depositBB (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOCreditVault.depositBB ctx amount) := by
  simp -zeta only [IdleCDOCreditVault.depositBB, IdleCDOCreditVault._checkNotAuthorized]
  repeat' (with_reducible hoare_step)
  obtain ⟨s, hi, he⟩ := ha
  apply cdoFixedDeployFrm_deposit
  rw [← hi.2, he]
  exact hi.1.1.deployment.cdo.ne_bb

theorem cdo_depositAA_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
    (hi : DeployState s) (h : IdleCDOCreditVault.depositAA ctx amount s = .success v t) : DeployState t := by
  exact (cdoFixedDeployFrm_depositAA s.thisAddress (tokenOf s) (strategyOf s) ctx amount
    _ _ _ ⟨⟨hi, rfl, rfl⟩, rfl⟩ h).2.1.1

theorem cdo_depositBB_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
    (hi : DeployState s) (h : IdleCDOCreditVault.depositBB ctx amount s = .success v t) : DeployState t := by
  exact (cdoFixedDeployFrm_depositBB s.thisAddress (tokenOf s) (strategyOf s) ctx amount
    _ _ _ ⟨⟨hi, rfl, rfl⟩, rfl⟩ h).2.1.1

theorem cdoFixedDeployFrm_epoch_mintShares (cdo tok strat tr dst : Address)
    (ctx : Contracts.ExecutableCallContext) (shares underlyings : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._mintShares ctx tr dst shares underlyings) := by
  simp -zeta only [IdleCDOEpochVariant._mintShares, IdleCDOEpochVariant._trancheMint]
  refine Hoare.bind' (cdoFixedDeployFrm_trancheMint cdo tok strat tr dst shares hne) (fun _ => ?_)
  repeat' (first | with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_writeSlot _ _ _ _ _ (by decide +kernel)

theorem cdoFixedDeployFrm_epoch_mintSharesAtCurrPrice (cdo tok strat tr dst : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._mintSharesAtCurrPrice ctx amount dst tr) := by
  simp -zeta only [IdleCDOEpochVariant._mintSharesAtCurrPrice, IdleCDOEpochVariant._lastSavedNAV, IdleCDOEpochVariant._trancheSupply]
  repeat' (first | with_reducible exact cdoFixedDeployFrm_epoch_mintShares _ _ _ _ _ _ _ _ hne | apply_assumption | hoare_jp | with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_viewRet _ _ _

theorem cdoDeployFrm_epoch_instantBalance (tok strat tr : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._virtualBalance ctx tr true) := by
  simp -zeta only [IdleCDOEpochVariant._virtualBalance, ↓reduceIte, IdleCDOEpochVariant._trancheSupply,
    IdleCDOEpochVariant._tranchePrice]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals first | exact cdoDeployFrm_withCallsRd _ _ | exact cdoDeployFrm_viewRet _ _

theorem cdoDeployFrm_epoch_getAARatio_instant (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._getAARatio ctx true) := by
  simp -zeta only [IdleCDOEpochVariant._getAARatio, ↓reduceIte]
  repeat' (first | with_reducible exact cdoDeployFrm_epoch_instantBalance _ _ _ _ | apply_assumption | hoare_jp | hoare_step)

theorem cdoDeployFrm_epoch_updateSplitRatio (tok strat : Address) (ratio : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._updateSplitRatio ratio) := by
  simp -zeta only [IdleCDOEpochVariant._updateSplitRatio]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals exact cdoDeployFrm_writeSlot _ _ _ _ (by decide +kernel)

/-- Choose a helper by its syntactic callee, avoiding reduction of unrelated generated bodies. -/
syntax "deploy_call " ident " => " tactic : tactic
elab_rules : tactic
  | `(tactic| deploy_call $fn:ident => $step:tactic) => do
    let name ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo fn
    let target ← Lean.Elab.Tactic.getMainTarget
    unless target.getAppArgs.size == 3 && target.getAppArgs[2]!.getAppFn.isConstOf name do
      throwError "different contract call"
    Lean.Elab.Tactic.evalTactic step

elab "deploy_join" : tactic => do
  let target ← Lean.Elab.Tactic.getMainTarget
  unless target.getAppArgs.size == 3 && target.getAppArgs[2]!.isLet do
    throwError "no generated join point"
  Lean.Elab.Tactic.evalTactic (← `(tactic| hoare_jp))

elab "deploy_assumption" : tactic => do
  let target ← Lean.Elab.Tactic.getMainTarget
  unless target.getAppFn.isConstOf ``Hoare && target.getAppArgs.size == 3 &&
      target.getAppArgs[2]!.getAppFn.isFVar do
    throwError "not a Hoare goal"
  Lean.Elab.Tactic.evalTactic (← `(tactic| (with_reducible apply_assumption; done)))

theorem cdoFixedDeployFrm_epoch_strategyDeposit_read (cdo tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot 212) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyDeposit ctx target amount) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans (show s.readAddrSlot 212 = strat from hi.1.2.2)]
  apply cdoFixedDeployFrm_lift
  simp only [IdleCDOEpochVariant._strategyDeposit]
  repeat' (with_reducible hoare_step)
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_deposit cdo strat tok ctx amount)

theorem cdoDeployFrm_epoch_guarded (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) : Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._guarded ctx amount) := by
  simp -zeta only [IdleCDOEpochVariant._guarded]
  repeat' (first | with_reducible exact cdoDeployFrm_epoch_getContractValue _ _ _ | with_reducible hoare_step)

theorem cdoDeployFrm_epoch_transferUnderlyingsFrom (tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (src dst : Address) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._transferUnderlyingsFrom ctx src dst amount) := by
  simpa only [IdleCDOEpochVariant._transferUnderlyingsFrom, IdleCDOCreditVault._transferUnderlyingsFrom,
    IdleCDOEpochVariant._safeTransferFrom, IdleCDOCreditVault._safeTransferFrom,
    IdleCDOEpochVariant.token, IdleCDOCreditVault.token] using
      cdoDeployFrm_transferUnderlyingsFrom tok strat ctx src dst amount

theorem cdoDeployFrm_epoch_keyringCheckCredential (tok strat key : Address) (policy : Uint256) (user : Address) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._keyringCheckCredential key policy user) := by
  simp only [IdleCDOEpochVariant._keyringCheckCredential]
  repeat' (with_reducible hoare_step)
  all_goals exact cdoDeployFrm_withCallsRd _ _

theorem cdoDeployFrm_epoch_contractTokenBalance (tok strat target : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._contractTokenBalance ctx target) := by
  simp only [IdleCDOEpochVariant._contractTokenBalance]
  repeat' (with_reducible hoare_step)
  all_goals exact cdoDeployFrm_withCallsRd _ _

theorem cdoFixedDeployFrm_epoch_deposit (cdo tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._deposit ctx amount tr) := by
  simp -zeta only [IdleCDOEpochVariant._deposit]
  repeat' (first
    | with_reducible exact cdoFixedDeployFrm_epoch_mintSharesAtCurrPrice _ _ _ _ _ _ _ hne
    | (deploy_call IdleCDOEpochVariant._guarded => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_guarded _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._updateAccounting => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_updateAccounting _ _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyingsFrom => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_transferUnderlyingsFrom _ _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyings => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_transferUnderlyings _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._getAARatio => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_getAARatio_instant _ _ _))
    | (deploy_call IdleCDOEpochVariant._updateSplitRatio => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_updateSplitRatio _ _ _))
    | (with_reducible apply cdoFixedDeployFrm_epoch_strategyDeposit_read; simpa only [IdleCDOEpochVariant.strategy] using ha)
    | (deploy_call IdleCDOEpochVariant._contractTokenBalance => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_contractTokenBalance _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._keyringCheckCredential => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_keyringCheckCredential _ _ _ _ _))
    | with_reducible hoare_step)

theorem cdoFixedDeployFrm_epoch_depositAA (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant.depositAA ctx amount) := by
  simp only [IdleCDOEpochVariant.depositAA]
  repeat' (with_reducible hoare_step)
  obtain ⟨s, hi, he⟩ := ha
  apply cdoFixedDeployFrm_epoch_deposit
  rw [← hi.2, he]
  exact hi.1.1.deployment.cdo.ne_aa

theorem cdoFixedDeployFrm_epoch_depositBB (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant.depositBB ctx amount) := by
  simp -zeta only [IdleCDOEpochVariant.depositBB, IdleCDOEpochVariant._checkNotAuthorized]
  repeat' (with_reducible hoare_step)
  obtain ⟨s, hi, he⟩ := ha
  apply cdoFixedDeployFrm_epoch_deposit
  rw [← hi.2, he]
  exact hi.1.1.deployment.cdo.ne_bb

theorem cdo_epochDepositAA_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
    (hi : DeployState s) (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) : DeployState t := by
  exact (cdoFixedDeployFrm_epoch_depositAA s.thisAddress (tokenOf s) (strategyOf s) ctx amount
    _ _ _ ⟨⟨hi, rfl, rfl⟩, rfl⟩ h).2.1.1

theorem cdo_epochDepositBB_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256}
    (hi : DeployState s) (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) : DeployState t := by
  exact (cdoFixedDeployFrm_epoch_depositBB s.thisAddress (tokenOf s) (strategyOf s) ctx amount
    _ _ _ ⟨⟨hi, rfl, rfl⟩, rfl⟩ h).2.1.1

theorem cdoFixedDeployFrm_epoch_strategyMint_read (cdo tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot 212) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyMintStrategyTokens ctx target amount) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans (show s.readAddrSlot 212 = strat from hi.1.2.2)]
  apply cdoFixedDeployFrm_lift
  simp only [IdleCDOEpochVariant._strategyMintStrategyTokens]
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_mintStrategyTokens cdo strat tok amount)

theorem cdoDeployFrm_epoch_calcInterest (tok strat : Address) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._calcInterest amount) := by
  simp -zeta only [IdleCDOEpochVariant._calcInterest, IdleCDOEpochVariant._getStrategyApr,
    IdleCDOEpochVariant._strategyGetApr, IdleCDOEpochVariant._calcInterestWithApr]
  repeat' (with_reducible hoare_step)
  all_goals exact cdoDeployFrm_viewRet _ _

theorem cdoDeployFrm_epoch_calculateManagementFee (tok strat : Address) (nav duration : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._calculateManagementFee nav duration) := by
  simp -zeta only [IdleCDOEpochVariant._calculateManagementFee, IdleCDOEpochVariant._strategyEpochNumber]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cdoDeployFrm_viewRet _ _

theorem cdoDeployFrm_epoch_performanceFee (tok strat : Address) (gain : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._performanceFee gain) := by
  simp -zeta only [IdleCDOEpochVariant._performanceFee]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoDeployFrm_epoch_calcTrancheInterestShare (tok strat : Address) (interest : Uint256) (tr : Address) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._calcTrancheInterestShare interest tr) := by
  simp -zeta only [IdleCDOEpochVariant._calcTrancheInterestShare]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoDeployFrm_epoch_lastSavedNAV (tok strat : Address) (tr : Address) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._lastSavedNAV tr) := by
  simp -zeta only [IdleCDOEpochVariant._lastSavedNAV]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoDeployFrm_epoch_projectedTrancheNAV (tok strat : Address) (interest : Uint256) (tr : Address) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._projectedTrancheNAV interest tr amount) := by
  simp -zeta only [IdleCDOEpochVariant._projectedTrancheNAV]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._lastSavedNAV => exact cdoDeployFrm_epoch_lastSavedNAV _ _ _)
    | (deploy_call IdleCDOEpochVariant._calculateManagementFee => exact cdoDeployFrm_epoch_calculateManagementFee _ _ _ _)
    | (deploy_call IdleCDOEpochVariant._virtualPriceAux => exact cdoDeployFrm_epoch_virtualPriceAux _ _ _ _ _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoDeployFrm_epoch_borrower (tok strat : Address)  :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._borrower) := by
  simp -zeta only [IdleCDOEpochVariant._borrower, IdleCDOEpochVariant._strategyBorrower]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cdoDeployFrm_viewRet _ _

theorem cdoDeployFrm_epoch_trancheSupply (tok strat : Address) (tr : Address) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._trancheSupply tr) := by
  simp -zeta only [IdleCDOEpochVariant._trancheSupply]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cdoDeployFrm_viewRet _ _

theorem cdoDeployFrm_epoch_isWalletAllowed (tok strat user : Address) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant.isWalletAllowed user) := by
  simp -zeta only [IdleCDOEpochVariant.isWalletAllowed]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._keyringCheckCredential => exact cdoDeployFrm_epoch_keyringCheckCredential _ _ _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoFixedDeployFrm_depositDuringEpoch (cdo tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant.depositDuringEpoch ctx amount tr) := by
  simp -zeta only [IdleCDOEpochVariant.depositDuringEpoch, IdleCDOEpochVariant._checkTranche,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._mintStrategyTokens]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._mintShares => with_reducible exact cdoFixedDeployFrm_epoch_mintShares _ _ _ _ _ _ _ _ hne)
    | (deploy_call IdleCDOEpochVariant._skimDonatedAssets => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_skimDonatedAssets _ _ _))
    | (deploy_call IdleCDOEpochVariant._guarded => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_guarded _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._updateAccounting => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_updateAccounting _ _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyingsFrom => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_transferUnderlyingsFrom _ _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyings => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_transferUnderlyings _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._calcInterest => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_calcInterest _ _ _))
    | (deploy_call IdleCDOEpochVariant._projectedTrancheNAV => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_projectedTrancheNAV _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._borrower => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_borrower _ _))
    | (deploy_call IdleCDOEpochVariant._trancheSupply => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_trancheSupply _ _ _))
    | (deploy_call IdleCDOEpochVariant.isWalletAllowed => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_isWalletAllowed _ _ _))
    | (deploy_call IdleCDOEpochVariant._strategyMintStrategyTokens => (with_reducible apply cdoFixedDeployFrm_epoch_strategyMint_read; simpa only [IdleCDOEpochVariant.strategy] using ha))
    | deploy_assumption
    | deploy_join
    | with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_writeSlot _ _ _ _ _ (by decide +kernel)

theorem cdo_depositDuringEpoch_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
    (hi : DeployState s) (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) : DeployState t := by
  have htr : tr = aaOf s ∨ tr = bbOf s := by
    have hx := h
    unfold IdleCDOEpochVariant.depositDuringEpoch at hx
    obtain ⟨u, s1, hc, _⟩ := bindM_success.mp hx
    exact (Steps.checkTranche_success hc).1
  have hne : s.thisAddress ≠ tr := by
    rcases htr with e | e
    · rw [e]; exact hi.deployment.cdo.ne_aa
    · rw [e]; exact hi.deployment.cdo.ne_bb
  exact (cdoFixedDeployFrm_depositDuringEpoch s.thisAddress (tokenOf s) (strategyOf s) tr ctx amount hne
    _ _ _ ⟨⟨hi, rfl, rfl⟩, rfl⟩ h).2.1.1





theorem tranche_burn_balance_guard {s t : ContractState} {a : Address}
    {amount : Uint256} {v : Unit}
    (h : Tokens.IdleCDOTranche.burn a amount s = .success v t) :
    amount.val ≤ (s.readMap 0 a).val := by
  unfold Tokens.IdleCDOTranche.burn at h
  peel sender s1 hSender
  obtain ⟨rfl, rfl⟩ := msgSender_inv hSender
  peel minter s2 hMinter
  obtain ⟨rfl, rfl⟩ := getStorageAddr_inv hMinter
  peel authorized s3 hAuth
  obtain ⟨_, rfl⟩ := require_inv hAuth
  simp only [Tokens.IdleCDOTranche._burn, Tokens.IdleCDOTranche._beforeTokenTransfer,
    pure_bind_c] at h
  peel nonzero s4 hNonzero
  obtain ⟨_, rfl⟩ := require_inv hNonzero
  peel balance s5 hBalance
  obtain ⟨rfl, rfl⟩ := getMapping_inv hBalance
  peel enough s6 hEnough
  obtain ⟨hEnough, rfl⟩ := require_inv hEnough
  exact (Core.Uint256.le_def _ _).mp (of_decide_eq_true hEnough)

theorem erc20Burn_balances {s : ContractState} {a : Address} {amount : Uint256}
    (hb : amount.val ≤ (s.readMap 0 a).val) (u : Fin (2 ^ 160)) :
    ((Steps.erc20Burn s a amount).readMap 0 (Core.Address.ofNat u.val)).val =
      Function.update (fun v : Fin (2 ^ 160) => (s.readMap 0 (Core.Address.ofNat v.val)).val)
        (addressIndex a) ((s.readMap 0 a).val - amount.val) u := by
  by_cases hu : u = addressIndex a
  · subst u
    simp [Steps.erc20Burn, mapState, ContractState.readMap, ContractState.storageMap,
      ContractState.writeSlot, ContractState.writeMap, address_of_index]
    exact Core.Uint256.subNoWrap hb
  · have haddr : Core.Address.ofNat u.val ≠ a := fun h => hu ((address_eq_index u a).mp h)
    simp [Steps.erc20Burn, mapState, ContractState.readMap, ContractState.storageMap,
      ContractState.writeSlot, ContractState.writeMap, Function.update_of_ne hu, haddr]

theorem tranche_burn_preserves_activeTokenConsistency {s t : ContractState}
    {a : Address} {amount : Uint256} {v : Unit} (hi : ActiveTokenConsistency s 0 2)
    (h : Tokens.IdleCDOTranche.burn a amount s = .success v t) : ActiveTokenConsistency t 0 2 := by
  have hb := tranche_burn_balance_guard h
  have hs := hb.trans (active_balance_le_supply hi a)
  have hj := Steps.tranche_burn_success h
  rw [hj]
  constructor
  · change (∑ u : Fin (2 ^ 160),
      ((Steps.erc20Burn s a amount).readMap 0 (Core.Address.ofNat u.val)).val) ≤
      ((Steps.erc20Burn s a amount).readSlot 2).val
    have hSupply : ((Steps.erc20Burn s a amount).readSlot 2).val =
        (s.readSlot 2).val - amount.val := by
      simpa [Steps.erc20Burn, mapState, ContractState.readSlot,
        ContractState.writeMap, ContractState.writeSlot, ContractState.storage] using Core.Uint256.subNoWrap hs
    rw [hSupply]
    simp_rw [erc20Burn_balances hb]
    have hsum := balanceSum_update_delta
      (fun u : Fin (2 ^ 160) => (s.readMap 0 (Core.Address.ofNat u.val)).val)
      (addressIndex a) ((s.readMap 0 a).val - amount.val)
    simp only [address_of_index] at hsum
    have hi := hi.balances_le_supply
    omega
  · exact ((Steps.erc20Burn s a amount).readSlot 2).isLt

theorem tranche_burn_hop_preserves_underlyingTokenConsistency {s t : ContractState}
    {tok a : Address} {amount : Uint256} {v : Unit}
    (hne : s.thisAddress.toNat ≠ tok.toNat) (hi : TokenConsistency s tok 0 2)
    (h : Contract.hopCall tok (Tokens.IdleCDOTranche.burn a amount) s = .success v t) :
    TokenConsistency t tok 0 2 := by
  exact hopCall_preserves_tokenConsistency hne hi
    (fun _ _ _ hp hb => tranche_burn_preserves_activeTokenConsistency hp hb) h


theorem erc20Burn_storageWords (s : ContractState) (a : Address) (amount : Uint256) (k : StorageKey)
    (hslot : k ≠ .slot 2) (huser : k ≠ .map 0 a) :
    (Steps.erc20Burn s a amount).storageWords k = s.storageWords k := by
  simp [Steps.erc20Burn, mapState, ContractState.writeMap, ContractState.writeSlot, hslot, huser]

theorem erc20Burn_addrKeep (s : ContractState) (a : Address) (amount : Uint256) :
    Steps.AddrKeep s (Steps.erc20Burn s a amount) := by
  exact (Steps.AddrKeep.mapState _ _ _ _).trans (Steps.AddrKeep.writeSlot _ _ _)

theorem tranche_burn_hop_protected {s t : ContractState} {tr dst : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t)
    (k : StorageKey) (ha : ¬ Steps.OwnAlias s.thisAddress.toNat k)
    (hp : Steps.HopKey tr.toNat k)
    (hslot : Steps.toInner s.thisAddress.toNat tr.toNat k ≠ .slot 2)
    (huser : Steps.toInner s.thisAddress.toNat tr.toNat k ≠ .map 0 dst)
    :
    t.storageWords k = s.storageWords k := by
  have hj := Steps.hopCall_effect' (f := fun w => Steps.erc20Burn w dst amount) hne (fun _ _ hb => Steps.tranche_burn_success hb) h
  rw [hj.sw]
  exact Steps.hopEffect_sw k ha hp (erc20Burn_storageWords _ _ _ _ hslot huser)

theorem tranche_burn_hop_rootSlot {s t : ContractState} {tr dst : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t) (n : Nat) :
    t.readSlot n = s.readSlot n := by
  apply tranche_burn_hop_protected hne h (.slot n)
  all_goals simp [Steps.OwnAlias, Steps.HopKey, Steps.toInner]

theorem tranche_burn_hop_contractSlot {s t : ContractState} {tr dst other : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (ho : s.thisAddress ≠ other)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t)
    (n : Nat) (hn : n ≠ 2 ∨ other ≠ tr) :
    t.storageWords (.contractSlot other.toNat n) = s.storageWords (.contractSlot other.toNat n) := by
  have hnat : other.toNat ≠ s.thisAddress.toNat := Steps.natne ho.symm
  apply tranche_burn_hop_protected hne h (.contractSlot other.toNat n)
  · simpa [Steps.OwnAlias] using hnat
  · trivial
  all_goals by_cases hc : other.toNat = tr.toNat
  all_goals simp only [Steps.toInner, hc, if_true, if_false]
  all_goals first
    | (simp; done)
    | (rcases hn with hn | hn
       · simpa using hn
       · exact False.elim (hn (Core.Address.toNat_injective _ _ hc)))

theorem tranche_burn_hop_map {s t : ContractState} {tr dst other : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (ho : s.thisAddress ≠ other)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t)
    (n : Nat) (u : Address) (hn : n ≠ 0 ∨ other ≠ tr) :
    t.storageWords (.scoped other.toNat (.map n u)) = s.storageWords (.scoped other.toNat (.map n u)) := by
  have hnat : other.toNat ≠ s.thisAddress.toNat := Steps.natne ho.symm
  apply tranche_burn_hop_protected hne h (.scoped other.toNat (.map n u))
  · simpa [Steps.OwnAlias] using hnat
  · intro _; rfl
  all_goals by_cases hc : other.toNat = tr.toNat
  all_goals simp only [Steps.toInner, hc, if_true, if_false]
  all_goals first
    | (simp; done)
    | (rcases hn with hn | hn
       · simp [hn]
       · exact False.elim (hn (Core.Address.toNat_injective _ _ hc)))

theorem tranche_burn_hop_map2 {s t : ContractState} {tr dst other : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (ho : s.thisAddress ≠ other)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t)
    (n : Nat) (a b : Address) :
    t.storageWords (.scoped other.toNat (.map2 n a b)) = s.storageWords (.scoped other.toNat (.map2 n a b)) := by
  have hnat : other.toNat ≠ s.thisAddress.toNat := Steps.natne ho.symm
  apply tranche_burn_hop_protected hne h (.scoped other.toNat (.map2 n a b))
  · simpa [Steps.OwnAlias] using hnat
  · intro _; rfl
  all_goals by_cases hc : other.toNat = tr.toNat <;> simp [Steps.toInner, hc]

theorem tranche_burn_hop_addrKeep {s t : ContractState} {tr dst : Address}
    {amount : Uint256} {v : Unit} (hne : s.thisAddress ≠ tr)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t) :
    Steps.AddrKeep s t := by
  have hj := Steps.hopCall_effect' (f := fun w => Steps.erc20Burn w dst amount) hne (fun _ _ hb => Steps.tranche_burn_success hb) h
  exact Steps.AddrKeep.of_jrnl
    (Steps.AddrKeep.hop (Steps.natne hne) (erc20Burn_addrKeep _ _ _)) hj


/-- Every successful generated tranche burn preserves deployment obligations.
A tranche may coincide with the underlying or strategy token. -/
theorem tranche_burn_hop_preserves_DeployState {s t : ContractState} {tr dst : Address}
    {amount : Uint256} {v : Unit} (hi : DeployState s) (hne : s.thisAddress ≠ tr)
    (h : Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount) s = .success v t) :
    DeployState t := by
  have ha := tranche_burn_hop_addrKeep hne h
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress (ha.keys (.addr 212) trivial)
  have ht : tokenOf t = tokenOf s := congrArg wordToAddress (ha.keys (.addr 207) trivial)
  have hsupply := tranche_burn_hop_contractSlot hne hi.deployment.cdo.ne_strat h 103 (Or.inl (by decide +kernel))
  have hbal (u : Fin (2 ^ 160)) := tranche_burn_hop_map hne hi.deployment.cdo.ne_strat h 101
    (Core.Address.ofNat u.val) (Or.inl (by decide +kernel))
  refine ⟨deployment_of_keep hi.deployment ha (tranche_burn_hop_rootSlot hne h _), ?_, ?_, ?_, ?_⟩
  · rw [ht]
    by_cases htr : tr = tokenOf s
    · subst tr
      exact tranche_burn_hop_preserves_underlyingTokenConsistency (Steps.natne hi.deployment.cdo.ne_tok) hi.underlying h
    · constructor
      · have hm (u : Fin (2 ^ 160)) := tranche_burn_hop_map hne hi.deployment.cdo.ne_tok h 0
          (Core.Address.ofNat u.val) (Or.inr (Ne.symm htr))
        change (∑ u : Fin (2 ^ 160), (t.storageWords (.scoped (tokenOf s).toNat
          (.map 0 (Core.Address.ofNat u.val)))).val) ≤ (t.storageWords (.contractSlot (tokenOf s).toNat 2)).val
        simp_rw [hm]
        rw [tranche_burn_hop_contractSlot hne hi.deployment.cdo.ne_tok h 2 (Or.inr (Ne.symm htr))]
        exact hi.underlying.balances_le_supply
      · exact (t.storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
  · rw [hst]
    constructor
    · change (∑ u : Fin (2 ^ 160), (t.storageWords (.scoped (strategyOf s).toNat
        (.map 101 (Core.Address.ofNat u.val)))).val) ≤ (t.storageWords (.contractSlot (strategyOf s).toNat 103)).val
      simp_rw [hbal]
      rw [hsupply]
      exact hi.strategy.balances_le_supply
    · exact (t.storageWords (.contractSlot (strategyOf s).toNat 103)).isLt
  · unfold RecoveryInitialized
    rw [hst]
    change t.storageWords (.contractSlot (strategyOf s).toNat 231) ≠ 0
    rw [tranche_burn_hop_contractSlot hne hi.deployment.cdo.ne_strat h 231 (Or.inl (by decide +kernel))]
    exact hi.initialized
  · constructor
    · rw [ht, hst, ha.this_eq, tranche_burn_hop_map2 hne hi.deployment.cdo.ne_tok h]
      exact hi.allowances.underlying_to_strategy
    · rw [hst, ha.this_eq, tranche_burn_hop_map2 hne hi.deployment.cdo.ne_strat h]
      exact hi.allowances.shares_to_strategy
    · rw [ht, hst, ha.this_eq, tranche_burn_hop_map2 hne hi.deployment.cdo.ne_tok h]
      exact hi.allowances.no_reverse_underlying


theorem cdoFixedDeployFrm_trancheBurn (cdo tok strat tr dst : Address) (amount : Uint256)
    (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (Contract.hopCall tr (Tokens.IdleCDOTranche.burn dst amount)) := by
  intro s v t hi h
  have hst : s.thisAddress ≠ tr := by rw [hi.2]; exact hne
  exact cdoFixedDeployFrm_of hi (tranche_burn_hop_addrKeep hst h)
    (tranche_burn_hop_preserves_DeployState hi.1.1 hst h)

theorem cdoFixedDeployFrm_epoch_withdrawOps (cdo tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (amount underlyings : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._withdrawOps ctx amount underlyings tr) := by
  simp -zeta only [IdleCDOEpochVariant._withdrawOps, IdleCDOEpochVariant._trancheBurn]
  repeat' (first
    | (deploy_call Contract.hopCall => with_reducible exact cdoFixedDeployFrm_trancheBurn _ _ _ _ _ _ hne)
    | (deploy_call IdleCDOEpochVariant._getAARatio => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_getAARatio_instant _ _ _))
    | (deploy_call IdleCDOEpochVariant._updateSplitRatio => with_reducible exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_updateSplitRatio _ _ _))
    | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_writeSlot _ _ _ _ _ (by decide +kernel)

theorem cdoDeployFrm_strategyRequestWithdraw (tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount principal : Uint256) (user : Address) :
    Hoare (cdoDeployFrm tok strat) (Contract.hopCall strat (IdleCreditVault.requestWithdraw ctx amount user principal)) := by
  intro s v t hi h
  have hne : s.thisAddress ≠ strat := by rw [← hi.2.2]; exact hi.1.deployment.cdo.ne_strat
  obtain ⟨u, hu, rfl⟩ := (hopCall_success hne).mp h
  have hf := (strategy_requestWithdraw_protected ctx amount principal user) _ _ _ trivial hu
  have ha : Steps.AddrKeep s (s.exitHop u s.thisAddress strat) := by
    have hh := Steps.AddrKeep.hop (f := fun _ => u) (Steps.natne hne) (strategyRequestFrame_addrKeep hf.1)
    exact ⟨rfl, rfl, hh.keys⟩
  apply cdoDeployFrm_of hi ha
  rw [← hi.2.2] at hu ⊢
  exact strategy_requestWithdraw_preserves_DeployState hi.1 hu

theorem cdoDeployFrm_strategyRequestInstantWithdraw (tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (user : Address) :
    Hoare (cdoDeployFrm tok strat) (Contract.hopCall strat (IdleCreditVault.requestInstantWithdraw ctx amount user)) := by
  intro s v t hi h
  have hne : s.thisAddress ≠ strat := by rw [← hi.2.2]; exact hi.1.deployment.cdo.ne_strat
  obtain ⟨u, hu, rfl⟩ := (hopCall_success hne).mp h
  have hf := (strategy_requestInstantWithdraw_protected ctx amount user) _ _ _ trivial hu
  have ha : Steps.AddrKeep s (s.exitHop u s.thisAddress strat) := by
    have hh := Steps.AddrKeep.hop (f := fun _ => u) (Steps.natne hne) (strategyRequestFrame_addrKeep hf.1)
    exact ⟨rfl, rfl, hh.keys⟩
  apply cdoDeployFrm_of hi ha
  rw [← hi.2.2] at hu ⊢
  exact strategy_requestInstantWithdraw_preserves_DeployState hi.1 hu


theorem cdoDeployFrm_epoch_managedContractValue (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._managedContractValue ctx) := by
  simp -zeta only [IdleCDOEpochVariant._managedContractValue]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._contractTokenBalance => exact cdoDeployFrm_epoch_contractTokenBalance _ _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoDeployFrm_epoch_userTrancheBal (tok strat user tr : Address) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._userTrancheBal user tr) := by
  simp only [IdleCDOEpochVariant._userTrancheBal]
  repeat' (with_reducible hoare_step)
  all_goals exact cdoDeployFrm_viewRet _ _

theorem cdoDeployFrm_epoch_trancheToUnderlyings (tok strat tr : Address) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._trancheToUnderlyings amount tr) := by
  simp -zeta only [IdleCDOEpochVariant._trancheToUnderlyings]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._trancheSupply => exact cdoDeployFrm_epoch_trancheSupply _ _ _)
    | (deploy_call IdleCDOEpochVariant._lastSavedNAV => exact cdoDeployFrm_epoch_lastSavedNAV _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoDeployFrm_epoch_withdrawRequestManagementFeeDuration (tok strat : Address) :
    Hoare (cdoDeployFrm tok strat) IdleCDOEpochVariant._withdrawRequestManagementFeeDuration := by
  simp -zeta only [IdleCDOEpochVariant._withdrawRequestManagementFeeDuration]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoDeployFrm_epoch_totalWithdrawFees (tok strat : Address) (principal interest : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._totalWithdrawFees principal interest) := by
  simp -zeta only [IdleCDOEpochVariant._totalWithdrawFees]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._withdrawRequestManagementFeeDuration => exact cdoDeployFrm_epoch_withdrawRequestManagementFeeDuration _ _)
    | (deploy_call IdleCDOEpochVariant._calculateManagementFee => exact cdoDeployFrm_epoch_calculateManagementFee _ _ _ _)
    | (deploy_call IdleCDOEpochVariant._performanceFee => exact cdoDeployFrm_epoch_performanceFee _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoDeployFrm_epoch_calcInterestWithdrawRequest (tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (cdoDeployFrm tok strat) (IdleCDOEpochVariant._calcInterestWithdrawRequest ctx amount tr) := by
  simp -zeta only [IdleCDOEpochVariant._calcInterestWithdrawRequest]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._managedContractValue => exact cdoDeployFrm_epoch_managedContractValue _ _ _)
    | (deploy_call IdleCDOEpochVariant._calcInterest => exact cdoDeployFrm_epoch_calcInterest _ _ _)
    | (deploy_call IdleCDOEpochVariant._calcTrancheInterestShare => exact cdoDeployFrm_epoch_calcTrancheInterestShare _ _ _ _)
    | (deploy_call IdleCDOEpochVariant._lastSavedNAV => exact cdoDeployFrm_epoch_lastSavedNAV _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoFixedDeployFrm_epoch_strategyRequestWithdraw_read (cdo tok strat target user : Address)
    (ctx : Contracts.ExecutableCallContext) (amount principal : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot 212) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyRequestWithdraw ctx target amount user principal) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans (show s.readAddrSlot 212 = strat from hi.1.2.2)]
  apply cdoFixedDeployFrm_lift
  simp only [IdleCDOEpochVariant._strategyRequestWithdraw]
  exact cdoDeployFrm_strategyRequestWithdraw _ _ _ _ _ _

theorem cdoFixedDeployFrm_epoch_strategyRequestInstantWithdraw_read (cdo tok strat target user : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot 212) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyRequestInstantWithdraw ctx target amount user) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans (show s.readAddrSlot 212 = strat from hi.1.2.2)]
  apply cdoFixedDeployFrm_lift
  simp only [IdleCDOEpochVariant._strategyRequestInstantWithdraw]
  exact cdoDeployFrm_strategyRequestInstantWithdraw _ _ _ _ _

theorem cdoFixedDeployFrm_requestWithdraw (cdo tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant.requestWithdraw ctx amount tr) := by
  simp -zeta only [IdleCDOEpochVariant.requestWithdraw, IdleCDOEpochVariant._checkTranche,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._isInstantWithdrawEnabled,
    IdleCDOEpochVariant._strategyUnscaledApr]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._withdrawOps => exact cdoFixedDeployFrm_epoch_withdrawOps _ _ _ _ _ _ _ hne)
    | (deploy_call IdleCDOEpochVariant._skimDonatedAssets => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_skimDonatedAssets _ _ _))
    | (deploy_call IdleCDOEpochVariant._updateAccounting => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_updateAccounting _ _ _))
    | (deploy_call IdleCDOEpochVariant.isWalletAllowed => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_isWalletAllowed _ _ _))
    | (deploy_call IdleCDOEpochVariant._userTrancheBal => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_userTrancheBal _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._trancheToUnderlyings => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_trancheToUnderlyings _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._calcInterestWithdrawRequest => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_calcInterestWithdrawRequest _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._totalWithdrawFees => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_totalWithdrawFees _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._strategyRequestWithdraw => (apply cdoFixedDeployFrm_epoch_strategyRequestWithdraw_read; simpa only [IdleCDOEpochVariant.strategy] using ha))
    | (deploy_call IdleCDOEpochVariant._strategyRequestInstantWithdraw => (apply cdoFixedDeployFrm_epoch_strategyRequestInstantWithdraw_read; simpa only [IdleCDOEpochVariant.strategy] using ha))
    | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals first
    | exact cdoFixedDeployFrm_writeSlot _ _ _ _ _ (by decide +kernel)
    | exact cdoFixedDeployFrm_viewRet _ _ _

theorem cdo_requestWithdraw_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
    (hi : DeployState s) (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : DeployState t := by
  have htr : tr = aaOf s ∨ tr = bbOf s := by
    have hx := h
    unfold IdleCDOEpochVariant.requestWithdraw at hx
    obtain ⟨u, s1, hc, _⟩ := bindM_success.mp hx
    exact (Steps.checkTranche_success hc).1
  have hne : s.thisAddress ≠ tr := by
    rcases htr with e | e
    · rw [e]; exact hi.deployment.cdo.ne_aa
    · rw [e]; exact hi.deployment.cdo.ne_bb
  exact (cdoFixedDeployFrm_requestWithdraw s.thisAddress (tokenOf s) (strategyOf s) tr ctx amount hne
    _ _ _ ⟨⟨hi, rfl, rfl⟩, rfl⟩ h).2.1.1


theorem deployState_of_sameWords {s t : ContractState} (hi : DeployState s)
    (hw : t.storageWords = s.storageWords) (ht : t.thisAddress = s.thisAddress) : DeployState t := by
  have hr (n : Nat) : t.readAddrSlot n = s.readAddrSlot n := congrArg wordToAddress (congrFun hw (.addr n))
  have hst : strategyOf t = strategyOf s := hr _
  have htok : tokenOf t = tokenOf s := hr _
  have haa : aaOf t = aaOf s := hr _
  have hbb : bbOf t = bbOf s := hr _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rw [hst, htok, haa, hbb]
      constructor
      · rw [hr]; exact hi.deployment.cdo.strat_eq
      · rw [hr]; exact hi.deployment.cdo.stratTok_eq
      · rw [hr]; exact hi.deployment.cdo.tok_eq
      · rw [hr]; exact hi.deployment.cdo.aa_eq
      · rw [hr]; exact hi.deployment.cdo.bb_eq
      · rw [ht]; exact hi.deployment.cdo.ne_strat
      · rw [ht]; exact hi.deployment.cdo.ne_tok
      · rw [ht]; exact hi.deployment.cdo.ne_aa
      · rw [ht]; exact hi.deployment.cdo.ne_bb
      · exact hi.deployment.cdo.strat_ne_tok
      · rw [hw, ht]; exact hi.deployment.cdo.strat_cdo
      · rw [hw]; exact hi.deployment.cdo.strat_tok
    · unfold parkedAddr; rw [hw, hst, htok]; exact hi.deployment.strategy_token
    · unfold parkedAddr; rw [hw, haa, ht]; exact hi.deployment.aa_minter
    · unfold parkedAddr; rw [hw, hbb, ht]; exact hi.deployment.bb_minter
    · change t.storageWords (.slot _) = 0
      rw [hw]; exact hi.deployment.programmable_zero
    · simpa only [haa,hbb,htok,hst] using hi.deployment.tranche_fresh
  · rw [htok]; constructor
    · rw [hw]; exact hi.underlying.balances_le_supply
    · rw [hw]; exact hi.underlying.supply_lt_word
  · rw [hst]; constructor
    · rw [hw]; exact hi.strategy.balances_le_supply
    · rw [hw]; exact hi.strategy.supply_lt_word
  · unfold RecoveryInitialized; rw [hst, hw]; exact hi.initialized
  · constructor
    · rw [htok, hst, ht, hw]; exact hi.allowances.underlying_to_strategy
    · rw [hst, ht, hw]; exact hi.allowances.shares_to_strategy
    · rw [htok, hst, ht, hw]; exact hi.allowances.no_reverse_underlying

theorem cdoFixedDeployFrm_selfCall {α : Type} (cdo tok strat : Address) (body : Contract α)
    (hb : Hoare (cdoFixedDeployFrm cdo tok strat) body) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (Contract.selfCall body) := by
  intro s v r hi h
  obtain ⟨t, ht, rfl⟩ := selfCall_success.mp h
  have he : (cdoFixedDeployFrm cdo tok strat).I
      { s with sender := s.thisAddress, msgValue := 0, returndata := [] } := by
    exact ⟨⟨deployState_of_sameWords hi.1.1 rfl rfl, hi.1.2.1, hi.1.2.2⟩, hi.2⟩
  obtain ⟨ha, hd⟩ := hb _ _ _ he ht
  have ha' : Steps.AddrKeep s
      { t with sender := s.sender, thisAddress := s.thisAddress, msgValue := s.msgValue } := by
    refine ⟨rfl, rfl, fun k hk => ?_⟩
    exact ha.keys k hk
  apply cdoFixedDeployFrm_of hi ha'
  exact deployState_of_sameWords hd.1.1 rfl ha.this_eq.symm

theorem cdoFixedDeployFrm_bindProgrammableZero {β : Type} (cdo tok strat : Address)
    (k : Uint256 → Contract β) (hk : Hoare (cdoFixedDeployFrm cdo tok strat) (k 0)) :
    Hoare (cdoFixedDeployFrm cdo tok strat)
      (getStorage IdleCDOEpochVariant.isProgrammableBorrower >>= k) := by
  intro s v t hi h
  obtain ⟨a, s1, h1, h2⟩ := bindM_success.mp h
  obtain ⟨rfl, e⟩ := getStorage_inv h1
  subst s1
  rw [show s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 from hi.1.1.deployment.programmable_zero] at h2
  exact hk _ _ _ hi h2


theorem cdoFixedDeployFrm_authorize (cdo tok strat : Address) :
    Hoare (cdoFixedDeployFrm cdo tok strat) IdleCDOEpochVariant._checkOnlyOwnerOrManager := by
  simp -zeta only [IdleCDOEpochVariant._checkOnlyOwnerOrManager, IdleCDOEpochVariant._checkNotAllowed,
    IdleCDOEpochVariant._strategyManager, IdleCDOEpochVariant.owner]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_viewRet _ _ _

theorem cdoFixedDeployFrm_mode (cdo tok strat : Address) :
    Hoare (cdoFixedDeployFrm cdo tok strat) IdleCDOEpochVariant._checkProgrammableBorrowerMode := by
  simp only [IdleCDOEpochVariant._checkProgrammableBorrowerMode]
  apply cdoFixedDeployFrm_bindProgrammableZero
  simp -zeta
  with_reducible hoare_step

theorem cdoFixedDeployFrm_resolveStopEpochInterest (cdo tok strat : Address) (interest : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._resolveStopEpochInterest interest) := by
  simp only [IdleCDOEpochVariant._resolveStopEpochInterest]
  apply cdoFixedDeployFrm_bindProgrammableZero
  simp -zeta
  repeat' (with_reducible hoare_step)

theorem cdoFixedDeployFrm_withEvent (cdo tok strat : Address) :
    ∀ s e, (cdoFixedDeployFrm cdo tok strat).I s →
      (cdoFixedDeployFrm cdo tok strat).R s (withEvent s e) ∧
      (cdoFixedDeployFrm cdo tok strat).I (withEvent s e) := by
  intro s e hi
  obtain ⟨ha, hd⟩ := cdoDeployFrm_withEvent tok strat s e hi.1
  exact ⟨ha, hd, ha.this_eq.trans hi.2⟩

theorem cdoFixedDeployFrm_handleBorrowerDefault (cdo tok strat : Address) (ctx : Contracts.ExecutableCallContext) (funds : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._handleBorrowerDefault ctx funds) := by
  simp -zeta only [IdleCDOEpochVariant._handleBorrowerDefault, IdleCDOEpochVariant.paused, IdleCDOEpochVariant._pause, IdleCDOEpochVariant._msgSender]
  repeat' (first
    | (with_reducible apply cdoFixedDeployFrm_bindProgrammableZero; simp -zeta)
    | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals first
    | exact cdoFixedDeployFrm_writeSlot _ _ _ _ _ (by decide +kernel)
    | exact cdoFixedDeployFrm_withEvent _ _ _

theorem cdoFixedDeployFrm_strategyPendingWithdraws (cdo tok strat target : Address) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyPendingWithdraws target) := by
  simp only [IdleCDOEpochVariant._strategyPendingWithdraws]
  repeat' (with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_viewRet _ _ _

theorem cdoFixedDeployFrm_getFundsFromBorrower (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant.getFundsFromBorrower ctx amount) := by
  simp -zeta only [IdleCDOEpochVariant.getFundsFromBorrower, IdleCDOEpochVariant._checkNotAllowed]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._borrower => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_borrower _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyingsFrom => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_transferUnderlyingsFrom _ _ _ _ _ _))
    | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoFixedDeployFrm_feeReceiverAmount (cdo tok strat : Address) (amount : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._feeReceiverAmount amount) := by
  simp only [IdleCDOEpochVariant._feeReceiverAmount]
  repeat' (with_reducible hoare_step)

theorem cdoFixedDeployFrm_transferFeeUnderlyings (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._transferFeeUnderlyings ctx amount) := by
  simp -zeta only [IdleCDOEpochVariant._transferFeeUnderlyings, IdleCDOEpochVariant.owner]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._feeReceiverAmount => exact cdoFixedDeployFrm_feeReceiverAmount _ _ _ _)
    | (deploy_call IdleCDOEpochVariant._transferUnderlyings => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_transferUnderlyings _ _ _ _ _))
    | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdoFixedDeployFrm_previewLoss (cdo tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (loss : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyPreviewLossAdjustedWithdrawFunds ctx target loss) := by
  simp only [IdleCDOEpochVariant._strategyPreviewLossAdjustedWithdrawFunds]
  repeat' (with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_viewRet _ _ _

theorem cdoFixedDeployFrm_strategyPrepareStopEpochWithApr0Resolved_read (cdo tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (interest : Uint256) (isProg : Bool)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot IdleCDOEpochVariant.strategy.slot) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved ctx target interest isProg) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans hi.1.2.2]
  apply cdoFixedDeployFrm_lift
  simp only [IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved]
  repeat' (with_reducible hoare_step)
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_prepareStopEpochWithApr0Resolved cdo strat tok ctx interest isProg)

theorem cdoFixedDeployFrm_strategyPrepareStopEpochWithApr0_read (cdo tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (interest : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot IdleCDOEpochVariant.strategy.slot) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0 ctx target interest) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans hi.1.2.2]
  apply cdoFixedDeployFrm_lift
  simp only [IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0]
  repeat' (with_reducible hoare_step)
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_prepareStopEpochWithApr0 cdo strat tok ctx interest)

theorem cdoFixedDeployFrm_strategyCollectWithdrawFunds_read (cdo tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot IdleCDOEpochVariant.strategy.slot) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyCollectWithdrawFunds ctx target amount) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans hi.1.2.2]
  apply cdoFixedDeployFrm_lift
  simp only [IdleCDOEpochVariant._strategyCollectWithdrawFunds]
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_collectWithdrawFunds cdo strat tok ctx amount)

theorem cdoFixedDeployFrm_strategyBurnStrategyTokens_read (cdo tok strat target : Address) (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot IdleCDOEpochVariant.strategy.slot) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyBurnStrategyTokens ctx target amount) := by
  obtain ⟨s, hi, he⟩ := hread
  rw [he.trans hi.1.2.2]
  apply cdoFixedDeployFrm_lift
  simp only [IdleCDOEpochVariant._strategyBurnStrategyTokens]
  exact cdoDeployFrm_strategyHop _ _ _ (fun cdo => strategyTokenFrm_burnStrategyTokens cdo strat tok amount)

theorem cdoFixedDeployFrm_mintSharesAtCurrPrice_readAA (cdo tok strat tr dst : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ tr = s.readAddrSlot IdleCDOEpochVariant.AATranche.slot) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._mintSharesAtCurrPrice ctx amount dst tr) := by
  obtain ⟨s, hi, he⟩ := hread
  apply cdoFixedDeployFrm_epoch_mintSharesAtCurrPrice
  rw [← hi.2, he]
  exact hi.1.1.deployment.cdo.ne_aa



theorem cdoFixedDeployFrm_calcInterestWithApr (cdo tok strat : Address) (amount apr : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._calcInterestWithApr amount apr) := by
  simp only [IdleCDOEpochVariant._calcInterestWithApr]
  repeat' (with_reducible hoare_step)

theorem cdoFixedDeployFrm_strategyDeposit_readSlot (cdo tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot IdleCDOEpochVariant.strategy.slot) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyDeposit ctx target amount) := by
  apply cdoFixedDeployFrm_epoch_strategyDeposit_read
  simpa only [IdleCDOEpochVariant.strategy] using hread

theorem cdoFixedDeployFrm_strategyMint_readSlot (cdo tok strat target : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
    (hread : ∃ s, (cdoFixedDeployFrm cdo tok strat).I s ∧ target = s.readAddrSlot IdleCDOEpochVariant.strategy.slot) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyMintStrategyTokens ctx target amount) := by
  apply cdoFixedDeployFrm_epoch_strategyMint_read
  simpa only [IdleCDOEpochVariant.strategy] using hread

theorem cdoFixedDeployFrm_stop_pendingInstant (cdo tok strat : Address)  :
    Hoare (cdoFixedDeployFrm cdo tok strat) IdleCDOEpochVariant._pendingInstant := by
  simp only [IdleCDOEpochVariant._pendingInstant, IdleCDOEpochVariant._strategyPendingInstantWithdraws]
  repeat' (with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_viewRet _ _ _

theorem cdoFixedDeployFrm_stop_pendingWithdrawals (cdo tok strat : Address) :
    Hoare (cdoFixedDeployFrm cdo tok strat) IdleCDOEpochVariant._pendingWithdrawals := by
  simp only [IdleCDOEpochVariant._pendingWithdrawals, IdleCDOEpochVariant._strategyPendingWithdraws]
  repeat' (with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_viewRet _ _ _

theorem cdoFixedDeployFrm_mintStrategyTokens (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._mintStrategyTokens ctx amount) := by
  simp only [IdleCDOEpochVariant._mintStrategyTokens]
  repeat' (first
    | (apply cdoFixedDeployFrm_strategyMint_readSlot; assumption)
    | with_reducible hoare_step)

theorem cdoFixedDeployFrm_burnStrategyTokens (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._burnStrategyTokens ctx amount) := by
  simp only [IdleCDOEpochVariant._burnStrategyTokens]
  repeat' (first
    | (apply cdoFixedDeployFrm_strategyBurnStrategyTokens_read; assumption)
    | with_reducible hoare_step)

theorem cdoFixedDeployFrm_stop_maxApr (cdo tok strat : Address) (target : Address) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyMaxApr target) := by
  simp only [IdleCDOEpochVariant._strategyMaxApr]
  repeat' (with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_viewRet _ _ _

theorem cdoFixedDeployFrm_stop_unscaledApr (cdo tok strat : Address) (target : Address) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._strategyUnscaledApr target) := by
  simp only [IdleCDOEpochVariant._strategyUnscaledApr]
  repeat' (with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_viewRet _ _ _

theorem cdoFixedDeployFrm_stop_checkNotAllowed (cdo tok strat : Address) (condition : Bool) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._checkNotAllowed condition) := by
  simp only [IdleCDOEpochVariant._checkNotAllowed]
  repeat' (with_reducible hoare_step)

theorem cdoFixedDeployFrm_stop_beforeStop (cdo tok strat : Address) (closing : Bool) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._beforeStopEpoch closing) := by
  simp only [IdleCDOEpochVariant._beforeStopEpoch]
  with_reducible hoare_step

theorem cdoFixedDeployFrm_stop_owner (cdo tok strat : Address) :
    Hoare (cdoFixedDeployFrm cdo tok strat) IdleCDOEpochVariant.owner := by
  simp only [IdleCDOEpochVariant.owner]
  repeat' (with_reducible hoare_step)

theorem cdoFixedDeployFrm_stop_unpause (cdo tok strat : Address) :
    Hoare (cdoFixedDeployFrm cdo tok strat) IdleCDOEpochVariant._unpause := by
  simp -zeta -zetaHave only [IdleCDOEpochVariant._unpause, IdleCDOEpochVariant._msgSender]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals first
    | exact cdoFixedDeployFrm_writeSlot _ _ _ _ _ (by decide +kernel)
    | exact cdoFixedDeployFrm_withEvent _ _ _

syntax "deploy_stop_call " ident " => " tactic : tactic
elab_rules : tactic
  | `(tactic| deploy_stop_call $fn:ident => $step:tactic) => do
    let name ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo fn
    let target := (← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)).consumeMData
    unless target.getAppArgs.size == 3 && target.getAppArgs[2]!.consumeMData.getAppFn.isConstOf name do
      throwError "different stop call"
    Lean.Elab.Tactic.evalTactic step

elab "deploy_structural" : tactic => do
  let target := (← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)).consumeMData
  unless target.getAppFn.isConstOf ``Hoare && target.getAppArgs.size == 3 do
    throwError "not structural Hoare goal"
  let body := target.getAppArgs[2]!.consumeMData
  if body.getAppFn.isConstOf ``Bind.bind then
    let args := body.getAppArgs
    let lhs := args[4]!.consumeMData
    let frame := target.getAppArgs[0]!
    let goal ← Lean.Elab.Tactic.getMainGoal
    if lhs.getAppFn.isConstOf ``getStorageAddr then
      let proof := Lean.mkAppN (Lean.mkConst ``Hoare.bindAddr) #[frame, args[3]!, lhs.getAppArgs[0]!, args[5]!]
      let gs ← goal.apply proof
      let (_, g1) ← gs[0]!.intro1P
      let (_, g2) ← g1.intro1P
      Lean.Elab.Tactic.replaceMainGoal [g2]
    else if lhs.isConstOf ``contractAddress || lhs.isConstOf ``msgSender then
      let nm := if lhs.isConstOf ``contractAddress then ``Hoare.bindThis else ``Hoare.bindSender
      let proof := Lean.mkAppN (Lean.mkConst nm) #[frame, args[3]!, args[5]!]
      let gs ← goal.apply proof
      let (_, g1) ← gs[0]!.intro1P
      let (_, g2) ← g1.intro1P
      Lean.Elab.Tactic.replaceMainGoal [g2]
    else
      let proof := Lean.mkAppN (Lean.mkConst ``Hoare.bind') #[frame, args[2]!, args[3]!, args[4]!, args[5]!]
      let gs ← goal.apply proof
      let (_, continued) ← gs[1]!.intro1P
      Lean.Elab.Tactic.replaceMainGoal [gs[0]!, continued]
  else if body.getAppFn.isConstOf ``ite then
    Lean.Elab.Tactic.evalTactic (← `(tactic| with_reducible refine Hoare.ite' ?_ ?_))
  else if body.getAppFn.isConstOf ``Pure.pure then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact Hoare.pure' _))
  else if body.getAppFn.isConstOf ``getStorage then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact Hoare.getStorage' _))
  else if body.getAppFn.isConstOf ``getStorageAddr then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact Hoare.getStorageAddr' _))
  else if body.isConstOf ``blockTimestamp then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact Hoare.blockTimestamp'))
  else if body.getAppFn.isConstOf ``Verity.Stdlib.Math.AddPanic.addPanic then
    Lean.Elab.Tactic.evalTactic (← `(tactic| first | exact Hoare.addU' _ _ | exact Hoare.addI' _ _))
  else if body.getAppFn.isConstOf ``Verity.Stdlib.Math.SubPanic.subPanic then
    Lean.Elab.Tactic.evalTactic (← `(tactic| first | exact Hoare.subU' _ _ | exact Hoare.subI' _ _))
  else if body.getAppFn.isConstOf ``Verity.Stdlib.Math.MulPanic.mulPanic then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact Hoare.mulU' _ _))
  else if body.getAppFn.isConstOf ``Verity.Stdlib.Math.DivPanic.divPanic then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact Hoare.divU' _ _))
  else if body.getAppFn.isConstOf ``setStorage then
    Lean.Elab.Tactic.evalTactic (← `(tactic| with_reducible refine Hoare.setStorage' _ _ ?_))
  else if body.getAppFn.isConstOf ``Contract.hopCallView then
    Lean.Elab.Tactic.evalTactic (← `(tactic| with_reducible refine Hoare.hopCallView' _ _ ?_))
  else if body.getAppFn.isConstOf ``Contracts.emit then
    Lean.Elab.Tactic.evalTactic (← `(tactic| with_reducible refine Hoare.emit' _ _ ?_ ?_))
  else
    Lean.Elab.Tactic.evalTactic (← `(tactic| with_reducible hoare_step))

elab "deploy_beta" : tactic => do
  let target := (← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)).consumeMData
  unless target.getAppFn.isConstOf ``Hoare && target.getAppArgs.size == 3 do throwError "not Hoare"
  let body := target.getAppArgs[2]!
  let mut next := body.consumeMData.headBeta.consumeMData
  if next.isApp then
    if let .letE n ty v rest nondep := next.getAppFn.consumeMData then
      next := .letE n ty v (Lean.mkAppN rest (next.getAppArgs.map (fun a => a.liftLooseBVars 0 1))) nondep
  if body == next then throwError "not a head beta step"
  let goal ← Lean.Elab.Tactic.getMainGoal
  Lean.Elab.Tactic.replaceMainGoal [← goal.change (Lean.mkAppN target.getAppFn (target.getAppArgs.set! 2 next))]

elab "deploy_stop_join" : tactic => do
  let target := (← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)).consumeMData
  unless target.getAppArgs.size == 3 do throwError "not a join"
  let body := target.getAppArgs[2]!.consumeMData
  let .letE n valueType value rest _ := body | throwError "not a let"
  let rec arity : Lean.Expr → Nat
    | .lam _ _ b _ => 1 + arity b
    | _ => 0
  let count := arity value
  if !n.toString.startsWith "__do_jp" then
    let next := rest.instantiate1 value
    let args := target.getAppArgs.set! 2 next
    let goal ← Lean.Elab.Tactic.getMainGoal
    Lean.Elab.Tactic.replaceMainGoal [← goal.change (Lean.mkAppN target.getAppFn args)]
  else
    unless count >= 1 && count <= 4 do throwError "unsupported join arity"
    let goal ← Lean.Elab.Tactic.getMainGoal
    let defined ← goal.define `deploymentJoin valueType value
    let (fn, introduced) ← defined.intro1P
    let nextBody := rest.instantiate1 (.fvar fn)
    let nextTarget := Lean.mkAppN target.getAppFn (target.getAppArgs.set! 2 nextBody)
    let changed ← introduced.withContext (introduced.change nextTarget)
    Lean.Elab.Tactic.replaceMainGoal [changed]
    let ident := Lean.mkIdent `deploymentJoin
    if count == 1 then
      Lean.Elab.Tactic.evalTactic (← `(tactic| (refine Hoare.jp1 (j := $ident:ident) ?_ ?_; (on_goal 2 => (intro hjp; clear_value $ident:ident)); (on_goal 1 => (intro _; dsimp -zeta -zetaHave only [$ident:ident])))))
    else if count == 2 then
      Lean.Elab.Tactic.evalTactic (← `(tactic| (refine Hoare.jp2 (j := $ident:ident) ?_ ?_; (on_goal 2 => (intro hjp; clear_value $ident:ident)); (on_goal 1 => (intro _ _; dsimp -zeta -zetaHave only [$ident:ident])))))
    else if count == 3 then
      Lean.Elab.Tactic.evalTactic (← `(tactic| (refine Hoare.jp3 (j := $ident:ident) ?_ ?_; (on_goal 2 => (intro hjp; clear_value $ident:ident)); (on_goal 1 => (intro _ _ _; dsimp -zeta -zetaHave only [$ident:ident])))))
    else
      Lean.Elab.Tactic.evalTactic (← `(tactic| (refine Hoare.jp4 (j := $ident:ident) ?_ ?_; (on_goal 2 => (intro hjp; clear_value $ident:ident)); (on_goal 1 => (intro _ _ _ _; dsimp -zeta -zetaHave only [$ident:ident])))))

elab "deploy_pb" : tactic => do
  let target := (← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)).consumeMData
  unless target.getAppArgs.size == 3 do throwError "not Hoare"
  let body := target.getAppArgs[2]!.consumeMData
  unless body.getAppArgs.any (fun a => a.getAppFn.isConstOf ``getStorage &&
      a.getAppArgs.any (fun b => b.isConstOf ``IdleCDOEpochVariant.isProgrammableBorrower)) do
    throwError "not programmable read bind"
  Lean.Elab.Tactic.evalTactic (← `(tactic| (apply cdoFixedDeployFrm_bindProgrammableZero; simp -zeta -zetaHave only [show ((0 : Uint256) != 0) = false from by decide +kernel, Bool.false_eq_true, if_false, Bool.and_false])))

theorem cdoFixedDeployFrm_stopEpoch_internal (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (apr interest loss : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant._stopEpoch ctx apr interest loss) := by
  simp -zeta -zetaHave only [IdleCDOEpochVariant._stopEpoch]
  repeat' (first
    | (deploy_stop_call IdleCDOEpochVariant._pendingInstant => exact cdoFixedDeployFrm_stop_pendingInstant _ _ _ )
    | (deploy_stop_call IdleCDOEpochVariant._pendingWithdrawals => exact cdoFixedDeployFrm_stop_pendingWithdrawals _ _ _ )
    | (deploy_stop_call IdleCDOEpochVariant._strategyPendingWithdraws => exact cdoFixedDeployFrm_strategyPendingWithdraws _ _ _ _ )
    | (deploy_stop_call IdleCDOEpochVariant._strategyMaxApr => exact cdoFixedDeployFrm_stop_maxApr _ _ _ _ )
    | (deploy_stop_call IdleCDOEpochVariant._strategyUnscaledApr => exact cdoFixedDeployFrm_stop_unscaledApr _ _ _ _ )
    | (deploy_stop_call IdleCDOEpochVariant._checkNotAllowed => exact cdoFixedDeployFrm_stop_checkNotAllowed _ _ _ _ )
    | (deploy_stop_call IdleCDOEpochVariant._beforeStopEpoch => exact cdoFixedDeployFrm_stop_beforeStop _ _ _ _ )
    | (deploy_stop_call IdleCDOEpochVariant.owner => exact cdoFixedDeployFrm_stop_owner _ _ _ )
    | (deploy_stop_call IdleCDOEpochVariant._unpause => exact cdoFixedDeployFrm_stop_unpause _ _ _ )
    | (deploy_stop_call IdleCDOEpochVariant._checkOnlyOwnerOrManager => exact cdoFixedDeployFrm_authorize _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant._checkProgrammableBorrowerMode => exact cdoFixedDeployFrm_mode _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant._resolveStopEpochInterest => exact cdoFixedDeployFrm_resolveStopEpochInterest _ _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant._skimDonatedAssets => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_skimDonatedAssets _ _ _))
    | (deploy_stop_call IdleCDOEpochVariant._accrueManagementFee => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_accrueManagementFee _ _ _))
    | (deploy_stop_call IdleCDOEpochVariant.getContractValue => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_getContractValue _ _ _))
    | (deploy_stop_call IdleCDOEpochVariant._contractTokenBalance => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_contractTokenBalance _ _ _ _))
    | (deploy_stop_call IdleCDOEpochVariant._calcInterestWithApr => exact cdoFixedDeployFrm_calcInterestWithApr _ _ _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved => (apply cdoFixedDeployFrm_strategyPrepareStopEpochWithApr0Resolved_read; assumption))
    | (deploy_stop_call IdleCDOEpochVariant._strategyPreviewLossAdjustedWithdrawFunds => exact cdoFixedDeployFrm_previewLoss _ _ _ _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant._strategyCollectWithdrawFunds => (apply cdoFixedDeployFrm_strategyCollectWithdrawFunds_read; assumption))
    | (deploy_stop_call IdleCDOEpochVariant._mintStrategyTokens => exact cdoFixedDeployFrm_mintStrategyTokens _ _ _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant._strategyMintStrategyTokens => (apply cdoFixedDeployFrm_strategyMint_readSlot; assumption))
    | (deploy_stop_call IdleCDOEpochVariant._strategyDeposit => (apply cdoFixedDeployFrm_strategyDeposit_readSlot; assumption))
    | (deploy_stop_call IdleCDOEpochVariant._burnStrategyTokens => exact cdoFixedDeployFrm_burnStrategyTokens _ _ _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant._strategyBurnStrategyTokens => (apply cdoFixedDeployFrm_strategyBurnStrategyTokens_read; assumption))
    | (deploy_stop_call IdleCDOEpochVariant._handleBorrowerDefault => exact cdoFixedDeployFrm_handleBorrowerDefault _ _ _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant.getFundsFromBorrower => exact cdoFixedDeployFrm_getFundsFromBorrower _ _ _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant._transferFeeUnderlyings => exact cdoFixedDeployFrm_transferFeeUnderlyings _ _ _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant._transferUnderlyings => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_transferUnderlyings _ _ _ _ _))
    | (deploy_stop_call IdleCDOEpochVariant._feeReceiverAmount => exact cdoFixedDeployFrm_feeReceiverAmount _ _ _ _)
    | (deploy_stop_call IdleCDOEpochVariant._mintSharesAtCurrPrice => (apply cdoFixedDeployFrm_mintSharesAtCurrPrice_readAA; assumption))
    | (deploy_stop_call IdleCDOEpochVariant._getAARatio => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_getAARatio_instant _ _ _))
    | (deploy_stop_call IdleCDOEpochVariant._updateSplitRatio => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_updateSplitRatio _ _ _))
    | (deploy_stop_call IdleCDOEpochVariant._updateAccounting => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_updateAccounting _ _ _))
    | (deploy_stop_call IdleCDOEpochVariant._forceUpdateAccounting => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_forceUpdateAccounting _ _ _))
    | (deploy_stop_call IdleCDOEpochVariant._setScaledApr => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_setScaledApr _ _ _ _))
    | (deploy_stop_call Contract.selfCall => apply cdoFixedDeployFrm_selfCall)
    | (deploy_stop_call Contract.tryWith => with_reducible refine Hoare.tryWith' ?_ (fun _ => ?_) (fun _ => ?_))
    | deploy_pb
    | deploy_assumption | deploy_beta | deploy_stop_join | deploy_structural)
  all_goals first
    | exact cdoFixedDeployFrm_writeSlot _ _ _ _ _ (by decide +kernel)
    | exact cdoFixedDeployFrm_viewRet _ _ _
    | exact cdoFixedDeployFrm_withEvent _ _ _
    | exact cdoFixedDeployFrm_withCallsRd _ _ _
    | (repeat' (first
        | exact fun _ h => absurd h List.not_mem_nil
        | refine List.forall_mem_cons.mpr ⟨Hoare.toWord_word_pure _, ?_⟩))


theorem cdoFixedDeployFrm_setEpochParams (cdo tok strat : Address) (duration buffer : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant.setEpochParams duration buffer) := by
  simp -zeta -zetaHave only [IdleCDOEpochVariant.setEpochParams, IdleCDOEpochVariant._checkNotAllowed]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._checkOnlyOwnerOrManager => exact cdoFixedDeployFrm_authorize _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cdoFixedDeployFrm_writeSlot _ _ _ _ _ (by decide +kernel)

theorem cdoFixedDeployFrm_stopEpoch (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (apr interest : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant.stopEpoch ctx apr interest) := by
  simpa only [IdleCDOEpochVariant.stopEpoch] using cdoFixedDeployFrm_stopEpoch_internal cdo tok strat ctx apr interest 0

theorem cdoFixedDeployFrm_stopEpochWithDuration (cdo tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (apr interest duration loss : Uint256) :
    Hoare (cdoFixedDeployFrm cdo tok strat) (IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss) := by
  simp -zeta -zetaHave only [IdleCDOEpochVariant.stopEpochWithDuration, IdleCDOEpochVariant._afterStopEpochWithDuration]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._stopEpoch => exact cdoFixedDeployFrm_stopEpoch_internal _ _ _ _ _ _ _)
    | (deploy_call IdleCDOEpochVariant.setEpochParams => exact cdoFixedDeployFrm_setEpochParams _ _ _ _ _)
    | (deploy_call IdleCDOEpochVariant._setScaledApr => exact cdoFixedDeployFrm_lift _ _ _ _ (cdoDeployFrm_epoch_setScaledApr _ _ _ _))
    | deploy_assumption | deploy_join | with_reducible hoare_step)

theorem cdo_stopEpoch_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {apr interest : Uint256} {v : Unit}
    (hi : DeployState s) (h : IdleCDOEpochVariant.stopEpoch ctx apr interest s = .success v t) : DeployState t := by
  exact (cdoFixedDeployFrm_stopEpoch s.thisAddress (tokenOf s) (strategyOf s) ctx apr interest
    _ _ _ ⟨⟨hi, rfl, rfl⟩, rfl⟩ h).2.1.1

theorem cdo_stopEpochWithDuration_preserves_DeployState {s t : ContractState}
    {ctx : Contracts.ExecutableCallContext} {apr interest duration loss : Uint256} {v : Unit}
    (hi : DeployState s) (h : IdleCDOEpochVariant.stopEpochWithDuration ctx apr interest duration loss s = .success v t) : DeployState t := by
  exact (cdoFixedDeployFrm_stopEpochWithDuration s.thisAddress (tokenOf s) (strategyOf s) ctx apr interest duration loss
    _ _ _ ⟨⟨hi, rfl, rfl⟩, rfl⟩ h).2.1.1


/-- Historical impossibility for CandidateInvDBeforeRepair, without a reachability or source-exploit claim. -/
theorem invDBeforeRepair_strategyInstant_preservation_impossible :
    ¬ (∀ (s t : ContractState) (ctx : Contracts.ExecutableCallContext)
        (amount : Uint256) (user : Address) (v : Unit),
      CandidateInvDBeforeRepair s →
      IdleCreditVault.requestInstantWithdraw ctx amount user
        (s.enterHop s.thisAddress (strategyOf s)) = .success v t →
      CandidateInvDBeforeRepair (s.exitHop t s.thisAddress (strategyOf s))) := by
  intro hall
  obtain ⟨s, t, v, hi, h, _, hn⟩ := strategy_requestInstantWithdraw_can_break_CandidateInvDBeforeRepair
  exact hn (hall s t Steps.Witness.ctx 1000000000 Steps.Witness.cdo v hi h)


/-- Source call-graph premise for the external CDO request entry (A-CDO-SELF-1).
In the executable model msgSender reads ContractState.sender. -/
def CdoDoesNotRequestItself (s : ContractState) : Prop := s.sender ≠ s.thisAddress

/-- Receipt basis in the active strategy coordinate, with the CDO explicit. -/
def ActiveCdoNoReceipts (s : ContractState) (cdo : Address) : Prop :=
  (s.storageWords (.map 209 cdo)).val +
  (s.storageWords (.map 210 cdo)).val +
  (s.storageWords (.map 227 cdo)).val +
  (s.storageWords (.mapChain 219 [cdo.toNat] 0)).val +
  (s.storageWords (.mapChain 219 [cdo.toNat] 2)).val = 0

/-- The instant-request summary frames all CDO receipt kinds when its user
is distinct from the CDO. No restriction on other users' receipts is added. -/
theorem strategy_requestInstantWithdraw_preserves_ActiveCdoNoReceipts
    {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount : Uint256} {user cdo : Address} {v : Unit}
    (hi : ActiveCdoNoReceipts s cdo) (hne : user ≠ cdo)
    (h : IdleCreditVault.requestInstantWithdraw ctx amount user s = .success v t) :
    ActiveCdoNoReceipts t cdo := by
  have hf := Steps.requestInstantWithdraw_frame ctx amount user (run_success_iff.mpr h)
  unfold ActiveCdoNoReceipts at *
  have h209 := hf (.map 209 cdo) (by simp [Steps.InstantRequestWrites])
  have h210 := hf (.map 210 cdo) (by simp [Steps.InstantRequestWrites, hne.symm])
  have h227 := hf (.map 227 cdo) (by simp [Steps.InstantRequestWrites])
  have h0 := hf (.mapChain 219 [cdo.toNat] 0) (by simp [Steps.InstantRequestWrites])
  have h2 := hf (.mapChain 219 [cdo.toNat] 2) (by simp [Steps.InstantRequestWrites])
  rw [h209, h210, h227, h0, h2]
  exact hi

/-- The normal/APR0/finalized request summary frames all CDO receipt kinds
under the same recipient separation premise. -/
theorem strategy_requestWithdraw_preserves_ActiveCdoNoReceipts
    {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
    {amount principal : Uint256} {user cdo strat tok : Address} {v : Unit}
    (href : Steps.RefinesPareto ctx cdo strat tok)
    (hcaller : s.sender = cdo) (hstrategy : s.thisAddress ≠ cdo)
    (hi : ActiveCdoNoReceipts s cdo) (hne : user ≠ cdo)
    (h : IdleCreditVault.requestWithdraw ctx amount user principal s = .success v t) :
    ActiveCdoNoReceipts t cdo := by
  have hf := Steps.strategy_requestWithdraw_frame href amount user principal hcaller hstrategy
    (run_success_iff.mpr h)
  have hn : cdo.toNat ≠ user.toNat := Steps.natne hne.symm
  unfold ActiveCdoNoReceipts at *
  have h209 := hf (.map 209 cdo) (by simp [Steps.StrategyRequestWrites, hne.symm])
  have h210 := hf (.map 210 cdo) (by simp [Steps.StrategyRequestWrites])
  have h227 := hf (.map 227 cdo) (by simp [Steps.StrategyRequestWrites, hne.symm])
  have h0 := hf (.mapChain 219 [cdo.toNat] 0) (by simp [Steps.StrategyRequestWrites, hn])
  have h2 := hf (.mapChain 219 [cdo.toNat] 2) (by simp [Steps.StrategyRequestWrites, hn])
  rw [h209, h210, h227, h0, h2]
  exact hi

namespace RequestNonvacuity
open Steps.Witness

def user : Address := Core.Address.ofNat 8

def instantRun := (IdleCreditVault.requestInstantWithdraw ctx 1000000000 user).run
  (CE4Deployed.before.enterHop CE4Deployed.before.thisAddress (strategyOf CE4Deployed.before))

/-- A nonzero request with a genuine external recipient on an CandidateInvD state. -/
theorem instant_succeeds : okB instantRun = true := by decide +kernel

theorem instant_nonvacuous : ∃ s t v, CandidateInvD s ∧ user ≠ s.thisAddress ∧
    IdleCreditVault.requestInstantWithdraw ctx 1000000000 user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB instant_succeeds
  exact ⟨CE4Deployed.before, t, v, CE4Deployed.before_CandidateInvD, by decide +kernel,
    run_success_iff.mp h⟩
end RequestNonvacuity

namespace CdoRequestNonvacuity
open Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def before : ContractState :=
  Links.writeKey CE4Deployed.before (.scoped aa.toNat (.map 0 user)) 1000000000000000000

theorem underlying_words (k : StorageKey) :
    before.storageWords (.scoped tok.toNat k) = CE4Deployed.before.storageWords (.scoped tok.toNat k) := by
  have ha : aa.toNat = 1 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  simp [before, Links.writeKey, ContractState.withStorageWords, ha, ht]

theorem strategy_words (k : StorageKey) :
    before.storageWords (.scoped strat.toNat k) = CE4Deployed.before.storageWords (.scoped strat.toNat k) := by
  have ha : aa.toNat = 1 := by decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  simp [before, Links.writeKey, ContractState.withStorageWords, ha, hs]

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hn : strategyOf before = strat := by decide +kernel
  have ho : strategyOf CE4Deployed.before = strat := by decide +kernel
  simpa only [ReceiptWordsZero, hn, ho, strategy_words] using CE4Deployed.before_receipts_zero

theorem before_deployState : DeployState before := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · have hn : tokenOf before = tok := by decide +kernel
    rw [hn]
    constructor
    · have hSupply : before.storageWords (.contractSlot tok.toNat 2) =
          CE4Deployed.before.storageWords (.contractSlot tok.toNat 2) := by decide +kernel
      simpa only [Tokens.ERC20._balances, Tokens.ERC20._totalSupply, underlying_words, hSupply]
        using CE4Deployed.underlying_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
  · have hn : strategyOf before = strat := by decide +kernel
    rw [hn]
    constructor
    · have hSupply : before.storageWords (.contractSlot strat.toNat 103) =
          CE4Deployed.before.storageWords (.contractSlot strat.toNat 103) := by decide +kernel
      simpa only [ERC20Upgradeable._balances, ERC20Upgradeable._totalSupply, strategy_words, hSupply]
        using CE4Deployed.strategy_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := by
  refine ⟨before_deployState, ⟨?_, cdoNoReceipts_of_zero before_receipts_zero⟩⟩
  refine ⟨?_, ?_, ?_, openAPR0Accounting_of_zero before_receipts_zero (by decide +kernel),
    noOrphanReceipts_of_zero before_receipts_zero, ?_, ?_⟩
  · right; unfold Checkpoint; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · have hr := receiptAccounting_of_zero before_receipts_zero (by decide +kernel)
    exact hr.instant
  · unfold ReserveBound; decide +kernel

def result := (IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa).run before

theorem succeeds : okB result = true := by decide +kernel

theorem nonvacuous : ∃ s t v, CandidateInvD s ∧ CdoDoesNotRequestItself s ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB succeeds
  exact ⟨before, t, v, before_CandidateInvD, by unfold CdoDoesNotRequestItself; decide +kernel,
    run_success_iff.mp h⟩
end CdoRequestNonvacuity

namespace RequestNonvacuity
open Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def normalRun := (IdleCreditVault.requestWithdraw ctx 1000000 user 1000000).run
  (CE4Deployed.before.enterHop CE4Deployed.before.thisAddress (strategyOf CE4Deployed.before))

theorem normal_succeeds : okB normalRun = true := by decide +kernel

theorem normal_nonvacuous : ∃ s t v, CandidateInvD s ∧ user ≠ s.thisAddress ∧
    IdleCreditVault.requestWithdraw ctx 1000000 user 1000000
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB normal_succeeds
  exact ⟨CE4Deployed.before, t, v, CE4Deployed.before_CandidateInvD, by decide +kernel,
    run_success_iff.mp h⟩
end RequestNonvacuity

namespace SendReserveCE
open Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def before : ContractState :=
  let s := Links.writeKey CE4Deployed.before (.scoped tok.toNat (.map 0 user)) 0
  let s := Links.writeKey s (.scoped tok.toNat (.map 0 strat)) 100000000
  s.writeContractSlot strat.toNat 222 100000000

def result := (IdleCreditVault.sendInterestAndDeposits ctx 100000000).run
  (before.enterHop cdo strat)
def activeAfter := match result with
  | .success _ t => t
  | .revert _ t => t
def after := before.exitHop activeAfter cdo strat

abbrev stratIndex : Fin (2 ^ 160) := ⟨3, by decide +kernel⟩
theorem address_strat_index (u : Fin (2 ^ 160)) :
    Core.Address.ofNat u.val = strat ↔ u = stratIndex := by
  constructor
  · intro h
    apply Fin.ext
    have hv := congrArg Core.Address.toNat h
    change u.val % (2 ^ 160) = 3 at hv
    rw [Nat.mod_eq_of_lt u.isLt] at hv
    exact hv
  · intro h; subst u; decide +kernel

theorem underlying_consistent : TokenConsistency before tok 0 2 := by
  apply tokenConsistency_of_single_balance stratIndex 100000000
  · intro u
    have hi := address_strat_index u
    have hu := RequestResetCE.address_index u
    have hs : strat.toNat = 3 := by decide +kernel
    have ht : tok.toNat = 4 := by decide +kernel
    have hc : cdo.toNat = 7 := by decide +kernel
    have ha : aa.toNat = 1 := by decide +kernel
    have hbb : bb.toNat = 2 := by decide +kernel
    have hv : (100000000 : Uint256).val = 100000000 := by decide +kernel
    simp [before, CE4Deployed.before, CE4.before, epochDD, epochBase, cdoBase,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, hs, ht, hc, ha, hbb, hi, hu, hv]
    split_ifs <;> simp_all
  · decide +kernel

theorem strategy_words (k : StorageKey) :
    before.storageWords (.scoped strat.toNat k) = CE4Deployed.before.storageWords (.scoped strat.toNat k) := by
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  simp [before, Links.writeKey, ContractState.writeContractSlot, ContractState.withStorageWords, hs, ht]

theorem strategy_consistent : TokenConsistency before strat 101 103 := by
  constructor
  · have hSupply : before.storageWords (.contractSlot strat.toNat 103) =
        CE4Deployed.before.storageWords (.contractSlot strat.toNat 103) := by decide +kernel
    simpa only [ERC20Upgradeable._balances, ERC20Upgradeable._totalSupply, strategy_words, hSupply] using CE4Deployed.strategy_consistent.balances_le_supply
  · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hn : strategyOf before = strat := by decide +kernel
  have ho : strategyOf CE4Deployed.before = strat := by decide +kernel
  simpa only [ReceiptWordsZero, hn, ho, strategy_words] using CE4Deployed.before_receipts_zero

theorem before_deployState : DeployState before := by
  refine ⟨?_, underlying_consistent, strategy_consistent, ?_, ?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := by
  refine ⟨before_deployState, ⟨?_, cdoNoReceipts_of_zero before_receipts_zero⟩⟩
  refine ⟨?_, ?_, ?_, openAPR0Accounting_of_zero before_receipts_zero (by decide +kernel),
    noOrphanReceipts_of_zero before_receipts_zero, ?_, ?_⟩
  · right; unfold Checkpoint; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · have hr := receiptAccounting_of_zero before_receipts_zero (by decide +kernel)
    exact hr.instant
  · unfold ReserveBound; decide +kernel

theorem succeeds : okB result = true := by decide +kernel

theorem reserve_fails : ¬ ReserveBound after := by
  unfold ReserveBound
  decide +kernel

theorem actual_success : ∃ v, IdleCreditVault.sendInterestAndDeposits ctx 100000000
    (before.enterHop before.thisAddress (strategyOf before)) = .success v activeAfter := by
  obtain ⟨v, t, h⟩ := ok_of_okB succeeds
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  refine ⟨v, ?_⟩
  rw [hc, hs]
  have ha : activeAfter = t := by simp [activeAfter, h]
  rw [ha]
  exact run_success_iff.mp h

theorem after_deployState : DeployState after := by
  obtain ⟨v, h⟩ := actual_success
  have ht := strategy_sendInterestAndDeposits_preserves_DeployState before_deployState h
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  simpa only [after, hc, hs] using ht

theorem internal_boundary_accounting_fact : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.sendInterestAndDeposits ctx 100000000
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) ∧
    ¬ CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v, h⟩ := actual_success
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  refine ⟨before, activeAfter, v, before_CandidateInvD, h, ?_, ?_⟩
  · simpa only [after, hc, hs] using after_deployState
  · intro hi
    apply reserve_fails
    simpa only [after, hc, hs] using hi.2.reserve

end SendReserveCE

namespace ReserveDefaultCE
open Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def result := (IdleCreditVault.reserveDefaultRecovery 1).run
  (CE4Deployed.before.enterHop cdo strat)
def activeAfter := match result with
  | .success _ t => t
  | .revert _ t => t
def after := CE4Deployed.before.exitHop activeAfter cdo strat

theorem succeeds : okB result = true := by decide +kernel

theorem actual_success : ∃ v, IdleCreditVault.reserveDefaultRecovery 1
    (CE4Deployed.before.enterHop CE4Deployed.before.thisAddress (strategyOf CE4Deployed.before)) =
      .success v activeAfter := by
  obtain ⟨v, t, h⟩ := ok_of_okB succeeds
  have hc : CE4Deployed.before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf CE4Deployed.before = strat := by decide +kernel
  refine ⟨v, ?_⟩
  rw [hc, hs]
  have ha : activeAfter = t := by simp [activeAfter, h]
  rw [ha]
  exact run_success_iff.mp h

theorem reserve_fails : ¬ ReserveBound after := by
  unfold ReserveBound
  decide +kernel

theorem after_deployState : DeployState after := by
  obtain ⟨v, h⟩ := actual_success
  have ht := strategy_reserveDefaultRecovery_preserves_DeployState CE4Deployed.before_deployState h
  have hc : CE4Deployed.before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf CE4Deployed.before = strat := by decide +kernel
  simpa only [after, hc, hs] using ht

theorem internal_boundary_accounting_fact : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.reserveDefaultRecovery 1
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) ∧
    ¬ CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v, h⟩ := actual_success
  have hc : CE4Deployed.before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf CE4Deployed.before = strat := by decide +kernel
  refine ⟨CE4Deployed.before, activeAfter, v, CE4Deployed.before_CandidateInvD, h, ?_, ?_⟩
  · simpa only [after, hc, hs] using after_deployState
  · intro hi
    apply reserve_fails
    simpa only [after, hc, hs] using hi.2.reserve
end ReserveDefaultCE

/-- Observations protected by a strategy mint/burn to the CDO. Token
consistency is proved separately from the generated successful body. -/
structure CdoShareFrame (s t : ContractState) : Prop where
  addr : Steps.AddrKeep s t
  scalar : ∀ n, t.readSlot n = s.readSlot n
  slots : ∀ c n, c ≠ s.thisAddress.toNat → n ≠ 103 →
    t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n)
  maps : ∀ c k, c ≠ s.thisAddress.toNat → k.isPlainNonSlot = true →
    k ≠ .map 101 s.thisAddress →
    t.storageWords (.scoped c k) = s.storageWords (.scoped c k)

theorem invD_of_cdoShareFrame {s t : ContractState} (hi : CandidateInvD s)
    (hd : DeployState t) (hf : CdoShareFrame s t) : CandidateInvD t := by
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
  have htok : tokenOf t = tokenOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
  have haa : aaOf t = aaOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
  have hbb : bbOf t = bbOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
  have hns := Steps.natne hi.1.deployment.cdo.ne_strat.symm
  have hnu := Steps.natne hi.1.deployment.cdo.ne_tok.symm
  have hsupply (tr : Address) (hne : s.thisAddress ≠ tr) :
      Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr := by
    simp only [Price1Proof.supplyOf, hf.addr.this_eq, if_neg hne]
    exact hf.slots tr.toNat 2 (Steps.natne hne.symm) (by decide +kernel)
  have hm (n : Nat) (u : Address) (hn : n ≠ 101) :
      t.storageWords (.scoped (strategyOf s).toNat (.map n u)) =
      s.storageWords (.scoped (strategyOf s).toNat (.map n u)) :=
    hf.maps _ _ hns rfl (by simp [hn])
  have hc (n : Nat) (ks : List Nat) (o : Nat) :
      t.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) :=
    hf.maps _ _ hns rfl (by simp)
  have hu (n : Nat) (e : Uint256) :
      t.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) :=
    hf.maps _ _ hns rfl (by simp)
  have hp (n : Nat) (hn : n ≠ 103) :
      t.storageWords (.contractSlot (strategyOf s).toNat n) =
      s.storageWords (.contractSlot (strategyOf s).toNat n) := hf.slots _ _ hns hn
  have hr (u : Address) : receiptShareBasis t u = receiptShareBasis s u := by
    unfold receiptShareBasis
    rw [hst, hm 209 u (by decide +kernel), hm 210 u (by decide +kernel),
      hm 227 u (by decide +kernel), hc 219 [u.toNat] 0, hc 219 [u.toNat] 2]
  refine ⟨hd, ⟨?_, ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold EmptyOrCheckpoint Checkpoint
      rw [haa, hsupply _ hi.1.deployment.cdo.ne_aa, hf.scalar, hf.scalar]
      exact hi.2.aa
    · unfold EmptyOrCheckpoint Checkpoint
      rw [hbb, hsupply _ hi.1.deployment.cdo.ne_bb, hf.scalar, hf.scalar]
      exact hi.2.bb
    · unfold FeeBound
      rw [hf.scalar]
      exact hi.2.fee
    · unfold OpenAPR0Accounting openAPR0Principal
      simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber]
      rw [hst, hp 218 (by decide +kernel)]
      simp_rw [hc, hp 216 (by decide +kernel)]
      exact hi.2.apr0
    · intro u
      rw [hr]
      by_cases he : u = s.thisAddress
      · subst u
        rw [hi.2.cdo_no_receipts]
        exact Nat.zero_le _
      · rw [hst, hf.maps _ _ hns rfl (by simp [he])]
        exact hi.2.no_orphans u
    · intro e
      unfold instantEpochBucket instantReceipt
      rw [hst, hu]
      simp_rw [hc]
      exact hi.2.instant_epochs e
    · unfold ReserveBound
      simp only [IdleCreditVault.defaultRecoveryReserve, Tokens.ERC20._balances]
      rw [hst, htok, hp 222 (by decide +kernel), hf.maps _ _ hnu rfl (by simp)]
      exact hi.2.reserve
  · unfold CdoNoReceipts
    rw [hf.addr.this_eq, hr]
    exact hi.2.cdo_no_receipts

/-- Transport a strategy body frame to the CDO coordinate. Only the
strategy's supply and the CDO's own strategy shares may change. -/
theorem cdoShareFrame_of_strategyFrame {s t : ContractState}
    (hne : s.thisAddress.toNat ≠ (strategyOf s).toNat)
    (ha : Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s)) t)
    (hw : ∀ k, k ≠ .slot 103 → k ≠ .map 101 s.thisAddress →
      t.storageWords k = (s.enterHop s.thisAddress (strategyOf s)).storageWords k) :
    CdoShareFrame s (s.exitHop t s.thisAddress (strategyOf s)) := by
  have ho : ClaimCore.OwnWorld (s.enterHop s.thisAddress (strategyOf s)) t :=
    ⟨fun c n => hw _ (by simp) (by simp), fun c k => hw _ (by simp) (by simp)⟩
  have hh := Steps.AddrKeep.hop (f := fun _ => t) hne ha
  refine ⟨⟨rfl, rfl, hh.keys⟩, ?_, ?_, ?_⟩
  · intro n
    exact ClaimCore.exitHop_slot s t _ _ hne ho n
  · intro c n hn h103
    by_cases hc : c = (strategyOf s).toNat
    · subst c
      rw [ClaimCore.exitHop_contractSlot_callee s t _ _ hne n,
        hw _ (by simp [h103]) (by simp), ClaimCore.enterHop_slot]
    · exact ClaimCore.exitHop_contractSlot_other s t _ _ hne ho c hn hc n
  · intro c k hn hk hmap
    by_cases hc : c = (strategyOf s).toNat
    · subst c
      have hslot : k ≠ .slot 103 := by intro he; subst k; contradiction
      rw [ClaimCore.exitHop_scoped_callee s t _ _ hne k hk,
        hw _ hslot hmap, ClaimCore.enterHop_plainNonSlot s _ _ k hk]
    · exact ClaimCore.exitHop_scoped_other s t _ _ hne ho c hn hc k


/-- Complete repaired CandidateInvD preservation by the generated strategy mint.
Only input CandidateInvD and actual successful execution are public hypotheses. -/
theorem mintStrategyTokens_preserves_CandidateInvD {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : CandidateInvD s)
    (h : IdleCreditVault.mintStrategyTokens amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hd := mintStrategyTokens_preserves_DeployState hi.1 h
  have hj := (Steps.strategy_mintStrategyTokens_success h).2
  have hj' : Steps.Jrnl
      (Steps.strategyMint (s.enterHop s.thisAddress (strategyOf s))
        (s.enterHop s.thisAddress (strategyOf s)).sender amount) t := hj
  have ha := (Steps.keep_strategyMint _ _ _).of_jrnl hj'
  apply invD_of_cdoShareFrame hi hd
  apply cdoShareFrame_of_strategyFrame (Steps.natne hi.1.deployment.cdo.ne_strat) ha
  intro k hn hm
  rw [hj'.sw]
  simp only [Steps.strategyMint, mapState_storageWords, ContractState.storageWords_writeMap]
  rw [if_neg (by simpa [ContractState.enterHop] using hm)]
  rw [ContractState.storageWords_writeSlot, if_neg (by simpa using hn)]

/-- Complete repaired CandidateInvD preservation by the generated strategy burn.
CdoNoReceipts protects backing when the CDO's shares decrease. -/
theorem burnStrategyTokens_preserves_CandidateInvD {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : CandidateInvD s)
    (h : IdleCreditVault.burnStrategyTokens amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hd := burnStrategyTokens_preserves_DeployState hi.1 h
  have hj := (Steps.strategy_burnStrategyTokens_success h).2
  have ha' : Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s))
      (Steps.strategyBurn (s.enterHop s.thisAddress (strategyOf s))
        (s.enterHop s.thisAddress (strategyOf s)).sender amount) :=
    (Steps.AddrKeep.mapState _ _ _ _).trans (Steps.AddrKeep.writeSlot _ _ _)
  have ha := ha'.of_jrnl hj
  apply invD_of_cdoShareFrame hi hd
  apply cdoShareFrame_of_strategyFrame (Steps.natne hi.1.deployment.cdo.ne_strat) ha
  intro k hn hm
  rw [hj.sw]
  simp only [Steps.strategyBurn, ContractState.storageWords_writeSlot]
  rw [if_neg (by simpa using hn)]
  rw [mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simpa [ContractState.enterHop] using hm)]

namespace StrategyShareNonvacuity
open Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def mintRun := (IdleCreditVault.mintStrategyTokens 1).run
  (CE4Deployed.before.enterHop CE4Deployed.before.thisAddress (strategyOf CE4Deployed.before))
def burnRun := (IdleCreditVault.burnStrategyTokens 1).run
  (CE4Deployed.before.enterHop CE4Deployed.before.thisAddress (strategyOf CE4Deployed.before))

theorem mint_succeeds : okB mintRun = true := by decide +kernel
theorem burn_succeeds : okB burnRun = true := by decide +kernel

theorem mint_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.mintStrategyTokens 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB mint_succeeds
  exact ⟨CE4Deployed.before, t, v, CE4Deployed.before_CandidateInvD, run_success_iff.mp h⟩

theorem burn_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.burnStrategyTokens 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB burn_succeeds
  exact ⟨CE4Deployed.before, t, v, CE4Deployed.before_CandidateInvD, run_success_iff.mp h⟩
end StrategyShareNonvacuity


namespace DepositNonvacuity
open Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def before : ContractState :=
  CE4Deployed.before.writeSlot IdleCDOEpochVariant.isEpochRunning.slot 0

theorem underlying_words (k : StorageKey) :
    before.storageWords (.scoped tok.toNat k) = CE4Deployed.before.storageWords (.scoped tok.toNat k) := by
  have ha : aa.toNat = 1 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  simp [before, ContractState.writeSlot]

theorem strategy_words (k : StorageKey) :
    before.storageWords (.scoped strat.toNat k) = CE4Deployed.before.storageWords (.scoped strat.toNat k) := by
  have ha : aa.toNat = 1 := by decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  simp [before, ContractState.writeSlot]

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hn : strategyOf before = strat := by decide +kernel
  have ho : strategyOf CE4Deployed.before = strat := by decide +kernel
  simpa only [ReceiptWordsZero, hn, ho, strategy_words] using CE4Deployed.before_receipts_zero

theorem before_deployState : DeployState before := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · have hn : tokenOf before = tok := by decide +kernel
    rw [hn]
    constructor
    · have hSupply : before.storageWords (.contractSlot tok.toNat 2) =
          CE4Deployed.before.storageWords (.contractSlot tok.toNat 2) := by decide +kernel
      simpa only [Tokens.ERC20._balances, Tokens.ERC20._totalSupply, underlying_words, hSupply]
        using CE4Deployed.underlying_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
  · have hn : strategyOf before = strat := by decide +kernel
    rw [hn]
    constructor
    · have hSupply : before.storageWords (.contractSlot strat.toNat 103) =
          CE4Deployed.before.storageWords (.contractSlot strat.toNat 103) := by decide +kernel
      simpa only [ERC20Upgradeable._balances, ERC20Upgradeable._totalSupply, strategy_words, hSupply]
        using CE4Deployed.strategy_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := by
  refine ⟨before_deployState, ⟨?_, cdoNoReceipts_of_zero before_receipts_zero⟩⟩
  refine ⟨?_, ?_, ?_, openAPR0Accounting_of_zero before_receipts_zero (by decide +kernel),
    noOrphanReceipts_of_zero before_receipts_zero, ?_, ?_⟩
  · right; unfold Checkpoint; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · have hr := receiptAccounting_of_zero before_receipts_zero (by decide +kernel)
    exact hr.instant
  · unfold ReserveBound; decide +kernel


def creditAARun := (IdleCDOCreditVault.depositAA ctx 1000000).run before

theorem creditAA_succeeds : okB creditAARun = true := by decide +kernel

theorem creditAA_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCDOCreditVault.depositAA ctx 1000000 s = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB creditAA_succeeds
  exact ⟨before, t, v, before_CandidateInvD, run_success_iff.mp h⟩

def creditBBRun := (IdleCDOCreditVault.depositBB ctx 1000000).run before

theorem creditBB_succeeds : okB creditBBRun = true := by decide +kernel

theorem creditBB_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCDOCreditVault.depositBB ctx 1000000 s = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB creditBB_succeeds
  exact ⟨before, t, v, before_CandidateInvD, run_success_iff.mp h⟩

def epochAARun := (IdleCDOEpochVariant.depositAA ctx 1000000).run before

theorem epochAA_succeeds : okB epochAARun = true := by decide +kernel

theorem epochAA_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCDOEpochVariant.depositAA ctx 1000000 s = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB epochAA_succeeds
  exact ⟨before, t, v, before_CandidateInvD, run_success_iff.mp h⟩

def epochBBRun := (IdleCDOEpochVariant.depositBB ctx 1000000).run before

theorem epochBB_succeeds : okB epochBBRun = true := by decide +kernel

theorem epochBB_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCDOEpochVariant.depositBB ctx 1000000 s = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB epochBB_succeeds
  exact ⟨before, t, v, before_CandidateInvD, run_success_iff.mp h⟩

end DepositNonvacuity

namespace FundedStopNonvacuity
open Steps Steps.StopWitness
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
abbrev borrowerAddr : Address := (10 : Address)
abbrev ctx := Links.paretoCtx cdoAddr stratAddr tokAddr

def before : ContractState :=
  let s := StopFundedWitness.fundedState.writeContractSlot tokAddr.toNat 2 1000
  let s := Links.writeScopedAddr s aaAddr Tokens.IdleCDOTranche.minter.slot cdoAddr
  let s := Links.writeScopedAddr s bbAddr Tokens.IdleCDOTranche.minter.slot cdoAddr
  let s := Links.writeKey s (.scoped tokAddr.toNat (.map2 1 cdoAddr stratAddr)) Tokens.ERC20.MAX_UINT256
  Links.writeKey s (.scoped stratAddr.toNat (.map2 102 cdoAddr stratAddr)) ERC20Upgradeable.MAX_UINT256


theorem underlying_consistent : TokenConsistency before tokAddr 0 2 := by
  apply tokenConsistency_of_single_balance (addressIndex borrowerAddr) 1000
  · intro u
    have hi := address_eq_index u borrowerAddr
    have hv : (1000 : Uint256).val = 1000 := by decide +kernel
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [before, StopFundedWitness.fundedState, StopFundedWitness.word, stopState,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ht, hs, hc, ha, hb, hbor, hi, hv, IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.maxApr, IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees, IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.trancheAPRSplitRatio, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.oneToken, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.fee, IdleCDOEpochVariant.feeSplit, Tokens.IdleCDOTranche.minter, IdleCreditVault.borrower, IdleCreditVault.manager, IdleCreditVault.underlyingToken, IdleCreditVault.token, IdleCreditVault.idleCDO]
  · decide +kernel

theorem strategy_consistent : TokenConsistency before stratAddr 101 103 := by
  apply tokenConsistency_of_single_balance (addressIndex cdoAddr) 100
  · intro u
    have hi := address_eq_index u cdoAddr
    have hv : (100 : Uint256).val = 100 := by decide +kernel
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [before, StopFundedWitness.fundedState, StopFundedWitness.word, stopState,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ht, hs, hc, ha, hb, hbor, hi, hv, IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.maxApr, IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees, IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.trancheAPRSplitRatio, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.oneToken, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.fee, IdleCDOEpochVariant.feeSplit, Tokens.IdleCDOTranche.minter, IdleCreditVault.borrower, IdleCreditVault.manager, IdleCreditVault.underlyingToken, IdleCreditVault.token, IdleCreditVault.idleCDO]
  · decide +kernel

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hn : strategyOf before = stratAddr := by decide +kernel
  unfold ReceiptWordsZero
  rw [hn]
  refine ⟨?_, ?_, ?_⟩
  · intro u
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [before, StopFundedWitness.fundedState, StopFundedWitness.word, stopState,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ht, hs, hc, ha, hb, hbor, IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.maxApr, IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees, IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.trancheAPRSplitRatio, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.oneToken, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.fee, IdleCDOEpochVariant.feeSplit, Tokens.IdleCDOTranche.minter, IdleCreditVault.borrower, IdleCreditVault.manager, IdleCreditVault.underlyingToken, IdleCreditVault.token, IdleCreditVault.idleCDO]
  · intro u e
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [before, StopFundedWitness.fundedState, StopFundedWitness.word, stopState,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ht, hs, hc, ha, hb, hbor, IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.maxApr, IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees, IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.trancheAPRSplitRatio, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.oneToken, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.fee, IdleCDOEpochVariant.feeSplit, Tokens.IdleCDOTranche.minter, IdleCreditVault.borrower, IdleCreditVault.manager, IdleCreditVault.underlyingToken, IdleCreditVault.token, IdleCreditVault.idleCDO]
  · intro e
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [before, StopFundedWitness.fundedState, StopFundedWitness.word, stopState,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ht, hs, hc, ha, hb, hbor, IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.maxApr, IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees, IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.trancheAPRSplitRatio, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.oneToken, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.fee, IdleCDOEpochVariant.feeSplit, Tokens.IdleCDOTranche.minter, IdleCreditVault.borrower, IdleCreditVault.manager, IdleCreditVault.underlyingToken, IdleCreditVault.token, IdleCreditVault.idleCDO]

theorem before_deployState : DeployState before := by
  refine ⟨?_, underlying_consistent, strategy_consistent, ?_, ?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := by
  refine ⟨before_deployState, ⟨?_, cdoNoReceipts_of_zero before_receipts_zero⟩⟩
  refine ⟨?_, ?_, ?_, openAPR0Accounting_of_zero before_receipts_zero (by decide +kernel),
    noOrphanReceipts_of_zero before_receipts_zero, ?_, ?_⟩
  · left; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · have hr := receiptAccounting_of_zero before_receipts_zero (by decide +kernel)
    exact hr.instant
  · unfold ReserveBound; decide +kernel

def entry := runStagePost stopNormalEntry before
def preparation := runStagePost (stopNormalPreparation ctx stratAddr) entry
def accrual := runStagePost (stopNormalAccrual ctx stratAddr 100 10) preparation
def pulled := runStagePost (stopNormalPull ctx 100 20) accrual
def settlement := runStagePost (stopCashSettlement ctx stratAddr 20 10 100) pulled
def net := runStagePost (stopCashNet 100 10 9) settlement
def finished := runStagePost (stopCashFinish ctx 7 stratAddr 100 0 19 81) net

theorem entry_check : runStageCheck stopNormalEntry stratAddr before = true := by decide +kernel
theorem preparation_check : runStageCheck (stopNormalPreparation ctx stratAddr)
    (⟨0, 100, 10, 20, false⟩ : StopPreparationPacket) entry = true := by decide +kernel
theorem accrual_check : runStageCheck (stopNormalAccrual ctx stratAddr 100 10) (20, 0) preparation = true := by decide +kernel
theorem pull_check : runStageCheck (stopNormalPull ctx 100 20) () accrual = true := by decide +kernel
theorem settlement_check : runStageCheck (stopCashSettlement ctx stratAddr 20 10 100) 9 pulled = true := by decide +kernel
theorem net_check : runStageCheck (stopCashNet 100 10 9) (19, 81) settlement = true := by decide +kernel
theorem finish_check : runStageCheck (stopCashFinish ctx 7 stratAddr 100 0 19 81) () net = true := by decide +kernel

theorem accrual_pb0 : accrual.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel

theorem internal_success : IdleCDOEpochVariant._stopEpoch ctx 7 0 0 before = .success () finished := by
  rw [stopEpoch_segments, stopS0_normal_factor]
  apply bindM_success.mpr
  refine ⟨stratAddr, entry, runStage_success entry_check, ?_⟩
  rw [stopS1_normal_factor]
  apply bindM_success.mpr
  refine ⟨⟨0, 100, 10, 20, false⟩, preparation, runStage_success preparation_check, ?_⟩
  dsimp only
  rw [stopS2_cash_factor]
  apply bindM_success.mpr
  refine ⟨(20, 0), accrual, runStage_success accrual_check, ?_⟩
  dsimp only
  apply stopS3_pb0_of_pull accrual_pb0 (runStage_success pull_check)
  rw [stopS5_cash_settlement_factor]
  apply bindM_success.mpr
  refine ⟨9, settlement, runStage_success settlement_check, ?_⟩
  rw [stopS7_cash_factor]
  apply bindM_success.mpr
  exact ⟨(19, 81), net, runStage_success net_check, runStage_success finish_check⟩

theorem stop_success : IdleCDOEpochVariant.stopEpoch ctx 7 0 before = .success () finished := by
  simpa only [IdleCDOEpochVariant.stopEpoch] using internal_success
theorem stop_nonvacuous : ∃ s t, CandidateInvD s ∧
    IdleCDOEpochVariant.stopEpoch ctx 7 0 s = .success () t :=
  ⟨before, finished, before_CandidateInvD, stop_success⟩

/-- Empty tranche supplies are explicitly permitted by CandidateInvD. This witness
still has real token supply, nonzero active strategy shares and cash funding. -/
theorem nonzero_funding_inputs :
    (before.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val = 100 ∧
    (before.storageWords (.contractSlot stratAddr.toNat 211)).val = 20 ∧
    (before.storageWords (.scoped stratAddr.toNat (.map 101 cdoAddr))).val = 100 ∧
    (before.storageWords (.scoped tokAddr.toNat (.map 0 borrowerAddr))).val = 1000 := by decide +kernel

end FundedStopNonvacuity

namespace FinalizationNonvacuity
open Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def before : ContractState :=
  Links.writeKey ((CE4Deployed.before.writeAddrSlot IdleCDOEpochVariant._owner.slot user).writeSlot IdleCDOEpochVariant.defaulted.slot 1)
    (.scoped tok.toNat (.map2 1 user strat)) 1000000

theorem underlying_balances (u : Address) :
    before.storageWords (.scoped tok.toNat (.map 0 u)) = CE4Deployed.before.storageWords (.scoped tok.toNat (.map 0 u)) := by
  simp [before, Links.writeKey, ContractState.writeSlot, ContractState.writeAddrSlot]

theorem strategy_words (k : StorageKey) :
    before.storageWords (.scoped strat.toNat k) = CE4Deployed.before.storageWords (.scoped strat.toNat k) := by
  have ha : aa.toNat = 1 := by decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  simp [before, Links.writeKey, ContractState.writeSlot, ContractState.writeAddrSlot, hs, ht]

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hn : strategyOf before = strat := by decide +kernel
  have ho : strategyOf CE4Deployed.before = strat := by decide +kernel
  simpa only [ReceiptWordsZero, hn, ho, strategy_words] using CE4Deployed.before_receipts_zero

theorem before_deployState : DeployState before := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · have hn : tokenOf before = tok := by decide +kernel
    rw [hn]
    constructor
    · have hSupply : before.storageWords (.contractSlot tok.toNat 2) =
          CE4Deployed.before.storageWords (.contractSlot tok.toNat 2) := by decide +kernel
      simpa only [Tokens.ERC20._balances, Tokens.ERC20._totalSupply, underlying_balances, hSupply]
        using CE4Deployed.underlying_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
  · have hn : strategyOf before = strat := by decide +kernel
    rw [hn]
    constructor
    · have hSupply : before.storageWords (.contractSlot strat.toNat 103) =
          CE4Deployed.before.storageWords (.contractSlot strat.toNat 103) := by decide +kernel
      simpa only [ERC20Upgradeable._balances, ERC20Upgradeable._totalSupply, strategy_words, hSupply]
        using CE4Deployed.strategy_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := by
  refine ⟨before_deployState, ⟨?_, cdoNoReceipts_of_zero before_receipts_zero⟩⟩
  refine ⟨?_, ?_, ?_, openAPR0Accounting_of_zero before_receipts_zero (by decide +kernel),
    noOrphanReceipts_of_zero before_receipts_zero, ?_, ?_⟩
  · right; unfold Checkpoint; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · have hr := receiptAccounting_of_zero before_receipts_zero (by decide +kernel)
    exact hr.instant
  · unfold ReserveBound; decide +kernel



def cdoRun := (IdleCDOEpochVariant.finalizeDefault ctx 1000000 user).run before
theorem cdo_succeeds : okB cdoRun = true := by decide +kernel
theorem cdo_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCDOEpochVariant.finalizeDefault ctx 1000000 user s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB cdo_succeeds
  exact ⟨before,t,v,before_CandidateInvD,run_success_iff.mp h⟩
def strategyRun := (IdleCreditVault.finalizeDefaultRecovery ctx 1000000 user).run (before.enterHop cdo strat)
theorem strategy_succeeds : okB strategyRun = true := by decide +kernel
theorem strategy_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.finalizeDefaultRecovery ctx 1000000 user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB strategy_succeeds
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  exact ⟨before,t,v,before_CandidateInvD,by simpa only [hc,hs] using run_success_iff.mp h⟩
end FinalizationNonvacuity

namespace AprPrepareCE
open Steps Steps.Witness
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
def before := (LegacyReset.before.writeContractSlot strat.toNat 231 1).writeContractSlot strat.toNat 217 0

theorem before_inv : CandidateInv' before := by
  have hs : strat.toNat = 3 := by decide +kernel
  have hn : strategyOf LegacyReset.before = strat := by decide +kernel
  have ha : aaOf LegacyReset.before = aa := by decide +kernel
  have hb : bbOf LegacyReset.before = bb := by decide +kernel
  have haa : aa.toNat = 1 := by decide +kernel
  have hbb : bb.toNat = 2 := by decide +kernel
  have hthis : LegacyReset.before.thisAddress = cdo := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ht : tokenOf LegacyReset.before = tok := by decide +kernel
  have htok : tok.toNat = 4 := by decide +kernel
  have old := LegacyReset.before_inv'
  constructor
  · constructor
    · simpa [before, EmptyOrCheckpoint, Checkpoint, Price1Proof.supplyOf, aaOf,
        ContractState.readAddrSlot, ContractState.storageAddr, ContractState.readSlot, ContractState.storage,
        ContractState.writeContractSlot, ContractState.writeSlot, ContractState.withStorageWords, Tokens.IdleCDOTranche._totalSupply, ERC20Upgradeable._balances, IdleCDOEpochVariant.fee, hs, hn, ha, hb, haa, hbb, hthis, hc, ht, htok,
        IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.lastNAVAA] using old.aa
    · simpa [before, EmptyOrCheckpoint, Checkpoint, Price1Proof.supplyOf, bbOf,
        ContractState.readAddrSlot, ContractState.storageAddr, ContractState.readSlot, ContractState.storage,
        ContractState.writeContractSlot, ContractState.writeSlot, ContractState.withStorageWords, Tokens.IdleCDOTranche._totalSupply, ERC20Upgradeable._balances, IdleCDOEpochVariant.fee, hs, hn, ha, hb, haa, hbb, hthis, hc, ht, htok,
        IdleCDOEpochVariant.priceBB, IdleCDOEpochVariant.lastNAVBB] using old.bb
    · simpa [before, FeeBound, ContractState.readSlot, ContractState.storage,
        ContractState.writeContractSlot, ContractState.writeSlot, ContractState.withStorageWords, Tokens.IdleCDOTranche._totalSupply, ERC20Upgradeable._balances, IdleCDOEpochVariant.fee, hs, hn, ha, hb, haa, hbb, hthis, hc, ht, htok] using old.fee
    · simpa [before, OpenAPR0Accounting, openAPR0Principal, strategyOf, ContractState.readAddrSlot, ContractState.storageAddr,
        ContractState.writeContractSlot, ContractState.writeSlot, ContractState.withStorageWords, Tokens.IdleCDOTranche._totalSupply, ERC20Upgradeable._balances, IdleCDOEpochVariant.fee, hs, hn, ha, hb, haa, hbb, hthis, hc, ht, htok,
        IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber] using old.apr0
    · simpa [before, NoOrphanReceipts, receiptShareBasis, strategyOf, ContractState.readAddrSlot, ContractState.storageAddr,
        ContractState.writeContractSlot, ContractState.writeSlot, ContractState.withStorageWords, Tokens.IdleCDOTranche._totalSupply, ERC20Upgradeable._balances, IdleCDOEpochVariant.fee, hs, hn, ha, hb, haa, hbb, hthis, hc, ht, htok] using old.no_orphans
    · simpa [before, instantEpochBucket, instantReceipt, strategyOf, ContractState.readAddrSlot, ContractState.storageAddr,
        ContractState.writeContractSlot, ContractState.writeSlot, ContractState.withStorageWords, Tokens.IdleCDOTranche._totalSupply, ERC20Upgradeable._balances, IdleCDOEpochVariant.fee, hs, hn, ha, hb, haa, hbb, hthis, hc, ht, htok] using old.instant_epochs
    · simpa [before, ReserveBound, strategyOf, tokenOf, ContractState.readAddrSlot, ContractState.storageAddr,
        ContractState.writeContractSlot, ContractState.writeSlot, ContractState.withStorageWords, Tokens.IdleCDOTranche._totalSupply, ERC20Upgradeable._balances, IdleCDOEpochVariant.fee, hs, hn, ha, hb, haa, hbb, hthis, hc, ht, htok,
        IdleCreditVault.defaultRecoveryReserve] using old.reserve
  · simpa [before, CdoNoReceipts, receiptShareBasis, strategyOf, ContractState.readAddrSlot, ContractState.storageAddr,
        ContractState.writeContractSlot, ContractState.writeSlot, ContractState.withStorageWords, Tokens.IdleCDOTranche._totalSupply, ERC20Upgradeable._balances, IdleCDOEpochVariant.fee, hs, hn, ha, hb, haa, hbb, hthis, hc, ht, htok] using old.cdo_no_receipts

theorem underlying_words (k : StorageKey) :
    before.storageWords (.scoped tok.toNat k) = LegacyReset.before.storageWords (.scoped tok.toNat k) := by
  have hs : strat.toNat = 3 := by decide +kernel
  simp [before, ContractState.writeContractSlot, hs]
theorem strategy_balances (u : Address) :
    before.storageWords (.scoped strat.toNat (.map 101 u)) = LegacyReset.before.storageWords (.scoped strat.toNat (.map 101 u)) := by
  have hs : strat.toNat = 3 := by decide +kernel
  simp [before, ContractState.writeContractSlot, hs]

theorem before_deploy : DeployState before := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · have ht : tokenOf before = tok := by decide +kernel
    rw [ht]
    constructor
    · have hh : before.storageWords (.contractSlot tok.toNat 2) = LegacyReset.before.storageWords (.contractSlot tok.toNat 2) := by decide +kernel
      simpa only [Tokens.ERC20._balances, Tokens.ERC20._totalSupply, underlying_words, hh] using LegacyReset.underlying_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
  · have ht : strategyOf before = strat := by decide +kernel
    rw [ht]
    constructor
    · have hh : before.storageWords (.contractSlot strat.toNat 103) = LegacyReset.before.storageWords (.contractSlot strat.toNat 103) := by decide +kernel
      simpa only [ERC20Upgradeable._balances, ERC20Upgradeable._totalSupply, strategy_balances, hh] using LegacyReset.strategy_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := ⟨before_deploy, before_inv⟩

def result := (IdleCreditVault.prepareStopEpochWithApr0 ctx 2).run (before.enterHop cdo strat)
def activeAfter := match result with | .success _ t => t | .revert _ t => t
def after := before.exitHop activeAfter cdo strat

theorem succeeds : okB result = true := by decide +kernel

theorem actual_success : ∃ v, IdleCreditVault.prepareStopEpochWithApr0 ctx 2
    (before.enterHop before.thisAddress (strategyOf before)) = .success v activeAfter := by
  obtain ⟨v,t,h⟩ := ok_of_okB succeeds
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  have ht : activeAfter = t := by simp [activeAfter, h]
  exact ⟨v,by simpa only [hc,hs,ht] using run_success_iff.mp h⟩

theorem after_not_apr0 : ¬ OpenAPR0Accounting after := by
  classical
  intro hh
  have ht : (after.storageWords (.contractSlot (strategyOf after).toNat IdleCreditVault.apr0TotalPrincipal.slot)).val = 0 := by decide +kernel
  have hu : openAPR0Principal after (Core.Address.ofNat RequestResetCE.requester.val) = 200 := by decide +kernel
  have hs : openAPR0Principal after (Core.Address.ofNat RequestResetCE.requester.val) ≤
      ∑ u : Fin (2 ^ 160), openAPR0Principal after (Core.Address.ofNat u.val) :=
    Finset.single_le_sum (s := Finset.univ) (f := fun u : Fin (2 ^ 160) => openAPR0Principal after (Core.Address.ofNat u.val)) (a := RequestResetCE.requester) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  unfold OpenAPR0Accounting at hh
  rw [← hh,ht,hu] at hs
  omega

theorem after_deploy : DeployState after := by
  obtain ⟨v,h⟩ := actual_success
  have ht := strategy_prepareStopEpochWithApr0_preserves_DeployState before_deploy h
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  simpa only [after,hc,hs] using ht

theorem internal_boundary_accounting_fact : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.prepareStopEpochWithApr0 ctx 2 (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) ∧
    ¬ CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v,h⟩ := actual_success
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  refine ⟨before,activeAfter,v,before_CandidateInvD,h,?_,?_⟩
  · simpa only [after,hc,hs] using after_deploy
  · intro hi
    apply after_not_apr0
    simpa only [after,hc,hs] using hi.2.apr0

end AprPrepareCE

namespace ClaimNonvacuity
open Steps Steps.Witness
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before (instant : Bool) : ContractState :=
  let s := CE4Deployed.before.writeSlot IdleCDOEpochVariant.epochEndDate.slot 0
  let s := s.writeSlot IdleCDOEpochVariant.allowInstantWithdraw.slot 1
  let s := Links.writeKey s (.scoped tok.toNat (.map 0 user)) 0
  let s := Links.writeKey s (.scoped tok.toNat (.map 0 strat)) 100000000
  let s := Links.writeKey s (.scoped strat.toNat (.map 101 user)) 200
  let s := Links.writeKey s (.scoped strat.toNat (.map 101 cdo)) 999999800
  let s := Links.writeKey s (.scoped strat.toNat (.map (if instant then 210 else 209) user)) 200
  if instant then
    let s := Links.writeKey s (.scoped strat.toNat (.mapChain 228 [user.toNat, 0] 0)) 200
    Links.writeKey s (.scoped strat.toNat (.mapUint 229 0)) 200
  else s

theorem underlying_consistent (instant : Bool) : TokenConsistency (before instant) tok 0 2 := by
  apply tokenConsistency_of_single_balance SendReserveCE.stratIndex 100000000
  · intro u
    have hi := SendReserveCE.address_strat_index u
    have hu := RequestResetCE.address_index u
    have hs : strat.toNat = 3 := by decide +kernel
    have ht : tok.toNat = 4 := by decide +kernel
    have hc : cdo.toNat = 7 := by decide +kernel
    have ha : aa.toNat = 1 := by decide +kernel
    have hb : bb.toNat = 2 := by decide +kernel
    have hv : (100000000 : Uint256).val = 100000000 := by decide +kernel
    cases instant <;> simp [before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
      Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
      ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
      Verity.defaultState,hs,ht,hc,ha,hb,hi,hu,hv]
    all_goals split_ifs <;> simp_all
  · cases instant <;> decide +kernel

theorem strategy_consistent (instant : Bool) : TokenConsistency (before instant) strat 101 103 := by
  apply tokenConsistency_of_two_balances CE4Deployed.cdoIndex RequestResetCE.requester 999999800 200
  · intro u
    have hfirst := CE4Deployed.address_cdo_index u
    have hsecond := RequestResetCE.address_index u
    have hs : strat.toNat = 3 := by decide +kernel
    have ht : tok.toNat = 4 := by decide +kernel
    have hc : cdo.toNat = 7 := by decide +kernel
    have ha : aa.toNat = 1 := by decide +kernel
    have hb : bb.toNat = 2 := by decide +kernel
    by_cases hf : u = CE4Deployed.cdoIndex
    · subst u; cases instant <;> decide +kernel
    · by_cases hu : u = RequestResetCE.requester
      · subst u; cases instant <;> decide +kernel
      · cases instant <;> simp [before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
          Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
          ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
          Verity.defaultState,hfirst,hsecond,hf,hu,hs,ht,hc,ha,hb]
  · cases instant <;> decide +kernel

theorem before_deploy (instant : Bool) : DeployState (before instant) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases instant <;> constructor
    all_goals first | (constructor <;> decide +kernel) | decide +kernel
  · have ht : tokenOf (before instant) = tok := by cases instant <;> decide +kernel
    rw [ht]; exact underlying_consistent instant
  · have ht : strategyOf (before instant) = strat := by cases instant <;> decide +kernel
    rw [ht]; exact strategy_consistent instant
  · unfold RecoveryInitialized; cases instant <;> decide +kernel
  · cases instant <;> constructor <;> decide +kernel

theorem open_principal_zero (instant : Bool) (u : Address) : openAPR0Principal (before instant) u = 0 := by
  have hn : strategyOf (before instant) = strat := by cases instant <;> decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  unfold openAPR0Principal
  rw [hn]
  cases instant <;> simp [before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
    Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
    ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
    Verity.defaultState,hs,ht,hc,ha,hb]

theorem no_orphans (instant : Bool) : NoOrphanReceipts (before instant) := by
  intro u
  have hn : strategyOf (before instant) = strat := by cases instant <;> decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  unfold receiptShareBasis
  rw [hn]
  by_cases he : u = user
  · subst u; cases instant <;> decide +kernel
  · cases instant <;> simp [before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
      Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
      ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
      Verity.defaultState,ERC20Upgradeable._balances,hs,ht,hc,ha,hb,he]

theorem instant_receipt (instant : Bool) (u : Fin (2 ^ 160)) (e : Uint256) :
    (instantReceipt (before instant) (Core.Address.ofNat u.val) e).val =
      if instant = true ∧ e = 0 ∧ u = RequestResetCE.requester then 200 else 0 := by
  have hn : strategyOf (before instant) = strat := by cases instant <;> decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  have hu : user.toNat = 9 := by decide +kernel
  have he : e.val = 0 ↔ e = 0 := ⟨fun h => Core.Uint256.ext h, fun h => congrArg Core.Uint256.val h⟩
  have hi := RequestResetCE.address_index u
  have hidx : u.val % Core.Address.modulus = 9 ↔ u = RequestResetCE.requester := by
    change (Core.Address.ofNat u.val).toNat = user.toNat ↔ _
    exact ⟨fun h => hi.mp (Core.Address.toNat_injective _ _ h), fun h => congrArg Core.Address.toNat (hi.mpr h)⟩
  have hv : (200 : Uint256).val = 200 := by decide +kernel
  unfold instantReceipt
  rw [hn]
  cases instant <;> simp [before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
    Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
    ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
    Verity.defaultState,hs,ht,hc,ha,hb,hu,he,hi,hidx,hv,Core.Address.toNat_ofNat, and_comm]

theorem instant_epochs (instant : Bool) (e : Uint256) :
    ((before instant).storageWords (.scoped (strategyOf (before instant)).toNat (.mapUint 229 e))).val = instantEpochBucket (before instant) e := by
  have hn : strategyOf (before instant) = strat := by cases instant <;> decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  have hv : (200 : Uint256).val = 200 := by decide +kernel
  unfold instantEpochBucket
  simp_rw [instant_receipt]
  rw [hn]
  cases instant <;> by_cases he : e = 0
  all_goals simp [before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
    Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
    ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
    Verity.defaultState,hs,ht,hc,ha,hb,hv,he]

theorem before_CandidateInvD (instant : Bool) : CandidateInvD (before instant) := by
  refine ⟨before_deploy instant, ⟨?_, ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, no_orphans instant, instant_epochs instant, ?_⟩
    · right; unfold Checkpoint; cases instant <;> decide +kernel
    · left; cases instant <;> decide +kernel
    · unfold FeeBound; cases instant <;> decide +kernel
    · unfold OpenAPR0Accounting
      simp_rw [open_principal_zero]
      simp only [Finset.sum_const_zero]
      cases instant <;> decide +kernel
    · unfold ReserveBound; cases instant <;> decide +kernel
  · unfold CdoNoReceipts receiptShareBasis
    cases instant <;> decide +kernel

def normalCdoRun := (IdleCDOEpochVariant.claimWithdrawRequest ctx).run (before false)
def instantCdoRun := (IdleCDOEpochVariant.claimInstantWithdrawRequest ctx).run (before true)
def normalStrategyRun := (IdleCreditVault.claimWithdrawRequest ctx user).run ((before false).enterHop cdo strat)
def instantStrategyRun := (IdleCreditVault.claimInstantWithdrawRequest ctx user).run ((before true).enterHop cdo strat)
theorem normal_cdo_succeeds : okB normalCdoRun = true := by decide +kernel
theorem instant_cdo_succeeds : okB instantCdoRun = true := by decide +kernel
theorem normal_strategy_succeeds : okB normalStrategyRun = true := by decide +kernel
theorem instant_strategy_succeeds : okB instantStrategyRun = true := by decide +kernel

theorem normal_cdo_nonvacuous : ∃ s t v, CandidateInvD s ∧ IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB normal_cdo_succeeds
  exact ⟨before false,t,v,before_CandidateInvD false,run_success_iff.mp h⟩
theorem instant_cdo_nonvacuous : ∃ s t v, CandidateInvD s ∧ IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB instant_cdo_succeeds
  exact ⟨before true,t,v,before_CandidateInvD true,run_success_iff.mp h⟩
theorem normal_strategy_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.claimWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB normal_strategy_succeeds
  have hc : (before false).thisAddress = cdo := by decide +kernel
  have hs : strategyOf (before false) = strat := by decide +kernel
  exact ⟨before false,t,v,before_CandidateInvD false,by simpa only [hc,hs] using run_success_iff.mp h⟩
theorem instant_strategy_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.claimInstantWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB instant_strategy_succeeds
  have hc : (before true).thisAddress = cdo := by decide +kernel
  have hs : strategyOf (before true) = strat := by decide +kernel
  exact ⟨before true,t,v,before_CandidateInvD true,by simpa only [hc,hs] using run_success_iff.mp h⟩
theorem nonzero_receipts :
    (before false).storageWords (.scoped strat.toNat (.map 209 user)) = 200 ∧
    (before true).storageWords (.scoped strat.toNat (.map 210 user)) = 200 := by decide +kernel

end ClaimNonvacuity

namespace FundingNonvacuity
open Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def before : ContractState :=
  let s := Links.writeKey CE4Deployed.before (.scoped tok.toNat (.map 0 user)) 0
  let s := Links.writeKey s (.scoped tok.toNat (.map 0 cdo)) 100000000
  let s := s.writeContractSlot strat.toNat 211 1
  s.writeContractSlot strat.toNat 212 1

theorem underlying_consistent : TokenConsistency before tok 0 2 := by
  apply tokenConsistency_of_single_balance CE4Deployed.cdoIndex 100000000
  · intro u
    have hi := CE4Deployed.address_cdo_index u
    have hu := RequestResetCE.address_index u
    have hs : strat.toNat = 3 := by decide +kernel
    have ht : tok.toNat = 4 := by decide +kernel
    have hc : cdo.toNat = 7 := by decide +kernel
    have ha : aa.toNat = 1 := by decide +kernel
    have hb : bb.toNat = 2 := by decide +kernel
    have hv : (100000000 : Uint256).val = 100000000 := by decide +kernel
    simp [before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
      Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
      ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
      Verity.defaultState,hs,ht,hc,ha,hb,hi,hu,hv]
    split_ifs <;> simp_all
  · decide +kernel

theorem strategy_words (k : StorageKey) :
    before.storageWords (.scoped strat.toNat k) = CE4Deployed.before.storageWords (.scoped strat.toNat k) := by
  have ha : aa.toNat = 1 := by decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  simp [before, Links.writeKey, ContractState.writeContractSlot, ContractState.writeSlot, hs, ht]

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hn : strategyOf before = strat := by decide +kernel
  have ho : strategyOf CE4Deployed.before = strat := by decide +kernel
  simpa only [ReceiptWordsZero, hn, ho, strategy_words] using CE4Deployed.before_receipts_zero

theorem before_deployState : DeployState before := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · have hn : tokenOf before = tok := by decide +kernel
    rw [hn]; exact underlying_consistent
  · have hn : strategyOf before = strat := by decide +kernel
    rw [hn]
    constructor
    · have hSupply : before.storageWords (.contractSlot strat.toNat 103) =
          CE4Deployed.before.storageWords (.contractSlot strat.toNat 103) := by decide +kernel
      simpa only [ERC20Upgradeable._balances, ERC20Upgradeable._totalSupply, strategy_words, hSupply]
        using CE4Deployed.strategy_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := by
  refine ⟨before_deployState, ⟨?_, cdoNoReceipts_of_zero before_receipts_zero⟩⟩
  refine ⟨?_, ?_, ?_, openAPR0Accounting_of_zero before_receipts_zero (by decide +kernel),
    noOrphanReceipts_of_zero before_receipts_zero, ?_, ?_⟩
  · right; unfold Checkpoint; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · have hr := receiptAccounting_of_zero before_receipts_zero (by decide +kernel)
    exact hr.instant
  · unfold ReserveBound; decide +kernel



def depositRun := (IdleCreditVault.deposit ctx 1).run (before.enterHop cdo strat)
def instantRun := (IdleCreditVault.collectInstantWithdrawFunds ctx 1).run (before.enterHop cdo strat)
def normalRun := (IdleCreditVault.collectWithdrawFunds ctx 1).run (before.enterHop cdo strat)
theorem deposit_succeeds : okB depositRun = true := by decide +kernel
theorem instant_succeeds : okB instantRun = true := by decide +kernel
theorem normal_succeeds : okB normalRun = true := by decide +kernel

theorem deposit_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.deposit ctx 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB deposit_succeeds
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  exact ⟨before,t,v,before_CandidateInvD,by simpa only [hc,hs] using run_success_iff.mp h⟩

theorem instant_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.collectInstantWithdrawFunds ctx 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB instant_succeeds
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  exact ⟨before,t,v,before_CandidateInvD,by simpa only [hc,hs] using run_success_iff.mp h⟩

theorem normal_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.collectWithdrawFunds ctx 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB normal_succeeds
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  exact ⟨before,t,v,before_CandidateInvD,by simpa only [hc,hs] using run_success_iff.mp h⟩
end FundingNonvacuity

namespace EpochAdvanceCE
open Steps Steps.Witness
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
abbrev before := AprPrepareCE.before
def result := (IdleCreditVault.deposit ctx 0).run (before.enterHop cdo strat)
def activeAfter := match result with | .success _ t => t | .revert _ t => t
def after := before.exitHop activeAfter cdo strat

theorem succeeds : okB result = true := by decide +kernel
theorem actual_success : ∃ v, IdleCreditVault.deposit ctx 0
    (before.enterHop before.thisAddress (strategyOf before)) = .success v activeAfter := by
  obtain ⟨v,t,h⟩ := ok_of_okB succeeds
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  have ht : activeAfter = t := by simp [activeAfter,h]
  exact ⟨v,by simpa only [hc,hs,ht] using run_success_iff.mp h⟩

theorem active_storage : activeAfter.storageWords =
    (strategyDepositState (before.enterHop cdo strat) 0).storageWords := by
  obtain ⟨v,h⟩ := actual_success
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  rw [hc,hs] at h
  have hj := (strategy_deposit_success (pareto_refines cdo strat tok)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h).2.2
  unfold Jrnl at hj
  have hw := congrArg ContractState.storageWords hj
  exact hw

theorem principal_epoch_zero (u : Address) :
    after.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0 := by
  have hne : cdo.toNat ≠ strat.toNat := by decide +kernel
  rw [show after = before.exitHop activeAfter cdo strat from rfl,
    ClaimCore.exitHop_scoped_callee before activeAfter cdo strat hne (.mapChain 219 [u.toNat] 1) rfl]
  rw [active_storage]
  rw [strategyDepositState_sw _ _ _ (by simp [OwnAlias]) (by constructor <;> simp [WfKey])
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
  rw [ClaimCore.enterHop_plainNonSlot before cdo strat (.mapChain 219 [u.toNat] 1) rfl]
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  simp [before,AprPrepareCE.before,LegacyReset.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
    Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
    ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,hs,ht,hc,ha,hb]

theorem open_principal_zero (u : Address) : openAPR0Principal after u = 0 := by
  have hn : strategyOf after = strat := by decide +kernel
  have he : after.storageWords (.contractSlot strat.toNat IdleCreditVault.epochNumber.slot) = 1 := by decide +kernel
  unfold openAPR0Principal
  rw [hn,principal_epoch_zero,he]
  simp [show (0 : Uint256) ≠ 1 from by decide +kernel]

theorem after_not_apr0 : ¬ OpenAPR0Accounting after := by
  intro h
  unfold OpenAPR0Accounting at h
  have ht : (after.storageWords (.contractSlot (strategyOf after).toNat IdleCreditVault.apr0TotalPrincipal.slot)).val = 200 := by decide +kernel
  rw [ht] at h
  simp_rw [open_principal_zero] at h
  simp at h

theorem after_deploy : DeployState after := by
  obtain ⟨v,h⟩ := actual_success
  have ht := strategy_deposit_preserves_DeployState AprPrepareCE.before_deploy h
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  simpa only [after,hc,hs] using ht

theorem internal_boundary_accounting_fact : ∃ s t v, CandidateInvD s ∧
    IdleCreditVault.deposit ctx 0 (s.enterHop s.thisAddress (strategyOf s)) = .success v t ∧
    DeployState (s.exitHop t s.thisAddress (strategyOf s)) ∧
    ¬ CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  obtain ⟨v,h⟩ := actual_success
  have hc : before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf before = strat := by decide +kernel
  refine ⟨before,activeAfter,v,AprPrepareCE.before_CandidateInvD,h,?_,?_⟩
  · simpa only [after,hc,hs] using after_deploy
  · intro hi
    apply after_not_apr0
    simpa only [after,hc,hs] using hi.2.apr0

end EpochAdvanceCE

theorem cdo_depositDuringEpoch_nonvacuous : ∃ s t v, CandidateInvD s ∧
    IdleCDOEpochVariant.depositDuringEpoch Steps.Witness.ctx 1000000 Steps.Witness.aa s = .success v t := by
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB CE4Deployed.succeeds_true
  exact ⟨CE4Deployed.before,t,v,CE4Deployed.before_CandidateInvD,run_success_iff.mp h⟩

end DeploymentClosure

end ParetoCreditVault.Audit.Verity.Source.Invariant

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy
open ParetoCreditVault.Audit.Common.Exec
open Steps
open ParetoCreditVault.Audit.Verity.Source.Steps.StopWitness
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.FundedDurationNonvacuity
abbrev borrowerAddr : Address := (10 : Address)
abbrev ctx := Links.paretoCtx cdoAddr stratAddr tokAddr

def before : ContractState :=
  let s := (StopFundedWitness.fundedState.writeSlot IdleCDOEpochVariant.epochDuration.slot 1).writeContractSlot tokAddr.toNat 2 1000
  let s := Links.writeScopedAddr s aaAddr Tokens.IdleCDOTranche.minter.slot cdoAddr
  let s := Links.writeScopedAddr s bbAddr Tokens.IdleCDOTranche.minter.slot cdoAddr
  let s := Links.writeKey s (.scoped tokAddr.toNat (.map2 1 cdoAddr stratAddr)) Tokens.ERC20.MAX_UINT256
  Links.writeKey s (.scoped stratAddr.toNat (.map2 102 cdoAddr stratAddr)) ERC20Upgradeable.MAX_UINT256


theorem underlying_consistent : TokenConsistency before tokAddr 0 2 := by
  apply tokenConsistency_of_single_balance (addressIndex borrowerAddr) 1000
  · intro u
    have hi := address_eq_index u borrowerAddr
    have hv : (1000 : Uint256).val = 1000 := by decide +kernel
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [before, StopFundedWitness.fundedState, StopFundedWitness.word, stopState,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ht, hs, hc, ha, hb, hbor, hi, hv, IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.maxApr, IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees, IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.trancheAPRSplitRatio, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.oneToken, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.fee, IdleCDOEpochVariant.feeSplit, Tokens.IdleCDOTranche.minter, IdleCreditVault.borrower, IdleCreditVault.manager, IdleCreditVault.underlyingToken, IdleCreditVault.token, IdleCreditVault.idleCDO]
  · decide +kernel

theorem strategy_consistent : TokenConsistency before stratAddr 101 103 := by
  apply tokenConsistency_of_single_balance (addressIndex cdoAddr) 100
  · intro u
    have hi := address_eq_index u cdoAddr
    have hv : (100 : Uint256).val = 100 := by decide +kernel
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [before, StopFundedWitness.fundedState, StopFundedWitness.word, stopState,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ht, hs, hc, ha, hb, hbor, hi, hv, IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.maxApr, IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees, IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.trancheAPRSplitRatio, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.oneToken, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.fee, IdleCDOEpochVariant.feeSplit, Tokens.IdleCDOTranche.minter, IdleCreditVault.borrower, IdleCreditVault.manager, IdleCreditVault.underlyingToken, IdleCreditVault.token, IdleCreditVault.idleCDO]
  · decide +kernel

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hn : strategyOf before = stratAddr := by decide +kernel
  unfold ReceiptWordsZero
  rw [hn]
  refine ⟨?_, ?_, ?_⟩
  · intro u
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [before, StopFundedWitness.fundedState, StopFundedWitness.word, stopState,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ht, hs, hc, ha, hb, hbor, IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.maxApr, IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees, IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.trancheAPRSplitRatio, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.oneToken, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.fee, IdleCDOEpochVariant.feeSplit, Tokens.IdleCDOTranche.minter, IdleCreditVault.borrower, IdleCreditVault.manager, IdleCreditVault.underlyingToken, IdleCreditVault.token, IdleCreditVault.idleCDO]
  · intro u e
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [before, StopFundedWitness.fundedState, StopFundedWitness.word, stopState,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ht, hs, hc, ha, hb, hbor, IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.maxApr, IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees, IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.trancheAPRSplitRatio, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.oneToken, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.fee, IdleCDOEpochVariant.feeSplit, Tokens.IdleCDOTranche.minter, IdleCreditVault.borrower, IdleCreditVault.manager, IdleCreditVault.underlyingToken, IdleCreditVault.token, IdleCreditVault.idleCDO]
  · intro e
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [before, StopFundedWitness.fundedState, StopFundedWitness.word, stopState,
      Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
      ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
      Verity.defaultState, ht, hs, hc, ha, hb, hbor, IdleCreditVault._balances, IdleCreditVault._totalSupply, IdleCreditVault.pendingWithdraws, IdleCreditVault.defaultRecoveryInitialized, IdleCreditVault.maxApr, IdleCDOEpochVariant.expectedEpochInterest, IdleCDOEpochVariant.pendingWithdrawFees, IdleCDOEpochVariant.lastNAVAA, IdleCDOEpochVariant.priceAA, IdleCDOEpochVariant.trancheAPRSplitRatio, IdleCDOEpochVariant.isEpochRunning, IdleCDOEpochVariant.epochEndDate, IdleCDOEpochVariant.epochDuration, IdleCDOEpochVariant.oneToken, IdleCDOEpochVariant._paused, IdleCDOEpochVariant.fee, IdleCDOEpochVariant.feeSplit, Tokens.IdleCDOTranche.minter, IdleCreditVault.borrower, IdleCreditVault.manager, IdleCreditVault.underlyingToken, IdleCreditVault.token, IdleCreditVault.idleCDO]

theorem before_deployState : DeployState before := by
  refine ⟨?_, underlying_consistent, strategy_consistent, ?_, ?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := by
  refine ⟨before_deployState, ⟨?_, cdoNoReceipts_of_zero before_receipts_zero⟩⟩
  refine ⟨?_, ?_, ?_, openAPR0Accounting_of_zero before_receipts_zero (by decide +kernel),
    noOrphanReceipts_of_zero before_receipts_zero, ?_, ?_⟩
  · left; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · have hr := receiptAccounting_of_zero before_receipts_zero (by decide +kernel)
    exact hr.instant
  · unfold ReserveBound; decide +kernel

def entry := runStagePost stopNormalEntry before
def preparation := runStagePost (stopNormalPreparation ctx stratAddr) entry
def accrual := runStagePost (stopNormalAccrual ctx stratAddr 100 10) preparation
def pulled := runStagePost (stopNormalPull ctx 100 20) accrual
def settlement := runStagePost (stopCashSettlement ctx stratAddr 20 10 100) pulled
def net := runStagePost (stopCashNet 100 10 9) settlement
def finished := runStagePost (stopCashFinish ctx 7 stratAddr 100 0 19 81) net

theorem entry_check : runStageCheck stopNormalEntry stratAddr before = true := by decide +kernel
theorem preparation_check : runStageCheck (stopNormalPreparation ctx stratAddr)
    (⟨0, 100, 10, 20, false⟩ : StopPreparationPacket) entry = true := by decide +kernel
theorem accrual_check : runStageCheck (stopNormalAccrual ctx stratAddr 100 10) (20, 0) preparation = true := by decide +kernel
theorem pull_check : runStageCheck (stopNormalPull ctx 100 20) () accrual = true := by decide +kernel
theorem settlement_check : runStageCheck (stopCashSettlement ctx stratAddr 20 10 100) 9 pulled = true := by decide +kernel
theorem net_check : runStageCheck (stopCashNet 100 10 9) (19, 81) settlement = true := by decide +kernel
theorem finish_check : runStageCheck (stopCashFinish ctx 7 stratAddr 100 0 19 81) () net = true := by decide +kernel

theorem accrual_pb0 : accrual.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by decide +kernel

theorem internal_success : IdleCDOEpochVariant._stopEpoch ctx 7 0 0 before = .success () finished := by
  rw [stopEpoch_segments, stopS0_normal_factor]
  apply bindM_success.mpr
  refine ⟨stratAddr, entry, runStage_success entry_check, ?_⟩
  rw [stopS1_normal_factor]
  apply bindM_success.mpr
  refine ⟨⟨0, 100, 10, 20, false⟩, preparation, runStage_success preparation_check, ?_⟩
  dsimp only
  rw [stopS2_cash_factor]
  apply bindM_success.mpr
  refine ⟨(20, 0), accrual, runStage_success accrual_check, ?_⟩
  dsimp only
  apply stopS3_pb0_of_pull accrual_pb0 (runStage_success pull_check)
  rw [stopS5_cash_settlement_factor]
  apply bindM_success.mpr
  refine ⟨9, settlement, runStage_success settlement_check, ?_⟩
  rw [stopS7_cash_factor]
  apply bindM_success.mpr
  exact ⟨(19, 81), net, runStage_success net_check, runStage_success finish_check⟩

theorem stop_success : IdleCDOEpochVariant.stopEpoch ctx 7 0 before = .success () finished := by
  simpa only [IdleCDOEpochVariant.stopEpoch] using internal_success
theorem stop_nonvacuous : ∃ s t, CandidateInvD s ∧
    IdleCDOEpochVariant.stopEpoch ctx 7 0 s = .success () t :=
  ⟨before, finished, before_CandidateInvD, stop_success⟩

/-- Empty tranche supplies are explicitly permitted by CandidateInvD. This witness
still has real token supply, nonzero active strategy shares and cash funding. -/
theorem nonzero_funding_inputs :
    (before.readSlot IdleCDOEpochVariant.expectedEpochInterest.slot).val = 100 ∧
    (before.storageWords (.contractSlot stratAddr.toNat 211)).val = 20 ∧
    (before.storageWords (.scoped stratAddr.toNat (.map 101 cdoAddr))).val = 100 ∧
    (before.storageWords (.scoped tokAddr.toNat (.map 0 borrowerAddr))).val = 1000 := by decide +kernel


theorem finish_fields :
 finished.readSlot IdleCDOEpochVariant.epochDuration.slot = 1 ∧
 finished.readSlot IdleCDOEpochVariant.defaulted.slot = 0 ∧
 finished.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0 ∧
 finished.readSlot IdleCDOEpochVariant.bufferPeriod.slot = 0 ∧
 finished.readAddrSlot IdleCDOEpochVariant._owner.slot = ownerAddr ∧
 finished.readAddrSlot IdleCDOEpochVariant.strategy.slot = stratAddr ∧
 finished.sender = ownerAddr ∧ finished.thisAddress = cdoAddr ∧
 finished.storageWords (.contractSlot stratAddr.toNat IdleCreditVault.maxApr.slot) = 0 := by decide +kernel
theorem params_success {s : ContractState}
    (ho : s.sender = s.readAddrSlot IdleCDOEpochVariant._owner.slot)
    (hd : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    (hr : s.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 0)
    (ht : s.readSlot IdleCDOEpochVariant.epochDuration.slot = 1) :
    IdleCDOEpochVariant.setEpochParams 1 0 s =
      .success () ((s.writeSlot IdleCDOEpochVariant.epochDuration.slot 1).writeSlot IdleCDOEpochVariant.bufferPeriod.slot 0) := by
  simp only [ContractState.readSlot, ContractState.readAddrSlot] at ho hd hr ht
  simp [IdleCDOEpochVariant.setEpochParams, IdleCDOEpochVariant._checkOnlyOwnerOrManager,
    IdleCDOEpochVariant.owner, IdleCDOEpochVariant._checkNotAllowed,
    getStorage, getStorageAddr, setStorage, msgSender, _root_.Verity.bind, _root_.Verity.pure, Pure.pure, Bind.bind, SeqRight.seqRight,
    ho,hd,hr,ht, ContractState.readSlot, ContractState.readAddrSlot, ContractState.writeSlot, show (1 : Uint256) ≠ 0 from by decide +kernel]

theorem apr_success {s : ContractState}
    (hc : s.sender = s.readAddrSlot IdleCreditVault.idleCDO.slot)
    (hm : s.readSlot IdleCreditVault.maxApr.slot = 0) :
    IdleCreditVault.setAprsWithBuffer ctx 7 1 0 s =
      .success () ((s.writeSlot IdleCreditVault.unscaledApr.slot 7).writeSlot IdleCreditVault.lastApr.slot 7) := by
  simp only [ContractState.readSlot,ContractState.readAddrSlot,ContractState.storage,ContractState.storageAddr,
    IdleCreditVault.idleCDO,IdleCreditVault.maxApr] at hc hm
  have hAdd : Verity.Stdlib.Math.AddPanic.addPanic (1 : Uint256) 0 = Verity.pure 1 := by rfl
  have hMul : Verity.Stdlib.Math.MulPanic.mulPanic (7 : Uint256) 1 = Verity.pure 7 := by rfl
  have hDiv : Verity.Stdlib.Math.DivPanic.divPanic (7 : Uint256) 1 = Verity.pure 7 := by rfl
  simp [IdleCreditVault.setAprsWithBuffer,IdleCreditVault._setApr,
    getStorage,getStorageAddr,setStorage,msgSender,_root_.Verity.bind,_root_.Verity.pure,
    Pure.pure,Bind.bind,ContractState.writeSlot,ContractState.readSlot,ContractState.readAddrSlot,
    ContractState.storage,ContractState.storageAddr,hc,hm,
    hAdd,hMul,hDiv, show (1 : Uint256) ≠ 0 from by decide +kernel,
    IdleCreditVault.idleCDO,IdleCreditVault.maxApr,IdleCreditVault.unscaledApr,IdleCreditVault.lastApr,wordToAddress]
  all_goals split_ifs <;> simp_all [getStorage,getStorageAddr,setStorage,msgSender,
    _root_.Verity.bind,_root_.Verity.pure,Pure.pure,Bind.bind,ContractState.readSlot,
    ContractState.readAddrSlot,ContractState.storage,ContractState.storageAddr,ContractState.writeSlot,
    wordToAddress,IdleCreditVault.idleCDO,IdleCreditVault.maxApr,IdleCreditVault.unscaledApr,IdleCreditVault.lastApr]

def paramsAfter := (finished.writeSlot IdleCDOEpochVariant.epochDuration.slot 1).writeSlot IdleCDOEpochVariant.bufferPeriod.slot 0
def aprActive := paramsAfter.enterHop paramsAfter.thisAddress stratAddr
def aprAfter := (aprActive.writeSlot IdleCreditVault.unscaledApr.slot 7).writeSlot IdleCreditVault.lastApr.slot 7
def durationAfter := paramsAfter.exitHop aprAfter paramsAfter.thisAddress stratAddr

attribute [local irreducible] finished paramsAfter aprActive aprAfter durationAfter

theorem scaled_success : IdleCDOEpochVariant._setScaledApr ctx 7 paramsAfter = .success () durationAfter := by
  have hstr : paramsAfter.readAddrSlot IdleCDOEpochVariant.strategy.slot = stratAddr := by
    simpa [paramsAfter,ContractState.readAddrSlot,ContractState.storageAddr,ContractState.writeSlot] using finish_fields.2.2.2.2.2.1
  have hdu : paramsAfter.readSlot IdleCDOEpochVariant.epochDuration.slot = 1 := by simp [paramsAfter,ContractState.readSlot,ContractState.storage,ContractState.writeSlot,IdleCDOEpochVariant.epochDuration,IdleCDOEpochVariant.bufferPeriod]
  have hbu : paramsAfter.readSlot IdleCDOEpochVariant.bufferPeriod.slot = 0 := by simp [paramsAfter,ContractState.readSlot,ContractState.storage,ContractState.writeSlot,IdleCDOEpochVariant.epochDuration,IdleCDOEpochVariant.bufferPeriod]
  have hx : paramsAfter.thisAddress = cdoAddr := by
    simpa [paramsAfter,ContractState.writeSlot] using finish_fields.2.2.2.2.2.2.2.1
  have hne : paramsAfter.thisAddress ≠ stratAddr := by
    rw [hx]
    decide +kernel
  have hw := (cdo_stopEpoch_preserves_DeployState before_deployState stop_success).deployment.cdo.strat_cdo
  have hst : strategyOf finished = stratAddr := finish_fields.2.2.2.2.2.1
  rw [hst] at hw
  have hq : wordToAddress (paramsAfter.storageWords (.scoped stratAddr.toNat (.addr 205))) = paramsAfter.thisAddress := by
    simpa [paramsAfter,ContractState.writeSlot] using hw
  have hc : aprActive.sender = aprActive.readAddrSlot IdleCreditVault.idleCDO.slot := by
    unfold aprActive
    change paramsAfter.thisAddress = wordToAddress ((paramsAfter.enterHop paramsAfter.thisAddress stratAddr).storageWords (.addr 205))
    rw [ClaimCore.enterHop_plainNonSlot paramsAfter paramsAfter.thisAddress stratAddr (.addr 205) rfl]
    exact hq.symm
  have hm : aprActive.readSlot IdleCreditVault.maxApr.slot = 0 := by
    unfold aprActive
    change (paramsAfter.enterHop paramsAfter.thisAddress stratAddr).storageWords (.slot 221) = 0
    rw [ClaimCore.enterHop_slot]
    simpa [paramsAfter,ContractState.writeSlot,IdleCreditVault.maxApr] using finish_fields.2.2.2.2.2.2.2.2
  try dsimp only [aprActive] at hc hm
  have hop : Contract.hopCall stratAddr (IdleCreditVault.setAprsWithBuffer ctx 7 1 0) paramsAfter = .success () durationAfter := by
    apply (hopCall_success hne).mpr
    refine ⟨aprAfter, ?_, ?_⟩
    · simpa only [aprAfter, aprActive] using (apr_success (s := aprActive) hc hm)
    · unfold durationAfter
      rfl
  simpa only [IdleCDOEpochVariant._setScaledApr,IdleCDOEpochVariant._strategySetAprsWithBuffer,
    getStorage,getStorageAddr,Bind.bind,_root_.Verity.bind,_root_.Verity.pure,hstr,hdu,hbu] using hop

theorem duration_success : IdleCDOEpochVariant.stopEpochWithDuration ctx 7 0 1 0 before = .success () durationAfter := by
  have hp : IdleCDOEpochVariant.setEpochParams 1 0 finished = .success () paramsAfter := by
    unfold paramsAfter
    exact params_success (s := finished)
      (finish_fields.2.2.2.2.2.2.1.trans finish_fields.2.2.2.2.1.symm)
      finish_fields.2.1 finish_fields.2.2.1 finish_fields.1
  have hd := finish_fields.2.1
  have hb := finish_fields.2.2.2.1
  unfold IdleCDOEpochVariant.stopEpochWithDuration
  apply bindM_success.mpr
  refine ⟨(),finished,internal_success,?_⟩
  simp only [getStorage,Bind.bind,_root_.Verity.bind,_root_.Verity.pure,
    hd,hb,bne_self_eq_false,beq_self_eq_true,Bool.false_eq_true,if_true,
    show ((0 : Uint256) != 1) = true from by decide +kernel,
    Bool.true_and,Pure.pure,IdleCDOEpochVariant._afterStopEpochWithDuration]
  rw [hp]
  dsimp only
  rw [scaled_success]

theorem duration_nonvacuous : ∃ s t, CandidateInvD s ∧ IdleCDOEpochVariant.stopEpochWithDuration ctx 7 0 1 0 s = .success () t :=
  ⟨before,durationAfter,before_CandidateInvD,duration_success⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.FundedDurationNonvacuity

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps Steps.Witness
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.ClaimPhaseCE
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before : ContractState :=
 let s := AprPrepareCE.before.writeSlot IdleCDOEpochVariant.epochEndDate.slot 0
 let s := Links.writeKey s (.scoped tok.toNat (.map 0 user)) 0
 Links.writeKey s (.scoped tok.toNat (.map 0 strat)) 100000000

theorem strategy_words (k : StorageKey) : before.storageWords (.scoped strat.toNat k) = AprPrepareCE.before.storageWords (.scoped strat.toNat k) := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 simp [before, Links.writeKey, ContractState.writeSlot, hs, ht]
theorem strategy_slots (n : Nat) : before.storageWords (.contractSlot strat.toNat n) = AprPrepareCE.before.storageWords (.contractSlot strat.toNat n) := by
 simp [before, Links.writeKey, ContractState.writeSlot]

theorem before_inv : CandidateInv' before := by
 have hn : strategyOf before = strat := by decide +kernel
 have ho : strategyOf AprPrepareCE.before = strat := by decide +kernel
 have hc : before.thisAddress = AprPrepareCE.before.thisAddress := by decide +kernel
 refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
 · right; unfold Checkpoint; decide +kernel
 · left; decide +kernel
 · unfold FeeBound; decide +kernel
 · simpa only [OpenAPR0Accounting, openAPR0Principal, hn, ho, strategy_words, strategy_slots] using AprPrepareCE.before_inv.apr0
 · simpa only [NoOrphanReceipts,receiptShareBasis,hn,ho,strategy_words] using AprPrepareCE.before_inv.no_orphans
 · intro e
   simpa only [instantEpochBucket,instantReceipt,hn,ho,strategy_words] using AprPrepareCE.before_inv.instant_epochs e
 · unfold ReserveBound; decide +kernel
 · simpa only [CdoNoReceipts,receiptShareBasis,hn,ho,hc,strategy_words] using AprPrepareCE.before_inv.cdo_no_receipts

theorem underlying_words (k : StorageKey) : before.storageWords (.scoped tok.toNat k) = (ClaimNonvacuity.before false).storageWords (.scoped tok.toNat k) := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 simp [before,ClaimNonvacuity.before,AprPrepareCE.before,LegacyReset.before, Links.writeKey,ContractState.writeContractSlot,ContractState.writeSlot,hs,ht]

theorem before_deploy : DeployState before := by
 refine ⟨?_, ?_, ?_, ?_, ?_⟩
 · constructor
   · constructor <;> decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
 · have ht : tokenOf before = tok := by decide +kernel
   rw [ht]
   constructor
   · have hh : before.storageWords (.contractSlot tok.toNat 2) = (ClaimNonvacuity.before false).storageWords (.contractSlot tok.toNat 2) := by decide +kernel
     simpa only [Tokens.ERC20._balances,Tokens.ERC20._totalSupply,underlying_words,hh] using (ClaimNonvacuity.underlying_consistent false).balances_le_supply
   · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
 · have ht : strategyOf before = strat := by decide +kernel
   have ho : strategyOf AprPrepareCE.before = strat := by decide +kernel
   rw [ht]
   constructor
   · simpa only [ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply,strategy_words,strategy_slots,ho] using AprPrepareCE.before_deploy.strategy.balances_le_supply
   · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
 · unfold RecoveryInitialized; decide +kernel
 · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := ⟨before_deploy,before_inv⟩

def result := (IdleCreditVault.claimWithdrawRequest ctx user).run (before.enterHop cdo strat)
def activeAfter := match result with | .success _ t => t | .revert _ t => t
def after := before.exitHop activeAfter cdo strat
attribute [local irreducible] after activeAfter

theorem succeeds : okB result = true := by decide +kernel

theorem nonzero_payout : (match result with | .success v _ => v.val | .revert _ _ => 0) = 200 := by decide +kernel

theorem principal_cleared : openAPR0Principal after user = 0 := by decide +kernel

theorem aggregate_kept : after.storageWords (.contractSlot strat.toNat 218) = 200 := by decide +kernel
theorem actual_success : ∃ v, IdleCreditVault.claimWithdrawRequest ctx user (before.enterHop before.thisAddress (strategyOf before)) = .success v activeAfter := by
 obtain ⟨v,t,h⟩ := ok_of_okB succeeds
 have hc : before.thisAddress = cdo := by decide +kernel
 have hs : strategyOf before = strat := by decide +kernel
 have ht : activeAfter = t := by simp [activeAfter,h]
 exact ⟨v,by simpa only [hc,hs,ht] using run_success_iff.mp h⟩

theorem principal_other_zero (u : Address) (hu : u ≠ user) : after.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
 obtain ⟨v,h⟩ := actual_success
 have hc : before.thisAddress = cdo := by decide +kernel
 have hs : strategyOf before = strat := by decide +kernel
 rw [hc,hs] at h
 have hne : cdo.toNat ≠ strat.toNat := by decide +kernel
 have hsu : (before.enterHop cdo strat).thisAddress.toNat ≠ ((before.enterHop cdo strat).readAddrSlot 204).toNat := by decide +kernel
 have hun : u.toNat ≠ user.toNat := fun he => hu (Core.Address.toNat_injective _ _ he)
 have hf := Steps.claimWithdrawRequest_frame hsu h (.mapChain 219 [u.toNat] 0) (Or.inr rfl)
   (by simp [Steps.FundedKey,hun]) (by simp [Steps.PostDefaultKey])
   (fun e => by simp [Steps.DefaultedKey,hun]) (fun e => by simp [Steps.LossAdjustedKey,hun])
 rw [show after = before.exitHop activeAfter cdo strat from by unfold after; rfl,
   ClaimCore.exitHop_scoped_callee before activeAfter cdo strat hne _ rfl,hf,
   ClaimCore.enterHop_plainNonSlot before cdo strat _ rfl,strategy_words]
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 have ha : aa.toNat = 1 := by decide +kernel
 have hb : bb.toNat = 2 := by decide +kernel
 have hc : cdo.toNat = 7 := by decide +kernel
 simp [AprPrepareCE.before,LegacyReset.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
   Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
   ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,hs,ht,ha,hb,hc,hun]

theorem open_principal_zero (u : Address) : openAPR0Principal after u = 0 := by
 by_cases hu : u = user
 · subst u; exact principal_cleared
 · have hs : strategyOf after = strat := by decide +kernel
   unfold openAPR0Principal
   rw [hs,principal_other_zero u hu]
   split_ifs <;> rfl

theorem after_not_apr0 : ¬ OpenAPR0Accounting after := by
 intro hh
 have hs : strategyOf after = strat := by decide +kernel
 unfold OpenAPR0Accounting at hh
 simp_rw [open_principal_zero] at hh
 rw [Finset.sum_const_zero,hs] at hh
 have ht : (after.storageWords (.contractSlot strat.toNat IdleCreditVault.apr0TotalPrincipal.slot)).val = 200 := by decide +kernel
 rw [ht] at hh
 contradiction

theorem after_deploy : DeployState after := by
 obtain ⟨v,h⟩ := actual_success
 have ht := strategy_claimWithdrawRequest_preserves_DeployState before_deploy h
 have hc : before.thisAddress = cdo := by decide +kernel
 have hs : strategyOf before = strat := by decide +kernel
 simpa only [after,hc,hs] using ht



theorem cdo_success : IdleCDOEpochVariant.claimWithdrawRequest ctx before = .success () after := by
 obtain ⟨v,h⟩ := actual_success
 have hc : before.thisAddress = cdo := by decide +kernel
 have hs : strategyOf before = strat := by decide +kernel
 have hu : before.sender = user := by decide +kernel
 have hne : before.thisAddress ≠ strat := by decide +kernel
 have hop : Contract.hopCall strat (IdleCreditVault.claimWithdrawRequest ctx user) before = .success v after := by
   apply (hopCall_success hne).mpr
   refine ⟨activeAfter, ?_, ?_⟩
   · simpa only [hc,hs] using h
   · simp only [after,hc]
 unfold IdleCDOEpochVariant.claimWithdrawRequest IdleCDOEpochVariant._strategyClaimWithdrawRequest
 simp only [getStorageAddr,msgSender,Bind.bind,_root_.Verity.bind,_root_.Verity.pure]
 have hstr : before.readAddrSlot IdleCDOEpochVariant.strategy.slot = strat := by decide +kernel
 rw [hstr,hu,hop]
 rfl

end ParetoCreditVault.Audit.Verity.Source.Invariant.ClaimPhaseCE

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps Steps.Witness
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.StopPhaseCE
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before := (AprPrepareCE.before.writeAddrSlot IdleCDOEpochVariant._owner.slot user).writeSlot IdleCDOEpochVariant.epochEndDate.slot 1000

theorem scoped_words (a : Address) (k : StorageKey) : before.storageWords (.scoped a.toNat k) = AprPrepareCE.before.storageWords (.scoped a.toNat k) := by
 simp [before,ContractState.writeAddrSlot,ContractState.writeSlot]
theorem contract_slots (a : Address) (n : Nat) : before.storageWords (.contractSlot a.toNat n) = AprPrepareCE.before.storageWords (.contractSlot a.toNat n) := by
 simp [before,ContractState.writeAddrSlot,ContractState.writeSlot]

theorem before_inv : CandidateInv' before := by
 have hn : strategyOf before = strat := by decide +kernel
 have ho : strategyOf AprPrepareCE.before = strat := by decide +kernel
 have hc : before.thisAddress = AprPrepareCE.before.thisAddress := by decide +kernel
 refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
 · right; unfold Checkpoint; decide +kernel
 · left; decide +kernel
 · unfold FeeBound; decide +kernel
 · simpa only [OpenAPR0Accounting,openAPR0Principal,hn,ho,scoped_words,contract_slots] using AprPrepareCE.before_inv.apr0
 · simpa only [NoOrphanReceipts,receiptShareBasis,hn,ho,scoped_words] using AprPrepareCE.before_inv.no_orphans
 · intro e
   simpa only [instantEpochBucket,instantReceipt,hn,ho,scoped_words] using AprPrepareCE.before_inv.instant_epochs e
 · unfold ReserveBound; decide +kernel
 · simpa only [CdoNoReceipts,receiptShareBasis,hn,ho,hc,scoped_words] using AprPrepareCE.before_inv.cdo_no_receipts

theorem before_deploy : DeployState before := by
 refine ⟨?_, ?_, ?_, ?_, ?_⟩
 · constructor
   · constructor <;> decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
 · have ht : tokenOf before = tok := by decide +kernel
   have ho : tokenOf AprPrepareCE.before = tok := by decide +kernel
   rw [ht]
   constructor
   · simpa only [Tokens.ERC20._balances,Tokens.ERC20._totalSupply,scoped_words,contract_slots,ho] using AprPrepareCE.before_deploy.underlying.balances_le_supply
   · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
 · have ht : strategyOf before = strat := by decide +kernel
   have ho : strategyOf AprPrepareCE.before = strat := by decide +kernel
   rw [ht]
   constructor
   · simpa only [ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply,scoped_words,contract_slots,ho] using AprPrepareCE.before_deploy.strategy.balances_le_supply
   · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
 · unfold RecoveryInitialized; decide +kernel
 · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := ⟨before_deploy,before_inv⟩

theorem entry_fields : before.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 1 ∧
 before.readSlot IdleCDOEpochVariant.epochEndDate.slot = 1000 ∧ before.blockTimestamp = 1000 ∧
 before.storageWords (.contractSlot strat.toNat 218) = 200 := by decide +kernel
def result := (IdleCDOEpochVariant.stopEpoch ctx 7 0).run before
def after := match result with | .success _ t => t | .revert _ t => t
attribute [local irreducible] after

theorem succeeds : okB result = true := by decide +kernel

theorem actual_success : ∃ v, IdleCDOEpochVariant.stopEpoch ctx 7 0 before = .success v after := by
 obtain ⟨v,t,h⟩ := ok_of_okB succeeds
 have ht : after = t := by simp [after,h]
 exact ⟨v,by simpa only [ht] using run_success_iff.mp h⟩

theorem accounting_fields :
 (after.storageWords (.contractSlot (strategyOf after).toNat IdleCreditVault.apr0TotalPrincipal.slot)).val = 0 ∧
 openAPR0Principal after (Core.Address.ofNat RequestResetCE.requester.val) = 200 ∧
 after.readSlot IdleCDOEpochVariant.defaulted.slot = 1 := by decide +kernel

theorem after_not_apr0 : ¬ OpenAPR0Accounting after := by
 intro hh
 have hs : openAPR0Principal after (Core.Address.ofNat RequestResetCE.requester.val) ≤
   ∑ u : Fin (2 ^ 160), openAPR0Principal after (Core.Address.ofNat u.val) :=
   Finset.single_le_sum (s := Finset.univ) (f := fun u : Fin (2 ^ 160) => openAPR0Principal after (Core.Address.ofNat u.val))
     (a := RequestResetCE.requester) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
 unfold OpenAPR0Accounting at hh
 rw [← hh,accounting_fields.1,accounting_fields.2.1] at hs
 omega

theorem after_deploy : DeployState after := by
 obtain ⟨v,h⟩ := actual_success
 exact cdo_stopEpoch_preserves_DeployState before_deploy h


theorem duration_success : IdleCDOEpochVariant.stopEpochWithDuration ctx 7 0 1 0 before = .success () after := by
 obtain ⟨v,h⟩ := actual_success
 have hi : IdleCDOEpochVariant._stopEpoch ctx 7 0 0 before = .success () after := by
   cases v
   simpa only [IdleCDOEpochVariant.stopEpoch] using h
 unfold IdleCDOEpochVariant.stopEpochWithDuration
 apply bindM_success.mpr
 refine ⟨(),after,hi,?_⟩
 have hd := accounting_fields.2.2
 simp only [getStorage,Bind.bind,_root_.Verity.bind,_root_.Verity.pure,hd]
 have hb : ((0 : Uint256) != 1 && (1 : Uint256) == 0) = false := by decide +kernel
 rw [hb]
 rfl

end ParetoCreditVault.Audit.Verity.Source.Invariant.StopPhaseCE

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
/- Full instant-request closure. Checked execution supplies the aggregate
addition and burn bounds; full-domain token consistency prevents recipient
balance wrap. No receipt or phase condition is added to the entry premise. -/
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InstantRequestClosure
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
set_option hygiene false in
macro "instant_keep_prim " hs:ident : tactic => `(tactic| first
 | with_reducible (obtain ⟨ha, rfl⟩ := addU_success.mp $hs; have hbound := (safeAddU_some ha).2; obtain rfl := request_add_value ha; clear ha; try clear $hs)
 | request_prim $hs)
set_option hygiene false in
macro "instant_keep_run" : tactic => `(tactic| repeat' (first
 | with_reducible (exact absurd h revertCustomError_not_success)
 | with_reducible (exact absurd hs revertCustomError_not_success)
 | (exfalso; contradiction)
 | (split at hs; instant_keep_prim hs)
 | (rw [bindM_success] at h; obtain ⟨_, _, hs, h⟩ := h; try instant_keep_prim hs)
 | (split at h)
 | instant_keep_prim h))

@[simp] theorem initialized_mapUint (s : ContractState) (n : Nat) (e : Uint256) :
 (requestInitializedState s).storageWords (.mapUint n e) = s.storageWords (.mapUint n e) :=
 requestInitializedState_frame s _ (by simp) (by simp) (by simp) (by simp)
@[simp] theorem initialized_epoch (s : ContractState) :
 (requestInitializedState s).storageWords (.slot 216) = s.storageWords (.slot 216) :=
 requestInitializedState_frame s _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem instant_claims_checked {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {user : Address} {s t : ContractState} {v : Unit}
 (h : IdleCreditVault.requestInstantWithdraw ctx amount user s = .success v t) :
 (s.readMapUint 229 (s.readSlot 216)).val + amount.val < Core.Uint256.modulus := by
 simp only [IdleCreditVault.requestInstantWithdraw,IdleCreditVault._onlyIdleCDO,
  IdleCreditVault._burn,IdleCreditVault._mint,IdleCreditVault._beforeTokenTransfer,
  IdleCreditVault._afterTokenTransfer,Contracts.emit,bind_assoc_c,pure_bind_c,ite_bind_c] at h
 instant_keep_run
 all_goals obtain ⟨cs,rd,rfl⟩ := requestInitialized_success ctx (by assumption)
 all_goals have hmax : Core.MAX_UINT256 + 1 = Core.Uint256.modulus := Core.Uint256.max_uint256_succ_eq_modulus
 all_goals try clear h
 all_goals run_tac Lean.Elab.Tactic.withMainContext do
   let ctx ← Lean.getLCtx
   let ds := ctx.foldl (fun acc d => acc.push d) (#[] : Array Lean.LocalDecl)
   let bs := ds.filter (fun d => d.userName.toString.startsWith "hbound")
   if bs.size < 2 then throwError "not enough retained addition bounds"
   let keep := bs[bs.size - 2]!.fvarId
   let clear := ds.filterMap (fun d => if d.fvarId == keep || d.userName == `hmax then none else some d.fvarId)
   let g ← (← Lean.Elab.Tactic.getMainGoal).tryClearMany clear
   let g ← g.rename keep `hclaims
   Lean.Elab.Tactic.replaceMainGoal [g]
 all_goals simp (config := { maxSteps := 1000000 }) [IdleCreditVault.instantWithdrawClaimsByEpoch,IdleCreditVault.epochNumber,
  IdleCreditVault._balances,IdleCreditVault._totalSupply,IdleCreditVault.instantWithdrawsRequests,
  IdleCreditVault.instantWithdrawsRequestsByEpoch,IdleCreditVault.pendingInstantWithdraws,
  mapState,ContractState.readMapUint,ContractState.storageMapUint,
  ContractState.readSlot,ContractState.storage,ContractState.writeSlot,ContractState.writeMap,
  ContractState.writeMapChain,ContractState.writeMapUint,withEvent,withCallsRd] at hclaims
 all_goals dsimp only [ContractState.readMapUint,ContractState.storageMapUint,ContractState.readSlot,ContractState.storage]
 all_goals omega
@[simp] theorem initialized_map (s : ContractState) (n : Nat) (a : Address) :
 (requestInitializedState s).storageWords (.map n a) = s.storageWords (.map n a) :=
 requestInitializedState_frame s _ (by simp) (by simp) (by simp) (by simp)
theorem instant_burn_checked {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {user : Address} {s t : ContractState} {v : Unit}
 (h : IdleCreditVault.requestInstantWithdraw ctx amount user s = .success v t) :
 amount.val ≤ (s.readMap 101 s.sender).val := by
 simp only [IdleCreditVault.requestInstantWithdraw,bind_assoc_c,pure_bind_c] at h
 peel auth e0 hAuth
 obtain ⟨rfl,hgate⟩ := request_onlyCDO_state hAuth
 peel init e1 hInit
 obtain ⟨cs,rd,rfl⟩ := requestInitialized_success ctx hInit
 peel sender e2 hSender
 obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
 peel burned e3 hBurn
 have hb := (Steps.strategyBurn_success hBurn).2.1
 simpa [withCallsRd,Core.Uint256.le_def,ContractState.readMap,ContractState.storageMap] using hb

open scoped BigOperators

def activeInstantBucket (s : ContractState) (e : Uint256) : Nat :=
 ∑ u : Fin (2 ^ 160), (s.readMapChain 228 [(Core.Address.ofNat u.val).toNat,e.val] 0).val

def ActiveInstantAccounting (s : ContractState) : Prop :=
 ∀ e, (s.readMapUint 229 e).val = activeInstantBucket s e

@[simp] theorem initialized_chain (s : ContractState) (n : Nat) (ks : List Nat) (o : Nat) :
 (requestInitializedState s).storageWords (.mapChain n ks o) = s.storageWords (.mapChain n ks o) :=
 requestInitializedState_frame s _ (by simp) (by simp) (by simp) (by simp)

theorem instant_receipt_post (s : ContractState) (amount : Uint256) (user u : Address) (e : Uint256) :
 (instantRequestState s amount user).readMapChain 228 [u.toNat,e.val] 0 =
 if e = s.readSlot 216 ∧ u = user then EVM.Uint256.add (s.readMapChain 228 [u.toNat,e.val] 0) amount
 else s.readMapChain 228 [u.toNat,e.val] 0 := by
 have hu : u.toNat = user.toNat ↔ u = user := ⟨fun h => Core.Address.toNat_injective _ _ h, fun h => congrArg Core.Address.toNat h⟩
 have he : e.val = (s.readSlot 216).val ↔ e = s.readSlot 216 := ⟨fun h => Core.Uint256.ext h,fun h => congrArg Core.Uint256.val h⟩
 simp [instantRequestState,ContractState.readMapChain,ContractState.storageMapChain,
  ContractState.writeSlot,ContractState.writeMap,ContractState.writeMapChain,ContractState.writeMapUint,
  mapState,hu,he, and_comm]
 split_ifs <;> simp_all

theorem instant_total_post (s : ContractState) (amount : Uint256) (user : Address) (e : Uint256) :
 (instantRequestState s amount user).readMapUint 229 e =
 if e = s.readSlot 216 then EVM.Uint256.add (s.readMapUint 229 e) amount else s.readMapUint 229 e := by
 simp [instantRequestState,ContractState.readMapUint,ContractState.storageMapUint,
  ContractState.writeSlot,ContractState.writeMap,ContractState.writeMapChain,ContractState.writeMapUint,
  mapState]
 split_ifs <;> simp_all

theorem instant_state_preserves_accounting (s : ContractState) (amount : Uint256) (user : Address)
 (hi : ActiveInstantAccounting s)
 (hb : (s.readMapUint 229 (s.readSlot 216)).val + amount.val < Core.Uint256.modulus) :
 ActiveInstantAccounting (instantRequestState s amount user) := by
 classical
 intro e
 by_cases he : e = s.readSlot 216
 · subst e
   have hu : (s.readMapChain 228 [user.toNat,(s.readSlot 216).val] 0).val ≤ activeInstantBucket s (s.readSlot 216) := by
     have hh := Finset.single_le_sum (s := Finset.univ)
       (f := fun u : Fin (2 ^ 160) => (s.readMapChain 228 [(Core.Address.ofNat u.val).toNat,(s.readSlot 216).val] 0).val)
       (a := addressIndex user) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
     simpa only [address_of_index,activeInstantBucket] using hh
   have hrb : (s.readMapChain 228 [user.toNat,(s.readSlot 216).val] 0).val + amount.val < Core.Uint256.modulus := by
     rw [← hi (s.readSlot 216)] at hu
     omega
   have hv : ∀ u : Fin (2 ^ 160),
     ((instantRequestState s amount user).readMapChain 228 [(Core.Address.ofNat u.val).toNat,(s.readSlot 216).val] 0).val =
     Function.update (fun u : Fin (2 ^ 160) => (s.readMapChain 228 [(Core.Address.ofNat u.val).toNat,(s.readSlot 216).val] 0).val)
       (addressIndex user) ((s.readMapChain 228 [user.toNat,(s.readSlot 216).val] 0).val + amount.val) u := by
     intro u
     rw [instant_receipt_post]
     by_cases hn : u = addressIndex user
     · subst u
       simp only [address_of_index, true_and, and_self, if_true]
       simpa [Function.update] using Core.Uint256.addNoWrap hrb
     · have hnu : Core.Address.ofNat u.val ≠ user := fun h => hn ((address_eq_index u user).mp h)
       simp [hnu,Function.update_of_ne hn]
   rw [instant_total_post,if_pos rfl,Core.Uint256.addNoWrap hb]
   unfold activeInstantBucket
   simp_rw [hv]
   have hd := balanceSum_update_delta
     (fun u : Fin (2 ^ 160) => (s.readMapChain 228 [(Core.Address.ofNat u.val).toNat,(s.readSlot 216).val] 0).val)
     (addressIndex user) ((s.readMapChain 228 [user.toNat,(s.readSlot 216).val] 0).val + amount.val)
   simp only [address_of_index] at hd
   have hh := hi (s.readSlot 216)
   unfold activeInstantBucket at hh
   omega
 · rw [instant_total_post,if_neg he]
   unfold activeInstantBucket
   simp_rw [instant_receipt_post]
   simp only [he,false_and,if_false]
   exact hi e

theorem instant_success_preserves_accounting {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {user : Address} {s t : ContractState} {v : Unit}
 (hi : ActiveInstantAccounting s) (h : IdleCreditVault.requestInstantWithdraw ctx amount user s = .success v t) : ActiveInstantAccounting t := by
 have hb := instant_claims_checked h
 have hs := Steps.requestInstantWithdraw_success ctx amount user (run_success_iff.mpr h)
 rw [hs]
 simpa [ActiveInstantAccounting,activeInstantBucket,ContractState.readMapUint,ContractState.storageMapUint,
  ContractState.readMapChain,ContractState.storageMapChain] using instant_state_preserves_accounting s amount user hi hb

theorem two_balances_le_supply {s : ContractState} (hi : ActiveTokenConsistency s 101 103)
 (a b : Address) (hne : a ≠ b) : (s.readMap 101 a).val + (s.readMap 101 b).val ≤ (s.readSlot 103).val := by
 classical
 let f := fun u : Fin (2 ^ 160) => (s.readMap 101 (Core.Address.ofNat u.val)).val
 have hn : addressIndex a ≠ addressIndex b := by
   intro he
   apply hne
   simpa only [address_of_index] using congrArg (fun u : Fin (2 ^ 160) => Core.Address.ofNat u.val) he
 have hsub : ({addressIndex a,addressIndex b} : Finset (Fin (2 ^ 160))) ⊆ Finset.univ := by simp
 have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub (by intro _ _ _; exact Nat.zero_le _)
 have hh' : (s.readMap 101 a).val + (s.readMap 101 b).val ≤ ∑ u : Fin (2 ^ 160), (s.readMap 101 (Core.Address.ofNat u.val)).val := by
   simpa [f,hn,address_of_index] using hh
 exact hh'.trans hi.balances_le_supply

theorem instant_recipient_noWrap {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {user : Address} {s t : ContractState} {v : Unit}
 (hi : ActiveTokenConsistency s 101 103) (hne : user ≠ s.sender)
 (h : IdleCreditVault.requestInstantWithdraw ctx amount user s = .success v t) :
 (s.readMap 101 user).val + amount.val < Core.Uint256.modulus := by
 have hh := two_balances_le_supply hi user s.sender hne
 have hb := instant_burn_checked h
 have hm := hi.supply_lt_word
 change (s.readSlot 103).val < Core.Uint256.modulus at hm
 omega

def activeReceiptBasis (s : ContractState) (u : Address) : Nat :=
 (s.readMap 209 u).val + (s.readMap 210 u).val + (s.readMap 227 u).val +
 (s.readMapChain 219 [u.toNat] 0).val + (s.readMapChain 219 [u.toNat] 2).val

theorem instant_basis_post (s : ContractState) (amount : Uint256) (user u : Address)
 (hb : (s.readMap 210 user).val + amount.val < Core.Uint256.modulus) :
 activeReceiptBasis (instantRequestState s amount user) u =
 if u = user then activeReceiptBasis s u + amount.val else activeReceiptBasis s u := by
 by_cases hu : u = user
 · subst u
   simp [activeReceiptBasis,instantRequestState,ContractState.readMap,ContractState.storageMap,
    ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot,
    ContractState.writeMap,ContractState.writeMapChain,ContractState.writeMapUint,mapState]
   have hh := Core.Uint256.addNoWrap hb
   dsimp only [ContractState.readMap,ContractState.storageMap] at hh
   rw [hh]
   omega
 · simp [activeReceiptBasis,instantRequestState,ContractState.readMap,ContractState.storageMap,
    ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot,
    ContractState.writeMap,ContractState.writeMapChain,ContractState.writeMapUint,mapState,hu]

theorem instant_balance_post (s : ContractState) (amount : Uint256) (user u : Address) (hne : user ≠ s.sender) :
 (instantRequestState s amount user).readMap 101 u =
 if u = user then EVM.Uint256.add (s.readMap 101 u) amount
 else if u = s.sender then EVM.Uint256.sub (s.readMap 101 u) amount else s.readMap 101 u := by
 by_cases hu : u = user
 · subst u
   simp [instantRequestState,ContractState.readMap,ContractState.storageMap,
    ContractState.writeSlot,ContractState.writeMap,ContractState.writeMapChain,
    ContractState.writeMapUint,mapState,hne]
 · simp [instantRequestState,ContractState.readMap,ContractState.storageMap,
    ContractState.writeSlot,ContractState.writeMap,ContractState.writeMapChain,
    ContractState.writeMapUint,mapState,hu]
   split_ifs <;> simp_all

theorem instant_state_preserves_no_orphans {s : ContractState} {amount : Uint256} {user : Address}
 (hi : ∀ u, activeReceiptBasis s u ≤ (s.readMap 101 u).val)
 (hc : activeReceiptBasis s s.sender = 0) (hne : user ≠ s.sender)
 (hb : (s.readMap 101 user).val + amount.val < Core.Uint256.modulus) :
 ∀ u, activeReceiptBasis (instantRequestState s amount user) u ≤ ((instantRequestState s amount user).readMap 101 u).val := by
 have h210 : (s.readMap 210 user).val ≤ activeReceiptBasis s user := by unfold activeReceiptBasis; omega
 have h210b : (s.readMap 210 user).val + amount.val < Core.Uint256.modulus := by have hh := hi user; omega
 intro u
 rw [instant_basis_post s amount user u h210b,instant_balance_post s amount user u hne]
 by_cases hu : u = user
 · subst u
   simp only [if_true,Core.Uint256.addNoWrap hb]
   have hh := hi user
   omega
 · rw [if_neg hu]
   by_cases hcu : u = s.sender
   · subst u
     simp only [if_neg hu,if_pos rfl,hc]
     exact Nat.zero_le _
   · simpa only [if_neg hu,if_neg hcu] using hi u

theorem instant_success_preserves_no_orphans {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {user : Address} {s t : ContractState} {v : Unit}
 (ht : ActiveTokenConsistency s 101 103)
 (hi : ∀ u, activeReceiptBasis s u ≤ (s.readMap 101 u).val)
 (hc : activeReceiptBasis s s.sender = 0) (hne : user ≠ s.sender)
 (h : IdleCreditVault.requestInstantWithdraw ctx amount user s = .success v t) :
 ∀ u, activeReceiptBasis t u ≤ (t.readMap 101 u).val := by
 have hb := instant_recipient_noWrap ht hne h
 have hs := Steps.requestInstantWithdraw_success ctx amount user (run_success_iff.mpr h)
 rw [hs]
 simpa [activeReceiptBasis,ContractState.readMap,ContractState.storageMap,
  ContractState.readMapChain,ContractState.storageMapChain] using instant_state_preserves_no_orphans hi hc hne hb

theorem initialized_eq_of_flag (s : ContractState) (hi : s.readSlot 231 ≠ 0) : requestInitializedState s = s := by
 simp [requestInitializedState,hi]

theorem instant_slots_post (s : ContractState) (amount : Uint256) (user : Address)
 (hi : s.readSlot 231 ≠ 0) (n : Nat) (hn : n ≠ 212) :
 (instantRequestState s amount user).readSlot n = s.readSlot n := by
 simp [instantRequestState,initialized_eq_of_flag s hi,ContractState.readSlot,ContractState.storage,
  ContractState.writeSlot,ContractState.writeMap,ContractState.writeMapChain,ContractState.writeMapUint,mapState,hn]


theorem strategy_requestInstantWithdraw_preserves_CandidateInvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {user : Address} {v : Unit}
 (hi : CandidateInvD s) (hneUser : user ≠ s.thisAddress)
 (h : IdleCreditVault.requestInstantWithdraw ctx amount user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 have hf := ((strategy_requestInstantWithdraw_protected ctx amount user) a v t trivial h).1
 have hw : ClaimCore.OwnWorld a t := ⟨fun c n => hf.keys _ trivial,fun c k => hf.keys _ trivial⟩
 have ha : Steps.AddrKeep a t := by
   refine ⟨hf.this_eq,hf.sender_eq,?_⟩
   intro k hk
   cases k <;> simp [Steps.IsAddrKey] at hk
   all_goals exact hf.keys _ trivial
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hs (n : Nat) : out.readSlot n = s.readSlot n := ClaimCore.exitHop_slot s t _ _ hne hw n
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 have hps (n : Nat) : out.storageWords (.contractSlot (strategyOf s).toNat n) = t.storageWords (.slot n) := ClaimCore.exitHop_contractSlot_callee s t _ _ hne n
 have has : a.sender = s.thisAddress := rfl
 have hflag : a.readSlot 231 ≠ 0 := by
   change a.storageWords (.slot 231) ≠ 0
   rw [ClaimCore.enterHop_slot]
   exact hi.1.initialized
 have hj := Steps.requestInstantWithdraw_success ctx amount user (run_success_iff.mpr h)
 have hjsw (k : StorageKey) : t.storageWords k = (instantRequestState a amount user).storageWords k := by rw [hj]
 have hslots (n : Nat) (hn : n ≠ 212) : t.readSlot n = a.readSlot n := by
   change t.storageWords (.slot n) = _
   rw [hjsw]
   exact instant_slots_post a amount user hflag n hn
 have hsp (n : Nat) (hn : n ≠ 212) : out.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) := by
   rw [hps,← ClaimCore.enterHop_slot s _ _ n]
   exact hslots n hn
 have hapr (u : Address) (o : Nat) : out.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) = s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) := by
   rw [hpk _ rfl, Steps.requestInstantWithdraw_frame ctx amount user (run_success_iff.mpr h) _ (by simp [Steps.InstantRequestWrites]),hek _ rfl]
 have hpre (u : Address) : activeReceiptBasis a u = receiptShareBasis s u := by
   unfold activeReceiptBasis receiptShareBasis
   dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hek _ rfl,hek _ rfl,hek _ rfl,hek _ rfl,hek _ rfl]
 have hpost (u : Address) : receiptShareBasis out u = activeReceiptBasis t u := by
   unfold receiptShareBasis activeReceiptBasis
   rw [hst]
   dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hpk _ rfl,hpk _ rfl,hpk _ rfl,hpk _ rfl,hpk _ rfl]
 have hpreN : ∀ u, activeReceiptBasis a u ≤ (a.readMap 101 u).val := by
   intro u
   rw [hpre]
   change receiptShareBasis s u ≤ (a.storageWords (.map 101 u)).val
   rw [hek _ rfl]
   exact hi.2.no_orphans u
 have hpreC : activeReceiptBasis a a.sender = 0 := by
   rw [has,hpre]
   exact hi.2.cdo_no_receipts
 have hNo := instant_success_preserves_no_orphans (s := a) (t := t) (tokenConsistency_enterHop hi.1.strategy) hpreN hpreC (by simpa only [has] using hneUser) h
 have hAcct : ActiveInstantAccounting a := by
   intro e
   unfold activeInstantBucket
   dsimp only [ContractState.readMapUint,ContractState.storageMapUint,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hek _ rfl]
   simp_rw [hek (.mapChain 228 _ 0) rfl]
   exact hi.2.instant_epochs e
 have hAcctPost := instant_success_preserves_accounting hAcct h
 have hCpre : ActiveCdoNoReceipts a s.thisAddress := by
   simpa only [ActiveCdoNoReceipts,activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,has] using hpreC
 have hCpost := strategy_requestInstantWithdraw_preserves_ActiveCdoNoReceipts hCpre hneUser h
 have hsupply (tr : Address) (htr : s.thisAddress ≠ tr) : Price1Proof.supplyOf out tr = Price1Proof.supplyOf s tr := by
   simp only [Price1Proof.supplyOf,hao.this_eq,if_neg htr,Tokens.IdleCDOTranche._totalSupply]
   by_cases ht : tr.toNat = (strategyOf s).toNat
   · rw [ht,hsp 2 (by decide +kernel)]
   · exact ClaimCore.exitHop_contractSlot_other s t _ _ hne hw tr.toNat (Steps.natne htr.symm) ht 2
 refine ⟨strategy_requestInstantWithdraw_preserves_DeployState hi.1 h,⟨?_,?_⟩⟩
 · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
   · unfold EmptyOrCheckpoint Checkpoint
     rw [haa,hsupply _ hi.1.deployment.cdo.ne_aa,hs,hs]
     exact hi.2.aa
   · unfold EmptyOrCheckpoint Checkpoint
     rw [hbb,hsupply _ hi.1.deployment.cdo.ne_bb,hs,hs]
     exact hi.2.bb
   · unfold FeeBound
     rw [hs]
     exact hi.2.fee
   · change (out.storageWords (.contractSlot (strategyOf out).toNat 218)).val =
       ∑ x : Fin (2^160), (if out.storageWords (.scoped (strategyOf out).toNat (.mapChain 219 [(Core.Address.ofNat x.val).toNat] 1)) = out.storageWords (.contractSlot (strategyOf out).toNat 216)
         then (out.storageWords (.scoped (strategyOf out).toNat (.mapChain 219 [(Core.Address.ofNat x.val).toNat] 0))).val else 0)
     simp_rw [hst,hapr,hsp 218 (by decide +kernel),hsp 216 (by decide +kernel)]
     exact hi.2.apr0
   · intro u
     rw [hpost,hst,hpk _ rfl]
     exact hNo u
   · intro e
     change (out.storageWords (.scoped (strategyOf out).toNat (.mapUint 229 e))).val =
       ∑ u : Fin (2^160), (out.storageWords (.scoped (strategyOf out).toNat (.mapChain 228 [(Core.Address.ofNat u.val).toNat,e.val] 0))).val
     simp only [hst]
     rw [hpk (.mapUint 229 e) rfl]
     simp_rw [hpk (.mapChain 228 _ 0) rfl]
     exact hAcctPost e
   · unfold ReserveBound
     rw [hst,htok,hsp _ (by decide +kernel),ClaimCore.exitHop_scoped_other s t _ _ hne hw (tokenOf s).toNat (Steps.natne hi.1.deployment.cdo.ne_tok.symm) (Steps.natne hi.1.deployment.cdo.strat_ne_tok.symm)]
     exact hi.2.reserve
 · unfold CdoNoReceipts
   rw [hao.this_eq,hpost]
   simpa only [ActiveCdoNoReceipts,activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain] using hCpost

end ParetoCreditVault.Audit.Verity.Source.Invariant.InstantRequestClosure

/- A future APR0 stamp is admitted by CandidateInvD, but new principal then fails
the open-bucket equality. This is a candidate-domain obstruction. Solidity
only stamps the current epoch or zero; the stamp-range exclusion is proved below. -/
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps Steps.Witness
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.FutureAprRequestCE
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
open scoped BigOperators

def before : ContractState :=
 let s := AprPrepareCE.before.writeSlot IdleCDOEpochVariant.epochEndDate.slot 1000
 let s := s.writeContractSlot strat.toNat 218 0
 Links.writeKey s (.scoped strat.toNat (.mapChain 219 [user.toNat] 1)) 1

def result := (IdleCreditVault.requestWithdraw ctx 1 user 1).run (before.enterHop cdo strat)
def activeAfter := match result with | .success _ t => t | .revert _ t => t
def after := before.exitHop activeAfter cdo strat

theorem succeeds : okB result = true := by decide +kernel

theorem strategy_words (k : StorageKey) (hk : k ≠ .mapChain 219 [user.toNat] 1) :
 before.storageWords (.scoped strat.toNat k) = AprPrepareCE.before.storageWords (.scoped strat.toNat k) := by
 have hs : strat.toNat = 3 := by decide +kernel
 simp [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,hs,hk]

theorem strategy_slots (n : Nat) (hn : n ≠ 218) :
 before.storageWords (.contractSlot strat.toNat n) = AprPrepareCE.before.storageWords (.contractSlot strat.toNat n) := by
 have hs : strat.toNat = 3 := by decide +kernel
 simp [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,hs,hn,ne_comm]

theorem underlying_words (k : StorageKey) :
 before.storageWords (.scoped tok.toNat k) = AprPrepareCE.before.storageWords (.scoped tok.toNat k) := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 simp [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,hs,ht]

theorem before_deploy : DeployState before := by
 refine ⟨?_,?_,?_,?_,?_⟩
 · constructor
   · constructor <;> decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
 · have ht : tokenOf before = tok := by decide +kernel
   have ho : tokenOf AprPrepareCE.before = tok := by decide +kernel
   rw [ht]
   constructor
   · have hh : before.storageWords (.contractSlot tok.toNat 2) = AprPrepareCE.before.storageWords (.contractSlot tok.toNat 2) := by decide +kernel
     simpa only [Tokens.ERC20._balances,Tokens.ERC20._totalSupply,underlying_words,ho,hh] using AprPrepareCE.before_deploy.underlying.balances_le_supply
   · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
 · have ht : strategyOf before = strat := by decide +kernel
   have ho : strategyOf AprPrepareCE.before = strat := by decide +kernel
   rw [ht]
   constructor
   · have hb (u : Address) := strategy_words (.map 101 u) (by simp)
     have hp := strategy_slots 103 (by decide +kernel)
     simpa only [ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply,hb,hp,ho] using AprPrepareCE.before_deploy.strategy.balances_le_supply
   · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
 · unfold RecoveryInitialized; decide +kernel
 · constructor <;> decide +kernel

theorem before_principal (u : Address) :
 before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = if u = user then 200 else 0 := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 have hc : cdo.toNat = 7 := by decide +kernel
 have ha : aa.toNat = 1 := by decide +kernel
 have hb : bb.toNat = 2 := by decide +kernel
 have hu : u.toNat = user.toNat ↔ u = user := ⟨Core.Address.toNat_injective _ _,fun h => congrArg Core.Address.toNat h⟩
 simp [before,AprPrepareCE.before,LegacyReset.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
   Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
   ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,hs,ht,hc,ha,hb,hu]

theorem before_open_zero (u : Address) : openAPR0Principal before u = 0 := by
 have hn : strategyOf before = strat := by decide +kernel
 unfold openAPR0Principal
 rw [hn,before_principal]
 by_cases hu : u = user
 · subst u; decide +kernel
 · simp [hu]

theorem basis_same (u : Address) : receiptShareBasis before u = receiptShareBasis AprPrepareCE.before u := by
 have hn : strategyOf before = strat := by decide +kernel
 have ho : strategyOf AprPrepareCE.before = strat := by decide +kernel
 unfold receiptShareBasis
 rw [hn,ho,strategy_words _ (by simp),strategy_words _ (by simp),strategy_words _ (by simp),strategy_words _ (by simp),strategy_words _ (by simp)]

theorem before_inv : CandidateInv' before := by
 have hn : strategyOf before = strat := by decide +kernel
 have ho : strategyOf AprPrepareCE.before = strat := by decide +kernel
 refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
 · right; unfold Checkpoint; decide +kernel
 · left; decide +kernel
 · unfold FeeBound; decide +kernel
 · unfold OpenAPR0Accounting
   simp_rw [before_open_zero]
   simp only [Finset.sum_const_zero]
   decide +kernel
 · intro u
   rw [basis_same,hn,strategy_words _ (by simp)]
   simpa only [ho] using AprPrepareCE.before_inv.no_orphans u
 · intro e
   unfold instantEpochBucket instantReceipt
   rw [hn,strategy_words _ (by simp)]
   simp_rw [strategy_words (.mapChain 228 _ 0) (by simp)]
   exact AprPrepareCE.before_inv.instant_epochs e
 · unfold ReserveBound; decide +kernel
 · unfold CdoNoReceipts
   have hc : before.thisAddress = AprPrepareCE.before.thisAddress := by decide +kernel
   rw [hc,basis_same]
   exact AprPrepareCE.before_inv.cdo_no_receipts

theorem before_CandidateInvD : CandidateInvD before := ⟨before_deploy,before_inv⟩
attribute [local irreducible] after activeAfter

theorem actual_success : ∃ v, IdleCreditVault.requestWithdraw ctx 1 user 1
 (before.enterHop before.thisAddress (strategyOf before)) = .success v activeAfter := by
 obtain ⟨v,t,h⟩ := ok_of_okB succeeds
 have hc : before.thisAddress = cdo := by decide +kernel
 have hs : strategyOf before = strat := by decide +kernel
 have ht : activeAfter = t := by simp [activeAfter,h]
 exact ⟨v,by simpa only [hc,hs,ht] using run_success_iff.mp h⟩

theorem user_open_zero : openAPR0Principal after user = 0 := by decide +kernel
theorem aggregate : after.storageWords (.contractSlot strat.toNat 218) = 1 := by decide +kernel

theorem principal_other_zero (u : Address) (hu : u ≠ user) :
 after.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
 obtain ⟨v,h⟩ := actual_success
 have hc : before.thisAddress = cdo := by decide +kernel
 have hs : strategyOf before = strat := by decide +kernel
 rw [hc,hs] at h
 have hne : cdo.toNat ≠ strat.toNat := by decide +kernel
 have hun : u.toNat ≠ user.toNat := fun he => hu (Core.Address.toNat_injective _ _ he)
 have hf := Steps.strategy_requestWithdraw_frame (Steps.pareto_refines cdo strat tok) 1 user 1
   (by rfl : (before.enterHop cdo strat).sender = cdo) (by decide +kernel : (before.enterHop cdo strat).thisAddress ≠ cdo)
   (run_success_iff.mpr h) (.mapChain 219 [u.toNat] 0) (by simp [Steps.StrategyRequestWrites,hun])
 rw [show after = before.exitHop activeAfter cdo strat from by unfold after; rfl,
   ClaimCore.exitHop_scoped_callee before activeAfter cdo strat hne _ rfl,hf,
   ClaimCore.enterHop_plainNonSlot before cdo strat _ rfl,before_principal]
 simp [hu]

theorem open_principal_zero (u : Address) : openAPR0Principal after u = 0 := by
 by_cases hu : u = user
 · subst u; exact user_open_zero
 · have hn : strategyOf after = strat := by decide +kernel
   unfold openAPR0Principal
   rw [hn,principal_other_zero u hu]
   split <;> rfl

theorem after_not_apr0 : ¬ OpenAPR0Accounting after := by
 intro h
 have hn : strategyOf after = strat := by decide +kernel
 simp only [OpenAPR0Accounting,hn,IdleCreditVault.apr0TotalPrincipal] at h
 simp_rw [open_principal_zero] at h
 rw [aggregate] at h
 simp at h

theorem after_deploy : DeployState after := by
 obtain ⟨v,h⟩ := actual_success
 have hd := strategy_requestWithdraw_preserves_DeployState before_deploy h
 have hc : before.thisAddress = cdo := by decide +kernel
 have hs : strategyOf before = strat := by decide +kernel
 simpa only [after,hc,hs] using hd

end ParetoCreditVault.Audit.Verity.Source.Invariant.FutureAprRequestCE

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CollectionClosure
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem xfer_receiver_increases (m : Address → Uint256) (src dst : Address) (amount : Uint256)
 (supply : Nat) (hi : (∑ u : Fin (2^160), (m (Core.Address.ofNat u.val)).val) ≤ supply)
 (hS : supply < Core.Uint256.modulus) (hb : amount.val ≤ (m src).val) (hd : src ≠ dst) :
 (ClaimCore.xferMap m src dst amount dst).val = (m dst).val + amount.val := by
 let f : Fin (2^160) → Nat := fun u => (m (Core.Address.ofNat u.val)).val
 let debited := Function.update f (addressIndex src) (f (addressIndex src) - amount.val)
 have hb' : amount.val ≤ f (addressIndex src) := by simpa [f,address_of_index] using hb
 have hs := balanceSum_update_delta f (addressIndex src) (f (addressIndex src)-amount.val)
 have hsum : (∑ u, debited u)+amount.val = ∑ u,f u := by
   dsimp only [debited]
   omega
 have hidx : addressIndex dst ≠ addressIndex src := by
   intro he
   have ha := congrArg (fun i : Fin (2^160) => Core.Address.ofNat i.val) he
   exact hd (by simpa only [address_of_index] using ha.symm)
 have hdst := Finset.single_le_sum (s := Finset.univ) (f := debited)
   (fun _ _ => Nat.zero_le _) (Finset.mem_univ (addressIndex dst))
 have hv : debited (addressIndex dst) = (m dst).val := by
   simp [debited,f,Function.update_of_ne hidx,address_of_index]
 rw [hv] at hdst
 have hw : (m dst).val+amount.val < Core.Uint256.modulus := by
   change (∑ u,f u) ≤ supply at hi
   omega
 simp only [ClaimCore.xferMap,if_pos rfl,if_neg hd.symm]
 exact Core.Uint256.addNoWrap hw

/-- A component composition lemma for token inflows which frame strategy
receipt accounting, caller slots and physical tranche supplies. -/
theorem CandidateInvD_of_inflow_frame {s t : ContractState} (hi : CandidateInvD s) (hd : DeployState t)
 (hc : t.thisAddress = s.thisAddress)
 (hst : strategyOf t = strategyOf s) (htok : tokenOf t = tokenOf s)
 (haa : aaOf t = aaOf s) (hbb : bbOf t = bbOf s)
 (hslots : ∀ n, t.readSlot n = s.readSlot n)
 (hsupply : ∀ tr, Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr)
 (hss : ∀ n, n ≠ 211 → n ≠ 212 → t.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n))
 (hsm : ∀ k, k.isPlainNonSlot = true → (∀ e, k ≠ .mapUint 230 e) → t.storageWords (.scoped (strategyOf s).toNat k) = s.storageWords (.scoped (strategyOf s).toNat k))
 (hbal : (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
   (t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val) : CandidateInvD t := by
 have hmc (n : Nat) (ks : List Nat) (o : Nat) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) =
     s.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) :=
   hsm _ rfl (by intro e; simp)
 have hb (u : Address) : receiptShareBasis t u = receiptShareBasis s u := by
   unfold receiptShareBasis
   rw [hst,hsm _ rfl (by intro e; simp),hsm _ rfl (by intro e; simp),hsm _ rfl (by intro e; simp),hsm _ rfl (by intro e; simp),hsm _ rfl (by intro e; simp)]
 refine ⟨hd,⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩⟩
 · unfold EmptyOrCheckpoint Checkpoint
   rw [haa,hsupply,hslots,hslots]
   exact hi.2.aa
 · unfold EmptyOrCheckpoint Checkpoint
   rw [hbb,hsupply,hslots,hslots]
   exact hi.2.bb
 · unfold FeeBound
   rw [hslots]
   exact hi.2.fee
 · change (t.storageWords (.contractSlot (strategyOf t).toNat 218)).val =
     ∑ x : Fin (2^160), (if t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [(Core.Address.ofNat x.val).toNat] 1)) = t.storageWords (.contractSlot (strategyOf t).toNat 216)
       then (t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [(Core.Address.ofNat x.val).toNat] 0))).val else 0)
   simp_rw [hst,hmc,hss 218 (by decide +kernel) (by decide +kernel),hss 216 (by decide +kernel) (by decide +kernel)]
   exact hi.2.apr0
 · intro u
   rw [hb,hst,hsm _ rfl (by intro e; simp)]
   exact hi.2.no_orphans u
 · intro e
   unfold instantEpochBucket instantReceipt
   simp only [hst]
   rw [hsm _ rfl (by intro e; simp)]
   simp_rw [hmc]
   exact hi.2.instant_epochs e
 · unfold ReserveBound
   simp only [IdleCreditVault.defaultRecoveryReserve,Tokens.ERC20._balances]
   rw [hst,htok,hss 222 (by decide +kernel) (by decide +kernel)]
   exact Nat.le_trans hi.2.reserve hbal
 · unfold CdoNoReceipts
   rw [hc,hb]
   exact hi.2.cdo_no_receipts
theorem instant_collect_transfer {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {amount : Uint256} {v : Unit} (hz : amount ≠ 0)
 (hne : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
 (h : IdleCreditVault.collectInstantWithdrawFunds ctx amount s = .success v t) :
 ∃ b : ContractState, b = s.writeSlot 212 (s.readSlot 212 - amount) ∧
 amount ≤ ClaimCore.ubal b (b.readAddrSlot 204) (b.readAddrSlot 205) ∧
 ClaimCore.TokenHop b t (b.readAddrSlot 204)
   (ClaimCore.xferMap (ClaimCore.ubal b (b.readAddrSlot 204)) (b.readAddrSlot 205) b.thisAddress amount)
   (fun a d => if a = b.readAddrSlot 205 ∧ d = b.thisAddress ∧ ClaimCore.uallow b (b.readAddrSlot 204) (b.readAddrSlot 205) b.thisAddress ≠ Tokens.ERC20.MAX_UINT256
     then EVM.Uint256.sub (ClaimCore.uallow b (b.readAddrSlot 204) (b.readAddrSlot 205) b.thisAddress) amount
     else ClaimCore.uallow b (b.readAddrSlot 204) a d) := by
 simp only [IdleCreditVault.collectInstantWithdrawFunds,bind_assoc_c,pure_bind_c] at h
 peel auth e0 hAuth
 obtain ⟨rfl,_⟩ := request_onlyCDO_state hAuth
 simp only [hz,beq_iff_eq,if_false] at h
 peel pending e1 hPending
 obtain ⟨rfl,rfl⟩ := getStorage_inv hPending
 peel next e2 hSub
 obtain ⟨hs,rfl⟩ := subU_success.mp hSub
 obtain rfl := request_sub_value hs
 peel ignored e3 hWrite
 obtain rfl := setStorage_inv hWrite
 peel tok e4 hTok
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hTok
 peel cdo e5 hCdo
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hCdo
 peel self e6 hSelf
 obtain ⟨rfl,rfl⟩ := contractAddress_inv hSelf
 have ht := ClaimCore.safeTransferFrom_spec (by
   simpa [IdleCreditVault.pendingInstantWithdraws,IdleCreditVault.underlyingToken,
     ContractState.readAddrSlot,ContractState.storageAddr,ContractState.writeSlot] using hne) h
 refine ⟨_,rfl,ht.1,ht.2.2.2.2⟩
theorem exitHop_slot_of_caller_frame (s t : ContractState) (A B : Address)
 (hne : A.toNat ≠ B.toNat)
 (hc : ∀ n, t.storageWords (.contractSlot A.toNat n) = (s.enterHop A B).storageWords (.contractSlot A.toNat n))
 (n : Nat) : (s.exitHop t A B).readSlot n = s.readSlot n := by
 have hh := hc n
 change (s.exitHop t A B).storageWords (.slot n) = s.storageWords (.slot n)
 simp only [ContractState.exitHop,ContractState.switchSlotWorld,ContractState.withStorageWords] at hh ⊢
 rw [hh]
 simp [ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,hne]

theorem exitHop_scoped_third (s t : ContractState) (A B : Address) (c : Nat)
 (hA : c ≠ A.toNat) (hB : c ≠ B.toNat) (k : StorageKey) :
 (s.exitHop t A B).storageWords (.scoped c k) = t.storageWords (.scoped c k) := by
 simp [ContractState.exitHop,ContractState.switchSlotWorld,ContractState.withStorageWords,hA,hB]

theorem exitHop_contractSlot_third (s t : ContractState) (A B : Address) (c : Nat)
 (hA : c ≠ A.toNat) (hB : c ≠ B.toNat) (n : Nat) :
 (s.exitHop t A B).storageWords (.contractSlot c n) = t.storageWords (.contractSlot c n) := by
 simp [ContractState.exitHop,ContractState.switchSlotWorld,ContractState.withStorageWords,hA,hB]

theorem instant_collection_frames {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {amount : Uint256} {v : Unit} (hi : CandidateInvD s) (hz : amount ≠ 0)
 (h : IdleCreditVault.collectInstantWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 ∃ b : ContractState, b = (s.enterHop s.thisAddress (strategyOf s)).writeSlot 212
     ((s.enterHop s.thisAddress (strategyOf s)).readSlot 212-amount) ∧
 Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s)) t ∧
 (∀ n, n ≠ 212 → t.readSlot n = (s.enterHop s.thisAddress (strategyOf s)).readSlot n) ∧
 (∀ k, k.isPlainNonSlot = true → t.storageWords k = (s.enterHop s.thisAddress (strategyOf s)).storageWords k) ∧
 (∀ n, t.storageWords (.contractSlot s.thisAddress.toNat n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot s.thisAddress.toNat n)) ∧
 (∀ c n, c ≠ (strategyOf s).toNat → t.storageWords (.contractSlot c n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot c n)) ∧
 (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
   (t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 have wi := strategyTokenState_enter hi.1
 have hn : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 obtain ⟨b,hbase,hamount,hf⟩ := instant_collect_transfer hz hn h
 have hbs (n : Nat) (h212 : n ≠ 212) : b.readSlot n = a.readSlot n := by
   rw [hbase]
   simp [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,h212]
 have hbm (k : StorageKey) (hk : k.isPlainNonSlot = true) : b.storageWords k = a.storageWords k := by
   rw [hbase]
   have hh : k ≠ .slot 212 := by intro he; subst k; cases hk
   simp [ContractState.writeSlot,hh]
 have hbc (c n : Nat) : b.storageWords (.contractSlot c n) = a.storageWords (.contractSlot c n) := by
   rw [hbase]; simp [ContractState.writeSlot]
 have hbk (c : Nat) (k : StorageKey) : b.storageWords (.scoped c k) = a.storageWords (.scoped c k) := by
   rw [hbase]; simp [ContractState.writeSlot]
 have hbt : b.thisAddress = strategyOf s := by rw [hbase]; exact wi.this_eq
 have hba (n : Nat) : b.readAddrSlot n = a.readAddrSlot n := by
   rw [hbase]; simp [ContractState.readAddrSlot,ContractState.storageAddr,ContractState.writeSlot]
 have htok : b.readAddrSlot 204 = tokenOf s := (hba 204).trans wi.underlying_eq
 have hcdo : b.readAddrSlot 205 = s.thisAddress := (hba 205).trans wi.cdo_eq
 have hbkeep : Steps.AddrKeep a b := by
   refine ⟨?_,?_,?_⟩
   · rw [hbase]; rfl
   · rw [hbase]; rfl
   · intro k hk
     rw [hbase]
     cases k <;> simp [Steps.IsAddrKey] at hk
     all_goals simp [ContractState.writeSlot]
 have htkeep := hbkeep.trans (tokenHop_addrKeep hf)
 have hu : TokenConsistency b (tokenOf s) 0 2 := by
   constructor
   · simpa only [hbc,hbk,wi.underlying_eq] using wi.underlying.balances_le_supply
   · exact (b.storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
 have hab : amount.val ≤ (ClaimCore.ubal b (tokenOf s) s.thisAddress).val := by
   simpa only [htok,hcdo,Core.Uint256.le_def] using hamount
 have hp := xfer_receiver_increases (ClaimCore.ubal b (tokenOf s)) s.thisAddress (strategyOf s)
   amount (b.storageWords (.contractSlot (tokenOf s).toNat 2)).val hu.balances_le_supply
   hu.supply_lt_word hab hi.1.deployment.cdo.ne_strat
 refine ⟨b,hbase,htkeep,?_,?_,?_,?_,?_⟩
 · intro n hh
   change t.storageWords (.slot n) = _
   rw [hf.hslot]
   exact hbs n hh
 · intro k hk
   rw [hf.hplain k hk,hbm k hk]
 · intro n
   rw [hf.hoc _ _ (by rw [hbt]; exact Steps.natne hi.1.deployment.cdo.ne_strat)
     (by rw [htok]; exact Steps.natne hi.1.deployment.cdo.ne_tok),hbc]
 · intro c n hc
   by_cases he : c = (tokenOf s).toNat
   · rw [he,← htok,hf.htc,hbc]
   · rw [hf.hoc _ _ (by simpa only [hbt] using hc) (by simpa only [htok] using he),hbc]
 · have he := hf.hbal (strategyOf s)
   rw [htok,hcdo,hbt] at he
   change _ ≤ (ClaimCore.ubal t (tokenOf s) (strategyOf s)).val
   rw [he,hp]
   have hold : ClaimCore.ubal b (tokenOf s) (strategyOf s) = s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s))) := by
     unfold ClaimCore.ubal
     rw [hbk]
     simp [a,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
       hi.1.deployment.cdo.ne_tok.symm,hi.1.deployment.cdo.strat_ne_tok.symm,StorageKey.isPlainNonSlot]
   rw [hold]
   omega
theorem CandidateInvD_of_collection_effect {s t : ContractState} (hi : CandidateInvD s)
 (hd : DeployState (s.exitHop t s.thisAddress (strategyOf s)))
 (ha : Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s)) t)
 (hs : ∀ n,n ≠ 211 → n ≠ 212 → t.readSlot n = (s.enterHop s.thisAddress (strategyOf s)).readSlot n)
 (hm : ∀ k,k.isPlainNonSlot = true → (∀ e,k ≠ .mapUint 230 e) → t.storageWords k = (s.enterHop s.thisAddress (strategyOf s)).storageWords k)
 (hc : ∀ n,t.storageWords (.contractSlot s.thisAddress.toNat n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot s.thisAddress.toNat n))
 (hother : ∀ c n,c ≠ (strategyOf s).toNat → t.storageWords (.contractSlot c n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot c n))
 (hbal : (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
     (t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val) :
 CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hslots (n : Nat) : out.readSlot n = s.readSlot n := exitHop_slot_of_caller_frame s t _ _ hne hc n
 have hss (n : Nat) (h211 : n ≠ 211) (hn : n ≠ 212) :
   out.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) := by
   rw [ClaimCore.exitHop_contractSlot_callee s t _ _ hne n,← ClaimCore.enterHop_slot s _ _ n]
   exact hs n h211 hn
 have hsm (k : StorageKey) (hk : k.isPlainNonSlot = true) (h230 : ∀ e,k ≠ .mapUint 230 e) :
   out.storageWords (.scoped (strategyOf s).toNat k) = s.storageWords (.scoped (strategyOf s).toNat k) := by
   rw [ClaimCore.exitHop_scoped_callee s t _ _ hne k hk,hm k hk h230,ClaimCore.enterHop_plainNonSlot s _ _ k hk]
 have hsupply (tr : Address) : Price1Proof.supplyOf out tr = Price1Proof.supplyOf s tr := by
   simp only [Price1Proof.supplyOf,hao.this_eq,Tokens.IdleCDOTranche._totalSupply]
   by_cases hct : s.thisAddress = tr
   · subst tr
     simp only [if_pos rfl]
     exact hslots 2
   · rw [if_neg hct,if_neg hct]
     by_cases htr : tr.toNat = (strategyOf s).toNat
     · rw [htr,hss 2 (by decide +kernel) (by decide +kernel)]
     · rw [exitHop_contractSlot_third s t _ _ tr.toNat (Steps.natne (Ne.symm hct)) htr 2,hother _ _ htr]
       simp [ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
         Steps.natne (Ne.symm hct),htr]
 have hback : (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
   (out.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val := by
   rw [exitHop_scoped_third s t _ _ (tokenOf s).toNat (Steps.natne hi.1.deployment.cdo.ne_tok.symm)
     (Steps.natne hi.1.deployment.cdo.strat_ne_tok.symm)]
   exact hbal
 exact CandidateInvD_of_inflow_frame hi hd
   hao.this_eq hst htok haa hbb hslots hsupply hss hsm hback
theorem strategy_collectInstantWithdrawFunds_preserves_CandidateInvD_nonzero {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit}
 (hi : CandidateInvD s) (hz : amount ≠ 0)
 (h : IdleCreditVault.collectInstantWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 obtain ⟨b,hb,ha,hs,hm,hc,hother,hbal⟩ := instant_collection_frames hi hz h
 exact CandidateInvD_of_collection_effect hi (strategy_collectInstantWithdrawFunds_preserves_DeployState hi.1 h)
   ha (fun n _ hn => hs n hn) (fun k hk _ => hm k hk) hc hother hbal

theorem instant_collect_zero {s t : ContractState} {ctx : Contracts.ExecutableCallContext} {v : Unit}
 (h : IdleCreditVault.collectInstantWithdrawFunds ctx 0 s = .success v t) : t = s := by
 simp only [IdleCreditVault.collectInstantWithdrawFunds,bind_assoc_c,pure_bind_c] at h
 peel auth e0 hAuth
 obtain ⟨rfl,_⟩ := request_onlyCDO_state hAuth
 simp only [beq_self_eq_true,if_true] at h
 obtain ⟨_,rfl⟩ := pure_success.mp h
 rfl

theorem strategy_collectInstantWithdrawFunds_preserves_CandidateInvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit}
 (hi : CandidateInvD s)
 (h : IdleCreditVault.collectInstantWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 by_cases hz : amount = 0
 · subst amount
   rw [instant_collect_zero h]
   apply CandidateInvD_of_collection_effect hi
   · simpa only [instant_collect_zero h] using strategy_collectInstantWithdrawFunds_preserves_DeployState hi.1 h
   · exact Steps.AddrKeep.refl _
   · intro n _ _; rfl
   · intro k _ _; rfl
   · intro n; rfl
   · intro c n _; rfl
   · simp [ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
       hi.1.deployment.cdo.ne_tok.symm,hi.1.deployment.cdo.strat_ne_tok.symm,StorageKey.isPlainNonSlot]
 · exact strategy_collectInstantWithdrawFunds_preserves_CandidateInvD_nonzero hi hz h
theorem tokenHop_zero (s : ContractState) (tok src dst : Address) :
 ClaimCore.TokenHop s s tok (ClaimCore.xferMap (ClaimCore.ubal s tok) src dst 0)
   (fun a d => if a = src ∧ d = s.thisAddress ∧ ClaimCore.uallow s tok src s.thisAddress ≠ Tokens.ERC20.MAX_UINT256
     then EVM.Uint256.sub (ClaimCore.uallow s tok src s.thisAddress) 0 else ClaimCore.uallow s tok a d) := by
 have hsub : ∀ x : Uint256,EVM.Uint256.sub x 0 = x := fun x => Core.Uint256.sub_zero x
 have hadd : ∀ x : Uint256,EVM.Uint256.add x 0 = x := fun x => Core.Uint256.add_zero x
 refine ⟨fun _ => rfl,fun _ _ => rfl,rfl,rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,
   fun _ => rfl,fun _ _ _ => rfl,?_,?_⟩
 · intro a
   simp only [ClaimCore.xferMap,hsub,hadd]
   split_ifs <;> simp_all
 · intro a d
   simp only [hsub]
   split_ifs <;> simp_all

theorem loss_collect_transfer_spec {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {amount : Uint256} (hne : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
 (h : Steps.lossCollectTransfer ctx amount s = .success () t) :
 amount ≤ ClaimCore.ubal s (s.readAddrSlot 204) (s.readAddrSlot 205) ∧
 ClaimCore.TokenHop s t (s.readAddrSlot 204)
   (ClaimCore.xferMap (ClaimCore.ubal s (s.readAddrSlot 204)) (s.readAddrSlot 205) s.thisAddress amount)
   (fun a d => if a = s.readAddrSlot 205 ∧ d = s.thisAddress ∧ ClaimCore.uallow s (s.readAddrSlot 204) (s.readAddrSlot 205) s.thisAddress ≠ Tokens.ERC20.MAX_UINT256
     then EVM.Uint256.sub (ClaimCore.uallow s (s.readAddrSlot 204) (s.readAddrSlot 205) s.thisAddress) amount
     else ClaimCore.uallow s (s.readAddrSlot 204) a d) := by
 by_cases hz : amount = 0
 · subst amount
   unfold Steps.lossCollectTransfer at h
   simp only [bne_self_eq_false,Bool.false_eq_true,if_false] at h
   obtain ⟨_,rfl⟩ := pure_success.mp h
   refine ⟨?_,tokenHop_zero _ _ _ _⟩
   change (0 : Uint256).val ≤ _
   exact Nat.zero_le _
 ·
   unfold Steps.lossCollectTransfer at h
   simp only [bne_iff_ne] at h
   rw [if_pos hz] at h
   peel tok e1 hTok
   obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hTok
   peel cdo e2 hCdo
   obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hCdo
   peel self e3 hSelf
   obtain ⟨rfl,rfl⟩ := contractAddress_inv hSelf
   have ht := ClaimCore.safeTransferFrom_spec hne h
   exact ⟨ht.1,ht.2.2.2.2⟩

theorem normal_collect_transfer {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {amount : Uint256} {v : Unit}
 (hne : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
 (h : IdleCreditVault.collectWithdrawFunds ctx amount s = .success v t) :
 ∃ b : ContractState,b = Steps.lossCollectBasisState s amount ∧
 amount ≤ ClaimCore.ubal b (b.readAddrSlot 204) (b.readAddrSlot 205) ∧
 ClaimCore.TokenHop b t (b.readAddrSlot 204)
   (ClaimCore.xferMap (ClaimCore.ubal b (b.readAddrSlot 204)) (b.readAddrSlot 205) b.thisAddress amount)
   (fun a d => if a = b.readAddrSlot 205 ∧ d = b.thisAddress ∧ ClaimCore.uallow b (b.readAddrSlot 204) (b.readAddrSlot 205) b.thisAddress ≠ Tokens.ERC20.MAX_UINT256
     then EVM.Uint256.sub (ClaimCore.uallow b (b.readAddrSlot 204) (b.readAddrSlot 205) b.thisAddress) amount
     else ClaimCore.uallow b (b.readAddrSlot 204) a d) := by
 cases v
 rw [Steps.lossCollect_cps_segments] at h
 peel auth s1 hAuth
 have he := Steps.stopEpoch_onlyCdo_state _ _ _ hAuth
 subst s1
 peel basis s2 hBasis
 obtain ⟨hb,hs2⟩ := getStorage_inv hBasis
 subst s2
 subst basis
 obtain ⟨b,hb,htransfer⟩ := Steps.lossCollectBasisCps_success h
 have hn : b.thisAddress.toNat ≠ (b.readAddrSlot 204).toNat := by
   rw [hb]
   simp only [Steps.lossCollectBasisState]
   split <;> simpa [Steps.lossRecoveryCommitState,ContractState.readAddrSlot,ContractState.storageAddr,
     ContractState.writeSlot,ContractState.writeMapUint] using hne
 have ht := loss_collect_transfer_spec hn htransfer
 exact ⟨b,hb,ht.1,ht.2⟩
theorem normal_collection_frames {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {amount : Uint256} {v : Unit} (hi : CandidateInvD s)
 (h : IdleCreditVault.collectWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 ∃ b : ContractState,b = Steps.lossCollectBasisState (s.enterHop s.thisAddress (strategyOf s)) amount ∧
 Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s)) t ∧
 (∀ n, n ≠ 211 → t.readSlot n = (s.enterHop s.thisAddress (strategyOf s)).readSlot n) ∧
 (∀ k, k.isPlainNonSlot = true → (∀ e,k ≠ .mapUint 230 e) → t.storageWords k = (s.enterHop s.thisAddress (strategyOf s)).storageWords k) ∧
 (∀ n, t.storageWords (.contractSlot s.thisAddress.toNat n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot s.thisAddress.toNat n)) ∧
 (∀ c n, c ≠ (strategyOf s).toNat → t.storageWords (.contractSlot c n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot c n)) ∧
 (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
   (t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 have wi := strategyTokenState_enter hi.1
 have hn : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 obtain ⟨b,hbase,hamount,hf⟩ := normal_collect_transfer hn h
 have hbs (n : Nat) (h211 : n ≠ 211) : b.readSlot n = a.readSlot n := by
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simp [Steps.lossRecoveryCommitState,IdleCreditVault.pendingWithdraws,
     ContractState.readSlot,ContractState.storage,ContractState.writeSlot,ContractState.writeMapUint,h211]
 have hbm (k : StorageKey) (hk : k.isPlainNonSlot = true) (h230 : ∀ e,k ≠ .mapUint 230 e) : b.storageWords k = a.storageWords k := by
   have hh : k ≠ .slot 211 := by intro he; subst k; cases hk
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simp [Steps.lossRecoveryCommitState,IdleCreditVault.pendingWithdraws,
     IdleCreditVault.lossRecoveryPriceByEpoch,ContractState.writeSlot,ContractState.writeMapUint,hh,h230]
 have hbc (c n : Nat) : b.storageWords (.contractSlot c n) = a.storageWords (.contractSlot c n) := by
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simp [Steps.lossRecoveryCommitState,ContractState.writeSlot,ContractState.writeMapUint]
 have hbk (c : Nat) (k : StorageKey) : b.storageWords (.scoped c k) = a.storageWords (.scoped c k) := by
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simp [Steps.lossRecoveryCommitState,ContractState.writeSlot,ContractState.writeMapUint]
 have hbt : b.thisAddress = strategyOf s := by
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simpa [Steps.lossRecoveryCommitState] using wi.this_eq
 have hba (n : Nat) : b.readAddrSlot n = a.readAddrSlot n := by
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simp [Steps.lossRecoveryCommitState,ContractState.readAddrSlot,ContractState.storageAddr,
     ContractState.writeSlot,ContractState.writeMapUint]
 have htok : b.readAddrSlot 204 = tokenOf s := (hba 204).trans wi.underlying_eq
 have hcdo : b.readAddrSlot 205 = s.thisAddress := (hba 205).trans wi.cdo_eq
 have hbkeep : Steps.AddrKeep a b := by
   refine ⟨?_,?_,?_⟩
   · rw [hbase]; dsimp only [Steps.lossCollectBasisState]; split <;> rfl
   · rw [hbase]; dsimp only [Steps.lossCollectBasisState]; split <;> rfl
   · intro k hk
     rw [hbase]
     cases k <;> simp [Steps.IsAddrKey] at hk
     all_goals dsimp only [Steps.lossCollectBasisState]
     all_goals split <;> simp [Steps.lossRecoveryCommitState,ContractState.writeSlot,ContractState.writeMapUint]
 have htkeep := hbkeep.trans (tokenHop_addrKeep hf)
 have hu : TokenConsistency b (tokenOf s) 0 2 := by
   constructor
   · simpa only [hbc,hbk,wi.underlying_eq] using wi.underlying.balances_le_supply
   · exact (b.storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
 have hab : amount.val ≤ (ClaimCore.ubal b (tokenOf s) s.thisAddress).val := by
   simpa only [htok,hcdo,Core.Uint256.le_def] using hamount
 have hp := xfer_receiver_increases (ClaimCore.ubal b (tokenOf s)) s.thisAddress (strategyOf s)
   amount (b.storageWords (.contractSlot (tokenOf s).toNat 2)).val hu.balances_le_supply
   hu.supply_lt_word hab hi.1.deployment.cdo.ne_strat
 refine ⟨b,hbase,htkeep,?_,?_,?_,?_,?_⟩
 · intro n hh
   change t.storageWords (.slot n) = _
   rw [hf.hslot]
   exact hbs n hh
 · intro k hk h230
   rw [hf.hplain k hk,hbm k hk h230]
 · intro n
   rw [hf.hoc _ _ (by rw [hbt]; exact Steps.natne hi.1.deployment.cdo.ne_strat)
     (by rw [htok]; exact Steps.natne hi.1.deployment.cdo.ne_tok),hbc]
 · intro c n hc
   by_cases he : c = (tokenOf s).toNat
   · rw [he,← htok,hf.htc,hbc]
   · rw [hf.hoc _ _ (by simpa only [hbt] using hc) (by simpa only [htok] using he),hbc]
 · have he := hf.hbal (strategyOf s)
   rw [htok,hcdo,hbt] at he
   change _ ≤ (ClaimCore.ubal t (tokenOf s) (strategyOf s)).val
   rw [he,hp]
   have hold : ClaimCore.ubal b (tokenOf s) (strategyOf s) = s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s))) := by
     unfold ClaimCore.ubal
     rw [hbk]
     simp [a,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
       hi.1.deployment.cdo.ne_tok.symm,hi.1.deployment.cdo.strat_ne_tok.symm,StorageKey.isPlainNonSlot]
   rw [hold]
   omega

theorem strategy_collectWithdrawFunds_preserves_CandidateInvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit}
 (hi : CandidateInvD s)
 (h : IdleCreditVault.collectWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 obtain ⟨b,hb,ha,hs,hm,hc,hother,hbal⟩ := normal_collection_frames hi h
 exact CandidateInvD_of_collection_effect hi (strategy_collectWithdrawFunds_preserves_DeployState hi.1 h)
   ha (fun n hn _ => hs n hn) hm hc hother hbal
end ParetoCreditVault.Audit.Verity.Source.Invariant.CollectionClosure

/- Full generated instant-claim closure, including default recovery and funded payment. -/
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InstantClaimClosure
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem default_instant_basis_bound {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {user : Address} {v : Uint256}
 (h : IdleCreditVault._claimDefaultedInstantWithdrawRequest ctx user s = .success v t) :
 Steps.defaultInstantBasis s user ≤ s.readMap 210 user := by
 simp only [IdleCreditVault._claimDefaultedInstantWithdrawRequest,bind_assoc_c,pure_bind_c] at h
 peel epoch q1 hEpoch
 obtain ⟨rfl,rfl⟩ := getStorage_inv hEpoch
 peel basis q2 hBasis
 obtain ⟨rfl,rfl⟩ := request_getMappingN hBasis
 split at h
 · simp_all [Steps.defaultInstantBasis,IdleCreditVault.defaultRecoveryEpoch,
     IdleCreditVault.instantWithdrawsRequestsByEpoch,IdleCreditVault.ZERO,
     ContractState.readMapChain,ContractState.storageMapChain,Core.Uint256.le_def]
 · peel cleared q3 hClear
   obtain rfl := request_setMappingN hClear
   peel aggregate q4 hAggregate
   obtain ⟨rfl,rfl⟩ := getMapping_inv hAggregate
   peel remaining q5 hSub
   obtain ⟨hs,_⟩ := subU_success.mp hSub
   have hb := Steps.checkedSub_bound hs
   simpa [Steps.defaultInstantBasis,IdleCreditVault.defaultRecoveryEpoch,
     IdleCreditVault.instantWithdrawsRequestsByEpoch,IdleCreditVault.instantWithdrawsRequests,
     ContractState.readMapChain,ContractState.storageMapChain,ContractState.readMap,
     ContractState.storageMap,ContractState.writeMapChain] using hb
theorem funded_preserves_no_orphans {s t : ContractState} {user : Address}
 (hf : Steps.InstantFundedPost s t user)
 (hi : ∀ u, InstantRequestClosure.activeReceiptBasis s u ≤ (s.readMap 101 u).val) :
 ∀ u, InstantRequestClosure.activeReceiptBasis t u ≤ (t.readMap 101 u).val := by
 intro u
 have hl (k : StorageKey) (hk : ClaimCore.IsPlain k) := Steps.instantFundedPost_local hf k hk
 have hb : (s.readMap 210 user).val ≤ (s.readMap 101 user).val := by
  have hh := hi user
  unfold InstantRequestClosure.activeReceiptBasis at hh
  omega
 by_cases hu : u = user
 · subst u
   have hn := Core.Uint256.subNoWrap hb
   have hh := hi user
   simp only [InstantRequestClosure.activeReceiptBasis,ContractState.readMap,
    ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hl _ (Or.inr rfl),hl _ (Or.inr rfl),hl _ (Or.inr rfl),
    hl _ (Or.inr rfl),hl _ (Or.inr rfl),hl _ (Or.inr rfl)]
   simp only [Steps.instantFundedWords]
   simp
   simp only [InstantRequestClosure.activeReceiptBasis,ContractState.readMap,
    ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain] at hh hn
   dsimp only [ContractState.readMap,ContractState.storageMap,
    ContractState.readMapChain,ContractState.storageMapChain] at *
   change _ ≤ (Core.Uint256.sub (s.storageWords (.map 101 user))
    (s.storageWords (.map 210 user))).val
   rw [hn]
   omega
 · have hh := hi u
   simp only [InstantRequestClosure.activeReceiptBasis,ContractState.readMap,
    ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hl _ (Or.inr rfl),hl _ (Or.inr rfl),hl _ (Or.inr rfl),
    hl _ (Or.inr rfl),hl _ (Or.inr rfl),hl _ (Or.inr rfl)]
   simpa [Steps.instantFundedWords,hu,InstantRequestClosure.activeReceiptBasis,
    ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,
    ContractState.storageMapChain] using hh
theorem default_preserves_no_orphans {s t : ContractState} {user : Address} {basis : Uint256}
 (hf : Steps.DefaultInstantClaimPost s t user basis)
 (hb : (Steps.defaultInstantBasis s user).val ≤ (s.readMap 210 user).val)
 (hi : ∀ u, InstantRequestClosure.activeReceiptBasis s u ≤ (s.readMap 101 u).val) :
 ∀ u, InstantRequestClosure.activeReceiptBasis t u ≤ (t.readMap 101 u).val := by
 intro u
 have hl (k : StorageKey) (hk : ClaimCore.IsPlain k) := Steps.defaultInstantClaimPost_local hf k hk
 have hshare : (Steps.defaultInstantBasis s user).val ≤ (s.readMap 101 user).val := by
  have hh := hi user
  unfold InstantRequestClosure.activeReceiptBasis at hh
  omega
 have hn210 := Core.Uint256.subNoWrap hb
 have hn101 := Core.Uint256.subNoWrap hshare
 have hh := hi u
 simp only [InstantRequestClosure.activeReceiptBasis,ContractState.readMap,
  ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
 rw [hl _ (Or.inr rfl),hl _ (Or.inr rfl),hl _ (Or.inr rfl),
  hl _ (Or.inr rfl),hl _ (Or.inr rfl),hl _ (Or.inr rfl)]
 by_cases hz : Steps.defaultInstantBasis s user = 0
 · simpa [Steps.defaultInstantBurnWords,hz,InstantRequestClosure.activeReceiptBasis,
    ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,
    ContractState.storageMapChain] using hh
 · by_cases hu : u = user
   · subst u
     simp [Steps.defaultInstantBurnWords,hz]
     dsimp only [InstantRequestClosure.activeReceiptBasis,ContractState.readMap,
      ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain] at hh hn210 hn101 hb hshare ⊢
     change _ ≤ (Core.Uint256.sub (s.storageWords (.map 101 user))
      (Steps.defaultInstantBasis s user)).val
     rw [hn101]
     have h210 : (s.storageWords (.map 210 user) - Steps.defaultInstantBasis s user).val =
      (s.storageWords (.map 210 user)).val - (Steps.defaultInstantBasis s user).val := hn210
     rw [h210]
     omega
   · simpa [Steps.defaultInstantBurnWords,hz,hu,InstantRequestClosure.activeReceiptBasis,
      ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,
      ContractState.storageMapChain] using hh
theorem instant_claim_bound_success {ctx : Contracts.ExecutableCallContext}
    {user : Address} {u : Unit} {s t : ContractState}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = ContractResult.success u t) :
    ∃ d : ContractState,
      ((∃ basis, DefaultInstantClaimPost s d user basis ∧
        (defaultInstantBasis s user).val ≤ (s.readMap 210 user).val) ∨ d = s) ∧
      InstantFundedPost d t user := by
  simp only [IdleCreditVault.claimInstantWithdrawRequest,bind_assoc_c,pure_bind_c] at h
  claims_run
  all_goals
    have ho := _onlyIdleCDO_success (h := by assumption)
    obtain ⟨hauth,rfl⟩ := ho
    have hb := strategyBurn_success (h := by assumption)
    have wb := strategyBurn_wiring (h := by assumption)
    have hp0 := _transferFundedClaim_post (h := by assumption)
    skip
  · have hd := _claimDefaultedInstantWithdrawRequest_success hSU (h := by assumption)
    have wd := defaultInstantClaimPost_wiring hd
    have wm := WiringFrame.trans wb (mapState_wiring _ IdleCreditVault.instantWithdrawsRequests.slot user 0)
    have wa := WiringFrame.trans wd wm
    have hp := hp0 (by simpa only [wa.1,wa.2.2 204] using hSU)
    have hbound := default_instant_basis_bound (h := by assumption)
    refine ⟨_,Or.inl ⟨_,hd,(Core.Uint256.le_def _ _).mp hbound⟩,?_⟩
    · obtain ⟨hn,hbal,ha,hs,hw⟩ := hb
      have he : ∃ m : ContractState, m = _ ∧ FundedPayment m _ user _ := ⟨_,rfl,hp⟩
      obtain ⟨m,hm,hpay⟩ := he
      refine ⟨m,?_,?_,?_,?_⟩
      all_goals simp [hm,ContractState.writeMap,hw,instantFundedWords,ha,hs,
        ContractState.readMap,ContractState.storageMap,mapState,IdleCreditVault.instantWithdrawsRequests] at *
      all_goals try assumption
      all_goals try (intro k; split_ifs <;> simp_all <;> try rfl)
  · have wa := WiringFrame.trans wb (mapState_wiring _ IdleCreditVault.instantWithdrawsRequests.slot user 0)
    have hp := hp0 (by simpa only [wa.1,wa.2.2 204] using hSU)
    refine ⟨_,Or.inr rfl,?_⟩
    · obtain ⟨hn,hbal,ha,hs,hw⟩ := hb
      have he : ∃ m : ContractState, m = _ ∧ FundedPayment m _ user _ := ⟨_,rfl,hp⟩
      obtain ⟨m,hm,hpay⟩ := he
      refine ⟨m,?_,?_,?_,?_⟩
      all_goals simp [hm,ContractState.writeMap,hw,instantFundedWords,ha,hs,
        ContractState.readMap,ContractState.storageMap,mapState,IdleCreditVault.instantWithdrawsRequests] at *
      all_goals try assumption
      all_goals try (intro k; split_ifs <;> simp_all <;> try rfl)

theorem instant_claim_preserves_no_orphans {ctx : Contracts.ExecutableCallContext}
 {user : Address} {u : Unit} {s t : ContractState}
 (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
 (hi : ∀ u, InstantRequestClosure.activeReceiptBasis s u ≤ (s.readMap 101 u).val)
 (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = .success u t) :
 ∀ u, InstantRequestClosure.activeReceiptBasis t u ≤ (t.readMap 101 u).val := by
 obtain ⟨d,hd,hf⟩ := instant_claim_bound_success hSU h
 apply funded_preserves_no_orphans hf
 rcases hd with ⟨basis,hd,hbound⟩ | rfl
 · exact default_preserves_no_orphans hd hbound hi
 · exact hi
open scoped BigOperators
open InstantRequestClosure

theorem default_receipt_post {s t : ContractState} {user : Address} {basis : Uint256}
 (hf : Steps.DefaultInstantClaimPost s t user basis) (u : Address) (e : Uint256) :
 t.readMapChain 228 [u.toNat,e.val] 0 =
 if e = s.readSlot 224 ∧ u = user then 0 else s.readMapChain 228 [u.toNat,e.val] 0 := by
 have hl := Steps.defaultInstantClaimPost_local hf (.mapChain 228 [u.toNat,e.val] 0) (Or.inr rfl)
 have hu : u.toNat = user.toNat ↔ u = user := ⟨Core.Address.toNat_injective _ _,fun h => congrArg Core.Address.toNat h⟩
 have he : e.val = (s.readSlot 224).val ↔ e = s.readSlot 224 := ⟨Core.Uint256.ext,fun h => congrArg Core.Uint256.val h⟩
 dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
 rw [hl]
 simp only [reduceCtorEq,if_false,Steps.defaultInstantBurnWords]
 by_cases hz : Steps.defaultInstantBasis s user = 0
 · simp only [hz,ite_true]
   by_cases hc : e = s.readSlot 224 ∧ u = user
   · rw [if_pos hc]
     obtain ⟨rfl,rfl⟩ := hc
     simpa only [Steps.defaultInstantBasis] using hz
   · rw [if_neg hc]
 · simp [hz,hu,he,and_comm]

theorem default_total_post {s t : ContractState} {user : Address} {basis : Uint256}
 (hf : Steps.DefaultInstantClaimPost s t user basis) (e : Uint256) :
 t.readMapUint 229 e = if e = s.readSlot 224 then
 s.readMapUint 229 e - Steps.defaultInstantBasis s user else s.readMapUint 229 e := by
 dsimp only [ContractState.readMapUint,ContractState.storageMapUint]
 rw [Steps.defaultInstantClaimPost_local hf _ (Or.inr rfl)]
 by_cases hz : Steps.defaultInstantBasis s user = 0
 · simp [Steps.defaultInstantBurnWords,hz,Core.Uint256.sub_zero]
 · simp [Steps.defaultInstantBurnWords,hz]
   split_ifs with he
   · subst e; rfl
   · rfl

theorem default_preserves_accounting {s t : ContractState} {user : Address} {basis : Uint256}
 (hf : Steps.DefaultInstantClaimPost s t user basis) (hi : ActiveInstantAccounting s) :
 ActiveInstantAccounting t := by
 classical
 intro e
 by_cases he : e = s.readSlot 224
 · subst e
   have hu : (Steps.defaultInstantBasis s user).val ≤ activeInstantBucket s (s.readSlot 224) := by
     have hh := Finset.single_le_sum (s := Finset.univ)
       (f := fun u : Fin (2 ^ 160) => (s.readMapChain 228 [(Core.Address.ofNat u.val).toNat,(s.readSlot 224).val] 0).val)
       (a := addressIndex user) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
     simpa only [address_of_index,activeInstantBucket,Steps.defaultInstantBasis,
       ContractState.readMapChain,ContractState.storageMapChain] using hh
   have hb : (Steps.defaultInstantBasis s user).val ≤ (s.readMapUint 229 (s.readSlot 224)).val := by
     rw [hi]; exact hu
   have hv : ∀ u : Fin (2 ^ 160),
     (t.readMapChain 228 [(Core.Address.ofNat u.val).toNat,(s.readSlot 224).val] 0).val =
     Function.update (fun u : Fin (2 ^ 160) => (s.readMapChain 228 [(Core.Address.ofNat u.val).toNat,(s.readSlot 224).val] 0).val)
       (addressIndex user) 0 u := by
     intro u
     rw [default_receipt_post hf]
     by_cases hn : u = addressIndex user
     · subst u
       simp [address_of_index,Function.update]
     · have hnu : Core.Address.ofNat u.val ≠ user := fun h => hn ((address_eq_index u user).mp h)
       simp [hnu,Function.update_of_ne hn]
   rw [default_total_post hf,if_pos rfl]
   change (Core.Uint256.sub _ _).val = _
   rw [Core.Uint256.subNoWrap hb]
   unfold activeInstantBucket
   simp_rw [hv]
   have hd := balanceSum_update_delta
     (fun u : Fin (2 ^ 160) => (s.readMapChain 228 [(Core.Address.ofNat u.val).toNat,(s.readSlot 224).val] 0).val)
     (addressIndex user) 0
   simp only [address_of_index] at hd
   have hh := hi (s.readSlot 224)
   dsimp only [activeInstantBucket,Steps.defaultInstantBasis,ContractState.readMapChain,
    ContractState.storageMapChain] at hh hd ⊢
   omega
 · rw [default_total_post hf,if_neg he]
   unfold activeInstantBucket
   simp_rw [default_receipt_post hf]
   simp only [he,false_and,if_false]
   exact hi e
theorem funded_preserves_accounting {s t : ContractState} {user : Address}
 (hf : Steps.InstantFundedPost s t user) (hi : ActiveInstantAccounting s) :
 ActiveInstantAccounting t := by
 intro e
 have h229 := Steps.instantFundedPost_local hf (.mapUint 229 e) (Or.inr rfl)
 have h228 (u : Address) := Steps.instantFundedPost_local hf (.mapChain 228 [u.toNat,e.val] 0) (Or.inr rfl)
 simp only [Steps.instantFundedWords,reduceCtorEq,ite_false] at h229
 simp only [Steps.instantFundedWords,reduceCtorEq,ite_false] at h228
 dsimp only [ContractState.readMapUint,ContractState.storageMapUint,activeInstantBucket,
  ContractState.readMapChain,ContractState.storageMapChain]
 rw [h229]
 simp_rw [h228]
 exact hi e

theorem instant_claim_preserves_accounting {ctx : Contracts.ExecutableCallContext}
 {user : Address} {u : Unit} {s t : ContractState}
 (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
 (hi : ActiveInstantAccounting s)
 (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = .success u t) :
 ActiveInstantAccounting t := by
 obtain ⟨d,hd,hf⟩ := instant_claim_bound_success hSU h
 apply funded_preserves_accounting hf
 rcases hd with ⟨basis,hd,_⟩ | rfl
 · exact default_preserves_accounting hd hi
 · exact hi

theorem instant_claim_preserves_cdo_receipts {ctx : Contracts.ExecutableCallContext}
 {user cdo : Address} {u : Unit} {s t : ContractState}
 (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
 (hi : ActiveCdoNoReceipts s cdo)
 (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = .success u t) :
 ActiveCdoNoReceipts t cdo := by
 have hn := Steps.claimInstantWithdrawRequest_frame hSU h (.map 209 cdo) (Or.inr rfl) (by intro e; simp [Steps.DefaultInstantKey])
 have hp := Steps.claimInstantWithdrawRequest_frame hSU h (.map 227 cdo) (Or.inr rfl) (by intro e; simp [Steps.DefaultInstantKey])
 have ha := Steps.claimInstantWithdrawRequest_frame hSU h (.mapChain 219 [cdo.toNat] 0) (Or.inr rfl) (by intro e; simp [Steps.DefaultInstantKey])
 have hs := Steps.claimInstantWithdrawRequest_frame hSU h (.mapChain 219 [cdo.toNat] 2) (Or.inr rfl) (by intro e; simp [Steps.DefaultInstantKey])
 unfold ActiveCdoNoReceipts at hi ⊢
 rw [hn,hp,ha,hs]
 by_cases hu : cdo = user
 · subst cdo
   have hr := Steps.claimInstantWithdrawRequest_receipt hSU h
   change t.storageWords (.map 210 user) = 0 at hr
   rw [hr]
   simp only [Core.Uint256.val_zero]
   omega
 · have hr := Steps.claimInstantWithdrawRequest_frame hSU h (.map 210 cdo) (Or.inr rfl) (by intro e; simp [Steps.DefaultInstantKey,hu])
   rw [hr]
   exact hi
def ActiveReserveBound (s : ContractState) : Prop :=
 (s.readSlot 222).val ≤ (ClaimCore.ubal s (s.readAddrSlot 204) s.thisAddress).val

theorem xfer_sender_lower (m : Address → Uint256) (src dst : Address) (amount : Uint256)
 (hb : amount.val ≤ (m src).val) :
 (m src).val - amount.val ≤ (ClaimCore.xferMap m src dst amount src).val := by
 simp only [ClaimCore.xferMap,if_pos rfl]
 by_cases hd : src = dst
 · subst dst
   simp only [if_pos rfl]
   have hn := Core.Uint256.subNoWrap hb
   have ha : (Core.Uint256.sub (m src) amount).val + amount.val < Core.Uint256.modulus := by
    rw [hn]
    have hlt := (m src).isLt
    change (m src).val < Core.Uint256.modulus at hlt
    omega
   change _ ≤ (Core.Uint256.add (Core.Uint256.sub (m src) amount) amount).val
   rw [Core.Uint256.addNoWrap ha,hn]
   omega
 · rw [if_neg hd]
   exact le_of_eq (Core.Uint256.subNoWrap hb).symm

theorem funded_payment_preserves_reserve {s t : ContractState} {user : Address} {amount : Uint256}
 (hp : Steps.FundedPayment s t user amount) (hi : ActiveReserveBound s) :
 ActiveReserveBound t := by
 have hw := Steps.fundedPayment_wiring hp
 rcases hp.1 with ⟨hz,rfl⟩ | ⟨hn,hbal,hu,ht⟩
 · exact hi
 · have hg := hp.2 hn
   have hr := (Core.Uint256.le_def _ _).mp hg.1
   have ha := (Core.Uint256.le_def _ _).mp hg.2
   have hnsub := Core.Uint256.subNoWrap hr
   change amount.val ≤ (Core.Uint256.sub _ _).val at ha
   rw [hnsub] at ha
   have hlow := xfer_sender_lower (ClaimCore.ubal s (s.readAddrSlot 204)) s.thisAddress user amount
    ((Core.Uint256.le_def _ _).mp hbal)
   unfold ActiveReserveBound
   rw [hw.1,hw.2.2 204,ht.hbal]
   change (t.storageWords (.slot 222)).val ≤ _
   rw [ht.hslot]
   dsimp only [ContractState.readSlot,ContractState.storage] at ha hr
   have hsum := (Nat.le_sub_iff_add_le hr).mp ha
   rw [Nat.add_comm] at hsum
   exact (Nat.le_sub_of_add_le hsum).trans hlow

theorem recovery_payment_preserves_reserve {s t : ContractState} {user : Address} {amount : Uint256}
 (hp : Steps.RecoveryPayment s t user amount) (hi : ActiveReserveBound s) :
 ActiveReserveBound t := by
 have hw := Steps.recoveryPayment_wiring hp
 rcases hp.1 with ⟨hz,rfl⟩ | ⟨hn,ht⟩
 · exact hi
 · have hg := hp.2 hn
   have hr := (Core.Uint256.le_def _ _).mp hg.1
   change amount.val ≤ (s.readSlot 222).val at hr
   have hb := (Core.Uint256.le_def _ _).mp hg.2.2
   have hnsub := Core.Uint256.subNoWrap hr
   have hlow := xfer_sender_lower (ClaimCore.ubal s (s.readAddrSlot 204)) s.thisAddress user amount hb
   unfold ActiveReserveBound at hi ⊢
   rw [hw.1,hw.2.2 204,ht.hbal]
   change (t.storageWords (.slot 222)).val ≤ _
   rw [ht.hslot]
   simp only [ContractState.writeSlot,ite_true]
   change (Core.Uint256.sub _ _).val ≤ _
   rw [hnsub]
   exact (Nat.sub_le_sub_right hi amount.val).trans hlow
theorem default_preserves_reserve {s t : ContractState} {user : Address} {basis : Uint256}
 (hf : Steps.DefaultInstantClaimPost s t user basis) (hi : ActiveReserveBound s) :
 ActiveReserveBound t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
 apply recovery_payment_preserves_reserve hp
 have hu : m.readAddrSlot 204 = s.readAddrSlot 204 := by
  simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,Steps.defaultInstantBurnWords]
 have hr : m.readSlot 222 = s.readSlot 222 := by
  simp [ContractState.readSlot,ContractState.storage,hm,Steps.defaultInstantBurnWords]
 unfold ActiveReserveBound
 rw [ha,hu,hr]
 change (s.readSlot 222).val ≤ (m.storageWords (.scoped (s.readAddrSlot 204).toNat (.map 0 s.thisAddress))).val
 rw [hm]
 simpa [Steps.defaultInstantBurnWords,ActiveReserveBound] using hi

theorem funded_preserves_reserve {s t : ContractState} {user : Address}
 (hf : Steps.InstantFundedPost s t user) (hi : ActiveReserveBound s) :
 ActiveReserveBound t := by
 obtain ⟨m,hm,ha,hs,hp⟩ := hf
 apply funded_payment_preserves_reserve hp
 have hu : m.readAddrSlot 204 = s.readAddrSlot 204 := by
  simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,Steps.instantFundedWords]
 have hr : m.readSlot 222 = s.readSlot 222 := by
  simp [ContractState.readSlot,ContractState.storage,hm,Steps.instantFundedWords]
 unfold ActiveReserveBound
 rw [ha,hu,hr]
 change (s.readSlot 222).val ≤ (m.storageWords (.scoped (s.readAddrSlot 204).toNat (.map 0 s.thisAddress))).val
 rw [hm]
 simpa [Steps.instantFundedWords,ActiveReserveBound] using hi

theorem instant_claim_preserves_reserve {ctx : Contracts.ExecutableCallContext}
 {user : Address} {u : Unit} {s t : ContractState}
 (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
 (hi : ActiveReserveBound s)
 (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = .success u t) :
 ActiveReserveBound t := by
 obtain ⟨d,hd,hf⟩ := instant_claim_bound_success hSU h
 apply funded_preserves_reserve hf
 rcases hd with ⟨basis,hd,_⟩ | rfl
 · exact default_preserves_reserve hd hi
 · exact hi
theorem funded_payment_foreign_slots {s t : ContractState} {user : Address} {amount : Uint256}
 (hp : Steps.FundedPayment s t user amount) (c n : Nat) (hc : c ≠ s.thisAddress.toNat) :
 t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
 rcases hp.1 with ⟨_,rfl⟩ | ⟨_,_,_,ht⟩
 · rfl
 · by_cases hu : c = (s.readAddrSlot 204).toNat
   · rw [hu]; exact ht.htc n
   · exact ht.hoc c n hc hu

theorem recovery_payment_foreign_slots {s t : ContractState} {user : Address} {amount : Uint256}
 (hp : Steps.RecoveryPayment s t user amount) (c n : Nat) (hc : c ≠ s.thisAddress.toNat) :
 t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
 rcases hp.1 with ⟨_,rfl⟩ | ⟨_,ht⟩
 · rfl
 · have he : t.storageWords (.contractSlot c n) = (s.writeSlot 222 (s.readSlot 222 - amount)).storageWords (.contractSlot c n) := by
     by_cases hu : c = (s.readAddrSlot 204).toNat
     · rw [hu]; exact ht.htc n
     · exact ht.hoc c n hc hu
   simpa [ContractState.writeSlot] using he

theorem default_foreign_slots {s t : ContractState} {user : Address} {basis : Uint256}
 (hf : Steps.DefaultInstantClaimPost s t user basis) (c n : Nat) (hc : c ≠ s.thisAddress.toNat) :
 t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
 rw [recovery_payment_foreign_slots hp c n (by simpa [ha] using hc),hm]
 simp [Steps.defaultInstantBurnWords]

theorem funded_foreign_slots {s t : ContractState} {user : Address}
 (hf : Steps.InstantFundedPost s t user) (c n : Nat) (hc : c ≠ s.thisAddress.toNat) :
 t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
 obtain ⟨m,hm,ha,hs,hp⟩ := hf
 rw [funded_payment_foreign_slots hp c n (by simpa [ha] using hc),hm]
 simp [Steps.instantFundedWords]

theorem instant_claim_foreign_slots {ctx : Contracts.ExecutableCallContext}
 {user : Address} {u : Unit} {s t : ContractState}
 (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
 (h : IdleCreditVault.claimInstantWithdrawRequest ctx user s = .success u t)
 (c n : Nat) (hc : c ≠ s.thisAddress.toNat) :
 t.storageWords (.contractSlot c n) = s.storageWords (.contractSlot c n) := by
 obtain ⟨d,hd,hf⟩ := instant_claim_bound_success hSU h
 have hdthis : d.thisAddress = s.thisAddress := by
  rcases hd with ⟨basis,hd,_⟩ | rfl
  · exact (Steps.defaultInstantClaimPost_wiring hd).1
  · rfl
 rw [funded_foreign_slots hf c n (by simpa [hdthis] using hc)]
 rcases hd with ⟨basis,hd,_⟩ | rfl
 · exact default_foreign_slots hd c n hc
 · rfl
theorem strategy_claimInstantWithdrawRequest_preserves_CandidateInvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Unit}
 (hi : CandidateInvD s)
 (h : IdleCreditVault.claimInstantWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 CandidateInvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 obtain ⟨hf,ht⟩ := strategyTokenFrm_claimInstantWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
   a v t (strategyTokenState_enter hi.1) h
 have ha : Steps.AddrKeep a t := hf.addr
 have hSU : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   have wi := strategyTokenState_enter hi.1
   dsimp only [a]
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hs (n : Nat) : out.readSlot n = s.readSlot n := strategyToken_exit_callerSlot hi.1 hf n
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 have hps (n : Nat) : out.storageWords (.contractSlot (strategyOf s).toNat n) = t.storageWords (.slot n) := ClaimCore.exitHop_contractSlot_callee s t _ _ hne n
 have has : a.sender = s.thisAddress := rfl
 have hsp (n : Nat) (h103 : n ≠ 103) (h212 : n ≠ 212) (h222 : n ≠ 222) :
   out.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) := by
   rw [hps,← ClaimCore.enterHop_slot s _ _ n]
   exact Steps.claimInstantWithdrawRequest_frame hSU h (.slot n) (Or.inl rfl)
     (by intro e; simp [Steps.DefaultInstantKey,h103,h212,h222])
 have hapr (u : Address) (o : Nat) : out.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) = s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) := by
   rw [hpk _ rfl, Steps.claimInstantWithdrawRequest_frame hSU h _ (Or.inr rfl)
     (by intro e; simp [Steps.DefaultInstantKey]),hek _ rfl]
 have hpre (u : Address) : activeReceiptBasis a u = receiptShareBasis s u := by
   unfold activeReceiptBasis receiptShareBasis
   dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hek _ rfl,hek _ rfl,hek _ rfl,hek _ rfl,hek _ rfl]
 have hpost (u : Address) : receiptShareBasis out u = activeReceiptBasis t u := by
   unfold receiptShareBasis activeReceiptBasis
   rw [hst]
   dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hpk _ rfl,hpk _ rfl,hpk _ rfl,hpk _ rfl,hpk _ rfl]
 have hpreN : ∀ u, activeReceiptBasis a u ≤ (a.readMap 101 u).val := by
   intro u
   rw [hpre]
   change receiptShareBasis s u ≤ (a.storageWords (.map 101 u)).val
   rw [hek _ rfl]
   exact hi.2.no_orphans u
 have hpreC : activeReceiptBasis a a.sender = 0 := by
   rw [has,hpre]
   exact hi.2.cdo_no_receipts
 have hNo := instant_claim_preserves_no_orphans hSU hpreN h
 have hAcct : ActiveInstantAccounting a := by
   intro e
   unfold activeInstantBucket
   dsimp only [ContractState.readMapUint,ContractState.storageMapUint,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hek _ rfl]
   simp_rw [hek (.mapChain 228 _ 0) rfl]
   exact hi.2.instant_epochs e
 have hAcctPost := instant_claim_preserves_accounting hSU hAcct h
 have hCpre : ActiveCdoNoReceipts a s.thisAddress := by
   simpa only [ActiveCdoNoReceipts,activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,has] using hpreC
 have hCpost := instant_claim_preserves_cdo_receipts hSU hCpre h
 have hReservePre : ActiveReserveBound a := by
   have wi := strategyTokenState_enter hi.1
   unfold ActiveReserveBound
   rw [wi.underlying_eq,wi.this_eq]
   change (a.storageWords (.slot 222)).val ≤ (a.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val
   rw [ClaimCore.enterHop_slot]
   simpa [a,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
    hi.1.deployment.cdo.ne_tok.symm,hi.1.deployment.cdo.strat_ne_tok.symm,StorageKey.isPlainNonSlot] using (show (s.storageWords (.contractSlot (strategyOf s).toNat 222)).val ≤
      (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val from hi.2.reserve)
 have hReservePost := instant_claim_preserves_reserve hSU hReservePre h
 have hsupply (tr : Address) (htr : s.thisAddress ≠ tr) : Price1Proof.supplyOf out tr = Price1Proof.supplyOf s tr := by
   simp only [Price1Proof.supplyOf,hao.this_eq,if_neg htr,Tokens.IdleCDOTranche._totalSupply]
   by_cases he : tr.toNat = (strategyOf s).toNat
   · rw [he,hsp 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
   · rw [exitHop_contractSlot_other_word s t s.thisAddress (strategyOf s) tr.toNat 2
       (Steps.natne htr.symm) he,instant_claim_foreign_slots hSU h tr.toNat 2 (by change tr.toNat ≠ (strategyOf s).toNat; exact he)]
     simp [a,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
       Steps.natne htr.symm,he]
 refine ⟨strategy_claimInstantWithdrawRequest_preserves_DeployState hi.1 h,⟨?_,?_⟩⟩
 · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
   · unfold EmptyOrCheckpoint Checkpoint
     rw [haa,hsupply _ hi.1.deployment.cdo.ne_aa,hs,hs]
     exact hi.2.aa
   · unfold EmptyOrCheckpoint Checkpoint
     rw [hbb,hsupply _ hi.1.deployment.cdo.ne_bb,hs,hs]
     exact hi.2.bb
   · unfold FeeBound
     rw [hs]
     exact hi.2.fee
   · change (out.storageWords (.contractSlot (strategyOf out).toNat 218)).val =
       ∑ x : Fin (2^160), (if out.storageWords (.scoped (strategyOf out).toNat (.mapChain 219 [(Core.Address.ofNat x.val).toNat] 1)) = out.storageWords (.contractSlot (strategyOf out).toNat 216)
         then (out.storageWords (.scoped (strategyOf out).toNat (.mapChain 219 [(Core.Address.ofNat x.val).toNat] 0))).val else 0)
     simp_rw [hst,hapr,hsp 218 (by decide +kernel) (by decide +kernel) (by decide +kernel),hsp 216 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
     exact hi.2.apr0
   · intro u
     rw [hpost,hst,hpk _ rfl]
     exact hNo u
   · intro e
     change (out.storageWords (.scoped (strategyOf out).toNat (.mapUint 229 e))).val =
       ∑ u : Fin (2^160), (out.storageWords (.scoped (strategyOf out).toNat (.mapChain 228 [(Core.Address.ofNat u.val).toNat,e.val] 0))).val
     simp only [hst]
     rw [hpk (.mapUint 229 e) rfl]
     simp_rw [hpk (.mapChain 228 _ 0) rfl]
     exact hAcctPost e
   · change (out.storageWords (.contractSlot (strategyOf out).toNat 222)).val ≤
       (out.storageWords (.scoped (tokenOf out).toNat (.map 0 (strategyOf out)))).val
     rw [hst,htok,hps 222,exitHop_scoped_other_word s t s.thisAddress (strategyOf s) (tokenOf s).toNat
       (.map 0 (strategyOf s)) (Steps.natne hi.1.deployment.cdo.ne_tok.symm)
       (Steps.natne hi.1.deployment.cdo.strat_ne_tok.symm)]
     simpa only [ActiveReserveBound,ht.this_eq,ht.underlying_eq,ClaimCore.ubal,
       ContractState.readSlot,ContractState.storage] using hReservePost
 · unfold CdoNoReceipts
   rw [hao.this_eq,hpost]
   simpa only [ActiveCdoNoReceipts,activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain] using hCpost

theorem cdo_claimInstantWithdrawRequest_preserves_CandidateInvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : CandidateInvD s)
 (h : Cdo.IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t) :
 CandidateInvD t := by
 simp only [Cdo.IdleCDOEpochVariant.claimInstantWithdrawRequest,
  Cdo.IdleCDOEpochVariant._strategyClaimInstantWithdrawRequest,bind_assoc_c,pure_bind_c] at h
 peel allowed q1 hAllowed
 obtain ⟨rfl,rfl⟩ := getStorage_inv hAllowed
 peel guard q2 hGuard
 cases guard
 obtain ⟨_,rfl⟩ := Steps.stopEpoch_checkNotAllowed_success _ _ _ hGuard
 peel strat q3 hStrat
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hStrat
 peel sender q4 hSender
 obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
 obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.1.deployment.cdo.ne_strat).mp h
 exact strategy_claimInstantWithdrawRequest_preserves_CandidateInvD hi hq
end ParetoCreditVault.Audit.Verity.Source.Invariant.InstantClaimClosure

/- Historical witness for missing collected instant reserve backing on the old candidate domain. -/
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps Steps.Witness
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeReserveCE
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before : ContractState :=
 let s := (ClaimNonvacuity.before true).writeAddrSlot IdleCDOEpochVariant._owner.slot user
 let s := s.writeSlot IdleCDOEpochVariant.defaulted.slot 1
 let s := Links.writeKey s (.scoped tok.toNat (.map 0 strat)) 0
 s.writeContractSlot strat.toNat 212 1

def strategyRun := (IdleCreditVault.finalizeDefaultRecovery ctx 0 user).run (before.enterHop cdo strat)
def cdoRun := (IdleCDOEpochVariant.finalizeDefault ctx 0 user).run before
theorem strategy_words (k : StorageKey) :
 before.storageWords (.scoped strat.toNat k) = (ClaimNonvacuity.before true).storageWords (.scoped strat.toNat k) := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 simp [before,Links.writeKey,ContractState.writeAddrSlot,ContractState.writeSlot,
  ContractState.writeContractSlot,hs,ht]

theorem underlying_balance_le (u : Address) :
 (before.storageWords (.scoped tok.toNat (.map 0 u))).val ≤
 ((ClaimNonvacuity.before true).storageWords (.scoped tok.toNat (.map 0 u))).val := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 by_cases hu : u = strat
 · subst u
   simp [before,Links.writeKey,ContractState.writeAddrSlot,ContractState.writeSlot,
    ContractState.writeContractSlot,hs,ht]
 · simp [before,Links.writeKey,ContractState.writeAddrSlot,ContractState.writeSlot,
    ContractState.writeContractSlot,hs,ht,hu]

theorem before_deploy : DeployState before := by
 refine ⟨?_,?_,?_,?_,?_⟩
 · constructor
   · constructor <;> decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
 · have hn : tokenOf before = tok := by decide +kernel
   rw [hn]
   constructor
   · have hh := Finset.sum_le_sum (fun u (_ : u ∈ (Finset.univ : Finset (Fin (2^160)))) => underlying_balance_le (Core.Address.ofNat u.val))
     have hb := (ClaimNonvacuity.underlying_consistent true).balances_le_supply
     have he : before.storageWords (.contractSlot tok.toNat 2) =
       (ClaimNonvacuity.before true).storageWords (.contractSlot tok.toNat 2) := by decide +kernel
     simpa only [Tokens.ERC20._balances,Tokens.ERC20._totalSupply,he] using hh.trans hb
   · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
 · have hn : strategyOf before = strat := by decide +kernel
   rw [hn]
   constructor
   · have he : before.storageWords (.contractSlot strat.toNat 103) =
       (ClaimNonvacuity.before true).storageWords (.contractSlot strat.toNat 103) := by decide +kernel
     simpa only [ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply,strategy_words,he]
       using (ClaimNonvacuity.strategy_consistent true).balances_le_supply
   · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
 · unfold RecoveryInitialized; decide +kernel
 · constructor <;> decide +kernel

theorem before_CandidateInvD : CandidateInvD before := by
 have hn : strategyOf before = strat := by decide +kernel
 have ho : strategyOf (ClaimNonvacuity.before true) = strat := by decide +kernel
 have ha : before.storageWords (.contractSlot strat.toNat 218) =
   (ClaimNonvacuity.before true).storageWords (.contractSlot strat.toNat 218) := by decide +kernel
 have he : before.storageWords (.contractSlot strat.toNat 216) =
   (ClaimNonvacuity.before true).storageWords (.contractSlot strat.toNat 216) := by decide +kernel
 have hc : before.thisAddress = (ClaimNonvacuity.before true).thisAddress := rfl
 have hi := (ClaimNonvacuity.before_CandidateInvD true).2
 refine ⟨before_deploy,⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩⟩
 · right; unfold Checkpoint; decide +kernel
 · left; decide +kernel
 · unfold FeeBound; decide +kernel
 · simpa only [OpenAPR0Accounting,openAPR0Principal,hn,ho,strategy_words,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,ha,he] using hi.apr0
 · simpa only [NoOrphanReceipts,receiptShareBasis,hn,ho,strategy_words] using hi.no_orphans
 · intro e
   simpa only [instantEpochBucket,instantReceipt,hn,ho,strategy_words] using hi.instant_epochs e
 · unfold ReserveBound; decide +kernel
 · simpa only [CdoNoReceipts,receiptShareBasis,hn,ho,hc,strategy_words] using hi.cdo_no_receipts

def activeAfter := match strategyRun with | .success _ t => t | .revert _ t => t
 def after := before.exitHop activeAfter cdo strat
 def cdoAfter := match cdoRun with | .success _ t => t | .revert _ t => t
 theorem strategy_succeeds : okB strategyRun = true := by decide +kernel
 theorem cdo_succeeds : okB cdoRun = true := by decide +kernel
 theorem strategy_reserve_fails : ¬ReserveBound after := by unfold ReserveBound; decide +kernel
 theorem cdo_reserve_fails : ¬ReserveBound cdoAfter := by unfold ReserveBound; decide +kernel
theorem strategy_actual_success : ∃ v, IdleCreditVault.finalizeDefaultRecovery ctx 0 user
 (before.enterHop before.thisAddress (strategyOf before)) = .success v activeAfter := by
 obtain ⟨v,t,h⟩ := ok_of_okB strategy_succeeds
 have hc : before.thisAddress = cdo := by decide +kernel
 have hs : strategyOf before = strat := by decide +kernel
 refine ⟨v,?_⟩
 rw [hc,hs]
 have ha : activeAfter = t := by simp [activeAfter,h]
 rw [ha]
 exact run_success_iff.mp h

theorem cdo_actual_success : ∃ v, IdleCDOEpochVariant.finalizeDefault ctx 0 user before = .success v cdoAfter := by
 obtain ⟨v,t,h⟩ := ok_of_okB cdo_succeeds
 have ha : cdoAfter = t := by simp [cdoAfter,h]
 exact ⟨v,ha ▸ run_success_iff.mp h⟩

theorem strategy_after_deploy : DeployState after := by
 obtain ⟨v,h⟩ := strategy_actual_success
 have hh := strategy_finalizeDefaultRecovery_preserves_DeployState before_deploy h
 have hc : before.thisAddress = cdo := by decide +kernel
 have hs : strategyOf before = strat := by decide +kernel
 simpa only [after,hc,hs] using hh

theorem cdo_after_deploy : DeployState cdoAfter := by
 obtain ⟨v,h⟩ := cdo_actual_success
 exact cdo_finalizeDefault_preserves_DeployState before_deploy h





theorem bookkeeping_gap :
 before.storageWords (.scoped strat.toNat (.mapUint 229 0)) = 200 ∧
 before.storageWords (.contractSlot strat.toNat 212) = 1 ∧
 before.storageWords (.scoped tok.toNat (.map 0 strat)) = 0 ∧
 after.storageWords (.contractSlot strat.toNat 222) = 199 ∧
 cdoAfter.storageWords (.contractSlot strat.toNat 222) = 199 := by decide +kernel
end ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeReserveCE

/- The no-self-call premise does not exclude future-stamped APR0 principal. -/
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec
open Cdo Strategy Steps Steps.Witness
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.FutureCdoRequestCE
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
 def before := Links.writeKey FutureAprRequestCE.before (.scoped aa.toNat (.map 0 user)) 1000000000000000000

 theorem strategy_words (k : StorageKey) : before.storageWords (.scoped strat.toNat k) = FutureAprRequestCE.before.storageWords (.scoped strat.toNat k) := by
  have hs : strat.toNat = 3 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  simp [before,Links.writeKey,hs,ha]
 theorem underlying_words (k : StorageKey) : before.storageWords (.scoped tok.toNat k) = FutureAprRequestCE.before.storageWords (.scoped tok.toNat k) := by
  have ht : tok.toNat = 4 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  simp [before,Links.writeKey,ht,ha]
 theorem strategy_slots (n : Nat) : before.storageWords (.contractSlot strat.toNat n) = FutureAprRequestCE.before.storageWords (.contractSlot strat.toNat n) := by simp [before,Links.writeKey]
 theorem before_deploy : DeployState before := by
  have old := FutureAprRequestCE.before_deploy
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · have hn : tokenOf before = tok := by decide +kernel
    have ho : tokenOf FutureAprRequestCE.before = tok := by decide +kernel
    rw [hn]
    constructor
    · have hh : before.storageWords (.contractSlot tok.toNat 2) = FutureAprRequestCE.before.storageWords (.contractSlot tok.toNat 2) := by decide +kernel
      simpa only [Tokens.ERC20._balances,Tokens.ERC20._totalSupply,underlying_words,ho,hh] using old.underlying.balances_le_supply
    · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
  · have hn : strategyOf before = strat := by decide +kernel
    have ho : strategyOf FutureAprRequestCE.before = strat := by decide +kernel
    rw [hn]
    constructor
    · simpa only [ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply,strategy_words,strategy_slots,ho] using old.strategy.balances_le_supply
    · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel
 theorem before_CandidateInvD : CandidateInvD before := by
  have hn : strategyOf before = strat := by decide +kernel
  have ho : strategyOf FutureAprRequestCE.before = strat := by decide +kernel
  have hc : before.thisAddress = FutureAprRequestCE.before.thisAddress := rfl
  have hi := FutureAprRequestCE.before_inv
  refine ⟨before_deploy,⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩⟩
  · right; unfold Checkpoint; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · simpa only [OpenAPR0Accounting,openAPR0Principal,hn,ho,strategy_words,strategy_slots] using hi.apr0
  · simpa only [NoOrphanReceipts,receiptShareBasis,hn,ho,strategy_words] using hi.no_orphans
  · intro e
    simpa only [instantEpochBucket,instantReceipt,hn,ho,strategy_words] using hi.instant_epochs e
  · unfold ReserveBound; decide +kernel
  · simpa only [CdoNoReceipts,receiptShareBasis,hn,ho,hc,strategy_words] using hi.cdo_no_receipts





 def result := (IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa).run before
 theorem call_premise : CdoDoesNotRequestItself before := by unfold CdoDoesNotRequestItself; decide +kernel
 theorem cdo_succeeds : okB result = true := by decide +kernel
 def after := match result with | .success _ s => s | .revert _ s => s
 theorem actual_success : ∃ v, IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa before = .success v after := by
  obtain ⟨v,t,h⟩ := ok_of_okB cdo_succeeds
  have ha : after = t := by simp [after,h]
  rw [ha]
  exact ⟨v,run_success_iff.mp h⟩
 theorem after_deploy : DeployState after := by
  obtain ⟨v,h⟩ := actual_success
  exact cdo_requestWithdraw_preserves_DeployState before_deploy h
 theorem aggregate : after.storageWords (.contractSlot strat.toNat 218) = 1000281 := by decide +kernel
 theorem user_open_zero : openAPR0Principal after user = 0 := by decide +kernel
 theorem before_wired : Steps.CdoWired strat tok aa bb before := by constructor <;> decide +kernel
 theorem principal_other_zero (u : Address) (hu : u ≠ user) :
  after.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
  obtain ⟨v,h⟩ := actual_success
  have hc : before.thisAddress = cdo := by decide +kernel
  have hsender : before.sender = user := by decide +kernel
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have haa : aa.toNat = 1 := by decide +kernel
  have hcc : cdo.toNat = 7 := by decide +kernel
  have hun : u.toNat ≠ user.toNat := fun e => hu (Core.Address.toNat_injective _ _ e)
  have hf := Steps.cdo_requestWithdraw_frame (s := before) (strat := strat) (tok := tok) (aa := aa) (bb := bb)
   (by simpa only [hc] using Steps.pareto_refines cdo strat tok) before_wired (by decide +kernel) h
   (.scoped strat.toNat (.mapChain 219 [u.toNat] 0))
   (by simp [Steps.OwnAlias,hc,hs,hcc]) (by rfl)
   (by simp [Steps.RequestW,Steps.AccW,Steps.SkimW,Steps.BurnW,Steps.StratReqW,hc,hsender,hs,ht,haa,hun])
  rw [hf,strategy_words,FutureAprRequestCE.before_principal]
  simp [hu]
 theorem open_principal_zero (u : Address) : openAPR0Principal after u = 0 := by
  by_cases hu : u = user
  · subst u; exact user_open_zero
  · have hn : strategyOf after = strat := by decide +kernel
    unfold openAPR0Principal
    rw [hn,principal_other_zero u hu]
    split <;> rfl
 theorem after_not_apr0 : ¬OpenAPR0Accounting after := by
  intro h
  have hn : strategyOf after = strat := by decide +kernel
  simp only [OpenAPR0Accounting,hn,IdleCreditVault.apr0TotalPrincipal] at h
  simp_rw [open_principal_zero] at h
  rw [aggregate] at h
  simp only [Finset.sum_const_zero] at h
  exact (by decide +kernel : (1000281 : Uint256).val ≠ 0) h

end ParetoCreditVault.Audit.Verity.Source.Invariant.FutureCdoRequestCE

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Steps.Witness

/-- Controller witness (a) violates the source closed-pool domain. -/
theorem ClaimPhaseCE.excluded_closedPool : ¬ ClosedPoolAPR0 ClaimPhaseCE.before := by
  intro h
  have ht := (h (by decide +kernel) (by decide +kernel)).1
  exact (by decide +kernel :
    ClaimPhaseCE.before.storageWords
      (.contractSlot (strategyOf ClaimPhaseCE.before).toNat 218) ≠ 0) ht

/-- Controller witness (c) has a stamp strictly beyond the current epoch. -/
theorem FutureAprRequestCE.excluded_stampRange : ¬ APR0StampRange FutureAprRequestCE.before := by
  intro h
  have hb := (h user).1
  exact (by decide +kernel : ¬
    (FutureAprRequestCE.before.storageWords (.scoped
      (strategyOf FutureAprRequestCE.before).toNat (.mapChain 219 [user.toNat] 1))).val ≤
    (FutureAprRequestCE.before.storageWords
      (.contractSlot (strategyOf FutureAprRequestCE.before).toNat 216)).val) hb

/-- Controller witness (e) retains the same impossible future stamp. -/
theorem FutureCdoRequestCE.excluded_stampRange : ¬ APR0StampRange FutureCdoRequestCE.before := by
  intro h
  have hb := (h user).1
  exact (by decide +kernel : ¬
    (FutureCdoRequestCE.before.storageWords (.scoped
      (strategyOf FutureCdoRequestCE.before).toNat (.mapChain 219 [user.toNat] 1))).val ≤
    (FutureCdoRequestCE.before.storageWords
      (.contractSlot (strategyOf FutureCdoRequestCE.before).toNat 216)).val) hb

/-- Controller witness (d) has collected instant cash with no token backing. -/
theorem FinalizeReserveCE.excluded_collectedBacking :
    ¬ CollectedInstantReserveBacking FinalizeReserveCE.before := by
  intro h
  have hb := (h (by decide +kernel)).2
  exact (by decide +kernel : ¬
    (FinalizeReserveCE.before.storageWords
      (.contractSlot (strategyOf FinalizeReserveCE.before).toNat 222)).val +
      ((FinalizeReserveCE.before.storageWords (.scoped
        (strategyOf FinalizeReserveCE.before).toNat
        (.mapUint 229 (FinalizeReserveCE.before.storageWords
          (.contractSlot (strategyOf FinalizeReserveCE.before).toNat 216))))).val -
       (FinalizeReserveCE.before.storageWords
         (.contractSlot (strategyOf FinalizeReserveCE.before).toNat 212)).val) ≤
    (FinalizeReserveCE.before.storageWords (.scoped
      (tokenOf FinalizeReserveCE.before).toNat
      (.map 0 (strategyOf FinalizeReserveCE.before)))).val) hb

end ParetoCreditVault.Audit.Verity.Source.Invariant


namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
/-- Public-entry invariant repaired by the M4-5 controller review. Historical
candidate proofs above remain explicitly named CandidateInvD. Cash-ledger
coverage at finalization is supplied by CollectedInstantReserveBacking until
RECOVERY-1/LOSS-1 establishes the full collected and funded-unclaimed ledger. -/
structure Phase4Inv' (s : _root_.Verity.ContractState) : Prop where
  aa : EmptyOrCheckpoint s (aaOf s) Cdo.IdleCDOEpochVariant.priceAA.slot Cdo.IdleCDOEpochVariant.lastNAVAA.slot
  bb : EmptyOrCheckpoint s (bbOf s) Cdo.IdleCDOEpochVariant.priceBB.slot Cdo.IdleCDOEpochVariant.lastNAVBB.slot
  fee : FeeBound s
  apr0 : PhaseAPR0Accounting s
  no_orphans : NoOrphanReceipts s
  instant_epochs : ∀ e : _root_.Verity.Uint256,
    (s.storageWords (.scoped (strategyOf s).toNat (.mapUint 229 e))).val = instantEpochBucket s e
  reserve : ReserveBound s
  cdo_no_receipts : CdoNoReceipts s
  stamp_range : APR0StampRange s
  closed_pool : ClosedPoolAPR0 s

def Phase4InvD (s : _root_.Verity.ContractState) : Prop := DeployState s ∧ Phase4Inv' s

/-- M4-7(v), the public-entry gate used by ordinary deposits. -/
def RunningPaused (s : _root_.Verity.ContractState) : Prop :=
  s.readSlot Cdo.IdleCDOEpochVariant.isEpochRunning.slot ≠ 0 →
    s.readSlot Cdo.IdleCDOEpochVariant._paused.slot ≠ 0

/-- Strengthened public-entry domain. Phase 4 evidence remains explicitly
named Phase4InvD; its running-deposit witnesses are outside this domain. -/
structure Inv' (s : _root_.Verity.ContractState) extends Phase4Inv' s : Prop where
  running_paused : RunningPaused s
  tranches_distinct : aaOf s ≠ bbOf s

/-- Intermediate domain before distinct-tranche wiring was recorded. -/
def RunningInvD (s : _root_.Verity.ContractState) : Prop := Phase4InvD s ∧ RunningPaused s

def InvD (s : _root_.Verity.ContractState) : Prop := DeployState s ∧ Inv' s

theorem InvD.phase4 {s : _root_.Verity.ContractState} (h : InvD s) : Phase4InvD s :=
  ⟨h.1, h.2.toPhase4Inv'⟩


/-- Witness (a) is excluded by the closed-pool clause, not a refutation. -/
theorem ClaimPhaseCE.excluded_Phase4InvD : ¬ Phase4InvD ClaimPhaseCE.before :=
  fun h => ClaimPhaseCE.excluded_closedPool h.2.closed_pool

/-- Witness (c) is excluded by the stamp-range clause. -/
theorem FutureAprRequestCE.excluded_Phase4InvD : ¬ Phase4InvD FutureAprRequestCE.before :=
  fun h => FutureAprRequestCE.excluded_stampRange h.2.stamp_range

/-- Witness (e) is excluded by the stamp-range clause at the public CDO entry. -/
theorem FutureCdoRequestCE.excluded_Phase4InvD : ¬ Phase4InvD FutureCdoRequestCE.before :=
  fun h => FutureCdoRequestCE.excluded_stampRange h.2.stamp_range
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
set_option maxHeartbeats 2400000 in
/-- Witness (b) is expected source behavior. The default aggregate is zero
and therefore bounded by the surviving open user principal. -/
theorem StopPhaseCE.after_phaseAPR0 : PhaseAPR0Accounting StopPhaseCE.after := by
  constructor
  · intro h
    rw [StopPhaseCE.accounting_fields.2.2] at h
    exact False.elim ((by decide +kernel : (1 : _root_.Verity.Uint256) ≠ 0) h)
  · intro _
    change (StopPhaseCE.after.storageWords
      (.contractSlot (strategyOf StopPhaseCE.after).toNat 218)).val ≤ _
    have hz : (StopPhaseCE.after.storageWords
        (.contractSlot (strategyOf StopPhaseCE.after).toNat 218)).val = 0 := by
      simpa only [IdleCreditVault.apr0TotalPrincipal] using StopPhaseCE.accounting_fields.1
    rw [hz]
    exact Nat.zero_le _
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy
theorem phase4InvD_of_cdoShareFrame_repaired {s t : ContractState} (hi : Phase4InvD s)
    (hd : DeployState t) (hf : CdoShareFrame s t) : Phase4InvD t := by
  have hst : strategyOf t = strategyOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
  have htok : tokenOf t = tokenOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
  have haa : aaOf t = aaOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
  have hbb : bbOf t = bbOf s := congrArg wordToAddress
    (hf.addr.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
  have hns := Steps.natne hi.1.deployment.cdo.ne_strat.symm
  have hnu := Steps.natne hi.1.deployment.cdo.ne_tok.symm
  have hsupply (tr : Address) (hne : s.thisAddress ≠ tr) :
      Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr := by
    simp only [Price1Proof.supplyOf, hf.addr.this_eq, if_neg hne]
    exact hf.slots tr.toNat 2 (Steps.natne hne.symm) (by decide +kernel)
  have hm (n : Nat) (u : Address) (hn : n ≠ 101) :
      t.storageWords (.scoped (strategyOf s).toNat (.map n u)) =
      s.storageWords (.scoped (strategyOf s).toNat (.map n u)) :=
    hf.maps _ _ hns rfl (by simp [hn])
  have hc (n : Nat) (ks : List Nat) (o : Nat) :
      t.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) :=
    hf.maps _ _ hns rfl (by simp)
  have hu (n : Nat) (e : Uint256) :
      t.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) =
      s.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) :=
    hf.maps _ _ hns rfl (by simp)
  have hp (n : Nat) (hn : n ≠ 103) :
      t.storageWords (.contractSlot (strategyOf s).toNat n) =
      s.storageWords (.contractSlot (strategyOf s).toNat n) := hf.slots _ _ hns hn
  have hr (u : Address) : receiptShareBasis t u = receiptShareBasis s u := by
    unfold receiptShareBasis
    rw [hst, hm 209 u (by decide +kernel), hm 210 u (by decide +kernel),
      hm 227 u (by decide +kernel), hc 219 [u.toNat] 0, hc 219 [u.toNat] 2]
  refine ⟨hd, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold EmptyOrCheckpoint Checkpoint
    rw [haa, hsupply _ hi.1.deployment.cdo.ne_aa, hf.scalar, hf.scalar]
    exact hi.2.aa
  · unfold EmptyOrCheckpoint Checkpoint
    rw [hbb, hsupply _ hi.1.deployment.cdo.ne_bb, hf.scalar, hf.scalar]
    exact hi.2.bb
  · unfold FeeBound
    rw [hf.scalar]
    exact hi.2.fee
  · unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal
    simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber]
    simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst, hp 218 (by decide +kernel), hc, hp 216 (by decide +kernel), hf.scalar]
    exact hi.2.apr0
  · intro u
    rw [hr]
    by_cases he : u = s.thisAddress
    · subst u
      rw [hi.2.cdo_no_receipts]
      exact Nat.zero_le _
    · rw [hst, hf.maps _ _ hns rfl (by simp [he])]
      exact hi.2.no_orphans u
  · intro e
    unfold instantEpochBucket instantReceipt
    rw [hst, hu]
    simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hc]
    exact hi.2.instant_epochs e
  · unfold ReserveBound
    simp only [IdleCreditVault.defaultRecoveryReserve, Tokens.ERC20._balances]
    rw [hst, htok, hp 222 (by decide +kernel), hf.maps _ _ hnu rfl (by simp)]
    exact hi.2.reserve
  · unfold CdoNoReceipts
    rw [hf.addr.this_eq, hr]
    exact hi.2.cdo_no_receipts
  · unfold APR0StampRange
    simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst, hc, hp 216 (by decide +kernel)]
    exact hi.2.stamp_range
  · unfold ClosedPoolAPR0 openAPR0Principal
    simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst, hf.scalar, hp 218 (by decide +kernel), hc, hp 216 (by decide +kernel)]
    exact hi.2.closed_pool

theorem mintStrategyTokens_preserves_Phase4InvD {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : Phase4InvD s)
    (h : IdleCreditVault.mintStrategyTokens amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    Phase4InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hd := mintStrategyTokens_preserves_DeployState hi.1 h
  have hj := (Steps.strategy_mintStrategyTokens_success h).2
  have hj' : Steps.Jrnl
      (Steps.strategyMint (s.enterHop s.thisAddress (strategyOf s))
        (s.enterHop s.thisAddress (strategyOf s)).sender amount) t := hj
  have ha := (Steps.keep_strategyMint _ _ _).of_jrnl hj'
  apply phase4InvD_of_cdoShareFrame_repaired hi hd
  apply cdoShareFrame_of_strategyFrame (Steps.natne hi.1.deployment.cdo.ne_strat) ha
  intro k hn hm
  rw [hj'.sw]
  simp only [Steps.strategyMint, mapState_storageWords, ContractState.storageWords_writeMap]
  rw [if_neg (by simpa [ContractState.enterHop] using hm)]
  rw [ContractState.storageWords_writeSlot, if_neg (by simpa using hn)]

theorem burnStrategyTokens_preserves_Phase4InvD {s t : ContractState} {amount : Uint256} {v : Unit}
    (hi : Phase4InvD s)
    (h : IdleCreditVault.burnStrategyTokens amount
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
    Phase4InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
  have hd := burnStrategyTokens_preserves_DeployState hi.1 h
  have hj := (Steps.strategy_burnStrategyTokens_success h).2
  have ha' : Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s))
      (Steps.strategyBurn (s.enterHop s.thisAddress (strategyOf s))
        (s.enterHop s.thisAddress (strategyOf s)).sender amount) :=
    (Steps.AddrKeep.mapState _ _ _ _).trans (Steps.AddrKeep.writeSlot _ _ _)
  have ha := ha'.of_jrnl hj
  apply phase4InvD_of_cdoShareFrame_repaired hi hd
  apply cdoShareFrame_of_strategyFrame (Steps.natne hi.1.deployment.cdo.ne_strat) ha
  intro k hn hm
  rw [hj.sw]
  simp only [Steps.strategyBurn, ContractState.storageWords_writeSlot]
  rw [if_neg (by simpa using hn)]
  rw [mapState_storageWords, ContractState.storageWords_writeMap, if_neg (by simpa [ContractState.enterHop] using hm)]

end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
open ParetoCreditVault.Audit.Common.Exec
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- Lift checked historical evidence only after proving the two additional
source-domain clauses. The APR0 identity supplies both phase arms. -/
theorem phase4InvD_of_candidate {s : ContractState} (h : CandidateInvD s)
    (hst : APR0StampRange s) (hclosed : ClosedPoolAPR0 s) : Phase4InvD s :=
  ⟨h.1, h.2.aa, h.2.bb, h.2.fee, phaseAPR0Accounting_of_identity h.2.apr0,
    h.2.no_orphans, h.2.instant_epochs, h.2.reserve, h.2.cdo_no_receipts, hst, hclosed⟩

theorem CE4Deployed.before_stampRange : APR0StampRange CE4Deployed.before := by
  apply apr0StampRange_of_zero_stamps
  intro u
  have hn : strategyOf CE4Deployed.before = strat := CE4Deployed.before_wired.strat_eq
  rw [hn]
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  have hc : cdo.toNat = 7 := by decide +kernel
  have ha : aa.toNat = 1 := by decide +kernel
  have hb : bb.toNat = 2 := by decide +kernel
  simp [CE4Deployed.before, CE4.before, epochDD, epochBase, cdoBase,
    Links.writeKey, Links.writeScopedAddr, ContractState.writeContractSlot,
    ContractState.writeSlot, ContractState.writeAddrSlot, ContractState.withStorageWords,
    _root_.Verity.defaultState, hs, ht, hc, ha, hb]

theorem CE4Deployed.before_Phase4InvD : Phase4InvD CE4Deployed.before := by
  apply phase4InvD_of_candidate CE4Deployed.before_CandidateInvD CE4Deployed.before_stampRange
  intro h
  exact False.elim ((by decide +kernel :
    CE4Deployed.before.readSlot IdleCDOEpochVariant.epochEndDate.slot ≠ 0) h)

/-- A nonempty AA checkpoint and actual generated mint success inhabit the
repaired public-entry domain. -/
theorem StrategyShareNonvacuity.mint_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCreditVault.mintStrategyTokens 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB StrategyShareNonvacuity.mint_succeeds
  exact ⟨CE4Deployed.before, t, v, CE4Deployed.before_Phase4InvD, run_success_iff.mp h⟩

/-- The same nontrivial domain supports an actual generated burn success. -/
theorem StrategyShareNonvacuity.burn_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCreditVault.burnStrategyTokens 1 (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v, t, h⟩ := ok_of_okB StrategyShareNonvacuity.burn_succeeds
  exact ⟨CE4Deployed.before, t, v, CE4Deployed.before_Phase4InvD, run_success_iff.mp h⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CollectionClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem InvD_of_inflow_frame {s t : ContractState} (hi : Phase4InvD s) (hd : DeployState t)
 (hc : t.thisAddress = s.thisAddress)
 (hst : strategyOf t = strategyOf s) (htok : tokenOf t = tokenOf s)
 (haa : aaOf t = aaOf s) (hbb : bbOf t = bbOf s)
 (hslots : ∀ n, t.readSlot n = s.readSlot n)
 (hsupply : ∀ tr, Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr)
 (hss : ∀ n, n ≠ 211 → n ≠ 212 → t.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n))
 (hsm : ∀ k, k.isPlainNonSlot = true → (∀ e, k ≠ .mapUint 230 e) → t.storageWords (.scoped (strategyOf s).toNat k) = s.storageWords (.scoped (strategyOf s).toNat k))
 (hbal : (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
   (t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val) : Phase4InvD t := by
 have hmc (n : Nat) (ks : List Nat) (o : Nat) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) =
     s.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) :=
   hsm _ rfl (by intro e; simp)
 have hb (u : Address) : receiptShareBasis t u = receiptShareBasis s u := by
   unfold receiptShareBasis
   rw [hst,hsm _ rfl (by intro e; simp),hsm _ rfl (by intro e; simp),hsm _ rfl (by intro e; simp),hsm _ rfl (by intro e; simp),hsm _ rfl (by intro e; simp)]
 refine ⟨hd,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · unfold EmptyOrCheckpoint Checkpoint
   rw [haa,hsupply,hslots,hslots]
   exact hi.2.aa
 · unfold EmptyOrCheckpoint Checkpoint
   rw [hbb,hsupply,hslots,hslots]
   exact hi.2.bb
 · unfold FeeBound
   rw [hslots]
   exact hi.2.fee
 · unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst,hslots,hmc,hss 218 (by decide +kernel) (by decide +kernel),hss 216 (by decide +kernel) (by decide +kernel)]
   exact hi.2.apr0
 · intro u
   rw [hb,hst,hsm _ rfl (by intro e; simp)]
   exact hi.2.no_orphans u
 · intro e
   unfold instantEpochBucket instantReceipt
   simp only [hst]
   rw [hsm _ rfl (by intro e; simp)]
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hmc]
   exact hi.2.instant_epochs e
 · unfold ReserveBound
   simp only [IdleCreditVault.defaultRecoveryReserve,Tokens.ERC20._balances]
   rw [hst,htok,hss 222 (by decide +kernel) (by decide +kernel)]
   exact Nat.le_trans hi.2.reserve hbal
 · unfold CdoNoReceipts
   rw [hc,hb]
   exact hi.2.cdo_no_receipts
 · unfold APR0StampRange
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst,hmc,hss 216 (by decide +kernel) (by decide +kernel)]
   exact hi.2.stamp_range
 · unfold ClosedPoolAPR0 openAPR0Principal
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst,hslots,hmc,hss 218 (by decide +kernel) (by decide +kernel),hss 216 (by decide +kernel) (by decide +kernel)]
   exact hi.2.closed_pool

theorem instant_collection_frames_repaired {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {amount : Uint256} {v : Unit} (hi : Phase4InvD s) (hz : amount ≠ 0)
 (h : IdleCreditVault.collectInstantWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 ∃ b : ContractState, b = (s.enterHop s.thisAddress (strategyOf s)).writeSlot 212
     ((s.enterHop s.thisAddress (strategyOf s)).readSlot 212-amount) ∧
 Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s)) t ∧
 (∀ n, n ≠ 212 → t.readSlot n = (s.enterHop s.thisAddress (strategyOf s)).readSlot n) ∧
 (∀ k, k.isPlainNonSlot = true → t.storageWords k = (s.enterHop s.thisAddress (strategyOf s)).storageWords k) ∧
 (∀ n, t.storageWords (.contractSlot s.thisAddress.toNat n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot s.thisAddress.toNat n)) ∧
 (∀ c n, c ≠ (strategyOf s).toNat → t.storageWords (.contractSlot c n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot c n)) ∧
 (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
   (t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 have wi := strategyTokenState_enter hi.1
 have hn : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 obtain ⟨b,hbase,hamount,hf⟩ := instant_collect_transfer hz hn h
 have hbs (n : Nat) (h212 : n ≠ 212) : b.readSlot n = a.readSlot n := by
   rw [hbase]
   simp [ContractState.readSlot,ContractState.storage,ContractState.writeSlot,h212]
 have hbm (k : StorageKey) (hk : k.isPlainNonSlot = true) : b.storageWords k = a.storageWords k := by
   rw [hbase]
   have hh : k ≠ .slot 212 := by intro he; subst k; cases hk
   simp [ContractState.writeSlot,hh]
 have hbc (c n : Nat) : b.storageWords (.contractSlot c n) = a.storageWords (.contractSlot c n) := by
   rw [hbase]; simp [ContractState.writeSlot]
 have hbk (c : Nat) (k : StorageKey) : b.storageWords (.scoped c k) = a.storageWords (.scoped c k) := by
   rw [hbase]; simp [ContractState.writeSlot]
 have hbt : b.thisAddress = strategyOf s := by rw [hbase]; exact wi.this_eq
 have hba (n : Nat) : b.readAddrSlot n = a.readAddrSlot n := by
   rw [hbase]; simp [ContractState.readAddrSlot,ContractState.storageAddr,ContractState.writeSlot]
 have htok : b.readAddrSlot 204 = tokenOf s := (hba 204).trans wi.underlying_eq
 have hcdo : b.readAddrSlot 205 = s.thisAddress := (hba 205).trans wi.cdo_eq
 have hbkeep : Steps.AddrKeep a b := by
   refine ⟨?_,?_,?_⟩
   · rw [hbase]; rfl
   · rw [hbase]; rfl
   · intro k hk
     rw [hbase]
     cases k <;> simp [Steps.IsAddrKey] at hk
     all_goals simp [ContractState.writeSlot]
 have htkeep := hbkeep.trans (tokenHop_addrKeep hf)
 have hu : TokenConsistency b (tokenOf s) 0 2 := by
   constructor
   · simpa only [hbc,hbk,wi.underlying_eq] using wi.underlying.balances_le_supply
   · exact (b.storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
 have hab : amount.val ≤ (ClaimCore.ubal b (tokenOf s) s.thisAddress).val := by
   simpa only [htok,hcdo,Core.Uint256.le_def] using hamount
 have hp := xfer_receiver_increases (ClaimCore.ubal b (tokenOf s)) s.thisAddress (strategyOf s)
   amount (b.storageWords (.contractSlot (tokenOf s).toNat 2)).val hu.balances_le_supply
   hu.supply_lt_word hab hi.1.deployment.cdo.ne_strat
 refine ⟨b,hbase,htkeep,?_,?_,?_,?_,?_⟩
 · intro n hh
   change t.storageWords (.slot n) = _
   rw [hf.hslot]
   exact hbs n hh
 · intro k hk
   rw [hf.hplain k hk,hbm k hk]
 · intro n
   rw [hf.hoc _ _ (by rw [hbt]; exact Steps.natne hi.1.deployment.cdo.ne_strat)
     (by rw [htok]; exact Steps.natne hi.1.deployment.cdo.ne_tok),hbc]
 · intro c n hc
   by_cases he : c = (tokenOf s).toNat
   · rw [he,← htok,hf.htc,hbc]
   · rw [hf.hoc _ _ (by simpa only [hbt] using hc) (by simpa only [htok] using he),hbc]
 · have he := hf.hbal (strategyOf s)
   rw [htok,hcdo,hbt] at he
   change _ ≤ (ClaimCore.ubal t (tokenOf s) (strategyOf s)).val
   rw [he,hp]
   have hold : ClaimCore.ubal b (tokenOf s) (strategyOf s) = s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s))) := by
     unfold ClaimCore.ubal
     rw [hbk]
     simp [a,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
       hi.1.deployment.cdo.ne_tok.symm,hi.1.deployment.cdo.strat_ne_tok.symm,StorageKey.isPlainNonSlot]
   rw [hold]
   omega
theorem InvD_of_collection_effect {s t : ContractState} (hi : Phase4InvD s)
 (hd : DeployState (s.exitHop t s.thisAddress (strategyOf s)))
 (ha : Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s)) t)
 (hs : ∀ n,n ≠ 211 → n ≠ 212 → t.readSlot n = (s.enterHop s.thisAddress (strategyOf s)).readSlot n)
 (hm : ∀ k,k.isPlainNonSlot = true → (∀ e,k ≠ .mapUint 230 e) → t.storageWords k = (s.enterHop s.thisAddress (strategyOf s)).storageWords k)
 (hc : ∀ n,t.storageWords (.contractSlot s.thisAddress.toNat n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot s.thisAddress.toNat n))
 (hother : ∀ c n,c ≠ (strategyOf s).toNat → t.storageWords (.contractSlot c n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot c n))
 (hbal : (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
     (t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val) :
 Phase4InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hslots (n : Nat) : out.readSlot n = s.readSlot n := exitHop_slot_of_caller_frame s t _ _ hne hc n
 have hss (n : Nat) (h211 : n ≠ 211) (hn : n ≠ 212) :
   out.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) := by
   rw [ClaimCore.exitHop_contractSlot_callee s t _ _ hne n,← ClaimCore.enterHop_slot s _ _ n]
   exact hs n h211 hn
 have hsm (k : StorageKey) (hk : k.isPlainNonSlot = true) (h230 : ∀ e,k ≠ .mapUint 230 e) :
   out.storageWords (.scoped (strategyOf s).toNat k) = s.storageWords (.scoped (strategyOf s).toNat k) := by
   rw [ClaimCore.exitHop_scoped_callee s t _ _ hne k hk,hm k hk h230,ClaimCore.enterHop_plainNonSlot s _ _ k hk]
 have hsupply (tr : Address) : Price1Proof.supplyOf out tr = Price1Proof.supplyOf s tr := by
   simp only [Price1Proof.supplyOf,hao.this_eq,Tokens.IdleCDOTranche._totalSupply]
   by_cases hct : s.thisAddress = tr
   · subst tr
     simp only [if_pos rfl]
     exact hslots 2
   · rw [if_neg hct,if_neg hct]
     by_cases htr : tr.toNat = (strategyOf s).toNat
     · rw [htr,hss 2 (by decide +kernel) (by decide +kernel)]
     · rw [exitHop_contractSlot_third s t _ _ tr.toNat (Steps.natne (Ne.symm hct)) htr 2,hother _ _ htr]
       simp [ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
         Steps.natne (Ne.symm hct),htr]
 have hback : (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
   (out.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val := by
   rw [exitHop_scoped_third s t _ _ (tokenOf s).toNat (Steps.natne hi.1.deployment.cdo.ne_tok.symm)
     (Steps.natne hi.1.deployment.cdo.strat_ne_tok.symm)]
   exact hbal
 exact InvD_of_inflow_frame hi hd
   hao.this_eq hst htok haa hbb hslots hsupply hss hsm hback
theorem strategy_collectInstantWithdrawFunds_preserves_Phase4InvD_nonzero {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit}
 (hi : Phase4InvD s) (hz : amount ≠ 0)
 (h : IdleCreditVault.collectInstantWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 Phase4InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 obtain ⟨b,hb,ha,hs,hm,hc,hother,hbal⟩ := instant_collection_frames_repaired hi hz h
 exact InvD_of_collection_effect hi (strategy_collectInstantWithdrawFunds_preserves_DeployState hi.1 h)
   ha (fun n _ hn => hs n hn) (fun k hk _ => hm k hk) hc hother hbal

theorem strategy_collectInstantWithdrawFunds_preserves_Phase4InvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit}
 (hi : Phase4InvD s)
 (h : IdleCreditVault.collectInstantWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 Phase4InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 by_cases hz : amount = 0
 · subst amount
   rw [instant_collect_zero h]
   apply InvD_of_collection_effect hi
   · simpa only [instant_collect_zero h] using strategy_collectInstantWithdrawFunds_preserves_DeployState hi.1 h
   · exact Steps.AddrKeep.refl _
   · intro n _ _; rfl
   · intro k _ _; rfl
   · intro n; rfl
   · intro c n _; rfl
   · simp [ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
       hi.1.deployment.cdo.ne_tok.symm,hi.1.deployment.cdo.strat_ne_tok.symm,StorageKey.isPlainNonSlot]
 · exact strategy_collectInstantWithdrawFunds_preserves_Phase4InvD_nonzero hi hz h
theorem normal_collection_frames_repaired {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {amount : Uint256} {v : Unit} (hi : Phase4InvD s)
 (h : IdleCreditVault.collectWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 ∃ b : ContractState,b = Steps.lossCollectBasisState (s.enterHop s.thisAddress (strategyOf s)) amount ∧
 Steps.AddrKeep (s.enterHop s.thisAddress (strategyOf s)) t ∧
 (∀ n, n ≠ 211 → t.readSlot n = (s.enterHop s.thisAddress (strategyOf s)).readSlot n) ∧
 (∀ k, k.isPlainNonSlot = true → (∀ e,k ≠ .mapUint 230 e) → t.storageWords k = (s.enterHop s.thisAddress (strategyOf s)).storageWords k) ∧
 (∀ n, t.storageWords (.contractSlot s.thisAddress.toNat n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot s.thisAddress.toNat n)) ∧
 (∀ c n, c ≠ (strategyOf s).toNat → t.storageWords (.contractSlot c n) = (s.enterHop s.thisAddress (strategyOf s)).storageWords (.contractSlot c n)) ∧
 (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val ≤
   (t.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 have wi := strategyTokenState_enter hi.1
 have hn : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 obtain ⟨b,hbase,hamount,hf⟩ := normal_collect_transfer hn h
 have hbs (n : Nat) (h211 : n ≠ 211) : b.readSlot n = a.readSlot n := by
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simp [Steps.lossRecoveryCommitState,IdleCreditVault.pendingWithdraws,
     ContractState.readSlot,ContractState.storage,ContractState.writeSlot,ContractState.writeMapUint,h211]
 have hbm (k : StorageKey) (hk : k.isPlainNonSlot = true) (h230 : ∀ e,k ≠ .mapUint 230 e) : b.storageWords k = a.storageWords k := by
   have hh : k ≠ .slot 211 := by intro he; subst k; cases hk
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simp [Steps.lossRecoveryCommitState,IdleCreditVault.pendingWithdraws,
     IdleCreditVault.lossRecoveryPriceByEpoch,ContractState.writeSlot,ContractState.writeMapUint,hh,h230]
 have hbc (c n : Nat) : b.storageWords (.contractSlot c n) = a.storageWords (.contractSlot c n) := by
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simp [Steps.lossRecoveryCommitState,ContractState.writeSlot,ContractState.writeMapUint]
 have hbk (c : Nat) (k : StorageKey) : b.storageWords (.scoped c k) = a.storageWords (.scoped c k) := by
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simp [Steps.lossRecoveryCommitState,ContractState.writeSlot,ContractState.writeMapUint]
 have hbt : b.thisAddress = strategyOf s := by
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simpa [Steps.lossRecoveryCommitState] using wi.this_eq
 have hba (n : Nat) : b.readAddrSlot n = a.readAddrSlot n := by
   rw [hbase]
   dsimp only [Steps.lossCollectBasisState]
   split <;> simp [Steps.lossRecoveryCommitState,ContractState.readAddrSlot,ContractState.storageAddr,
     ContractState.writeSlot,ContractState.writeMapUint]
 have htok : b.readAddrSlot 204 = tokenOf s := (hba 204).trans wi.underlying_eq
 have hcdo : b.readAddrSlot 205 = s.thisAddress := (hba 205).trans wi.cdo_eq
 have hbkeep : Steps.AddrKeep a b := by
   refine ⟨?_,?_,?_⟩
   · rw [hbase]; dsimp only [Steps.lossCollectBasisState]; split <;> rfl
   · rw [hbase]; dsimp only [Steps.lossCollectBasisState]; split <;> rfl
   · intro k hk
     rw [hbase]
     cases k <;> simp [Steps.IsAddrKey] at hk
     all_goals dsimp only [Steps.lossCollectBasisState]
     all_goals split <;> simp [Steps.lossRecoveryCommitState,ContractState.writeSlot,ContractState.writeMapUint]
 have htkeep := hbkeep.trans (tokenHop_addrKeep hf)
 have hu : TokenConsistency b (tokenOf s) 0 2 := by
   constructor
   · simpa only [hbc,hbk,wi.underlying_eq] using wi.underlying.balances_le_supply
   · exact (b.storageWords (.contractSlot (tokenOf s).toNat 2)).isLt
 have hab : amount.val ≤ (ClaimCore.ubal b (tokenOf s) s.thisAddress).val := by
   simpa only [htok,hcdo,Core.Uint256.le_def] using hamount
 have hp := xfer_receiver_increases (ClaimCore.ubal b (tokenOf s)) s.thisAddress (strategyOf s)
   amount (b.storageWords (.contractSlot (tokenOf s).toNat 2)).val hu.balances_le_supply
   hu.supply_lt_word hab hi.1.deployment.cdo.ne_strat
 refine ⟨b,hbase,htkeep,?_,?_,?_,?_,?_⟩
 · intro n hh
   change t.storageWords (.slot n) = _
   rw [hf.hslot]
   exact hbs n hh
 · intro k hk h230
   rw [hf.hplain k hk,hbm k hk h230]
 · intro n
   rw [hf.hoc _ _ (by rw [hbt]; exact Steps.natne hi.1.deployment.cdo.ne_strat)
     (by rw [htok]; exact Steps.natne hi.1.deployment.cdo.ne_tok),hbc]
 · intro c n hc
   by_cases he : c = (tokenOf s).toNat
   · rw [he,← htok,hf.htc,hbc]
   · rw [hf.hoc _ _ (by simpa only [hbt] using hc) (by simpa only [htok] using he),hbc]
 · have he := hf.hbal (strategyOf s)
   rw [htok,hcdo,hbt] at he
   change _ ≤ (ClaimCore.ubal t (tokenOf s) (strategyOf s)).val
   rw [he,hp]
   have hold : ClaimCore.ubal b (tokenOf s) (strategyOf s) = s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s))) := by
     unfold ClaimCore.ubal
     rw [hbk]
     simp [a,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
       hi.1.deployment.cdo.ne_tok.symm,hi.1.deployment.cdo.strat_ne_tok.symm,StorageKey.isPlainNonSlot]
   rw [hold]
   omega

theorem strategy_collectWithdrawFunds_preserves_Phase4InvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {v : Unit}
 (hi : Phase4InvD s)
 (h : IdleCreditVault.collectWithdrawFunds ctx amount (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 Phase4InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 obtain ⟨b,hb,ha,hs,hm,hc,hother,hbal⟩ := normal_collection_frames_repaired hi h
 exact InvD_of_collection_effect hi (strategy_collectWithdrawFunds_preserves_DeployState hi.1 h)
   ha (fun n hn _ => hs n hn) hm hc hother hbal

end ParetoCreditVault.Audit.Verity.Source.Invariant.CollectionClosure

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
open ParetoCreditVault.Audit.Common.Exec
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem FundingNonvacuity.before_Phase4InvD : Phase4InvD FundingNonvacuity.before := by
  have hn : strategyOf FundingNonvacuity.before = strat := by decide +kernel
  have ho : strategyOf CE4Deployed.before = strat := CE4Deployed.before_wired.strat_eq
  have he : FundingNonvacuity.before.storageWords (.contractSlot strat.toNat 216) =
      CE4Deployed.before.storageWords (.contractSlot strat.toNat 216) := by decide +kernel
  apply phase4InvD_of_candidate FundingNonvacuity.before_CandidateInvD
  · simpa only [APR0StampRange, hn, ho, FundingNonvacuity.strategy_words, he] using
      CE4Deployed.before_stampRange
  · exact closedPoolAPR0_of_zero FundingNonvacuity.before_receipts_zero (by decide +kernel)

/-- Nonzero collected instant funding on a nonempty-tranche repaired state. -/
theorem FundingNonvacuity.instant_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCreditVault.collectInstantWithdrawFunds ctx 1
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB FundingNonvacuity.instant_succeeds
  have hc : FundingNonvacuity.before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf FundingNonvacuity.before = strat := by decide +kernel
  exact ⟨FundingNonvacuity.before,t,v,FundingNonvacuity.before_Phase4InvD,
    by simpa only [hc,hs] using run_success_iff.mp h⟩

/-- Nonzero normal funding on the same repaired state. -/
theorem FundingNonvacuity.normal_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCreditVault.collectWithdrawFunds ctx 1
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB FundingNonvacuity.normal_succeeds
  have hc : FundingNonvacuity.before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf FundingNonvacuity.before = strat := by decide +kernel
  exact ⟨FundingNonvacuity.before,t,v,FundingNonvacuity.before_Phase4InvD,
    by simpa only [hc,hs] using run_success_iff.mp h⟩

/-- Witness (d) is excluded from the permitted named finalization domain.
This states the missing ledger premise explicitly rather than claiming it
has already been established as an inductive Phase4InvD conjunct. -/
theorem FinalizeReserveCE.excluded_finalization_domain :
    ¬ (Phase4InvD FinalizeReserveCE.before ∧ CollectedInstantReserveBacking FinalizeReserveCE.before) :=
  fun h => FinalizeReserveCE.excluded_collectedBacking h.2

end ParetoCreditVault.Audit.Verity.Source.Invariant


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InstantRequestClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem strategy_requestInstantWithdraw_preserves_Phase4InvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {user : Address} {v : Unit}
 (hi : Phase4InvD s) (hneUser : user ≠ s.thisAddress)
 (h : IdleCreditVault.requestInstantWithdraw ctx amount user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 Phase4InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 have hf := ((strategy_requestInstantWithdraw_protected ctx amount user) a v t trivial h).1
 have hw : ClaimCore.OwnWorld a t := ⟨fun c n => hf.keys _ trivial,fun c k => hf.keys _ trivial⟩
 have ha : Steps.AddrKeep a t := by
   refine ⟨hf.this_eq,hf.sender_eq,?_⟩
   intro k hk
   cases k <;> simp [Steps.IsAddrKey] at hk
   all_goals exact hf.keys _ trivial
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hs (n : Nat) : out.readSlot n = s.readSlot n := ClaimCore.exitHop_slot s t _ _ hne hw n
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 have hps (n : Nat) : out.storageWords (.contractSlot (strategyOf s).toNat n) = t.storageWords (.slot n) := ClaimCore.exitHop_contractSlot_callee s t _ _ hne n
 have has : a.sender = s.thisAddress := rfl
 have hflag : a.readSlot 231 ≠ 0 := by
   change a.storageWords (.slot 231) ≠ 0
   rw [ClaimCore.enterHop_slot]
   exact hi.1.initialized
 have hj := Steps.requestInstantWithdraw_success ctx amount user (run_success_iff.mpr h)
 have hjsw (k : StorageKey) : t.storageWords k = (instantRequestState a amount user).storageWords k := by rw [hj]
 have hslots (n : Nat) (hn : n ≠ 212) : t.readSlot n = a.readSlot n := by
   change t.storageWords (.slot n) = _
   rw [hjsw]
   exact instant_slots_post a amount user hflag n hn
 have hsp (n : Nat) (hn : n ≠ 212) : out.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) := by
   rw [hps,← ClaimCore.enterHop_slot s _ _ n]
   exact hslots n hn
 have hapr (u : Address) (o : Nat) : out.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) = s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) := by
   rw [hpk _ rfl, Steps.requestInstantWithdraw_frame ctx amount user (run_success_iff.mpr h) _ (by simp [Steps.InstantRequestWrites]),hek _ rfl]
 have hpre (u : Address) : activeReceiptBasis a u = receiptShareBasis s u := by
   unfold activeReceiptBasis receiptShareBasis
   dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hek _ rfl,hek _ rfl,hek _ rfl,hek _ rfl,hek _ rfl]
 have hpost (u : Address) : receiptShareBasis out u = activeReceiptBasis t u := by
   unfold receiptShareBasis activeReceiptBasis
   rw [hst]
   dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hpk _ rfl,hpk _ rfl,hpk _ rfl,hpk _ rfl,hpk _ rfl]
 have hpreN : ∀ u, activeReceiptBasis a u ≤ (a.readMap 101 u).val := by
   intro u
   rw [hpre]
   change receiptShareBasis s u ≤ (a.storageWords (.map 101 u)).val
   rw [hek _ rfl]
   exact hi.2.no_orphans u
 have hpreC : activeReceiptBasis a a.sender = 0 := by
   rw [has,hpre]
   exact hi.2.cdo_no_receipts
 have hNo := instant_success_preserves_no_orphans (s := a) (t := t) (tokenConsistency_enterHop hi.1.strategy) hpreN hpreC (by simpa only [has] using hneUser) h
 have hAcct : ActiveInstantAccounting a := by
   intro e
   unfold activeInstantBucket
   dsimp only [ContractState.readMapUint,ContractState.storageMapUint,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hek _ rfl]
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hek (.mapChain 228 _ 0) rfl]
   exact hi.2.instant_epochs e
 have hAcctPost := instant_success_preserves_accounting hAcct h
 have hCpre : ActiveCdoNoReceipts a s.thisAddress := by
   simpa only [ActiveCdoNoReceipts,activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,has] using hpreC
 have hCpost := strategy_requestInstantWithdraw_preserves_ActiveCdoNoReceipts hCpre hneUser h
 have hsupply (tr : Address) (htr : s.thisAddress ≠ tr) : Price1Proof.supplyOf out tr = Price1Proof.supplyOf s tr := by
   simp only [Price1Proof.supplyOf,hao.this_eq,if_neg htr,Tokens.IdleCDOTranche._totalSupply]
   by_cases ht : tr.toNat = (strategyOf s).toNat
   · rw [ht,hsp 2 (by decide +kernel)]
   · exact ClaimCore.exitHop_contractSlot_other s t _ _ hne hw tr.toNat (Steps.natne htr.symm) ht 2
 refine ⟨strategy_requestInstantWithdraw_preserves_DeployState hi.1 h,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · unfold EmptyOrCheckpoint Checkpoint
   rw [haa,hsupply _ hi.1.deployment.cdo.ne_aa,hs,hs]
   exact hi.2.aa
 · unfold EmptyOrCheckpoint Checkpoint
   rw [hbb,hsupply _ hi.1.deployment.cdo.ne_bb,hs,hs]
   exact hi.2.bb
 · unfold FeeBound
   rw [hs]
   exact hi.2.fee
 · change PhaseAPR0Accounting out
   unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst,hs,hapr,hsp 218 (by decide +kernel),hsp 216 (by decide +kernel)]
   exact hi.2.apr0
 · intro u
   rw [hpost,hst,hpk _ rfl]
   exact hNo u
 · intro e
   change (out.storageWords (.scoped (strategyOf out).toNat (.mapUint 229 e))).val =
     ∑ u : Fin (2^160), (out.storageWords (.scoped (strategyOf out).toNat (.mapChain 228 [(Core.Address.ofNat u.val).toNat,e.val] 0))).val
   simp only [hst]
   rw [hpk (.mapUint 229 e) rfl]
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hpk (.mapChain 228 _ 0) rfl]
   exact hAcctPost e
 · unfold ReserveBound
   rw [hst,htok,hsp _ (by decide +kernel),ClaimCore.exitHop_scoped_other s t _ _ hne hw (tokenOf s).toNat (Steps.natne hi.1.deployment.cdo.ne_tok.symm) (Steps.natne hi.1.deployment.cdo.strat_ne_tok.symm)]
   exact hi.2.reserve
 · unfold CdoNoReceipts
   rw [hao.this_eq,hpost]
   simpa only [ActiveCdoNoReceipts,activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain] using hCpost


 · change APR0StampRange out
   unfold APR0StampRange
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst,hapr,hsp 216 (by decide +kernel)]
   exact hi.2.stamp_range
 · change ClosedPoolAPR0 out
   unfold ClosedPoolAPR0 openAPR0Principal
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst,hs,hapr,hsp 218 (by decide +kernel),hsp 216 (by decide +kernel)]
   exact hi.2.closed_pool

end ParetoCreditVault.Audit.Verity.Source.Invariant.InstantRequestClosure


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InstantClaimClosure
open InstantRequestClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem strategy_claimInstantWithdrawRequest_preserves_Phase4InvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Unit}
 (hi : Phase4InvD s)
 (h : IdleCreditVault.claimInstantWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 Phase4InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 obtain ⟨hf,ht⟩ := strategyTokenFrm_claimInstantWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
   a v t (strategyTokenState_enter hi.1) h
 have ha : Steps.AddrKeep a t := hf.addr
 have hSU : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   have wi := strategyTokenState_enter hi.1
   dsimp only [a]
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hs (n : Nat) : out.readSlot n = s.readSlot n := strategyToken_exit_callerSlot hi.1 hf n
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 have hps (n : Nat) : out.storageWords (.contractSlot (strategyOf s).toNat n) = t.storageWords (.slot n) := ClaimCore.exitHop_contractSlot_callee s t _ _ hne n
 have has : a.sender = s.thisAddress := rfl
 have hsp (n : Nat) (h103 : n ≠ 103) (h212 : n ≠ 212) (h222 : n ≠ 222) :
   out.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) := by
   rw [hps,← ClaimCore.enterHop_slot s _ _ n]
   exact Steps.claimInstantWithdrawRequest_frame hSU h (.slot n) (Or.inl rfl)
     (by intro e; simp [Steps.DefaultInstantKey,h103,h212,h222])
 have hapr (u : Address) (o : Nat) : out.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) = s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] o)) := by
   rw [hpk _ rfl, Steps.claimInstantWithdrawRequest_frame hSU h _ (Or.inr rfl)
     (by intro e; simp [Steps.DefaultInstantKey]),hek _ rfl]
 have hpre (u : Address) : activeReceiptBasis a u = receiptShareBasis s u := by
   unfold activeReceiptBasis receiptShareBasis
   dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hek _ rfl,hek _ rfl,hek _ rfl,hek _ rfl,hek _ rfl]
 have hpost (u : Address) : receiptShareBasis out u = activeReceiptBasis t u := by
   unfold receiptShareBasis activeReceiptBasis
   rw [hst]
   dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hpk _ rfl,hpk _ rfl,hpk _ rfl,hpk _ rfl,hpk _ rfl]
 have hpreN : ∀ u, activeReceiptBasis a u ≤ (a.readMap 101 u).val := by
   intro u
   rw [hpre]
   change receiptShareBasis s u ≤ (a.storageWords (.map 101 u)).val
   rw [hek _ rfl]
   exact hi.2.no_orphans u
 have hpreC : activeReceiptBasis a a.sender = 0 := by
   rw [has,hpre]
   exact hi.2.cdo_no_receipts
 have hNo := instant_claim_preserves_no_orphans hSU hpreN h
 have hAcct : ActiveInstantAccounting a := by
   intro e
   unfold activeInstantBucket
   dsimp only [ContractState.readMapUint,ContractState.storageMapUint,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hek _ rfl]
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hek (.mapChain 228 _ 0) rfl]
   exact hi.2.instant_epochs e
 have hAcctPost := instant_claim_preserves_accounting hSU hAcct h
 have hCpre : ActiveCdoNoReceipts a s.thisAddress := by
   simpa only [ActiveCdoNoReceipts,activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,has] using hpreC
 have hCpost := instant_claim_preserves_cdo_receipts hSU hCpre h
 have hReservePre : ActiveReserveBound a := by
   have wi := strategyTokenState_enter hi.1
   unfold ActiveReserveBound
   rw [wi.underlying_eq,wi.this_eq]
   change (a.storageWords (.slot 222)).val ≤ (a.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val
   rw [ClaimCore.enterHop_slot]
   simpa [a,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
    hi.1.deployment.cdo.ne_tok.symm,hi.1.deployment.cdo.strat_ne_tok.symm,StorageKey.isPlainNonSlot] using (show (s.storageWords (.contractSlot (strategyOf s).toNat 222)).val ≤
      (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val from hi.2.reserve)
 have hReservePost := instant_claim_preserves_reserve hSU hReservePre h
 have hsupply (tr : Address) (htr : s.thisAddress ≠ tr) : Price1Proof.supplyOf out tr = Price1Proof.supplyOf s tr := by
   simp only [Price1Proof.supplyOf,hao.this_eq,if_neg htr,Tokens.IdleCDOTranche._totalSupply]
   by_cases he : tr.toNat = (strategyOf s).toNat
   · rw [he,hsp 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
   · rw [exitHop_contractSlot_other_word s t s.thisAddress (strategyOf s) tr.toNat 2
       (Steps.natne htr.symm) he,instant_claim_foreign_slots hSU h tr.toNat 2 (by change tr.toNat ≠ (strategyOf s).toNat; exact he)]
     simp [a,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
       Steps.natne htr.symm,he]
 refine ⟨strategy_claimInstantWithdrawRequest_preserves_DeployState hi.1 h,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · unfold EmptyOrCheckpoint Checkpoint
   rw [haa,hsupply _ hi.1.deployment.cdo.ne_aa,hs,hs]
   exact hi.2.aa
 · unfold EmptyOrCheckpoint Checkpoint
   rw [hbb,hsupply _ hi.1.deployment.cdo.ne_bb,hs,hs]
   exact hi.2.bb
 · unfold FeeBound
   rw [hs]
   exact hi.2.fee
 · change PhaseAPR0Accounting out
   unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst,hs,hapr,hsp 218 (by decide +kernel) (by decide +kernel) (by decide +kernel),hsp 216 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
   exact hi.2.apr0
 · intro u
   rw [hpost,hst,hpk _ rfl]
   exact hNo u
 · intro e
   change (out.storageWords (.scoped (strategyOf out).toNat (.mapUint 229 e))).val =
     ∑ u : Fin (2^160), (out.storageWords (.scoped (strategyOf out).toNat (.mapChain 228 [(Core.Address.ofNat u.val).toNat,e.val] 0))).val
   simp only [hst]
   rw [hpk (.mapUint 229 e) rfl]
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hpk (.mapChain 228 _ 0) rfl]
   exact hAcctPost e
 · change (out.storageWords (.contractSlot (strategyOf out).toNat 222)).val ≤
     (out.storageWords (.scoped (tokenOf out).toNat (.map 0 (strategyOf out)))).val
   rw [hst,htok,hps 222,exitHop_scoped_other_word s t s.thisAddress (strategyOf s) (tokenOf s).toNat
     (.map 0 (strategyOf s)) (Steps.natne hi.1.deployment.cdo.ne_tok.symm)
     (Steps.natne hi.1.deployment.cdo.strat_ne_tok.symm)]
   simpa only [ActiveReserveBound,ht.this_eq,ht.underlying_eq,ClaimCore.ubal,
     ContractState.readSlot,ContractState.storage] using hReservePost
 · unfold CdoNoReceipts
   rw [hao.this_eq,hpost]
   simpa only [ActiveCdoNoReceipts,activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain] using hCpost


 · change APR0StampRange out
   unfold APR0StampRange
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst,hapr,hsp 216 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
   exact hi.2.stamp_range
 · change ClosedPoolAPR0 out
   unfold ClosedPoolAPR0 openAPR0Principal
   simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, hst,hs,hapr,hsp 218 (by decide +kernel) (by decide +kernel) (by decide +kernel),hsp 216 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
   exact hi.2.closed_pool

theorem cdo_claimInstantWithdrawRequest_preserves_Phase4InvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : Phase4InvD s)
 (h : Cdo.IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t) :
 Phase4InvD t := by
 simp only [Cdo.IdleCDOEpochVariant.claimInstantWithdrawRequest,
  Cdo.IdleCDOEpochVariant._strategyClaimInstantWithdrawRequest,bind_assoc_c,pure_bind_c] at h
 peel allowed q1 hAllowed
 obtain ⟨rfl,rfl⟩ := getStorage_inv hAllowed
 peel guard q2 hGuard
 cases guard
 obtain ⟨_,rfl⟩ := Steps.stopEpoch_checkNotAllowed_success _ _ _ hGuard
 peel strat q3 hStrat
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hStrat
 peel sender q4 hSender
 obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
 obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.1.deployment.cdo.ne_strat).mp h
 exact strategy_claimInstantWithdrawRequest_preserves_Phase4InvD hi hq

end ParetoCreditVault.Audit.Verity.Source.Invariant.InstantClaimClosure

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open scoped BigOperators
open ParetoCreditVault.Audit.Common.Exec
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem ClaimNonvacuity.apr0_words (instant : Bool) (u : Address) (o : Nat) :
    (ClaimNonvacuity.before instant).storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] o)) =
      CE4Deployed.before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] o)) := by
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  cases instant <;> simp [ClaimNonvacuity.before, Links.writeKey, ContractState.writeSlot, hs, ht]

theorem ClaimNonvacuity.before_Phase4InvD (instant : Bool) : Phase4InvD (ClaimNonvacuity.before instant) := by
  apply phase4InvD_of_candidate (ClaimNonvacuity.before_CandidateInvD instant)
  · have hn : strategyOf (ClaimNonvacuity.before instant) = strat := by cases instant <;> decide +kernel
    have ho : strategyOf CE4Deployed.before = strat := CE4Deployed.before_wired.strat_eq
    have he : (ClaimNonvacuity.before instant).storageWords (.contractSlot strat.toNat 216) =
        CE4Deployed.before.storageWords (.contractSlot strat.toNat 216) := by cases instant <;> decide +kernel
    simpa only [APR0StampRange,hn,ho,ClaimNonvacuity.apr0_words,he] using CE4Deployed.before_stampRange
  · intro _ _
    constructor
    · cases instant <;> decide +kernel
    · simp only [IdleCreditVault.apr0TotalPrincipal, IdleCreditVault.epochNumber, ClaimNonvacuity.open_principal_zero]
      exact Finset.sum_const_zero

theorem RequestNonvacuity.instant_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    RequestNonvacuity.user ≠ s.thisAddress ∧
    IdleCreditVault.requestInstantWithdraw ctx 1000000000 RequestNonvacuity.user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB RequestNonvacuity.instant_succeeds
  exact ⟨CE4Deployed.before,t,v,CE4Deployed.before_Phase4InvD,by decide +kernel,run_success_iff.mp h⟩

theorem ClaimNonvacuity.instant_cdo_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCDOEpochVariant.claimInstantWithdrawRequest ctx s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB ClaimNonvacuity.instant_cdo_succeeds
  exact ⟨ClaimNonvacuity.before true,t,v,ClaimNonvacuity.before_Phase4InvD true,run_success_iff.mp h⟩

theorem ClaimNonvacuity.instant_strategy_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCreditVault.claimInstantWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB ClaimNonvacuity.instant_strategy_succeeds
  have hc : (ClaimNonvacuity.before true).thisAddress = cdo := by decide +kernel
  have hs : strategyOf (ClaimNonvacuity.before true) = strat := by decide +kernel
  exact ⟨ClaimNonvacuity.before true,t,v,ClaimNonvacuity.before_Phase4InvD true,
    by simpa only [hc,hs] using run_success_iff.mp h⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant








namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem RequestNonvacuity.normal_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    RequestNonvacuity.user ≠ s.thisAddress ∧
    IdleCreditVault.requestWithdraw ctx 1000000 RequestNonvacuity.user 1000000
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB RequestNonvacuity.normal_succeeds
  have href : RefinesPareto ctx CE4Deployed.before.thisAddress
      (strategyOf CE4Deployed.before) (tokenOf CE4Deployed.before) := by
    change RefinesPareto ctx cdo strat tok
    exact pareto_refines cdo strat tok
  exact ⟨CE4Deployed.before,t,v,CE4Deployed.before_Phase4InvD,href,by decide +kernel,run_success_iff.mp h⟩

theorem CdoRequestNonvacuity.before_Phase4InvD : Phase4InvD CdoRequestNonvacuity.before := by
  apply phase4InvD_of_candidate CdoRequestNonvacuity.before_CandidateInvD
  · intro u
    have hn : strategyOf CdoRequestNonvacuity.before = strat := by decide +kernel
    have ho : strategyOf CE4Deployed.before = strat := CE4Deployed.before_wired.strat_eq
    have he : CdoRequestNonvacuity.before.storageWords (.contractSlot strat.toNat 216) =
        CE4Deployed.before.storageWords (.contractSlot strat.toNat 216) := by decide +kernel
    simpa only [hn,ho,CdoRequestNonvacuity.strategy_words,he]
      using CE4Deployed.before_stampRange u
  · exact closedPoolAPR0_of_zero CdoRequestNonvacuity.before_receipts_zero (by decide +kernel)

theorem CdoRequestNonvacuity.repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    CdoDoesNotRequestItself s ∧
    IdleCDOEpochVariant.requestWithdraw ctx 1000000000000000000 aa s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB CdoRequestNonvacuity.succeeds
  exact ⟨CdoRequestNonvacuity.before,t,v,CdoRequestNonvacuity.before_Phase4InvD,
    by unfold CdoDoesNotRequestItself; decide +kernel,run_success_iff.mp h⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
/-- The expected borrower-default witness is inside the repaired entry
domain: its running pool is open and all APR0 stamps are zero. -/
theorem StopPhaseCE.before_Phase4InvD : Phase4InvD StopPhaseCE.before := by
  apply phase4InvD_of_candidate StopPhaseCE.before_CandidateInvD
  · apply apr0StampRange_of_zero_stamps
    intro u
    have hn : strategyOf StopPhaseCE.before = strat := by decide +kernel
    have ho : strategyOf CE4Deployed.before = strat := CE4Deployed.before_wired.strat_eq
    have hz : StopPhaseCE.before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) =
        CE4Deployed.before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) := by
      rw [StopPhaseCE.scoped_words]
      have hs : strat.toNat = 3 := by decide +kernel
      simp [AprPrepareCE.before,LegacyReset.before,Links.writeKey,ContractState.writeSlot,
        ContractState.writeContractSlot,ContractState.withStorageWords,hs]
    rw [hn,hz]
    apply Core.Uint256.ext
    have hr := (CE4Deployed.before_stampRange u).1
    have he : CE4Deployed.before.storageWords (.contractSlot strat.toNat 216) = 0 := by decide +kernel
    rw [ho,he] at hr
    exact Nat.eq_zero_of_le_zero hr
  · intro he _
    have hx := StopPhaseCE.entry_fields.2.1
    rw [he] at hx
    exact False.elim ((by decide +kernel : (0 : Uint256) ≠ 1000) hx)

/-- Default preparation is reachable from the repaired entry domain and
leaves the permitted zero-total upper bound against surviving principal. -/
theorem StopPhaseCE.phase_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCDOEpochVariant.stopEpoch ctx 7 0 s = .success v t ∧ PhaseAPR0Accounting t := by
  obtain ⟨v,h⟩ := StopPhaseCE.actual_success
  exact ⟨StopPhaseCE.before,StopPhaseCE.after,v,StopPhaseCE.before_Phase4InvD,h,StopPhaseCE.after_phaseAPR0⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem DepositNonvacuity.before_Phase4InvD : Phase4InvD DepositNonvacuity.before := by
  have hn : strategyOf DepositNonvacuity.before = strat := by decide +kernel
  have ho : strategyOf CE4Deployed.before = strat := CE4Deployed.before_wired.strat_eq
  have he : DepositNonvacuity.before.storageWords (.contractSlot strat.toNat 216) =
      CE4Deployed.before.storageWords (.contractSlot strat.toNat 216) := by decide +kernel
  apply phase4InvD_of_candidate DepositNonvacuity.before_CandidateInvD
  · simpa only [APR0StampRange, hn, ho, DepositNonvacuity.strategy_words, he] using
      CE4Deployed.before_stampRange
  · exact closedPoolAPR0_of_zero DepositNonvacuity.before_receipts_zero (by decide +kernel)

theorem DepositNonvacuity.creditAA_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCDOCreditVault.depositAA ctx 1000000 s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB DepositNonvacuity.creditAA_succeeds
  exact ⟨DepositNonvacuity.before,t,v,DepositNonvacuity.before_Phase4InvD,run_success_iff.mp h⟩

theorem DepositNonvacuity.creditBB_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCDOCreditVault.depositBB ctx 1000000 s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB DepositNonvacuity.creditBB_succeeds
  exact ⟨DepositNonvacuity.before,t,v,DepositNonvacuity.before_Phase4InvD,run_success_iff.mp h⟩

theorem DepositNonvacuity.epochAA_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCDOEpochVariant.depositAA ctx 1000000 s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB DepositNonvacuity.epochAA_succeeds
  exact ⟨DepositNonvacuity.before,t,v,DepositNonvacuity.before_Phase4InvD,run_success_iff.mp h⟩

theorem DepositNonvacuity.epochBB_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCDOEpochVariant.depositBB ctx 1000000 s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB DepositNonvacuity.epochBB_succeeds
  exact ⟨DepositNonvacuity.before,t,v,DepositNonvacuity.before_Phase4InvD,run_success_iff.mp h⟩

theorem cdo_depositDuringEpoch_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCDOEpochVariant.depositDuringEpoch ctx 1000000 aa s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB CE4Deployed.succeeds_true
  exact ⟨CE4Deployed.before,t,v,CE4Deployed.before_Phase4InvD,run_success_iff.mp h⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem invD_repaired_nonvacuous : ∃ s : ContractState, Phase4InvD s :=
  ⟨CE4Deployed.before, CE4Deployed.before_Phase4InvD⟩

theorem ClaimNonvacuity.normal_cdo_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB ClaimNonvacuity.normal_cdo_succeeds
  exact ⟨ClaimNonvacuity.before false,t,v,ClaimNonvacuity.before_Phase4InvD false,run_success_iff.mp h⟩

theorem ClaimNonvacuity.normal_strategy_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    IdleCreditVault.claimWithdrawRequest ctx user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB ClaimNonvacuity.normal_strategy_succeeds
  have hc : (ClaimNonvacuity.before false).thisAddress = cdo := by decide +kernel
  have hs : strategyOf (ClaimNonvacuity.before false) = strat := by decide +kernel
  exact ⟨ClaimNonvacuity.before false,t,v,ClaimNonvacuity.before_Phase4InvD false,
    by simpa only [hc,hs] using run_success_iff.mp h⟩

theorem FinalizationNonvacuity.before_Phase4InvD : Phase4InvD FinalizationNonvacuity.before := by
  have hn : strategyOf FinalizationNonvacuity.before = strat := by decide +kernel
  have ho : strategyOf CE4Deployed.before = strat := CE4Deployed.before_wired.strat_eq
  have he : FinalizationNonvacuity.before.storageWords (.contractSlot strat.toNat 216) =
      CE4Deployed.before.storageWords (.contractSlot strat.toNat 216) := by decide +kernel
  apply phase4InvD_of_candidate FinalizationNonvacuity.before_CandidateInvD
  · simpa only [APR0StampRange,hn,ho,FinalizationNonvacuity.strategy_words,he] using
      CE4Deployed.before_stampRange
  · exact closedPoolAPR0_of_zero FinalizationNonvacuity.before_receipts_zero (by decide +kernel)

theorem FinalizationNonvacuity.before_collectedBacking :
    CollectedInstantReserveBacking FinalizationNonvacuity.before :=
  collectedInstantReserveBacking_of_zero_pending (by decide +kernel)

theorem FinalizationNonvacuity.cdo_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    CollectedInstantReserveBacking s ∧
    IdleCDOEpochVariant.finalizeDefault ctx 1000000 user s = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB FinalizationNonvacuity.cdo_succeeds
  exact ⟨FinalizationNonvacuity.before,t,v,FinalizationNonvacuity.before_Phase4InvD,
    FinalizationNonvacuity.before_collectedBacking,run_success_iff.mp h⟩

theorem FinalizationNonvacuity.strategy_repaired_nonvacuous : ∃ s t v, Phase4InvD s ∧
    CollectedInstantReserveBacking s ∧
    IdleCreditVault.finalizeDefaultRecovery ctx 1000000 user
      (s.enterHop s.thisAddress (strategyOf s)) = .success v t := by
  obtain ⟨v,t,h⟩ := ok_of_okB FinalizationNonvacuity.strategy_succeeds
  have hc : FinalizationNonvacuity.before.thisAddress = cdo := by decide +kernel
  have hs : strategyOf FinalizationNonvacuity.before = strat := by decide +kernel
  exact ⟨FinalizationNonvacuity.before,t,v,FinalizationNonvacuity.before_Phase4InvD,
    FinalizationNonvacuity.before_collectedBacking,by simpa only [hc,hs] using run_success_iff.mp h⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CreditDepositRunningCE
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before := StopPhaseCE.before
def entry (bbEntry : Bool) := if bbEntry then IdleCDOCreditVault.depositBB ctx 1 else IdleCDOCreditVault.depositAA ctx 1
def result (bbEntry : Bool) := (entry bbEntry).run before
def after (bbEntry : Bool) := match result bbEntry with | .success _ t => t | .revert _ t => t
attribute [local irreducible] after

theorem before_Phase4InvD : Phase4InvD before := StopPhaseCE.before_Phase4InvD

theorem succeeds (bbEntry : Bool) : okB (result bbEntry) = true := by
  cases bbEntry <;> decide +kernel

theorem actual_success (bbEntry : Bool) : ∃ v, entry bbEntry before = .success v (after bbEntry) := by
  obtain ⟨v,t,h⟩ := ok_of_okB (succeeds bbEntry)
  have ht : after bbEntry = t := by simp [after,h]
  exact ⟨v,by simpa only [ht] using run_success_iff.mp h⟩

theorem before_fields : before.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 1 ∧
    before.storageWords (.contractSlot strat.toNat 218) = 200 ∧
    before.storageWords (.contractSlot strat.toNat 216) = 0 := by decide +kernel

theorem after_fields (bbEntry : Bool) : strategyOf (after bbEntry) = strat ∧
    (after bbEntry).storageWords (.contractSlot strat.toNat 218) = 200 ∧
    (after bbEntry).storageWords (.contractSlot strat.toNat 216) = 1 ∧
    (after bbEntry).readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by
  cases bbEntry <;> decide +kernel

theorem stamp_kept (bbEntry : Bool) (u : Address) :
    (after bbEntry).storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) =
      before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) := by
  obtain ⟨v,h⟩ := actual_success bbEntry
  have hw : CdoWired strat tok aa bb before := by
    simpa only [show strategyOf before = strat from by decide +kernel,
      show tokenOf before = tok from by decide +kernel,
      show aaOf before = aa from by decide +kernel,
      show bbOf before = bb from by decide +kernel] using before_Phase4InvD.1.deployment.cdo
  have hc : before.thisAddress = cdo := by decide +kernel
  have href : RefinesPareto ctx before.thisAddress strat tok := by
    rw [hc]; exact pareto_refines cdo strat tok
  cases bbEntry
  · exact depositAA_frame href hw h _ (by simp [OwnAlias,hc]; decide +kernel) (by rfl)
      (by simp [DepositW,AccW])
  · exact depositBB_frame href hw h _ (by simp [OwnAlias,hc]; decide +kernel) (by rfl)
      (by simp [DepositW,AccW])

theorem open_principal_zero (bbEntry : Bool) (u : Address) : openAPR0Principal (after bbEntry) u = 0 := by
  have hr := (before_Phase4InvD.2.stamp_range u).1
  have hs : strategyOf before = strat := by decide +kernel
  rw [hs,before_fields.2.2] at hr
  have hz : before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0 :=
    Core.Uint256.ext (Nat.eq_zero_of_le_zero hr)
  have hstamp : (after bbEntry).storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0 :=
    (stamp_kept bbEntry u).trans hz
  have hepoch : (after bbEntry).storageWords (.contractSlot strat.toNat IdleCreditVault.epochNumber.slot) = 1 := by
    simpa only [IdleCreditVault.epochNumber] using (after_fields bbEntry).2.2.1
  unfold openAPR0Principal
  apply if_neg
  rw [(after_fields bbEntry).1,hstamp,hepoch]
  decide +kernel

theorem after_not_Phase4InvD (bbEntry : Bool) : ¬ Phase4InvD (after bbEntry) := by
  intro hi
  have h := hi.2.apr0.1 (after_fields bbEntry).2.2.2
  unfold OpenAPR0Accounting at h
  simp only [IdleCreditVault.apr0TotalPrincipal] at h
  simp_rw [open_principal_zero] at h
  rw [Finset.sum_const_zero,(after_fields bbEntry).1,(after_fields bbEntry).2.1] at h
  contradiction

theorem credit_depositAA_breaks_Phase4InvD : ∃ s t v, Phase4InvD s ∧
    IdleCDOCreditVault.depositAA ctx 1 s = .success v t ∧ ¬ Phase4InvD t := by
  obtain ⟨v,h⟩ := actual_success false
  exact ⟨before,after false,v,before_Phase4InvD,h,after_not_Phase4InvD false⟩

theorem credit_depositBB_breaks_Phase4InvD : ∃ s t v, Phase4InvD s ∧
    IdleCDOCreditVault.depositBB ctx 1 s = .success v t ∧ ¬ Phase4InvD t := by
  obtain ⟨v,h⟩ := actual_success true
  exact ⟨before,after true,v,before_Phase4InvD,h,after_not_Phase4InvD true⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.CreditDepositRunningCE


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.FundedTranchesNonvacuity
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.StopWitness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before : ContractState :=
  let s := FundedStopNonvacuity.before.writeContractSlot aaAddr.toNat 2 50
  let s := s.writeContractSlot bbAddr.toNat 2 50
  let s := s.writeSlot IdleCDOEpochVariant.lastNAVBB.slot 100
  s.writeSlot IdleCDOEpochVariant.priceBB.slot 1000000000000000000

theorem strategy_words (k : StorageKey) :
    before.storageWords (.scoped stratAddr.toNat k) =
      FundedStopNonvacuity.before.storageWords (.scoped stratAddr.toNat k) := by
  have ha : aaAddr.toNat = 5 := by decide +kernel
  have hb : bbAddr.toNat = 6 := by decide +kernel
  have hs : stratAddr.toNat = 3 := by decide +kernel
  simp [before,ContractState.writeSlot,ContractState.writeContractSlot,
    ContractState.withStorageWords,ha,hb,hs]

theorem underlying_words (k : StorageKey) :
    before.storageWords (.scoped tokAddr.toNat k) =
      FundedStopNonvacuity.before.storageWords (.scoped tokAddr.toNat k) := by
  have ha : aaAddr.toNat = 5 := by decide +kernel
  have hb : bbAddr.toNat = 6 := by decide +kernel
  have ht : tokAddr.toNat = 4 := by decide +kernel
  simp [before,ContractState.writeSlot,ContractState.writeContractSlot,
    ContractState.withStorageWords,ha,hb,ht]

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hn : strategyOf before = stratAddr := by decide +kernel
  have ho : strategyOf FundedStopNonvacuity.before = stratAddr := by decide +kernel
  simpa only [ReceiptWordsZero,hn,ho,strategy_words] using FundedStopNonvacuity.before_receipts_zero

theorem before_deployState : DeployState before := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · have hn : tokenOf before = tokAddr := by decide +kernel
    rw [hn]
    constructor
    · have hSupply : before.storageWords (.contractSlot tokAddr.toNat 2) =
          FundedStopNonvacuity.before.storageWords (.contractSlot tokAddr.toNat 2) := by decide +kernel
      simpa only [Tokens.ERC20._balances, Tokens.ERC20._totalSupply,underlying_words,hSupply]
        using FundedStopNonvacuity.underlying_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot tokAddr.toNat 2)).isLt
  · have hn : strategyOf before = stratAddr := by decide +kernel
    rw [hn]
    constructor
    · have hSupply : before.storageWords (.contractSlot stratAddr.toNat 103) =
          FundedStopNonvacuity.before.storageWords (.contractSlot stratAddr.toNat 103) := by decide +kernel
      simpa only [ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply,strategy_words,hSupply]
        using FundedStopNonvacuity.strategy_consistent.balances_le_supply
    · exact (before.storageWords (.contractSlot stratAddr.toNat 103)).isLt
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_Phase4InvD : Phase4InvD before := by
  refine ⟨before_deployState,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · right; unfold Checkpoint; decide +kernel
  · right; unfold Checkpoint; decide +kernel
  · unfold FeeBound; decide +kernel
  · exact phaseAPR0Accounting_of_identity (openAPR0Accounting_of_zero before_receipts_zero (by decide +kernel))
  · exact noOrphanReceipts_of_zero before_receipts_zero
  · exact (receiptAccounting_of_zero before_receipts_zero (by decide +kernel)).instant
  · unfold ReserveBound; decide +kernel
  · exact cdoNoReceipts_of_zero before_receipts_zero
  · apply apr0StampRange_of_zero_stamps
    intro u
    have hn : strategyOf before = stratAddr := by decide +kernel
    rw [hn,strategy_words]
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [FundedStopNonvacuity.before,StopFundedWitness.fundedState,StopFundedWitness.word,
      stopState,Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
      ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
      Verity.defaultState,ha,hb,hs,ht,hc,hbor,
      IdleCreditVault._balances,IdleCreditVault._totalSupply,IdleCreditVault.pendingWithdraws,
      IdleCreditVault.defaultRecoveryInitialized,IdleCreditVault.maxApr]
  · exact closedPoolAPR0_of_zero before_receipts_zero (by decide +kernel)

theorem nonzero_tranches : (Price1Proof.supplyOf before aaAddr).val = 50 ∧
    (Price1Proof.supplyOf before bbAddr).val = 50 := by decide +kernel

def result := (IdleCDOEpochVariant.stopEpoch FundedStopNonvacuity.ctx 7 0).run before

theorem succeeds : ParetoCreditVault.Audit.Verity.Source.Steps.Witness.okB result = true := by decide +kernel

theorem stop_nonvacuous : ∃ s t, Phase4InvD s ∧
    (Price1Proof.supplyOf s (aaOf s)).val ≠ 0 ∧
    (Price1Proof.supplyOf s (bbOf s)).val ≠ 0 ∧
    IdleCDOEpochVariant.stopEpoch FundedStopNonvacuity.ctx 7 0 s = .success () t := by
  obtain ⟨v,t,h⟩ := ParetoCreditVault.Audit.Verity.Source.Steps.Witness.ok_of_okB succeeds
  cases v
  exact ⟨before,t,before_Phase4InvD,by decide +kernel,by decide +kernel,run_success_iff.mp h⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.FundedTranchesNonvacuity


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeSelfRecoveryCE
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before : ContractState :=
  let s := FinalizationNonvacuity.before.writeContractSlot tok.toNat Tokens.ERC20._totalSupply.slot 100000001
  let s := Links.writeKey s (.scoped tok.toNat (.map 0 strat)) 1
  let s := Links.writeKey s (.scoped tok.toNat (.map2 1 strat strat)) 1
  s.writeContractSlot strat.toNat IdleCreditVault.defaultRecoveryReserve.slot 1

theorem strategy_words (k : StorageKey) : before.storageWords (.scoped strat.toNat k) =
    FinalizationNonvacuity.before.storageWords (.scoped strat.toNat k) := by
  have hs : strat.toNat = 3 := by decide +kernel
  have ht : tok.toNat = 4 := by decide +kernel
  simp [before,Links.writeKey,ContractState.writeContractSlot,ContractState.withStorageWords,hs,ht]

theorem before_receipts_zero : ReceiptWordsZero before := by
  have hn : strategyOf before = strat := by decide +kernel
  have ho : strategyOf FinalizationNonvacuity.before = strat := by decide +kernel
  simpa only [ReceiptWordsZero,hn,ho,strategy_words] using FinalizationNonvacuity.before_receipts_zero

theorem underlying_consistent : TokenConsistency before tok 0 2 := by
  apply tokenConsistency_of_two_balances RequestResetCE.requester SendReserveCE.stratIndex 100000000 1
  · intro u
    have hi := RequestResetCE.address_index u
    have hu := SendReserveCE.address_strat_index u
    have hv : (100000000 : Uint256).val = 100000000 := by decide +kernel
    have hs : strat.toNat = 3 := by decide +kernel
    have ht : tok.toNat = 4 := by decide +kernel
    have hc : cdo.toNat = 7 := by decide +kernel
    have ha : aa.toNat = 1 := by decide +kernel
    have hb : bb.toNat = 2 := by decide +kernel
    simp [before,FinalizationNonvacuity.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
      Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
      ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,
      Tokens.ERC20._balances,Tokens.ERC20._totalSupply,Tokens.ERC20._allowances,
      ERC20Upgradeable._allowances,IdleCreditVault.defaultRecoveryInitialized,hs,ht,hc,ha,hb,hi,hu,hv]
    split_ifs <;> simp_all
  · decide +kernel

theorem before_deployState : DeployState before := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor
    · constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · have hn : tokenOf before = tok := by decide +kernel
    simpa only [hn,Tokens.ERC20._balances,Tokens.ERC20._totalSupply] using underlying_consistent
  · have hn : strategyOf before = strat := by decide +kernel
    have ho : strategyOf FinalizationNonvacuity.before = strat := by decide +kernel
    have he : before.storageWords (.contractSlot strat.toNat 103) =
        FinalizationNonvacuity.before.storageWords (.contractSlot strat.toNat 103) := by decide +kernel
    constructor
    · simpa only [ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply,hn,ho,strategy_words,he]
        using FinalizationNonvacuity.before_deployState.strategy.balances_le_supply
    · exact (before.storageWords (.contractSlot (strategyOf before).toNat 103)).isLt
  · unfold RecoveryInitialized; decide +kernel
  · constructor <;> decide +kernel

theorem before_Phase4InvD : Phase4InvD before := by
  refine ⟨before_deployState,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · right; unfold Checkpoint; decide +kernel
  · left; decide +kernel
  · unfold FeeBound; decide +kernel
  · exact phaseAPR0Accounting_of_identity (openAPR0Accounting_of_zero before_receipts_zero (by decide +kernel))
  · exact noOrphanReceipts_of_zero before_receipts_zero
  · exact (receiptAccounting_of_zero before_receipts_zero (by decide +kernel)).instant
  · unfold ReserveBound; decide +kernel
  · exact cdoNoReceipts_of_zero before_receipts_zero
  · have hn : strategyOf before = strat := by decide +kernel
    have ho : strategyOf CE4Deployed.before = strat := CE4Deployed.before_wired.strat_eq
    have he : before.storageWords (.contractSlot strat.toNat 216) =
        CE4Deployed.before.storageWords (.contractSlot strat.toNat 216) := by decide +kernel
    simpa only [APR0StampRange,hn,ho,strategy_words,FinalizationNonvacuity.strategy_words,he]
      using CE4Deployed.before_stampRange
  · exact closedPoolAPR0_of_zero before_receipts_zero (by decide +kernel)

theorem before_collectedBacking : CollectedInstantReserveBacking before :=
  collectedInstantReserveBacking_of_zero_pending (by decide +kernel)

def result := (IdleCDOEpochVariant.finalizeDefault ctx 1 strat).run before
def after := match result with | .success _ t => t | .revert _ t => t
attribute [local irreducible] after

theorem succeeds : okB result = true := by decide +kernel

theorem actual_success : IdleCDOEpochVariant.finalizeDefault ctx 1 strat before = .success () after := by
  obtain ⟨v,t,h⟩ := ok_of_okB succeeds
  cases v
  have ht : after = t := by simp [after,h]
  simpa only [ht] using run_success_iff.mp h

theorem after_cash : after.storageWords (.scoped tok.toNat (.map 0 strat)) = 1 ∧
    after.storageWords (.contractSlot strat.toNat 222) = 2 := by decide +kernel

theorem after_not_Phase4InvD : ¬ Phase4InvD after := by
  intro hi
  have h := hi.2.reserve
  have hs : strategyOf after = strat := by decide +kernel
  have ht : tokenOf after = tok := by decide +kernel
  unfold ReserveBound at h
  simp only [IdleCreditVault.defaultRecoveryReserve,Tokens.ERC20._balances] at h
  rw [hs,ht,after_cash.2,after_cash.1] at h
  exact (by decide +kernel : ¬ ((2 : Uint256).val ≤ (1 : Uint256).val)) h

/-- Collected-instant backing does not imply that a declared recovered
amount brings new cash when the recovery source is the strategy itself. -/
theorem cdo_finalizeDefault_breaks_collected_domain : ∃ s t, Phase4InvD s ∧
    CollectedInstantReserveBacking s ∧
    IdleCDOEpochVariant.finalizeDefault ctx 1 strat s = .success () t ∧ ¬ Phase4InvD t :=
  ⟨before,after,before_Phase4InvD,before_collectedBacking,actual_success,after_not_Phase4InvD⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.FinalizeSelfRecoveryCE


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps APR0Closure InstantRequestClosure
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem word_add_le (x y : Uint256) : (EVM.Uint256.add x y).val ≤ x.val + y.val := by
 change (x.val + y.val) % Core.Uint256.modulus ≤ _
 exact Nat.mod_le _ _

theorem settlement_basis_le (s : ContractState) (user u : Address) :
 activeReceiptBasis (apr0SettledState s user) u ≤ activeReceiptBasis s u := by
 unfold apr0SettledState
 dsimp only
 split
 · exact Nat.le_refl _
 · split
   · exact Nat.le_refl _
   · by_cases hu : u = user
     · subst u
       have hh := word_add_le (s.readMapChain 219 [user.toNat] 2) (s.readMapChain 219 [user.toNat] 0)
       dsimp only [ContractState.readMapChain,ContractState.storageMapChain] at hh
       split_ifs <;> simp [activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.writeMapChain,ContractState.readMapChain,ContractState.storageMapChain,ContractState.withStorageWords] <;> first | contradiction | omega
     · have hn : u.toNat ≠ user.toNat := Steps.natne hu
       split_ifs <;> simp [activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.writeMapChain,ContractState.readMapChain,ContractState.storageMapChain,ContractState.withStorageWords,hn]

theorem apr0_request_basis_le (s : ContractState) (amount : Uint256) (user u : Address) :
 activeReceiptBasis (apr0RequestState s amount user) u ≤ activeReceiptBasis s u + if u = user then amount.val else 0 := by
 have hh := settlement_basis_le s user u
 unfold apr0RequestState
 dsimp only
 by_cases hu : u = user
 · subst u
   have hb := word_add_le ((apr0SettledState s user).readMapChain 219 [user.toNat] 0) amount
   dsimp only [ContractState.readMapChain,ContractState.storageMapChain] at hb
   split_ifs <;> simp [activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.writeMapChain,ContractState.readMapChain,ContractState.storageMapChain,ContractState.withStorageWords] <;> simp only [activeReceiptBasis,ContractState.readMapChain,ContractState.storageMapChain,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeMap,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords] at hh <;> first | contradiction | omega
 · have hn : u.toNat ≠ user.toNat := Steps.natne hu
   split_ifs <;> simp [activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.writeMapChain,ContractState.readMapChain,ContractState.storageMapChain,ContractState.withStorageWords,hn,hu] <;> exact hh

theorem strategy_move_basis (s : ContractState) (burn mint : Uint256) (user u : Address) :
 activeReceiptBasis (strategyMoveState s burn mint user) u = activeReceiptBasis s u := by
 simp [activeReceiptBasis,strategyMoveState,mapState,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeMap,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords]

theorem normal_basis_le (s : ContractState) (amount principal endDate : Uint256) (user u : Address) :
 activeReceiptBasis (normalWithdrawState s amount user principal endDate) u ≤ activeReceiptBasis s u + if u = user then amount.val else 0 := by
 by_cases he : endDate = 0
 · have hh := word_add_le (s.readMap 209 user) amount
   by_cases hu : u = user
   · subst u
     simp [normalWithdrawState,he,activeReceiptBasis,strategyMoveState,mapState,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeMap,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords]
     dsimp only [ContractState.readMap,ContractState.storageMap] at hh
     omega
   · simp [normalWithdrawState,he,activeReceiptBasis,strategyMoveState,mapState,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeMap,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords,hu]
 · by_cases ha : s.readSlot 217 = 0
   · have hh := apr0_request_basis_le (mapState ((strategyMoveState s principal amount user).writeSlot 211 (EVM.Uint256.add (s.readSlot 211) amount)) 215 user (s.readSlot 216)) amount user u
     simpa [normalWithdrawState,he,ha,IdleCreditVault.unscaledApr,activeReceiptBasis,strategyMoveState,mapState,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeMap,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords] using hh
   · have hh := word_add_le (s.readMap 209 user) amount
     by_cases hu : u = user
     · subst u
       simp [normalWithdrawState,he,ha,activeReceiptBasis,strategyMoveState,mapState,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeMap,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords]
       dsimp only [ContractState.readMap,ContractState.storageMap] at hh
       omega
     · simp [normalWithdrawState,he,ha,activeReceiptBasis,strategyMoveState,mapState,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeMap,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords,hu]

theorem withdraw_basis_le (s : ContractState) (amount principal endDate : Uint256) (user u : Address)
 (hinit : s.readSlot 231 ≠ 0) :
 activeReceiptBasis (strategyWithdrawState s amount user principal endDate) u ≤ activeReceiptBasis s u + if u = user then amount.val else 0 := by
 have hi : requestInitializedState s = s := by simp [requestInitializedState,hinit]
 by_cases hz : amount = 0
 · simp [strategyWithdrawState,hi,hz]
 · by_cases hf : s.readSlot 225 = 0
   · simpa only [strategyWithdrawState,hi,bne_iff_ne,beq_iff_eq,if_neg hz,if_neg (not_not_intro hf)] using normal_basis_le s amount principal endDate user u
   · by_cases hu : u = user
     · subst u
       simp [strategyWithdrawState,hi,hz,hf,activeReceiptBasis,strategyMoveState,mapState,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeMap,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords]
       omega
     · simp [strategyWithdrawState,hi,hz,hf,activeReceiptBasis,strategyMoveState,mapState,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeMap,ContractState.writeSlot,ContractState.writeMapChain,ContractState.withStorageWords,hu]
end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem apr0_request_map101 (s : ContractState) (amount : Uint256) (user u : Address) :
 (apr0RequestState s amount user).readMap 101 u = s.readMap 101 u := by
 exact apr0RequestState_frame _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp)

theorem normal_request_map101 (s : ContractState) (amount principal endDate : Uint256) (user u : Address) :
 (normalWithdrawState s amount user principal endDate).readMap 101 u = (strategyMoveState s principal amount user).readMap 101 u := by
 unfold normalWithdrawState
 dsimp only
 split
 · rw [apr0_request_map101]
   split_ifs <;> simp [mapState,ContractState.readMap,ContractState.storageMap,ContractState.writeSlot]
 · split_ifs <;> simp [mapState,ContractState.readMap,ContractState.storageMap,ContractState.writeSlot,ContractState.writeMapChain]

theorem strategy_move_balance (s : ContractState) (burn mint : Uint256) (user u : Address) (hne : user ≠ s.sender) :
 (strategyMoveState s burn mint user).readMap 101 u =
 if u = user then EVM.Uint256.add (s.readMap 101 u) mint
 else if u = s.sender then EVM.Uint256.sub (s.readMap 101 u) burn else s.readMap 101 u := by
 by_cases hu : u = user
 · subst u
   simp [strategyMoveState,mapState,ContractState.readMap,ContractState.storageMap,ContractState.writeMap,ContractState.writeSlot,hne]
 · simp [strategyMoveState,mapState,ContractState.readMap,ContractState.storageMap,ContractState.writeMap,ContractState.writeSlot,hu]
   split_ifs <;> simp_all

theorem withdraw_request_balance (s : ContractState) (amount principal endDate : Uint256) (user u : Address)
 (hinit : s.readSlot 231 ≠ 0) (hne : user ≠ s.sender) (hz : amount ≠ 0) :
 (strategyWithdrawState s amount user principal endDate).readMap 101 u =
 if u = user then EVM.Uint256.add (s.readMap 101 u) amount
 else if u = s.sender then EVM.Uint256.sub (s.readMap 101 u) (if s.readSlot 225 ≠ 0 then amount else principal) else s.readMap 101 u := by
 have hi : requestInitializedState s = s := by simp [requestInitializedState,hinit]
 unfold strategyWithdrawState
 rw [hi]
 simp only [beq_iff_eq,bne_iff_ne,if_neg hz]
 by_cases hf : s.readSlot 225 ≠ 0
 · rw [if_pos hf]
   change (mapState (strategyMoveState s amount amount user) 227 user amount).readMap 101 u = _
   have hm : (mapState (strategyMoveState s amount amount user) 227 user amount).readMap 101 u = (strategyMoveState s amount amount user).readMap 101 u := by
     simp [mapState,ContractState.readMap,ContractState.storageMap]
   rw [hm,strategy_move_balance s amount amount user u hne,if_pos hf]
 · rw [if_neg hf,normal_request_map101,strategy_move_balance s principal amount user u hne,if_neg hf]
end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps APR0Closure
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem strategy_requestWithdraw_preserves_apr0_domain {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount principal : Uint256} {user : Address} {v : Unit}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s)) (hi : Phase4InvD s)
 (h : IdleCreditVault.requestWithdraw ctx amount user principal (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 PhaseAPR0Accounting (s.exitHop t s.thisAddress (strategyOf s)) ∧
 APR0StampRange (s.exitHop t s.thisAddress (strategyOf s)) ∧
 ClosedPoolAPR0 (s.exitHop t s.thisAddress (strategyOf s)) := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 have hf := ((strategy_requestWithdraw_protected ctx amount principal user) a v t trivial h).1
 have hw := strategyRequestFrame_ownWorld hf
 have ha := strategyRequestFrame_addrKeep hf
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have hs (n : Nat) : out.readSlot n = s.readSlot n := ClaimCore.exitHop_slot s t _ _ hne hw n
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hes (n : Nat) : a.readSlot n = s.storageWords (.contractSlot (strategyOf s).toNat n) := ClaimCore.enterHop_slot s _ _ n
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 have hps (n : Nat) : out.storageWords (.contractSlot (strategyOf s).toNat n) = t.storageWords (.slot n) := ClaimCore.exitHop_contractSlot_callee s t _ _ hne n
 have hflag : a.readSlot 231 ≠ 0 := by rw [hes]; exact hi.1.initialized
 have hcaller : a.sender = s.thisAddress := rfl
 have hstrategy : a.thisAddress ≠ s.thisAddress := hi.1.deployment.cdo.ne_strat.symm
 have hec : a.storageWords (.contractSlot s.thisAddress.toNat 290) = s.readSlot 290 := by
   simp [a,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,ContractState.readSlot,ContractState.storage,hne]
 have hpre : ActivePhaseAccounting a (s.readSlot IdleCDOEpochVariant.defaulted.slot) := by
   unfold ActivePhaseAccounting ActiveAPR0Accounting activeOpenPrincipal
   dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
   simp only [hes,hek (.mapChain 219 _ _) rfl]
   exact hi.2.apr0
 have hr : ActiveStampRange a := by
   unfold ActiveStampRange
   dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
   simp only [hes,hek (.mapChain 219 _ _) rfl]
   exact hi.2.stamp_range
 have hc : ActiveClosedPool a (a.storageWords (.contractSlot s.thisAddress.toNat 290)) (s.readSlot IdleCDOEpochVariant.defaulted.slot) := by
   unfold ActiveClosedPool activeOpenPrincipal
   dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
   simp only [hec,hes,hek (.mapChain 219 _ _) rfl]
   exact hi.2.closed_pool
 have hp := public_request_preserves_domain href amount user principal _ hpre hr hcaller hstrategy hflag h
 have hcp := public_request_preserves_closedPool href amount user principal _ hc hcaller hstrategy hflag h
 constructor
 · change PhaseAPR0Accounting out
   unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal
   simp only [hst,hs,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,hps,hpk (.mapChain 219 _ _) rfl]
   exact hp.1
 constructor
 · change APR0StampRange out
   unfold APR0StampRange
   simp only [hst,hps,hpk (.mapChain 219 _ _) rfl]
   exact hp.2
 · change ClosedPoolAPR0 out
   unfold ClosedPoolAPR0 openAPR0Principal
   simp only [hst,hs,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,hps,hpk (.mapChain 219 _ _) rfl]
   rw [hec] at hcp
   exact hcp
end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem burn_mint_recipient_bound {s b m : ContractState} {user src : Address} {burn amount : Uint256} {v w : Unit}
 (hi : ActiveTokenConsistency s 101 103) (hne : user ≠ src)
 (hb : IdleCreditVault._burn src burn s = .success v b)
 (hm : IdleCreditVault._mint user amount b = .success w m) :
 (s.readMap 101 user).val + amount.val < Core.Uint256.modulus := by
 have hc := strategy_burn_preserves_activeTokenConsistency hi hb
 have hsup := strategy_mint_checked hm
 have hbal := active_balance_le_supply hc user
 have hf := (strategyBurn_success hb).2.2.2.2 (.map 101 user)
 have he : b.readMap 101 user = s.readMap 101 user := by
   simpa only [ContractState.readMap,ContractState.storageMap,if_neg (by simp : StorageKey.map 101 user ≠ .slot 103),if_neg (by simp [hne] : StorageKey.map 101 user ≠ .map 101 src)] using hf
 rw [he] at hbal
 omega

theorem public_request_recipient_bound {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {amount principal : Uint256} {user : Address} {v : Unit}
 (hi : ActiveTokenConsistency s 101 103) (hne : user ≠ s.sender)
 (h : IdleCreditVault.requestWithdraw ctx amount user principal s = .success v t) :
 (s.readMap 101 user).val + amount.val < Core.Uint256.modulus := by
 simp only [IdleCreditVault.requestWithdraw,bind_assoc_c,pure_bind_c] at h
 peel u0 s0 hauth
 obtain ⟨hs0,hcaller⟩ := request_onlyCDO_state hauth
 subst s0
 peel u1 s1 hinit
 obtain ⟨ci,ri,hs1⟩ := requestInitialized_success ctx hinit
 subst s1
 have hii : ActiveTokenConsistency (withCallsRd (requestInitializedState s) ci ri) 101 103 := by
   apply activeTokenConsistency_of_storage hi
   · change (requestInitializedState s).readSlot 103 = s.readSlot 103
     exact requestInitialized_readSlot _ _ (by decide) (by decide) (by decide) (by decide)
   · intro u; change (requestInitializedState s).readMap 101 u = s.readMap 101 u; exact requestInitialized_readMap _ _ _
 by_cases hz : amount = 0
 · subst amount
   change (s.readMap 101 user).val < Core.UINT256_MODULUS
   exact (s.readMap 101 user).isLt
 · simp [hz] at h
   peel snd s2 hsender
   obtain ⟨rfl,rfl⟩ := msgSender_inv hsender
   peel finalized s3 hfinal
   obtain ⟨rfl,rfl⟩ := getStorage_inv hfinal
   by_cases hf : s.readSlot 225 = 0
   · simp [IdleCreditVault.defaultRecoveryFinalized,hf] at h
     peel cdo s4 hcdo
     obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hcdo
     peel endDate s5 hend
     obtain ⟨ce,re,rfl⟩ := request_endDate_frame ctx _ hend
     have hie : ActiveTokenConsistency (withCallsRd (withCallsRd (requestInitializedState s) ci ri) ce re) 101 103 :=
       activeTokenConsistency_of_storage hii rfl (fun _ => rfl)
     peel epoch s6 hepoch
     obtain ⟨rfl,rfl⟩ := getStorage_inv hepoch
     peel lossEpoch s7 hlossEpoch
     obtain ⟨rfl,rfl⟩ := getMapping_inv hlossEpoch
     peel lossPrice s8 hlossPrice
     obtain ⟨rfl,rfl⟩ := getMappingUint_inv hlossPrice
     split at h
     · peel burned sb hburn
       peel minted sm hmint
       have hbnd := burn_mint_recipient_bound hie (by simpa [withCallsRd] using hne) hburn hmint
       simpa only [request_calls_readMap,requestInitialized_readMap] using hbnd
     · peel byEpoch s9 hbyEpoch
       obtain ⟨rfl,rfl⟩ := request_getMappingN hbyEpoch
       peel aprPrincipal s10 hprincipal
       simp only [IdleCreditVault.structMember] at hprincipal
       obtain ⟨rfl,rfl⟩ := request_struct_read _ _ _ hprincipal
       peel aprEpoch s11 haprEpoch
       simp only [IdleCreditVault.structMember] at haprEpoch
       obtain ⟨rfl,rfl⟩ := request_struct_read _ _ _ haprEpoch
       split at h
       · peel impossible si himpossible
         exact absurd himpossible revertCustomError_not_success
       · peel burned sb hburn
         peel minted sm hmint
         have hbnd := burn_mint_recipient_bound hie (by simpa [withCallsRd] using hne) hburn hmint
         simpa only [request_calls_readMap,requestInitialized_readMap] using hbnd
   · simp [IdleCreditVault.defaultRecoveryFinalized,hf] at h
     peel hasReq s4 hhas
     obtain rfl := request_hasRequest_state user hhas
     peel instantReq s5 hinst
     obtain ⟨rfl,rfl⟩ := getMapping_inv hinst
     peel postReq s6 hpost
     obtain ⟨rfl,rfl⟩ := getMapping_inv hpost
     split at h
     · peel impossible si himpossible
       exact absurd himpossible revertCustomError_not_success
     · peel burned sb hburn
       peel minted sm hmint
       have hbnd := burn_mint_recipient_bound hii (by simpa [withCallsRd] using hne) hburn hmint
       simpa only [request_calls_readMap,requestInitialized_readMap] using hbnd
end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps InstantRequestClosure
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem public_request_preserves_no_orphans {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {amount principal : Uint256} {user cdo strat tok : Address} {v : Unit}
 (href : RefinesPareto ctx cdo strat tok) (hcaller : s.sender = cdo) (hstrategy : s.thisAddress ≠ cdo)
 (hinit : s.readSlot 231 ≠ 0) (hne : user ≠ s.sender)
 (hi : ∀ u, activeReceiptBasis s u ≤ (s.readMap 101 u).val)
 (hc : activeReceiptBasis s s.sender = 0)
 (hb : (s.readMap 101 user).val + amount.val < Core.Uint256.modulus)
 (h : IdleCreditVault.requestWithdraw ctx amount user principal s = .success v t) :
 ∀ u, activeReceiptBasis t u ≤ (t.readMap 101 u).val := by
 have hj := strategy_requestWithdraw_success href amount user principal hcaller hstrategy (run_success_iff.mpr h)
 have hbas (u : Address) : activeReceiptBasis t u ≤ activeReceiptBasis s u + if u = user then amount.val else 0 := by
   rw [hj]
   exact withdraw_basis_le s amount principal _ user u hinit
 by_cases hz : amount = 0
 · have hi0 : requestInitializedState s = s := by simp [requestInitializedState,hinit]
   intro u
   have hbal : t.readMap 101 u = s.readMap 101 u := by rw [hj]; simp [strategyWithdrawState,hz,hi0,ContractState.readMap,ContractState.storageMap]
   have hh := hbas u
   simp only [hz,Core.Uint256.val_zero,ite_self,Nat.add_zero] at hh
   rw [hbal]
   exact hh.trans (hi u)
 · have hbal (u : Address) : t.readMap 101 u =
     if u = user then EVM.Uint256.add (s.readMap 101 u) amount
     else if u = s.sender then EVM.Uint256.sub (s.readMap 101 u) (if s.readSlot 225 ≠ 0 then amount else principal) else s.readMap 101 u := by
     rw [hj]
     exact withdraw_request_balance s amount principal _ user u hinit hne hz
   intro u
   have hh := hbas u
   rw [hbal]
   by_cases hu : u = user
   · subst u
     simp only [ite_true,Core.Uint256.addNoWrap hb] at hh ⊢
     exact hh.trans (Nat.add_le_add_right (hi user) amount.val)
   · simp only [if_neg hu,Nat.add_zero] at hh ⊢
     by_cases hs : u = s.sender
     · subst u
       rw [if_pos rfl]
       rw [hc] at hh
       exact hh.trans (Nat.zero_le _)
     · rw [if_neg hs]
       exact hh.trans (hi u)
end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps InstantRequestClosure
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem strategy_requestWithdraw_preserves_Phase4InvD_given_recipient_bound {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount principal : Uint256} {user : Address} {v : Unit}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hbound : ((s.enterHop s.thisAddress (strategyOf s)).readMap 101 user).val + amount.val < Core.Uint256.modulus)
 (hi : Phase4InvD s) (hneUser : user ≠ s.thisAddress)
 (h : IdleCreditVault.requestWithdraw ctx amount user principal (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 Phase4InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 have hf := ((strategy_requestWithdraw_protected ctx amount principal user) a v t trivial h).1
 have hw : ClaimCore.OwnWorld a t := ⟨fun c n => hf.keys _ trivial,fun c k => hf.keys _ trivial⟩
 have ha : Steps.AddrKeep a t := by
   refine ⟨hf.this_eq,hf.sender_eq,?_⟩
   intro k hk
   cases k <;> simp [Steps.IsAddrKey] at hk
   all_goals exact hf.keys _ trivial
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hs (n : Nat) : out.readSlot n = s.readSlot n := ClaimCore.exitHop_slot s t _ _ hne hw n
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 have hps (n : Nat) : out.storageWords (.contractSlot (strategyOf s).toNat n) = t.storageWords (.slot n) := ClaimCore.exitHop_contractSlot_callee s t _ _ hne n
 have has : a.sender = s.thisAddress := rfl
 have hflag : a.readSlot 231 ≠ 0 := by
   change a.storageWords (.slot 231) ≠ 0
   rw [ClaimCore.enterHop_slot]
   exact hi.1.initialized
 have hstrat : a.thisAddress ≠ s.thisAddress := hi.1.deployment.cdo.ne_strat.symm
 have hfkey := Steps.strategy_requestWithdraw_frame href amount user principal has hstrat (run_success_iff.mpr h)
 have hsp (n : Nat) (h103 : n ≠ 103) (h211 : n ≠ 211) (h218 : n ≠ 218) (h231 : n ≠ 231) (h214 : n ≠ 214) :
   out.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) := by
   rw [hps, hfkey (.slot n) (by simp [Steps.StrategyRequestWrites,h103,h211,h218,h231,h214]),ClaimCore.enterHop_slot]
 have him (k : StorageKey) (hk : k.isPlainNonSlot = true) (hw : ¬ Steps.StrategyRequestWrites a user k) :
   out.storageWords (.scoped (strategyOf s).toNat k) = s.storageWords (.scoped (strategyOf s).toNat k) := by
   rw [hpk _ hk,hfkey k hw,hek _ hk]
 have hpre (u : Address) : activeReceiptBasis a u = receiptShareBasis s u := by
   unfold activeReceiptBasis receiptShareBasis
   dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hek _ rfl,hek _ rfl,hek _ rfl,hek _ rfl,hek _ rfl]
 have hpost (u : Address) : receiptShareBasis out u = activeReceiptBasis t u := by
   unfold receiptShareBasis activeReceiptBasis
   rw [hst]
   dsimp only [ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain]
   rw [hpk _ rfl,hpk _ rfl,hpk _ rfl,hpk _ rfl,hpk _ rfl]
 have hpreN : ∀ u, activeReceiptBasis a u ≤ (a.readMap 101 u).val := by
   intro u
   rw [hpre]
   change receiptShareBasis s u ≤ (a.storageWords (.map 101 u)).val
   rw [hek _ rfl]
   exact hi.2.no_orphans u
 have hpreC : activeReceiptBasis a a.sender = 0 := by
   rw [has,hpre]
   exact hi.2.cdo_no_receipts
 have hNo := public_request_preserves_no_orphans href has hstrat hflag (by simpa only [has] using hneUser) hpreN hpreC hbound h
 have hCpre : ActiveCdoNoReceipts a s.thisAddress := by
   simpa only [ActiveCdoNoReceipts,activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain,has] using hpreC
 have hCpost := strategy_requestWithdraw_preserves_ActiveCdoNoReceipts href has hstrat hCpre hneUser h
 have hDomain := strategy_requestWithdraw_preserves_apr0_domain href hi h
 have hsupply (tr : Address) (htr : s.thisAddress ≠ tr) : Price1Proof.supplyOf out tr = Price1Proof.supplyOf s tr := by
   simp only [Price1Proof.supplyOf,hao.this_eq,if_neg htr,Tokens.IdleCDOTranche._totalSupply]
   by_cases ht : tr.toNat = (strategyOf s).toNat
   · rw [ht,hsp 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
   · exact ClaimCore.exitHop_contractSlot_other s t _ _ hne hw tr.toNat (Steps.natne htr.symm) ht 2
 refine ⟨strategy_requestWithdraw_preserves_DeployState hi.1 h,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · unfold EmptyOrCheckpoint Checkpoint
   rw [haa,hsupply _ hi.1.deployment.cdo.ne_aa,hs,hs]
   exact hi.2.aa
 · unfold EmptyOrCheckpoint Checkpoint
   rw [hbb,hsupply _ hi.1.deployment.cdo.ne_bb,hs,hs]
   exact hi.2.bb
 · unfold FeeBound
   rw [hs]
   exact hi.2.fee
 · exact hDomain.1
 · intro u
   rw [hpost,hst,hpk _ rfl]
   exact hNo u
 · intro e
   change (out.storageWords (.scoped (strategyOf out).toNat (.mapUint 229 e))).val =
     ∑ u : Fin (2^160), (out.storageWords (.scoped (strategyOf out).toNat (.mapChain 228 [(Core.Address.ofNat u.val).toNat,e.val] 0))).val
   simp only [hst,him (.mapUint 229 e) rfl (by simp [Steps.StrategyRequestWrites]),him (.mapChain 228 _ 0) rfl (by simp [Steps.StrategyRequestWrites])]
   exact hi.2.instant_epochs e
 · unfold ReserveBound
   rw [hst,htok,hsp _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),ClaimCore.exitHop_scoped_other s t _ _ hne hw (tokenOf s).toNat (Steps.natne hi.1.deployment.cdo.ne_tok.symm) (Steps.natne hi.1.deployment.cdo.strat_ne_tok.symm)]
   exact hi.2.reserve
 · unfold CdoNoReceipts
   rw [hao.this_eq,hpost]
   simpa only [ActiveCdoNoReceipts,activeReceiptBasis,ContractState.readMap,ContractState.storageMap,ContractState.readMapChain,ContractState.storageMapChain] using hCpost


 · exact hDomain.2.1
 · exact hDomain.2.2

end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps
/-- Successful generated normal, APR0 and finalized requests preserve all
repaired invariant clauses. Recipient addition is bounded by the actual mint,
not supplied as a public premise. -/
theorem strategy_requestWithdraw_preserves_Phase4InvD {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount principal : Uint256} {user : Address} {v : Unit}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hi : Phase4InvD s) (hneUser : user ≠ s.thisAddress)
 (h : IdleCreditVault.requestWithdraw ctx amount user principal
   (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 Phase4InvD (s.exitHop t s.thisAddress (strategyOf s)) := by
 have hb := public_request_recipient_bound (tokenConsistency_enterHop hi.1.strategy) hneUser h
 exact strategy_requestWithdraw_preserves_Phase4InvD_given_recipient_bound href hb hi hneUser h
end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalRequestClosure


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps InstantClaimClosure
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem postDefault_preserves_reserve {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : PostDefaultClaimPost s t user amount) (hi : ActiveReserveBound s) : ActiveReserveBound t := by
 rcases hf.2 with ⟨_,rfl⟩ | ⟨_,m,hm,ha,hs,hp⟩
 · exact hi
 · apply recovery_payment_preserves_reserve hp
   have hu : m.readAddrSlot 204 = s.readAddrSlot 204 := by simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,postDefaultBurnWords]
   have hr : m.readSlot 222 = s.readSlot 222 := by simp [ContractState.readSlot,ContractState.storage,hm,postDefaultBurnWords]
   unfold ActiveReserveBound
   rw [ha,hu,hr]
   change (s.readSlot 222).val ≤ (m.storageWords (.scoped (s.readAddrSlot 204).toNat (.map 0 s.thisAddress))).val
   rw [hm]
   simpa [postDefaultBurnWords,ActiveReserveBound] using hi

theorem defaulted_preserves_reserve {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : DefaultedClaimPost s t user amount) (hi : ActiveReserveBound s) : ActiveReserveBound t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
 apply recovery_payment_preserves_reserve hp
 have hu : m.readAddrSlot 204 = s.readAddrSlot 204 := by simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,defaultedBurnWords,clearedWords]
 have hr : m.readSlot 222 = s.readSlot 222 := by simp [ContractState.readSlot,ContractState.storage,hm,defaultedBurnWords,clearedWords]
 unfold ActiveReserveBound
 rw [ha,hu,hr]
 change (s.readSlot 222).val ≤ (m.storageWords (.scoped (s.readAddrSlot 204).toNat (.map 0 s.thisAddress))).val
 rw [hm]
 simpa [defaultedBurnWords,clearedWords,ActiveReserveBound] using hi

theorem loss_preserves_reserve {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : LossAdjustedClaimPost s t user amount) (hi : ActiveReserveBound s) : ActiveReserveBound t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
 apply funded_payment_preserves_reserve hp
 have hu : m.readAddrSlot 204 = s.readAddrSlot 204 := by simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,lossBurnWords,clearedWords]
 have hr : m.readSlot 222 = s.readSlot 222 := by simp [ContractState.readSlot,ContractState.storage,hm,lossBurnWords,clearedWords]
 unfold ActiveReserveBound
 rw [ha,hu,hr]
 change (s.readSlot 222).val ≤ (m.storageWords (.scoped (s.readAddrSlot 204).toNat (.map 0 s.thisAddress))).val
 rw [hm]
 simpa [lossBurnWords,clearedWords,ActiveReserveBound] using hi

theorem funded_preserves_reserve {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : FundedPost ctx s t user amount) (hi : ActiveReserveBound s) : ActiveReserveBound t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf.1
 apply funded_payment_preserves_reserve hp
 have hu : m.readAddrSlot 204 = s.readAddrSlot 204 := by simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,fundedWords,settledWords]
 have hr : m.readSlot 222 = s.readSlot 222 := by simp [ContractState.readSlot,ContractState.storage,hm,fundedWords,settledWords]
 unfold ActiveReserveBound
 rw [ha,hu,hr]
 change (s.readSlot 222).val ≤ (m.storageWords (.scoped (s.readAddrSlot 204).toNat (.map 0 s.thisAddress))).val
 rw [hm]
 simpa [fundedWords,settledWords,ActiveReserveBound] using hi

theorem claimWithdrawRequest_preserves_activeReserve {ctx : Contracts.ExecutableCallContext}
 {user : Address} {amount : Uint256} {s t : ContractState}
 (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat) (hi : ActiveReserveBound s)
 (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) : ActiveReserveBound t := by
 have hp := (claimWithdrawRequest_success hSU h).2
 rcases hp with ⟨_,_,hp⟩ | ⟨d,l,aD,aL,aF,hd,hl,hf,_⟩
 · exact postDefault_preserves_reserve hp hi
 · apply funded_preserves_reserve hf
   apply loss_preserves_reserve hl
   rcases hd with ⟨_,rfl,_⟩ | ⟨_,_,hd⟩
   · exact hi
   · exact defaulted_preserves_reserve hd hi

theorem strategy_claimWithdrawRequest_preserves_reserve {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Uint256}
 (hi : Phase4InvD s)
 (h : IdleCreditVault.claimWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 ReserveBound (s.exitHop t s.thisAddress (strategyOf s)) := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 obtain ⟨hf,ht⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
   a v t (strategyTokenState_enter hi.1) h
 have ha : Steps.AddrKeep a t := hf.addr
 have hSU : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   have wi := strategyTokenState_enter hi.1
   dsimp only [a]
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hs (n : Nat) : out.readSlot n = s.readSlot n := strategyToken_exit_callerSlot hi.1 hf n
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 have hps (n : Nat) : out.storageWords (.contractSlot (strategyOf s).toNat n) = t.storageWords (.slot n) := ClaimCore.exitHop_contractSlot_callee s t _ _ hne n
 have has : a.sender = s.thisAddress := rfl
 have hReservePre : ActiveReserveBound a := by
   have wi := strategyTokenState_enter hi.1
   unfold ActiveReserveBound
   rw [wi.underlying_eq,wi.this_eq]
   change (a.storageWords (.slot 222)).val ≤ (a.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val
   rw [ClaimCore.enterHop_slot]
   simpa [a,ContractState.enterHop,ContractState.switchSlotWorld,ContractState.withStorageWords,
    hi.1.deployment.cdo.ne_tok.symm,hi.1.deployment.cdo.strat_ne_tok.symm,StorageKey.isPlainNonSlot] using (show (s.storageWords (.contractSlot (strategyOf s).toNat 222)).val ≤
      (s.storageWords (.scoped (tokenOf s).toNat (.map 0 (strategyOf s)))).val from hi.2.reserve)
 have hReservePost := claimWithdrawRequest_preserves_activeReserve hSU hReservePre h
 change (out.storageWords (.contractSlot (strategyOf out).toNat 222)).val ≤
   (out.storageWords (.scoped (tokenOf out).toNat (.map 0 (strategyOf out)))).val
 rw [hst,htok,hps 222,exitHop_scoped_other_word s t s.thisAddress (strategyOf s) (tokenOf s).toNat
   (.map 0 (strategyOf s)) (Steps.natne hi.1.deployment.cdo.ne_tok.symm)
   (Steps.natne hi.1.deployment.cdo.strat_ne_tok.symm)]
 simpa only [ActiveReserveBound,ht.this_eq,ht.underlying_eq,ClaimCore.ubal,
   ContractState.readSlot,ContractState.storage] using hReservePost


theorem cdo_claimWithdrawRequest_preserves_reserve {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) : ReserveBound t := by
 simp only [IdleCDOEpochVariant.claimWithdrawRequest,IdleCDOEpochVariant._strategyClaimWithdrawRequest,bind_assoc_c,pure_bind_c] at h
 peel strat q1 hStrat
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hStrat
 peel sender q2 hSender
 obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
 peel claimed q3 hClaim
 obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.1.deployment.cdo.ne_strat).mp hClaim
 obtain ⟨rfl,rfl⟩ := pure_success.mp h
 exact strategy_claimWithdrawRequest_preserves_reserve hi hq
end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps APR0Closure ClaimCore
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def PrincipalStampPairs (s : ContractState) (f : StorageKey → Uint256) : Prop := ∀ u : Address,
 (f (.mapChain 219 [u.toNat] 0) = s.readMapChain 219 [u.toNat] 0 ∧
  f (.mapChain 219 [u.toNat] 1) = s.readMapChain 219 [u.toNat] 1) ∨
 (f (.mapChain 219 [u.toNat] 0) = 0 ∧ f (.mapChain 219 [u.toNat] 1) = 0)

theorem stampRange_of_pairs {s t : ContractState} (hi : ActiveStampRange s)
 (he : t.readSlot 216 = s.readSlot 216) (hp : PrincipalStampPairs s t.storageWords) : ActiveStampRange t := by
 intro u
 rcases hp u with ⟨h0,h1⟩ | ⟨h0,h1⟩
 · simpa only [ContractState.readMapChain,ContractState.storageMapChain,he,h0,h1] using hi u
 · simp only [ContractState.readMapChain,ContractState.storageMapChain,he,h0,h1,Core.Uint256.val_zero,Nat.zero_le,true_and]
   intro _; trivial

theorem settledWords_pairs (s : ContractState) (user : Address) : PrincipalStampPairs s (settledWords s user) := by
 intro u
 by_cases hu : u = user
 · subst u
   by_cases hc : settlesApr0 s user
   · right; simp [settledWords,hc]
   · left; simp [settledWords,hc,ContractState.readMapChain,ContractState.storageMapChain]
 · left
   have hn : u.toNat ≠ user.toNat := Steps.natne hu
   simp [settledWords,hn,ContractState.readMapChain,ContractState.storageMapChain]

theorem fundedWords_pairs (s : ContractState) (user : Address) : PrincipalStampPairs s (fundedWords s user) := by
 intro u
 have hh := settledWords_pairs s user u
 by_cases hu : u = user
 · subst u
   by_cases hc : fundedPrincipal s user ≠ 0 ∨ fundedInterest s user ≠ 0
   · right; simp [fundedWords,hc]
   · simpa [fundedWords,hc] using hh
 · have hn : u.toNat ≠ user.toNat := Steps.natne hu
   simpa [fundedWords,hn] using hh

theorem clearedWords_pairs (s : ContractState) (user : Address) (epoch : Uint256) (clearApr0 : Bool) :
 PrincipalStampPairs s (clearedWords s user epoch clearApr0) := by
 intro u
 by_cases hu : u = user
 · subst u
   by_cases hz : epochClaimBasis s user epoch = 0
   · left; simp [clearedWords,hz,ContractState.readMapChain,ContractState.storageMapChain]
   · by_cases hc : apr0InEpoch s user epoch
     · right; simp [clearedWords,hz,hc]
     · left; simp [clearedWords,hz,hc,ContractState.readMapChain,ContractState.storageMapChain]
 · left
   have hn : u.toNat ≠ user.toNat := Steps.natne hu
   simp [clearedWords,hn,ContractState.readMapChain,ContractState.storageMapChain]

theorem defaultedWords_pairs (s : ContractState) (user : Address) : PrincipalStampPairs s (defaultedBurnWords s user) := by
 intro u
 have hh := clearedWords_pairs s user (s.readSlot 224) true u
 simpa [defaultedBurnWords] using hh

theorem lossWords_pairs (s : ContractState) (user : Address) : PrincipalStampPairs s (lossBurnWords s user) := by
 intro u
 by_cases hz : lossPrice s user = 0
 · left; simp [lossBurnWords,hz,ContractState.readMapChain,ContractState.storageMapChain]
 · have hh := clearedWords_pairs s user (lossEpoch s user) false u
   simpa [lossBurnWords,hz] using hh

theorem postDefaultWords_pairs (s : ContractState) (user : Address) : PrincipalStampPairs s (postDefaultBurnWords s user) := by
 intro u
 left
 simp [postDefaultBurnWords,ContractState.readMapChain,ContractState.storageMapChain]

theorem fundedPayment_preserves_stamp {s t : ContractState} {user : Address} {amount : Uint256}
 (hp : FundedPayment s t user amount) (hi : ActiveStampRange s) : ActiveStampRange t := by
 rcases hp.1 with ⟨_,rfl⟩ | ⟨_,_,_,ht⟩
 · exact hi
 · apply stampRange_of_pairs hi (ht.hslot 216)
   intro u
   left
   simp [ht.hplain (.mapChain 219 _ _) rfl,ContractState.readMapChain,ContractState.storageMapChain]

theorem recoveryPayment_preserves_stamp {s t : ContractState} {user : Address} {amount : Uint256}
 (hp : RecoveryPayment s t user amount) (hi : ActiveStampRange s) : ActiveStampRange t := by
 rcases hp.1 with ⟨_,rfl⟩ | ⟨_,ht⟩
 · exact hi
 · have hj : ActiveStampRange (s.writeSlot 222 (s.readSlot 222 - amount)) := by
     apply stampRange_of_pairs hi
     · simp [ContractState.readSlot,ContractState.storage,ContractState.writeSlot]
     · intro u; left; simp [ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot]
   apply stampRange_of_pairs hj (ht.hslot 216)
   intro u; left
   simp [ht.hplain (.mapChain 219 _ _) rfl,ContractState.readMapChain,ContractState.storageMapChain]

theorem postDefault_preserves_stamp {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : PostDefaultClaimPost s t user amount) (hi : ActiveStampRange s) : ActiveStampRange t := by
 rcases hf.2 with ⟨_,rfl⟩ | ⟨_,m,hm,ha,hs,hp⟩
 · exact hi
 · apply recoveryPayment_preserves_stamp hp
   apply stampRange_of_pairs hi
   · simp [ContractState.readSlot,ContractState.storage,hm,postDefaultBurnWords]
   · intro u; simpa only [hm] using postDefaultWords_pairs s user u

theorem defaulted_preserves_stamp {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : DefaultedClaimPost s t user amount) (hi : ActiveStampRange s) : ActiveStampRange t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
 apply recoveryPayment_preserves_stamp hp
 apply stampRange_of_pairs hi
 · simp [ContractState.readSlot,ContractState.storage,hm,defaultedBurnWords,clearedWords]
 · intro u; simpa only [hm] using defaultedWords_pairs s user u

theorem loss_preserves_stamp {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : LossAdjustedClaimPost s t user amount) (hi : ActiveStampRange s) : ActiveStampRange t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
 apply fundedPayment_preserves_stamp hp
 apply stampRange_of_pairs hi
 · simp [ContractState.readSlot,ContractState.storage,hm,lossBurnWords,clearedWords]
 · intro u; simpa only [hm] using lossWords_pairs s user u

theorem funded_preserves_stamp {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : FundedPost ctx s t user amount) (hi : ActiveStampRange s) : ActiveStampRange t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf.1
 apply fundedPayment_preserves_stamp hp
 apply stampRange_of_pairs hi
 · simp [ContractState.readSlot,ContractState.storage,hm,fundedWords,settledWords]
 · intro u; simpa only [hm] using fundedWords_pairs s user u

theorem claimWithdrawRequest_preserves_activeStamp {ctx : Contracts.ExecutableCallContext}
 {user : Address} {amount : Uint256} {s t : ContractState}
 (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat) (hi : ActiveStampRange s)
 (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) : ActiveStampRange t := by
 have hp := (claimWithdrawRequest_success hSU h).2
 rcases hp with ⟨_,_,hp⟩ | ⟨d,l,aD,aL,aF,hd,hl,hf,_⟩
 · exact postDefault_preserves_stamp hp hi
 · apply funded_preserves_stamp hf
   apply loss_preserves_stamp hl
   rcases hd with ⟨_,rfl,_⟩ | ⟨_,_,hd⟩
   · exact hi
   · exact defaulted_preserves_stamp hd hi

theorem strategy_claimWithdrawRequest_preserves_stamp {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Uint256}
 (hi : Phase4InvD s)
 (h : IdleCreditVault.claimWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 APR0StampRange (s.exitHop t s.thisAddress (strategyOf s)) := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 obtain ⟨hf,ht⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
   a v t (strategyTokenState_enter hi.1) h
 have ha : Steps.AddrKeep a t := hf.addr
 have hSU : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   have wi := strategyTokenState_enter hi.1
   dsimp only [a]
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hs (n : Nat) : out.readSlot n = s.readSlot n := strategyToken_exit_callerSlot hi.1 hf n
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 have hps (n : Nat) : out.storageWords (.contractSlot (strategyOf s).toNat n) = t.storageWords (.slot n) := ClaimCore.exitHop_contractSlot_callee s t _ _ hne n
 have has : a.sender = s.thisAddress := rfl
 have hes (n : Nat) : a.readSlot n = s.storageWords (.contractSlot (strategyOf s).toNat n) := ClaimCore.enterHop_slot s _ _ n
 have hpre : ActiveStampRange a := by
   unfold ActiveStampRange
   dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
   simp only [hes,hek (.mapChain 219 _ _) rfl]
   exact hi.2.stamp_range
 have hp := claimWithdrawRequest_preserves_activeStamp hSU hpre h
 change APR0StampRange out
 unfold APR0StampRange
 simp only [hst,hps,hpk (.mapChain 219 _ _) rfl]
 exact hp
theorem cdo_claimWithdrawRequest_preserves_stamp {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) : APR0StampRange t := by
 simp only [IdleCDOEpochVariant.claimWithdrawRequest,IdleCDOEpochVariant._strategyClaimWithdrawRequest,bind_assoc_c,pure_bind_c] at h
 peel strat q1 hStrat
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hStrat
 peel sender q2 hSender
 obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
 peel claimed q3 hClaim
 obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.1.deployment.cdo.ne_strat).mp hClaim
 obtain ⟨rfl,rfl⟩ := pure_success.mp h
 exact strategy_claimWithdrawRequest_preserves_stamp hi hq

end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimCE
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before : ContractState :=
 let s := ClaimPhaseCE.before.writeSlot IdleCDOEpochVariant.epochEndDate.slot 1000
 let s := s.writeContractSlot strat.toNat 216 1
 let s := Links.writeKey s (.scoped strat.toNat (.mapChain 219 [user.toNat] 1)) 1
 let s := Links.writeKey s (.scoped strat.toNat (.map 215 user)) 1
 Links.writeKey s (.scoped strat.toNat (.mapUint 230 1)) 1000000000000000000

def run := (IdleCDOEpochVariant.claimWithdrawRequest ctx).run before
 theorem succeeds : okB run = true := by decide +kernel
 def after := match run with | .success _ s => s | .revert _ s => s
 theorem fields : after.storageWords (.contractSlot strat.toNat 218) = 200 ∧
 after.storageWords (.scoped strat.toNat (.mapChain 219 [user.toNat] 0)) = 0 ∧
 after.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by decide +kernel
end ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimCE

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimCE
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem strat_nat : strat.toNat = 3 := by decide +kernel

theorem before_addresses : strategyOf before = strat ∧ tokenOf before = tok ∧
 aaOf before = aa ∧ bbOf before = bb ∧ before.thisAddress = cdo := by decide +kernel

theorem underlying_words (k : StorageKey) : before.storageWords (.scoped tok.toNat k) = ClaimPhaseCE.before.storageWords (.scoped tok.toNat k) := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 simp [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,hs,ht]

theorem share_words (u : Address) : before.storageWords (.scoped strat.toNat (.map 101 u)) = ClaimPhaseCE.before.storageWords (.scoped strat.toNat (.map 101 u)) := by
 simp [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,strat_nat]

theorem basis_eq (u : Address) : receiptShareBasis before u = receiptShareBasis ClaimPhaseCE.before u := by
 have ho : strategyOf ClaimPhaseCE.before = strat := by decide +kernel
 unfold receiptShareBasis
 rw [before_addresses.1,ho]
 simp [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,strat_nat]

theorem principal_other_zero (u : Address) (hu : u ≠ user) : before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
 have hs : strat.toNat = 3 := by decide +kernel
 have ht : tok.toNat = 4 := by decide +kernel
 have ha : aa.toNat = 1 := by decide +kernel
 have hb : bb.toNat = 2 := by decide +kernel
 have hc : cdo.toNat = 7 := by decide +kernel
 have hn : u.toNat ≠ user.toNat := Steps.natne hu
 simp [before,ClaimPhaseCE.before,AprPrepareCE.before,LegacyReset.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
   Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
   ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,hs,ht,ha,hb,hc,hn]

theorem open_principal_eq (u : Address) : openAPR0Principal before u = openAPR0Principal ClaimPhaseCE.before u := by
 by_cases hu : u = user
 · subst u; decide +kernel
 · have hn : u.toNat ≠ user.toNat := Steps.natne hu
   have ho : strategyOf ClaimPhaseCE.before = strat := by decide +kernel
   have hp : ClaimPhaseCE.before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
     simpa [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,strat_nat] using principal_other_zero u hu
   unfold openAPR0Principal
   simp only [before_addresses.1,ho,principal_other_zero u hu,hp]
   split_ifs <;> rfl

theorem before_deployState : DeployState before := by
 refine ⟨?_,?_,?_,?_,?_⟩
 · constructor
   · constructor <;> decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
   · decide +kernel
 · rw [before_addresses.2.1]
   have ho : tokenOf ClaimPhaseCE.before = tok := by decide +kernel
   have ht : before.storageWords (.contractSlot tok.toNat 2) = ClaimPhaseCE.before.storageWords (.contractSlot tok.toNat 2) := by decide +kernel
   constructor
   · simpa only [Tokens.ERC20._balances,Tokens.ERC20._totalSupply,underlying_words,ho,ht] using ClaimPhaseCE.before_deploy.underlying.balances_le_supply
   · exact (before.storageWords (.contractSlot tok.toNat 2)).isLt
 · rw [before_addresses.1]
   have ho : strategyOf ClaimPhaseCE.before = strat := by decide +kernel
   have ht : before.storageWords (.contractSlot strat.toNat 103) = ClaimPhaseCE.before.storageWords (.contractSlot strat.toNat 103) := by decide +kernel
   constructor
   · simpa only [ERC20Upgradeable._balances,ERC20Upgradeable._totalSupply,share_words,ho,ht] using ClaimPhaseCE.before_deploy.strategy.balances_le_supply
   · exact (before.storageWords (.contractSlot strat.toNat 103)).isLt
 · unfold RecoveryInitialized; decide +kernel
 · constructor <;> decide +kernel

theorem before_Phase4InvD : Phase4InvD before := by
 have ho : strategyOf ClaimPhaseCE.before = strat := by decide +kernel
 have ht : tokenOf ClaimPhaseCE.before = tok := by decide +kernel
 have hi := ClaimPhaseCE.before_inv
 refine ⟨before_deployState,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · right; unfold Checkpoint; decide +kernel
 · left; decide +kernel
 · unfold FeeBound; decide +kernel
 · apply phaseAPR0Accounting_of_identity
   have htotal : before.storageWords (.contractSlot strat.toNat 218) = ClaimPhaseCE.before.storageWords (.contractSlot strat.toNat 218) := by decide +kernel
   simpa only [OpenAPR0Accounting,before_addresses.1,ho,IdleCreditVault.apr0TotalPrincipal,htotal,open_principal_eq] using hi.apr0
 · intro u
   change receiptShareBasis before u ≤ (before.storageWords (.scoped strat.toNat (.map 101 u))).val
   rw [basis_eq,share_words]
   exact hi.no_orphans u
 · intro e
   have hh := hi.instant_epochs e
   unfold instantEpochBucket instantReceipt at hh ⊢
   rw [before_addresses.1]
   rw [ho] at hh
   simpa [before,Links.writeKey,ContractState.writeSlot,ContractState.writeContractSlot,strat_nat] using hh
 · unfold ReserveBound; decide +kernel
 · unfold CdoNoReceipts
   rw [before_addresses.2.2.2.2,basis_eq]
   exact hi.cdo_no_receipts
 · intro u
   by_cases hu : u = user
   · subst u
     constructor
     · decide +kernel
     · intro hz
       have hp : before.storageWords (.scoped (strategyOf before).toNat (.mapChain 219 [user.toNat] 0)) ≠ 0 := by decide +kernel
       exact False.elim (hp hz)
   · have hn : u.toNat ≠ user.toNat := Steps.natne hu
     have hs : strat.toNat = 3 := by decide +kernel
     have ht : tok.toNat = 4 := by decide +kernel
     have ha : aa.toNat = 1 := by decide +kernel
     have hb : bb.toNat = 2 := by decide +kernel
     have hc : cdo.toNat = 7 := by decide +kernel
     have hstamp : before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0 := by
       simp [before,ClaimPhaseCE.before,AprPrepareCE.before,LegacyReset.before,CE4Deployed.before,CE4.before,epochDD,epochBase,cdoBase,
         Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,ContractState.writeSlot,
         ContractState.writeAddrSlot,ContractState.withStorageWords,Verity.defaultState,hs,ht,ha,hb,hc,hn]
     simp [before_addresses.1,hstamp]
 · intro hend _
   have he : before.readSlot IdleCDOEpochVariant.epochEndDate.slot = 1000 := by decide +kernel
   rw [hend] at he
   contradiction
end ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimCE

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimCE
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem actual_success : ∃ v, IdleCDOEpochVariant.claimWithdrawRequest ctx before = .success v after := by
 obtain ⟨v,t,h⟩ := ok_of_okB succeeds
 have he : after = t := by simp [after,h]
 exact ⟨v,by simpa only [he] using run_success_iff.mp h⟩

theorem strategy_success : ∃ v q, IdleCreditVault.claimWithdrawRequest ctx user (before.enterHop cdo strat) = .success v q ∧
 after = before.exitHop q cdo strat := by
 obtain ⟨v,h⟩ := actual_success
 simp only [IdleCDOEpochVariant.claimWithdrawRequest,IdleCDOEpochVariant._strategyClaimWithdrawRequest,bind_assoc_c,pure_bind_c] at h
 peel strategy s1 hstrategy
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hstrategy
 peel sender s2 hsender
 obtain ⟨rfl,rfl⟩ := msgSender_inv hsender
 peel claimed s3 hclaim
 have hs : before.readAddrSlot IdleCDOEpochVariant.strategy.slot = strat := by decide +kernel
 have hu : before.sender = user := by decide +kernel
 rw [hs,hu] at hclaim
 obtain ⟨q,hq,rfl⟩ := (hopCall_success (by decide +kernel : before.thisAddress ≠ strat)).mp hclaim
 obtain ⟨rfl,he⟩ := pure_success.mp h
 have hc : before.thisAddress = cdo := before_addresses.2.2.2.2
 exact ⟨claimed,q,by simpa only [hc] using hq,by simpa only [hc] using he.symm⟩

theorem after_principal_other_zero (u : Address) (hu : u ≠ user) : after.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
 obtain ⟨v,q,hq,he⟩ := strategy_success
 have hne : cdo.toNat ≠ strat.toNat := by decide +kernel
 have hSU : (before.enterHop cdo strat).thisAddress.toNat ≠ ((before.enterHop cdo strat).readAddrSlot 204).toNat := by decide +kernel
 have hn : u.toNat ≠ user.toNat := Steps.natne hu
 have hf := claimWithdrawRequest_frame hSU hq (.mapChain 219 [u.toNat] 0) (Or.inr rfl)
   (by simp [FundedKey,hn]) (by simp [PostDefaultKey])
   (fun e => by simp [DefaultedKey,hn]) (fun e => by simp [LossAdjustedKey,hn])
 rw [he,ClaimCore.exitHop_scoped_callee before q cdo strat hne _ rfl,hf,ClaimCore.enterHop_plainNonSlot before cdo strat _ rfl]
 exact principal_other_zero u hu

theorem after_open_principal_zero (u : Address) : openAPR0Principal after u = 0 := by
 have hs : strategyOf after = strat := by decide +kernel
 have hp : after.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 := by
   by_cases hu : u = user
   · subst u; exact fields.2.1
   · exact after_principal_other_zero u hu
 unfold openAPR0Principal
 rw [hs,hp]
 split_ifs <;> rfl

theorem after_not_Phase4InvD : ¬ Phase4InvD after := by
 intro hi
 have h := hi.2.apr0.1 fields.2.2
 clear hi
 have hs : strategyOf after = strat := by decide +kernel
 unfold OpenAPR0Accounting at h
 simp_rw [after_open_principal_zero] at h
 rw [Finset.sum_const_zero,hs] at h
 simp only [IdleCreditVault.apr0TotalPrincipal] at h
 rw [fields.1] at h
 exact (by decide +kernel : ¬ ((200 : Uint256).val = 0)) h

/-- The ten-clause domain permits a non-default current-epoch loss price.
This is a domain gap; deployment reachability is not asserted. -/
theorem cdo_claimWithdrawRequest_breaks_Phase4InvD : ∃ s t v, Phase4InvD s ∧
 IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t ∧ ¬ Phase4InvD t := by
 obtain ⟨v,h⟩ := actual_success
 exact ⟨before,after,v,before_Phase4InvD,h,after_not_Phase4InvD⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.CurrentLossClaimCE


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.DepositClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-- Receipt and APR0 components at the actual depositDuringEpoch entry.
The A-P1 checkpoint exception is CE-4; cash-reserve preservation is separate. -/
theorem depositDuringEpoch_preserves_ledger {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) :
 DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
 (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
 CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t := by
 obtain ⟨htr,_,_,_,hj⟩ := depositDuringEpoch_success href hi.1.deployment.cdo hkey h
 have hne : s.thisAddress ≠ tr := by
   rcases htr with e | e
   · rw [e]; exact hi.1.deployment.cdo.ne_aa
   · rw [e]; exact hi.1.deployment.cdo.ne_bb
 have hk := (ddState_keep amount hi.1.deployment.cdo hne).of_jrnl hj
 have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hk.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have hf := depositDuringEpoch_frame href hi.1.deployment.cdo hkey h
 have hns : (strategyOf s).toNat ≠ s.thisAddress.toNat := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have hss (n : Nat) (hn : n ≠ 2) (h103 : n ≠ 103) :
   t.storageWords (.contractSlot (strategyOf s).toNat n) = s.storageWords (.contractSlot (strategyOf s).toNat n) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW,hn,h103])
 have hsm (n : Nat) (u : Address) (hn : n ≠ 0) (h101 : n ≠ 101) :
   t.storageWords (.scoped (strategyOf s).toNat (.map n u)) = s.storageWords (.scoped (strategyOf s).toNat (.map n u)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW,hn,h101])
 have hsc (n : Nat) (ks : List Nat) (o : Nat) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) = s.storageWords (.scoped (strategyOf s).toNat (.mapChain n ks o)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW])
 have hsu (n : Nat) (e : Uint256) :
   t.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) = s.storageWords (.scoped (strategyOf s).toNat (.mapUint n e)) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW])
 have hdefault : t.readSlot IdleCDOEpochVariant.defaulted.slot = s.readSlot IdleCDOEpochVariant.defaulted.slot := by
   exact hf _ (by simp [OwnAlias]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW]; decide +kernel)
 have hend : t.readSlot IdleCDOEpochVariant.epochEndDate.slot = s.readSlot IdleCDOEpochVariant.epochEndDate.slot := by
   exact hf _ (by simp [OwnAlias]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW]; decide +kernel)
 have hbasis (u : Address) : receiptShareBasis t u = receiptShareBasis s u := by
   unfold receiptShareBasis
   simp only [hst,hsm 209 _ (by decide) (by decide),hsm 210 _ (by decide) (by decide),hsm 227 _ (by decide) (by decide),hsc]
 have hc : CdoNoReceipts t := by unfold CdoNoReceipts; rw [hk.this_eq,hbasis]; exact hi.2.cdo_no_receipts
 refine ⟨cdo_depositDuringEpoch_preserves_DeployState hi.1 h,?_,?_,?_,?_,hc,?_,?_⟩
 · exact depositDuringEpoch_preserves_fee href hi.1.deployment.cdo hkey hi.2.fee h
 · unfold PhaseAPR0Accounting OpenAPR0Accounting openAPR0Principal
   simp only [hst,hdefault,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,hss 218 (by decide) (by decide),hss 216 (by decide) (by decide),hsc]
   exact hi.2.apr0
 · intro u
   by_cases hu : u = s.thisAddress
   · subst u
     have hzero : receiptShareBasis t s.thisAddress = 0 := by rw [hbasis]; exact hi.2.cdo_no_receipts
     rw [hzero]
     exact Nat.zero_le _
   · have hsbal : t.storageWords (.scoped (strategyOf s).toNat (.map 101 u)) = s.storageWords (.scoped (strategyOf s).toNat (.map 101 u)) :=
       hf _ (by simp [OwnAlias,hns]) (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [DdW,DdW1,AccW,SkimW,hu])
     change receiptShareBasis t u ≤ (t.storageWords (.scoped (strategyOf t).toNat (.map 101 u))).val
     rw [hbasis,hst,hsbal]
     exact hi.2.no_orphans u
 · intro e
   unfold instantEpochBucket instantReceipt
   simp only [hst,hsu,hsc]
   exact hi.2.instant_epochs e
 · unfold APR0StampRange
   simp only [hst,hsc,hss 216 (by decide) (by decide)]
   exact hi.2.stamp_range
 · unfold ClosedPoolAPR0 openAPR0Principal
   simp only [hst,hend,hdefault,IdleCreditVault.apr0TotalPrincipal,IdleCreditVault.epochNumber,hss 218 (by decide) (by decide),hss 216 (by decide) (by decide),hsc]
   exact hi.2.closed_pool
end ParetoCreditVault.Audit.Verity.Source.Invariant.DepositClosure


namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem FundedStopNonvacuity.before_Phase4InvD : Phase4InvD FundedStopNonvacuity.before := by
  apply phase4InvD_of_candidate FundedStopNonvacuity.before_CandidateInvD
  · apply apr0StampRange_of_zero_stamps
    intro u
    have hn : strategyOf FundedStopNonvacuity.before = stratAddr := by decide +kernel
    rw [hn]
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [FundedStopNonvacuity.before,StopFundedWitness.fundedState,StopFundedWitness.word,
      stopState,Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
      ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
      Verity.defaultState,ha,hb,hs,ht,hc,hbor,
      IdleCreditVault._balances,IdleCreditVault._totalSupply,IdleCreditVault.pendingWithdraws,
      IdleCreditVault.defaultRecoveryInitialized,IdleCreditVault.maxApr,IdleCDOEpochVariant.epochDuration]
  · exact closedPoolAPR0_of_zero FundedStopNonvacuity.before_receipts_zero (by decide +kernel)
theorem FundedDurationNonvacuity.before_Phase4InvD : Phase4InvD FundedDurationNonvacuity.before := by
  apply phase4InvD_of_candidate FundedDurationNonvacuity.before_CandidateInvD
  · apply apr0StampRange_of_zero_stamps
    intro u
    have hn : strategyOf FundedDurationNonvacuity.before = stratAddr := by decide +kernel
    rw [hn]
    have ha : aaAddr.toNat = 5 := by decide +kernel
    have hb : bbAddr.toNat = 6 := by decide +kernel
    have hs : stratAddr.toNat = 3 := by decide +kernel
    have ht : tokAddr.toNat = 4 := by decide +kernel
    have hc : cdoAddr.toNat = 7 := by decide +kernel
    have hbor : StopFundedWitness.borrowerAddr.toNat = 10 := by decide +kernel
    simp [FundedDurationNonvacuity.before,StopFundedWitness.fundedState,StopFundedWitness.word,
      stopState,Links.writeKey,Links.writeScopedAddr,ContractState.writeContractSlot,
      ContractState.writeSlot,ContractState.writeAddrSlot,ContractState.withStorageWords,
      Verity.defaultState,ha,hb,hs,ht,hc,hbor,
      IdleCreditVault._balances,IdleCreditVault._totalSupply,IdleCreditVault.pendingWithdraws,
      IdleCreditVault.defaultRecoveryInitialized,IdleCreditVault.maxApr,IdleCDOEpochVariant.epochDuration]
  · exact closedPoolAPR0_of_zero FundedDurationNonvacuity.before_receipts_zero (by decide +kernel)
theorem FundedStopNonvacuity.stop_repaired_nonvacuous : ∃ s t, Phase4InvD s ∧
    IdleCDOEpochVariant.stopEpoch FundedStopNonvacuity.ctx 7 0 s = .success () t :=
  ⟨FundedStopNonvacuity.before,FundedStopNonvacuity.finished,FundedStopNonvacuity.before_Phase4InvD,FundedStopNonvacuity.stop_success⟩
theorem FundedDurationNonvacuity.duration_repaired_nonvacuous : ∃ s t, Phase4InvD s ∧
    IdleCDOEpochVariant.stopEpochWithDuration FundedDurationNonvacuity.ctx 7 0 1 0 s = .success () t :=
  ⟨FundedDurationNonvacuity.before,FundedDurationNonvacuity.durationAfter,FundedDurationNonvacuity.before_Phase4InvD,FundedDurationNonvacuity.duration_success⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem claimWithdrawRequest_instant_frame {ctx : Contracts.ExecutableCallContext}
 {user u : Address} {e amount : Uint256} {s t : ContractState}
 (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
 (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) :
 t.storageWords (.mapUint 229 e) = s.storageWords (.mapUint 229 e) ∧
 t.storageWords (.mapChain 228 [u.toNat,e.val] 0) = s.storageWords (.mapChain 228 [u.toNat,e.val] 0) := by
 constructor
 all_goals apply claimWithdrawRequest_frame hSU h _ (Or.inr rfl)
 all_goals simp [FundedKey,PostDefaultKey,DefaultedKey,LossAdjustedKey]

theorem strategy_claimWithdrawRequest_preserves_instant_epochs {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Uint256}
 (hi : Phase4InvD s)
 (h : IdleCreditVault.claimWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 ∀ e : Uint256, ((s.exitHop t s.thisAddress (strategyOf s)).storageWords
 (.scoped (strategyOf (s.exitHop t s.thisAddress (strategyOf s))).toNat (.mapUint 229 e))).val =
 instantEpochBucket (s.exitHop t s.thisAddress (strategyOf s)) e := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 obtain ⟨hf,ht⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
   a v t (strategyTokenState_enter hi.1) h
 have ha : Steps.AddrKeep a t := hf.addr
 have hSU : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   have wi := strategyTokenState_enter hi.1
   dsimp only [a]
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 intro e
 change (out.storageWords (.scoped (strategyOf out).toNat (.mapUint 229 e))).val = instantEpochBucket out e
 unfold instantEpochBucket instantReceipt
 simp only [hst,hpk (.mapUint 229 _) rfl,hpk (.mapChain 228 _ _) rfl,
   (claimWithdrawRequest_instant_frame (u := user) (e := e) hSU h).1,
   (claimWithdrawRequest_instant_frame (e := e) hSU h).2,
   hek (.mapUint 229 _) rfl,hek (.mapChain 228 _ _) rfl]
 exact hi.2.instant_epochs e

theorem cdo_claimWithdrawRequest_preserves_instant_epochs {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) :
 ∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e := by
 simp only [IdleCDOEpochVariant.claimWithdrawRequest,IdleCDOEpochVariant._strategyClaimWithdrawRequest,bind_assoc_c,pure_bind_c] at h
 peel strat q1 hStrat
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hStrat
 peel sender q2 hSender
 obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
 peel claimed q3 hClaim
 obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.1.deployment.cdo.ne_strat).mp hClaim
 obtain ⟨rfl,rfl⟩ := pure_success.mp h
 exact strategy_claimWithdrawRequest_preserves_instant_epochs hi hq
end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps APR0Closure ClaimCore
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def ActiveEmptyAPR0 (s : ContractState) : Prop := s.readSlot 218 = 0 ∧
 (∑ u : Fin (2^160), activeOpenPrincipal s (Core.Address.ofNat u.val)) = 0

theorem emptyAPR0_of_pairs {s t : ContractState} (hi : ActiveEmptyAPR0 s)
 (ht : t.readSlot 218 = 0) (he : t.readSlot 216 = s.readSlot 216)
 (hp : PrincipalStampPairs s t.storageWords) : ActiveEmptyAPR0 t := by
 refine ⟨ht,?_⟩
 have hl (u : Address) : activeOpenPrincipal t u ≤ activeOpenPrincipal s u := by
   rcases hp u with ⟨h0,h1⟩ | ⟨h0,h1⟩
   · simp only [activeOpenPrincipal,ContractState.readMapChain,ContractState.storageMapChain,he,h0,h1]
     exact Nat.le_refl _
   · simp [activeOpenPrincipal,ContractState.readMapChain,ContractState.storageMapChain,h0,h1]
 have hs := Finset.sum_le_sum (s := Finset.univ) (fun (u : Fin (2^160)) _ => hl (Core.Address.ofNat u.val))
 rw [hi.2] at hs
 exact Nat.eq_zero_of_le_zero hs

theorem clearedWords_total_zero (s : ContractState) (user : Address) (epoch : Uint256) (clear : Bool)
 (hz : s.readSlot 218 = 0) : clearedWords s user epoch clear (.slot 218) = 0 := by
 have hb : s.readSlot 218 ≤ apr0Principal s user := by
   rw [hz]
   change (0 : Nat) ≤ _
   exact Nat.zero_le _
 have hs : s.storageWords (.slot 218) = 0 := hz
 simp [clearedWords,hz,hb,hs]

theorem postDefaultWords_total_zero (s : ContractState) (user : Address)
 (hz : s.readSlot 218 = 0) : postDefaultBurnWords s user (.slot 218) = 0 := by
 simpa [postDefaultBurnWords,ContractState.readSlot,ContractState.storage] using hz

theorem defaultedWords_total_zero (s : ContractState) (user : Address)
 (hz : s.readSlot 218 = 0) : defaultedBurnWords s user (.slot 218) = 0 := by
 simp [defaultedBurnWords,clearedWords_total_zero s user _ _ hz]

theorem lossWords_total_zero (s : ContractState) (user : Address)
 (hz : s.readSlot 218 = 0) : lossBurnWords s user (.slot 218) = 0 := by
 have hs : s.storageWords (.slot 218) = 0 := hz
 simp [lossBurnWords,hs,clearedWords_total_zero s user _ _ hz]

theorem fundedWords_total_zero (s : ContractState) (user : Address)
 (hz : s.readSlot 218 = 0) : fundedWords s user (.slot 218) = 0 := by
 simpa [fundedWords,settledWords,ContractState.readSlot,ContractState.storage] using hz

theorem fundedPayment_preserves_emptyAPR0 {s t : ContractState} {user : Address} {amount : Uint256}
 (hp : FundedPayment s t user amount) (hi : ActiveEmptyAPR0 s) : ActiveEmptyAPR0 t := by
 rcases hp.1 with ⟨_,rfl⟩ | ⟨_,_,_,ht⟩
 · exact hi
 · apply emptyAPR0_of_pairs hi ((ht.hslot 218).trans hi.1) (ht.hslot 216)
   intro u; left
   simp [ht.hplain (.mapChain 219 _ _) rfl,ContractState.readMapChain,ContractState.storageMapChain]

theorem recoveryPayment_preserves_emptyAPR0 {s t : ContractState} {user : Address} {amount : Uint256}
 (hp : RecoveryPayment s t user amount) (hi : ActiveEmptyAPR0 s) : ActiveEmptyAPR0 t := by
 rcases hp.1 with ⟨_,rfl⟩ | ⟨_,ht⟩
 · exact hi
 · have hj : ActiveEmptyAPR0 (s.writeSlot 222 (s.readSlot 222 - amount)) := by
     apply emptyAPR0_of_pairs hi
     · simpa [ContractState.readSlot,ContractState.storage,ContractState.writeSlot] using hi.1
     · simp [ContractState.readSlot,ContractState.storage,ContractState.writeSlot]
     · intro u; left; simp [ContractState.readMapChain,ContractState.storageMapChain,ContractState.writeSlot]
   apply emptyAPR0_of_pairs hj ((ht.hslot 218).trans hj.1) (ht.hslot 216)
   intro u; left
   simp [ht.hplain (.mapChain 219 _ _) rfl,ContractState.readMapChain,ContractState.storageMapChain]

theorem postDefault_preserves_emptyAPR0 {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : PostDefaultClaimPost s t user amount) (hi : ActiveEmptyAPR0 s) : ActiveEmptyAPR0 t := by
 rcases hf.2 with ⟨_,rfl⟩ | ⟨_,m,hm,ha,hs,hp⟩
 · exact hi
 · apply recoveryPayment_preserves_emptyAPR0 hp
   apply emptyAPR0_of_pairs hi
   · exact (hm (.slot 218)).trans (postDefaultWords_total_zero s user hi.1)
   · simp [ContractState.readSlot,ContractState.storage,hm,postDefaultBurnWords]
   · intro u; simpa only [hm] using postDefaultWords_pairs s user u

theorem defaulted_preserves_emptyAPR0 {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : DefaultedClaimPost s t user amount) (hi : ActiveEmptyAPR0 s) : ActiveEmptyAPR0 t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
 apply recoveryPayment_preserves_emptyAPR0 hp
 apply emptyAPR0_of_pairs hi
 · exact (hm (.slot 218)).trans (defaultedWords_total_zero s user hi.1)
 · simp [ContractState.readSlot,ContractState.storage,hm,defaultedBurnWords,clearedWords]
 · intro u; simpa only [hm] using defaultedWords_pairs s user u

theorem loss_preserves_emptyAPR0 {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : LossAdjustedClaimPost s t user amount) (hi : ActiveEmptyAPR0 s) : ActiveEmptyAPR0 t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
 apply fundedPayment_preserves_emptyAPR0 hp
 apply emptyAPR0_of_pairs hi
 · exact (hm (.slot 218)).trans (lossWords_total_zero s user hi.1)
 · simp [ContractState.readSlot,ContractState.storage,hm,lossBurnWords,clearedWords]
 · intro u; simpa only [hm] using lossWords_pairs s user u

theorem funded_preserves_emptyAPR0 {ctx : Contracts.ExecutableCallContext} {s t : ContractState} {user : Address} {amount : Uint256}
 (hf : FundedPost ctx s t user amount) (hi : ActiveEmptyAPR0 s) : ActiveEmptyAPR0 t := by
 obtain ⟨_,m,hm,ha,hs,hp⟩ := hf.1
 apply fundedPayment_preserves_emptyAPR0 hp
 apply emptyAPR0_of_pairs hi
 · exact (hm (.slot 218)).trans (fundedWords_total_zero s user hi.1)
 · simp [ContractState.readSlot,ContractState.storage,hm,fundedWords,settledWords]
 · intro u; simpa only [hm] using fundedWords_pairs s user u

theorem claimWithdrawRequest_preserves_emptyAPR0 {ctx : Contracts.ExecutableCallContext}
 {user : Address} {amount : Uint256} {s t : ContractState}
 (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat) (hi : ActiveEmptyAPR0 s)
 (h : IdleCreditVault.claimWithdrawRequest ctx user s = .success amount t) : ActiveEmptyAPR0 t := by
 have hp := (claimWithdrawRequest_success hSU h).2
 rcases hp with ⟨_,_,hp⟩ | ⟨d,l,aD,aL,aF,hd,hl,hf,_⟩
 · exact postDefault_preserves_emptyAPR0 hp hi
 · apply funded_preserves_emptyAPR0 hf
   apply loss_preserves_emptyAPR0 hl
   rcases hd with ⟨_,rfl,_⟩ | ⟨_,_,hd⟩
   · exact hi
   · exact defaulted_preserves_emptyAPR0 hd hi
theorem strategy_claimWithdrawRequest_preserves_closedPool {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {user : Address} {v : Uint256}
 (hi : Phase4InvD s)
 (h : IdleCreditVault.claimWithdrawRequest ctx user (s.enterHop s.thisAddress (strategyOf s)) = .success v t) :
 ClosedPoolAPR0 (s.exitHop t s.thisAddress (strategyOf s)) := by
 let a := s.enterHop s.thisAddress (strategyOf s)
 let out := s.exitHop t s.thisAddress (strategyOf s)
 have hne : s.thisAddress.toNat ≠ (strategyOf s).toNat := Steps.natne hi.1.deployment.cdo.ne_strat
 obtain ⟨hf,ht⟩ := strategyTokenFrm_claimWithdrawRequest s.thisAddress (strategyOf s) (tokenOf s) ctx user
   a v t (strategyTokenState_enter hi.1) h
 have ha : Steps.AddrKeep a t := hf.addr
 have hSU : a.thisAddress.toNat ≠ (a.readAddrSlot 204).toNat := by
   have wi := strategyTokenState_enter hi.1
   dsimp only [a]
   rw [wi.this_eq,wi.underlying_eq]
   exact wi.ne_token
 have hao : Steps.AddrKeep s out := by
   refine ⟨rfl,rfl,?_⟩
   intro k hk
   have hh := (Steps.AddrKeep.hop (f := fun _ => t) hne ha).keys k hk
   simpa only [Steps.hopEffect,Steps.withJ_storageWords] using hh
 have hst : strategyOf out = strategyOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf out = tokenOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have haa : aaOf out = aaOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.AATranche.slot) trivial)
 have hbb : bbOf out = bbOf s := congrArg wordToAddress (hao.keys (.addr IdleCDOEpochVariant.BBTranche.slot) trivial)
 have hs (n : Nat) : out.readSlot n = s.readSlot n := strategyToken_exit_callerSlot hi.1 hf n
 have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) : a.storageWords k = s.storageWords (.scoped (strategyOf s).toNat k) := ClaimCore.enterHop_plainNonSlot s _ _ k hk
 have hpk (k : StorageKey) (hk : k.isPlainNonSlot = true) : out.storageWords (.scoped (strategyOf s).toNat k) = t.storageWords k := ClaimCore.exitHop_scoped_callee s t _ _ hne k hk
 have hps (n : Nat) : out.storageWords (.contractSlot (strategyOf s).toNat n) = t.storageWords (.slot n) := ClaimCore.exitHop_contractSlot_callee s t _ _ hne n
 have has : a.sender = s.thisAddress := rfl
 have hes (n : Nat) : a.readSlot n = s.storageWords (.contractSlot (strategyOf s).toNat n) := ClaimCore.enterHop_slot s _ _ n
 change ClosedPoolAPR0 out
 intro hc hd
 have hc0 : s.readSlot IdleCDOEpochVariant.epochEndDate.slot = 0 := (hs _).symm.trans hc
 have hd0 : s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := (hs _).symm.trans hd
 have hclosed := hi.2.closed_pool hc0 hd0
 have hpre : ActiveEmptyAPR0 a := by
   unfold ActiveEmptyAPR0 activeOpenPrincipal
   dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
   simp only [hes,hek (.mapChain 219 _ _) rfl]
   exact hclosed
 have hp := claimWithdrawRequest_preserves_emptyAPR0 hSU hpre h
 change out.storageWords (.contractSlot (strategyOf out).toNat 218) = 0 ∧
   (∑ u : Fin (2^160), openAPR0Principal out (Core.Address.ofNat u.val)) = 0
 unfold openAPR0Principal
 simp only [hst,hps,hpk (.mapChain 219 _ _) rfl,IdleCreditVault.epochNumber]
 exact hp

theorem cdo_claimWithdrawRequest_preserves_closedPool {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {v : Unit} (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.claimWithdrawRequest ctx s = .success v t) : ClosedPoolAPR0 t := by
 simp only [IdleCDOEpochVariant.claimWithdrawRequest,IdleCDOEpochVariant._strategyClaimWithdrawRequest,bind_assoc_c,pure_bind_c] at h
 peel strat q1 hStrat
 obtain ⟨rfl,rfl⟩ := getStorageAddr_inv hStrat
 peel sender q2 hSender
 obtain ⟨rfl,rfl⟩ := msgSender_inv hSender
 peel claimed q3 hClaim
 obtain ⟨q,hq,rfl⟩ := (hopCall_success hi.1.deployment.cdo.ne_strat).mp hClaim
 obtain ⟨rfl,rfl⟩ := pure_success.mp h
 exact strategy_claimWithdrawRequest_preserves_closedPool hi hq

end ParetoCreditVault.Audit.Verity.Source.Invariant.NormalClaimClosure


/-! Cash preservation through the existing generated CDO Hoare composition.
The complete nonprice deposit law derives all bounds from DeployState and actual success. -/
namespace ParetoCreditVault.Audit.Verity.Source.Invariant.DepositClosure
open scoped BigOperators
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps ClaimCore
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem xfer_target_nondec (m : Address → Uint256) (src dst target : Address) (amount : Uint256)
 (supply : Nat) (hi : (∑ u : Fin (2^160), (m (Core.Address.ofNat u.val)).val) ≤ supply)
 (hS : supply < Core.Uint256.modulus) (hb : amount.val ≤ (m src).val)
 (hs : src = target → amount = 0) : (m target).val ≤ (xferMap m src dst amount target).val := by
 by_cases he : src = target
 · rw [hs he,Steps.xferMap_zero]
 · by_cases hd : dst = target
   · subst dst
     rw [CollectionClosure.xfer_receiver_increases m src target amount supply hi hS hb he]
     exact Nat.le_add_right _ _
   · simp [xferMap,Ne.symm hd,Ne.symm he]

theorem cdo_safeTransfer_cash_nondec {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {dst : Address} {amount : Uint256} {v : Unit} (hi : DeployState s)
 (h : IdleCDOCreditVault._safeTransfer ctx (tokenOf s) dst amount s = .success v t) :
 (ubal s (tokenOf s) (strategyOf s)).val ≤ (ubal t (tokenOf s) (strategyOf s)).val := by
 have hs : IdleCreditVault._safeTransfer ctx (tokenOf s) dst amount s = .success v t := by
   simpa only [IdleCDOCreditVault._safeTransfer,IdleCreditVault._safeTransfer] using h
 obtain ⟨hb,_,hh⟩ := safeTransfer_spec (Steps.natne hi.deployment.cdo.ne_tok) hs
 rw [hh.hbal]
 apply xfer_target_nondec (ubal s (tokenOf s)) s.thisAddress dst (strategyOf s) amount
   (s.storageWords (.contractSlot (tokenOf s).toNat 2)).val
   hi.underlying.balances_le_supply hi.underlying.supply_lt_word
 · exact (Core.Uint256.le_def _ _).mp hb
 · intro he; exact False.elim (hi.deployment.cdo.ne_strat he)

theorem cdo_safeTransferFrom_cash_nondec {s t : ContractState} {ctx : Contracts.ExecutableCallContext}
 {src dst : Address} {amount : Uint256} {v : Unit} (hi : DeployState s)
 (h : IdleCDOCreditVault._safeTransferFrom ctx (tokenOf s) src dst amount s = .success v t) :
 (ubal s (tokenOf s) (strategyOf s)).val ≤ (ubal t (tokenOf s) (strategyOf s)).val := by
 have hs : IdleCreditVault._safeTransferFrom ctx (tokenOf s) src dst amount s = .success v t := by
   simpa only [IdleCDOCreditVault._safeTransferFrom,IdleCreditVault._safeTransferFrom] using h
 obtain ⟨hb,_,_,hal,hh⟩ := safeTransferFrom_spec (Steps.natne hi.deployment.cdo.ne_tok) hs
 rw [hh.hbal]
 apply xfer_target_nondec (ubal s (tokenOf s)) src dst (strategyOf s) amount
   (s.storageWords (.contractSlot (tokenOf s).toNat 2)).val
   hi.underlying.balances_le_supply hi.underlying.supply_lt_word
 · exact (Core.Uint256.le_def _ _).mp hb
 · intro he
   subst src
   have hz : uallow s (tokenOf s) (strategyOf s) s.thisAddress = 0 := hi.allowances.no_reverse_underlying
   have hn : uallow s (tokenOf s) (strategyOf s) s.thisAddress ≠ Tokens.ERC20.MAX_UINT256 := by
     rw [hz]; decide +kernel
   have hx := hal hn
   rw [hz] at hx
   apply Core.Uint256.ext
   change amount.val = 0
   exact Nat.eq_zero_of_le_zero ((Core.Uint256.le_def _ _).mp hx)

def cashOf (s : ContractState) (tok strat : Address) : Nat := (ubal s tok strat).val

def cashFrm (tok strat : Address) : Frm where
 R := fun s t => Steps.AddrKeep s t ∧ cashOf s tok strat ≤ cashOf t tok strat
 I := (cdoDeployFrm tok strat).I
 refl := fun s => ⟨Steps.AddrKeep.refl s,Nat.le_refl _⟩
 trans := fun h1 h2 => ⟨h1.1.trans h2.1,h1.2.trans h2.2⟩

theorem cashFrm_of {tok strat : Address} {s t : ContractState}
 (hi : (cashFrm tok strat).I s) (ha : Steps.AddrKeep s t) (hd : DeployState t)
 (hc : cashOf s tok strat ≤ cashOf t tok strat) :
 (cashFrm tok strat).R s t ∧ (cashFrm tok strat).I t :=
 ⟨⟨ha,hc⟩,(cdoDeployFrm_of hi ha hd).2⟩

theorem cashFrm_writeSlot (tok strat : Address) (n : Nat) (v : Uint256)
 (hn : n ≠ IdleCDOEpochVariant.isProgrammableBorrower.slot) :
 ∀ s, (cashFrm tok strat).I s → (cashFrm tok strat).R s (s.writeSlot n v) ∧ (cashFrm tok strat).I (s.writeSlot n v) := by
 intro s hi
 obtain ⟨ha,hd⟩ := cdoDeployFrm_writeSlot tok strat n v hn s hi
 exact ⟨⟨ha,by exact Nat.le_refl _⟩,hd⟩

theorem cashFrm_mapState (tok strat : Address) (n : Nat) (a : Address) (v : Uint256) :
 ∀ s, (cashFrm tok strat).I s → (cashFrm tok strat).R s (mapState s n a v) ∧ (cashFrm tok strat).I (mapState s n a v) := by
 intro s hi
 obtain ⟨ha,hd⟩ := cdoDeployFrm_mapState tok strat n a v s hi
 exact ⟨⟨ha,by exact Nat.le_refl _⟩,hd⟩

theorem cashFrm_withCallsRd (tok strat : Address) :
 ∀ s c r, (cashFrm tok strat).I s → (cashFrm tok strat).R s (withCallsRd s c r) ∧ (cashFrm tok strat).I (withCallsRd s c r) := by
 intro s c r hi
 obtain ⟨ha,hd⟩ := cdoDeployFrm_withCallsRd tok strat s c r hi
 exact ⟨⟨ha,Nat.le_refl _⟩,hd⟩

theorem cashFrm_withEvent (tok strat : Address) :
 ∀ s e, (cashFrm tok strat).I s → (cashFrm tok strat).R s (withEvent s e) ∧ (cashFrm tok strat).I (withEvent s e) := by
 intro s e hi
 obtain ⟨ha,hd⟩ := cdoDeployFrm_withEvent tok strat s e hi
 exact ⟨⟨ha,Nat.le_refl _⟩,hd⟩

theorem cashFrm_viewRet (tok strat : Address) :
 ∀ s t, (cashFrm tok strat).I s → (cashFrm tok strat).R s (viewRet s t) ∧ (cashFrm tok strat).I (viewRet s t) := by
 intro s t hi
 obtain ⟨ha,hd⟩ := cdoDeployFrm_viewRet tok strat s t hi
 exact ⟨⟨ha,Nat.le_refl _⟩,hd⟩

theorem cashFrm_safeTransfer (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
 (dst : Address) (amount : Uint256) : Hoare (cashFrm tok strat) (IdleCDOCreditVault._safeTransfer ctx tok dst amount) := by
 intro s v t hi h
 obtain ⟨ha,hd⟩ := cdoDeployFrm_safeTransfer tok strat ctx dst amount s v t hi h
 refine ⟨⟨ha,?_⟩,hd⟩
 rw [← hi.2.1] at h
 rw [← hi.2.1,← hi.2.2]
 exact cdo_safeTransfer_cash_nondec hi.1 h

theorem cashFrm_safeTransferFrom (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
 (src dst : Address) (amount : Uint256) : Hoare (cashFrm tok strat) (IdleCDOCreditVault._safeTransferFrom ctx tok src dst amount) := by
 intro s v t hi h
 obtain ⟨ha,hd⟩ := cdoDeployFrm_safeTransferFrom tok strat ctx src dst amount s v t hi h
 refine ⟨⟨ha,?_⟩,hd⟩
 rw [← hi.2.1] at h
 rw [← hi.2.1,← hi.2.2]
 exact cdo_safeTransferFrom_cash_nondec hi.1 h

theorem cashFrm_mulI (tok strat : Address) (a b : Core.Int256) :
    Hoare (cashFrm tok strat) (Stdlib.Math.mulPanic a b : Contract Core.Int256) :=
  Hoare.stateless (fun _ _ _ h => (mulI_success.mp h).2)


theorem cashFrm_divI (tok strat : Address) (a b : Core.Int256) :
    Hoare (cashFrm tok strat) (Stdlib.Math.divPanic a b : Contract Core.Int256) :=
  Hoare.stateless (fun _ _ _ h => (divI_success h).2.2.2)


theorem cashFrm_transferUnderlyingsFrom (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (src dst : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOCreditVault._transferUnderlyingsFrom ctx src dst amount) := by
  simp only [IdleCDOCreditVault._transferUnderlyingsFrom]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := ha
  have hat : a = tok := he.trans hi.2.1
  rw [hat]
  exact cashFrm_safeTransferFrom _ _ _ _ _ _


theorem cashFrm_transferUnderlyings (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOCreditVault._transferUnderlyings ctx dst amount) := by
  simp only [IdleCDOCreditVault._transferUnderlyings]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := ha
  have hat : a = tok := he.trans hi.2.1
  rw [hat]
  exact cashFrm_safeTransfer _ _ _ _ _


/-- Management accrual mutates only CDO accounting scalars. All token
worlds, approvals and recovery initialization remain deployed. -/

theorem cashFrm_epoch_accrueManagementFee (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._accrueManagementFee ctx) := by
  simp -zeta only [IdleCDOEpochVariant._accrueManagementFee,
    IdleCDOEpochVariant._managedContractValue, IdleCDOEpochVariant._contractTokenBalance,
    IdleCDOEpochVariant._calculateManagementFee, IdleCDOEpochVariant._strategyEpochNumber]
  repeat' (first | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact cashFrm_writeSlot _ _ _ _ (by decide +kernel)
    | exact cashFrm_withCallsRd _ _
    | exact cashFrm_viewRet _ _


theorem cashFrm_epoch_getContractValue (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant.getContractValue ctx) := by
  simp only [IdleCDOEpochVariant.getContractValue, IdleCDOEpochVariant._erc20BalanceOf]
  repeat' hoare_step
  all_goals exact cashFrm_withCallsRd _ _


theorem cashFrm_epoch_virtualPriceAux (tok strat tr : Address)
    (nav lastNav lastTrancheNav split : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._virtualPriceAux tr nav lastNav lastTrancheNav split) := by
  simp -zeta only [IdleCDOEpochVariant._virtualPriceAux, IdleCDOEpochVariant._trancheSupply,
    IdleCDOEpochVariant._tranchePrice, IdleCDOEpochVariant._performanceFee]
  repeat' (first | exact cashFrm_mulI _ _ _ _ | exact cashFrm_divI _ _ _ _ | apply_assumption | hoare_jp | hoare_step)
  all_goals first | exact cashFrm_withCallsRd _ _ | exact cashFrm_viewRet _ _


theorem cashFrm_epoch_updateAccounting (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._updateAccounting ctx) := by
  simp -zeta only [IdleCDOEpochVariant._updateAccounting, IdleCDOEpochVariant._emergencyShutdown,
    IdleCDOEpochVariant.paused, IdleCDOEpochVariant._pause]
  repeat' (first
    | exact cashFrm_epoch_accrueManagementFee _ _ _
    | exact cashFrm_epoch_getContractValue _ _ _
    | exact cashFrm_epoch_virtualPriceAux _ _ _ _ _ _ _
    | apply_assumption | hoare_jp | hoare_step)
  all_goals first
    | exact cashFrm_writeSlot _ _ _ _ (by decide +kernel)
    | exact cashFrm_withEvent _ _


theorem cashFrm_epoch_safeTransfer (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._safeTransfer ctx tok dst amount) := by
  intro s v t hi h
  have hb : IdleCDOCreditVault._safeTransfer ctx tok dst amount s = .success v t := by
    simpa only [IdleCDOEpochVariant._safeTransfer, IdleCDOCreditVault._safeTransfer] using h
  exact cashFrm_safeTransfer _ _ _ _ _ _ _ _ hi hb


theorem cashFrm_epoch_transferUnderlyings (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (dst : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._transferUnderlyings ctx dst amount) := by
  simp only [IdleCDOEpochVariant._transferUnderlyings]
  repeat' hoare_step
  obtain ⟨s, hi, he⟩ := ha
  have hat : a = tok := he.trans hi.2.1
  rw [hat]
  exact cashFrm_epoch_safeTransfer _ _ _ _ _


theorem cashFrm_epoch_skimDonatedAssets (tok strat : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._skimDonatedAssets ctx) := by
  simp only [IdleCDOEpochVariant._skimDonatedAssets, IdleCDOEpochVariant._contractTokenBalance]
  repeat' (first | exact cashFrm_epoch_transferUnderlyings _ _ _ _ _ | hoare_step)
  all_goals exact cashFrm_withCallsRd _ _



theorem cashFrm_epoch_guarded (tok strat : Address) (ctx : Contracts.ExecutableCallContext)
    (amount : Uint256) : Hoare (cashFrm tok strat) (IdleCDOEpochVariant._guarded ctx amount) := by
  simp -zeta only [IdleCDOEpochVariant._guarded]
  repeat' (first | with_reducible exact cashFrm_epoch_getContractValue _ _ _ | with_reducible hoare_step)


theorem cashFrm_epoch_transferUnderlyingsFrom (tok strat : Address)
    (ctx : Contracts.ExecutableCallContext) (src dst : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._transferUnderlyingsFrom ctx src dst amount) := by
  simpa only [IdleCDOEpochVariant._transferUnderlyingsFrom, IdleCDOCreditVault._transferUnderlyingsFrom,
    IdleCDOEpochVariant._safeTransferFrom, IdleCDOCreditVault._safeTransferFrom,
    IdleCDOEpochVariant.token, IdleCDOCreditVault.token] using
      cashFrm_transferUnderlyingsFrom tok strat ctx src dst amount


theorem cashFrm_epoch_keyringCheckCredential (tok strat key : Address) (policy : Uint256) (user : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._keyringCheckCredential key policy user) := by
  simp only [IdleCDOEpochVariant._keyringCheckCredential]
  repeat' (with_reducible hoare_step)
  all_goals exact cashFrm_withCallsRd _ _


theorem cashFrm_epoch_contractTokenBalance (tok strat target : Address) (ctx : Contracts.ExecutableCallContext) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._contractTokenBalance ctx target) := by
  simp only [IdleCDOEpochVariant._contractTokenBalance]
  repeat' (with_reducible hoare_step)
  all_goals exact cashFrm_withCallsRd _ _


theorem cashFrm_epoch_calcInterest (tok strat : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._calcInterest amount) := by
  simp -zeta only [IdleCDOEpochVariant._calcInterest, IdleCDOEpochVariant._getStrategyApr,
    IdleCDOEpochVariant._strategyGetApr, IdleCDOEpochVariant._calcInterestWithApr]
  repeat' (with_reducible hoare_step)
  all_goals exact cashFrm_viewRet _ _


theorem cashFrm_epoch_calculateManagementFee (tok strat : Address) (nav duration : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._calculateManagementFee nav duration) := by
  simp -zeta only [IdleCDOEpochVariant._calculateManagementFee, IdleCDOEpochVariant._strategyEpochNumber]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cashFrm_viewRet _ _


theorem cashFrm_epoch_performanceFee (tok strat : Address) (gain : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._performanceFee gain) := by
  simp -zeta only [IdleCDOEpochVariant._performanceFee]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)


theorem cashFrm_epoch_calcTrancheInterestShare (tok strat : Address) (interest : Uint256) (tr : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._calcTrancheInterestShare interest tr) := by
  simp -zeta only [IdleCDOEpochVariant._calcTrancheInterestShare]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)


theorem cashFrm_epoch_lastSavedNAV (tok strat : Address) (tr : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._lastSavedNAV tr) := by
  simp -zeta only [IdleCDOEpochVariant._lastSavedNAV]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)


theorem cashFrm_epoch_projectedTrancheNAV (tok strat : Address) (interest : Uint256) (tr : Address) (amount : Uint256) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._projectedTrancheNAV interest tr amount) := by
  simp -zeta only [IdleCDOEpochVariant._projectedTrancheNAV]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._lastSavedNAV => exact cashFrm_epoch_lastSavedNAV _ _ _)
    | (deploy_call IdleCDOEpochVariant._calculateManagementFee => exact cashFrm_epoch_calculateManagementFee _ _ _ _)
    | (deploy_call IdleCDOEpochVariant._virtualPriceAux => exact cashFrm_epoch_virtualPriceAux _ _ _ _ _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)


theorem cashFrm_epoch_borrower (tok strat : Address)  :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._borrower) := by
  simp -zeta only [IdleCDOEpochVariant._borrower, IdleCDOEpochVariant._strategyBorrower]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cashFrm_viewRet _ _


theorem cashFrm_epoch_trancheSupply (tok strat : Address) (tr : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant._trancheSupply tr) := by
  simp -zeta only [IdleCDOEpochVariant._trancheSupply]
  repeat' (first | deploy_assumption | deploy_join | with_reducible hoare_step)
  all_goals exact cashFrm_viewRet _ _


theorem cashFrm_epoch_isWalletAllowed (tok strat user : Address) :
    Hoare (cashFrm tok strat) (IdleCDOEpochVariant.isWalletAllowed user) := by
  simp -zeta only [IdleCDOEpochVariant.isWalletAllowed]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._keyringCheckCredential => exact cashFrm_epoch_keyringCheckCredential _ _ _ _ _)
    | deploy_assumption | deploy_join | with_reducible hoare_step)


theorem erc20_mint_balance_nondec {s t : ContractState} {a target : Address} {amount : Uint256} {v : Unit}
 (hi : ActiveTokenConsistency s 0 2) (h : Tokens.ERC20._mint a amount s = .success v t) :
 (s.readMap 0 target).val ≤ (t.readMap 0 target).val := by
 have he := erc20_mint_success h
 have hp := erc20Mint_balances (a := a) hi (erc20_mint_checked h) (addressIndex target)
 simp only [address_of_index] at hp
 have ht : t.readMap 0 target = (Steps.erc20Mint s a amount).readMap 0 target := by rw [he]; rfl
 rw [ht,hp]
 by_cases ha : target = a
 · subst target
   simp only [Function.update_self]
   exact Nat.le_add_right _ _
 · have hn : addressIndex target ≠ addressIndex a := by
     intro hh
     have hh' := congrArg (fun u : Fin (2^160) => Core.Address.ofNat u.val) hh
     exact ha (by simpa only [address_of_index] using hh')
   simp [Function.update_of_ne hn,address_of_index]

def activeMintCashFrm (target : Address) : Frm where
 R := fun s t => (s.readMap 0 target).val ≤ (t.readMap 0 target).val
 I := fun s => ActiveTokenConsistency s 0 2
 refl := fun _ => Nat.le_refl _
 trans := Nat.le_trans

theorem activeMintCashFrm_mint_internal (target a : Address) (amount : Uint256) :
 Hoare (activeMintCashFrm target) (Tokens.IdleCDOTranche._mint a amount) := by
 intro s v t hi h
 have hb : Tokens.ERC20._mint a amount s = .success v t := by
   simpa only [Tokens.ERC20._mint,Tokens.IdleCDOTranche._mint,
    Tokens.ERC20._beforeTokenTransfer,Tokens.ERC20._afterTokenTransfer,
    Tokens.IdleCDOTranche._beforeTokenTransfer,Tokens.IdleCDOTranche._afterTokenTransfer,
    Tokens.ERC20._balances,Tokens.ERC20._totalSupply,
    Tokens.IdleCDOTranche._balances,Tokens.IdleCDOTranche._totalSupply] using h
 exact ⟨erc20_mint_balance_nondec (target := target) hi hb,erc20_mint_preserves_activeTokenConsistency hi hb⟩

theorem activeMintCashFrm_mint (target a : Address) (amount : Uint256) :
 Hoare (activeMintCashFrm target) (Tokens.IdleCDOTranche.mint a amount) := by
 simp only [Tokens.IdleCDOTranche.mint]
 repeat' (first | exact activeMintCashFrm_mint_internal target _ _ | apply_assumption | hoare_jp | hoare_step)

theorem tranche_mint_cash_nondec {s t : ContractState} {tr dst : Address} {amount : Uint256} {v : Unit}
 (hi : DeployState s) (hne : s.thisAddress ≠ tr)
 (h : Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount) s = .success v t) :
 cashOf s (tokenOf s) (strategyOf s) ≤ cashOf t (tokenOf s) (strategyOf s) := by
 by_cases he : tr = tokenOf s
 · subst tr
   obtain ⟨a,ha,rfl⟩ := (hopCall_success hne).mp h
   have hm := (activeMintCashFrm_mint (strategyOf s) dst amount _ _ _ (tokenConsistency_enterHop hi.underlying) ha).1
   change ((s.enterHop s.thisAddress (tokenOf s)).readMap 0 (strategyOf s)).val ≤ (a.readMap 0 (strategyOf s)).val at hm
   unfold cashOf ubal
   rw [ClaimCore.exitHop_scoped_callee s a _ _ (Steps.natne hne) (.map 0 (strategyOf s)) rfl]
   simpa only [ContractState.readMap,ContractState.storageMap,
    ClaimCore.enterHop_plainNonSlot s s.thisAddress (tokenOf s) (.map 0 (strategyOf s)) rfl] using hm
 · unfold cashOf ubal
   rw [tranche_mint_hop_map hne hi.deployment.cdo.ne_tok h 0 (strategyOf s) (Or.inr (Ne.symm he))]

-- Fixed CDO coordinates allow composition through tranche-address reads.
def cashFixedFrm (cdo tok strat : Address) : Frm where
 R := (cashFrm tok strat).R
 I := fun s => (cashFrm tok strat).I s ∧ s.thisAddress = cdo
 refl := (cashFrm tok strat).refl
 trans := (cashFrm tok strat).trans

theorem cashFixedFrm_lift {α : Type} (cdo tok strat : Address) (body : Contract α)
 (hb : Hoare (cashFrm tok strat) body) : Hoare (cashFixedFrm cdo tok strat) body := by
 intro s v t hi h
 obtain ⟨ha,hd⟩ := hb _ _ _ hi.1 h
 exact ⟨ha,hd,ha.1.this_eq.trans hi.2⟩

theorem cashFixedFrm_writeSlot (cdo tok strat : Address) (n : Nat) (v : Uint256)
 (hn : n ≠ IdleCDOEpochVariant.isProgrammableBorrower.slot) :
 ∀ s, (cashFixedFrm cdo tok strat).I s → (cashFixedFrm cdo tok strat).R s (s.writeSlot n v) ∧ (cashFixedFrm cdo tok strat).I (s.writeSlot n v) := by
 intro s hi
 obtain ⟨ha,hd⟩ := cashFrm_writeSlot tok strat n v hn s hi.1
 exact ⟨ha,hd,ha.1.this_eq.trans hi.2⟩

theorem cashFixedFrm_viewRet (cdo tok strat : Address) :
 ∀ s t, (cashFixedFrm cdo tok strat).I s → (cashFixedFrm cdo tok strat).R s (viewRet s t) ∧ (cashFixedFrm cdo tok strat).I (viewRet s t) := by
 intro s t hi
 obtain ⟨ha,hd⟩ := cashFrm_viewRet tok strat s t hi.1
 exact ⟨ha,hd,ha.1.this_eq.trans hi.2⟩

theorem cashFixedFrm_trancheMint (cdo tok strat tr dst : Address) (amount : Uint256)
 (hne : cdo ≠ tr) : Hoare (cashFixedFrm cdo tok strat) (Contract.hopCall tr (Tokens.IdleCDOTranche.mint dst amount)) := by
 intro s v t hi h
 have hn : s.thisAddress ≠ tr := by rw [hi.2]; exact hne
 obtain ⟨ha,hd⟩ := cdoFixedDeployFrm_trancheMint cdo tok strat tr dst amount hne s v t hi h
 refine ⟨⟨ha,?_⟩,hd⟩
 rw [← hi.1.2.1,← hi.1.2.2]
 exact tranche_mint_cash_nondec hi.1.1 hn h
theorem cashFixedFrm_epoch_mintShares (cdo tok strat tr dst : Address)
    (ctx : Contracts.ExecutableCallContext) (shares underlyings : Uint256) (hne : cdo ≠ tr) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariant._mintShares ctx tr dst shares underlyings) := by
  simp -zeta only [IdleCDOEpochVariant._mintShares, IdleCDOEpochVariant._trancheMint]
  refine Hoare.bind' (cashFixedFrm_trancheMint cdo tok strat tr dst shares hne) (fun _ => ?_)
  repeat' (first | with_reducible hoare_step)
  all_goals exact cashFixedFrm_writeSlot _ _ _ _ _ (by decide +kernel)

theorem cashFixedFrm_epoch_mintSharesAtCurrPrice (cdo tok strat tr dst : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariant._mintSharesAtCurrPrice ctx amount dst tr) := by
  simp -zeta only [IdleCDOEpochVariant._mintSharesAtCurrPrice, IdleCDOEpochVariant._lastSavedNAV, IdleCDOEpochVariant._trancheSupply]
  repeat' (first | with_reducible exact cashFixedFrm_epoch_mintShares _ _ _ _ _ _ _ _ hne | apply_assumption | hoare_jp | with_reducible hoare_step)
  all_goals exact cashFixedFrm_viewRet _ _ _


theorem cashFrm_epoch_strategyMint (tok strat : Address) (ctx : Contracts.ExecutableCallContext) (amount : Uint256) :
 Hoare (cashFrm tok strat) (IdleCDOEpochVariant._strategyMintStrategyTokens ctx strat amount) := by
 intro s v t hi h
 have hread : ∃ w, (cdoFixedDeployFrm s.thisAddress tok strat).I w ∧ strat = w.readAddrSlot 212 := by
   refine ⟨s,⟨hi,rfl⟩,?_⟩
   exact hi.2.2.symm
 obtain ⟨ha,hd⟩ := cdoFixedDeployFrm_epoch_strategyMint_read s.thisAddress tok strat strat ctx amount hread
   s v t ⟨hi,rfl⟩ h
 have hw : CdoWired strat tok (aaOf s) (bbOf s) s := by
   simpa only [hi.2.1,hi.2.2] using hi.1.deployment.cdo
 have hj := strategyMintTokens_hop hw h
 have hn : tok.toNat ≠ s.thisAddress.toNat := by
   rw [← hi.2.1]
   exact Steps.natne hi.1.deployment.cdo.ne_tok.symm
 have hts : tok.toNat ≠ strat.toNat := by
   rw [← hi.2.1,← hi.2.2]
   exact Steps.natne hi.1.deployment.cdo.strat_ne_tok.symm
 have hc : t.storageWords (.scoped tok.toNat (.map 0 strat)) = s.storageWords (.scoped tok.toNat (.map 0 strat)) := by
   rw [hj.sw]
   apply hopEffect_sw _ (by simp [OwnAlias,hn]) (by intro _; rfl)
   apply strategyMint_sw
   all_goals simp [Steps.toInner,hts]
 exact ⟨⟨ha,by unfold cashOf ubal; rw [hc]⟩,hd.1⟩

theorem cashFixedFrm_epoch_strategyMint_read (cdo tok strat target : Address)
 (ctx : Contracts.ExecutableCallContext) (amount : Uint256)
 (hread : ∃ s, (cashFixedFrm cdo tok strat).I s ∧ target = s.readAddrSlot 212) :
 Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariant._strategyMintStrategyTokens ctx target amount) := by
 obtain ⟨s,hi,he⟩ := hread
 rw [he.trans (show s.readAddrSlot 212 = strat from hi.1.2.2)]
 apply cashFixedFrm_lift
 exact cashFrm_epoch_strategyMint tok strat ctx amount
theorem cashFixedFrm_depositDuringEpoch (cdo tok strat tr : Address)
    (ctx : Contracts.ExecutableCallContext) (amount : Uint256) (hne : cdo ≠ tr) :
    Hoare (cashFixedFrm cdo tok strat) (IdleCDOEpochVariant.depositDuringEpoch ctx amount tr) := by
  simp -zeta only [IdleCDOEpochVariant.depositDuringEpoch, IdleCDOEpochVariant._checkTranche,
    IdleCDOEpochVariant._checkNotAllowed, IdleCDOEpochVariant._mintStrategyTokens]
  repeat' (first
    | (deploy_call IdleCDOEpochVariant._mintShares => with_reducible exact cashFixedFrm_epoch_mintShares _ _ _ _ _ _ _ _ hne)
    | (deploy_call IdleCDOEpochVariant._skimDonatedAssets => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_skimDonatedAssets _ _ _))
    | (deploy_call IdleCDOEpochVariant._guarded => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_guarded _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._updateAccounting => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_updateAccounting _ _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyingsFrom => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_transferUnderlyingsFrom _ _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._transferUnderlyings => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_transferUnderlyings _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._calcInterest => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_calcInterest _ _ _))
    | (deploy_call IdleCDOEpochVariant._projectedTrancheNAV => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_projectedTrancheNAV _ _ _ _ _))
    | (deploy_call IdleCDOEpochVariant._borrower => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_borrower _ _))
    | (deploy_call IdleCDOEpochVariant._trancheSupply => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_trancheSupply _ _ _))
    | (deploy_call IdleCDOEpochVariant.isWalletAllowed => with_reducible exact cashFixedFrm_lift _ _ _ _ (cashFrm_epoch_isWalletAllowed _ _ _))
    | (deploy_call IdleCDOEpochVariant._strategyMintStrategyTokens => (with_reducible apply cashFixedFrm_epoch_strategyMint_read; simpa only [IdleCDOEpochVariant.strategy] using ha))
    | deploy_assumption
    | deploy_join
    | with_reducible hoare_step)
  all_goals exact cashFixedFrm_writeSlot _ _ _ _ _ (by decide +kernel)


theorem depositDuringEpoch_preserves_reserve {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) : ReserveBound t := by
 obtain ⟨htr,_,_,_,_⟩ := depositDuringEpoch_success href hi.1.deployment.cdo hkey h
 have hne : s.thisAddress ≠ tr := by
   rcases htr with he | he
   · rw [he]; exact hi.1.deployment.cdo.ne_aa
   · rw [he]; exact hi.1.deployment.cdo.ne_bb
 have hc := cashFixedFrm_depositDuringEpoch s.thisAddress (tokenOf s) (strategyOf s) tr ctx amount hne
   s v t ⟨⟨hi.1,rfl,rfl⟩,rfl⟩ h
 have hst : strategyOf t = strategyOf s := congrArg wordToAddress (hc.1.1.keys (.addr IdleCDOEpochVariant.strategy.slot) trivial)
 have htok : tokenOf t = tokenOf s := congrArg wordToAddress (hc.1.1.keys (.addr IdleCDOEpochVariant.token.slot) trivial)
 have hf := depositDuringEpoch_frame href hi.1.deployment.cdo hkey h
 have hns := Steps.natne hi.1.deployment.cdo.ne_strat.symm
 have hr : t.storageWords (.contractSlot (strategyOf s).toNat 222) = s.storageWords (.contractSlot (strategyOf s).toNat 222) :=
   hf _ (by simp [OwnAlias,hns]) (by simp [WfKey]) (by simp [DdW,DdW1,AccW,SkimW])
 change (t.storageWords (.contractSlot (strategyOf t).toNat 222)).val ≤
   (t.storageWords (.scoped (tokenOf t).toNat (.map 0 (strategyOf t)))).val
 rw [hst,htok,hr]
 exact hi.2.reserve.trans hc.1.2

theorem depositDuringEpoch_preserves_nonprice {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : Phase4InvD s)
 (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) :
 DeployState t ∧ FeeBound t ∧ PhaseAPR0Accounting t ∧ NoOrphanReceipts t ∧
 (∀ e : Uint256, (t.storageWords (.scoped (strategyOf t).toNat (.mapUint 229 e))).val = instantEpochBucket t e) ∧
 ReserveBound t ∧ CdoNoReceipts t ∧ APR0StampRange t ∧ ClosedPoolAPR0 t := by
 obtain ⟨hd,hf,ha,hn,he,hc,hs,hp⟩ := depositDuringEpoch_preserves_ledger href hkey hi h
 exact ⟨hd,hf,ha,hn,he,depositDuringEpoch_preserves_reserve href hkey hi h,hc,hs,hp⟩

theorem depositDuringEpoch_nonprice_nonvacuous : ∃ s t v, Phase4InvD s ∧
 RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
 s.readAddrSlot keyringSlot = 0 ∧
 IdleCDOEpochVariant.depositDuringEpoch Steps.Witness.ctx 1000000 Steps.Witness.aa s = .success v t ∧
 ReserveBound t := by
 obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB CE4Deployed.succeeds_true
 have hs : strategyOf CE4Deployed.before = Steps.Witness.strat := CE4Deployed.before_wired.strat_eq
 have ht : tokenOf CE4Deployed.before = Steps.Witness.tok := CE4Deployed.before_wired.tok_eq
 have hc : CE4Deployed.before.thisAddress = Steps.Witness.cdo := by decide +kernel
 have href : RefinesPareto Steps.Witness.ctx CE4Deployed.before.thisAddress (strategyOf CE4Deployed.before) (tokenOf CE4Deployed.before) := by
   rw [hc,hs,ht]
   exact pareto_refines _ _ _
 have hkey : CE4Deployed.before.readAddrSlot keyringSlot = 0 := by decide +kernel
 have hrun := run_success_iff.mp h
 exact ⟨CE4Deployed.before,t,v,CE4Deployed.before_Phase4InvD,href,hkey,hrun,
   depositDuringEpoch_preserves_reserve href hkey CE4Deployed.before_Phase4InvD hrun⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.DepositClosure


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.CdoRequestClosure
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem cdo_requestWithdraw_preserves_cdoNoReceipts {s t : ContractState}
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : Phase4InvD s)
 (hself : CdoDoesNotRequestItself s)
 (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
 CdoNoReceipts t := by
 have hj := (cdo_requestWithdraw_success href hi.1.deployment.cdo hkey h).2.2.2.1
 have hf := cdo_requestWithdraw_frame href hi.1.deployment.cdo hkey h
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
 {ctx : Contracts.ExecutableCallContext} {amount v : Uint256} {tr u : Address}
 (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
 (hkey : s.readAddrSlot keyringSlot = 0) (hi : Phase4InvD s) (hu : u ≠ s.sender)
 (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) :
 (t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [u.toNat] 1))).val ≤
   (t.storageWords (.contractSlot (strategyOf t).toNat 216)).val ∧
 (t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [u.toNat] 0)) = 0 →
   t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [u.toNat] 1)) = 0) := by
 have hf := cdo_requestWithdraw_frame href hi.1.deployment.cdo hkey h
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

theorem cdo_requestWithdraw_receipt_nonvacuous : ∃ s t v, Phase4InvD s ∧
 RefinesPareto Steps.Witness.ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
 s.readAddrSlot keyringSlot = 0 ∧ CdoDoesNotRequestItself s ∧
 IdleCDOEpochVariant.requestWithdraw Steps.Witness.ctx 1000000000000000000 Steps.Witness.aa s = .success v t ∧
 CdoNoReceipts t ∧
 ((t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [s.thisAddress.toNat] 1))).val ≤
   (t.storageWords (.contractSlot (strategyOf t).toNat 216)).val ∧
 (t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [s.thisAddress.toNat] 0)) = 0 →
   t.storageWords (.scoped (strategyOf t).toNat (.mapChain 219 [s.thisAddress.toNat] 1)) = 0)) := by
 obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB CdoRequestNonvacuity.succeeds
 have hc : CdoRequestNonvacuity.before.thisAddress = Steps.Witness.cdo := by decide +kernel
 have hs : strategyOf CdoRequestNonvacuity.before = Steps.Witness.strat := by decide +kernel
 have ht : tokenOf CdoRequestNonvacuity.before = Steps.Witness.tok := by decide +kernel
 have href : RefinesPareto Steps.Witness.ctx CdoRequestNonvacuity.before.thisAddress
   (strategyOf CdoRequestNonvacuity.before) (tokenOf CdoRequestNonvacuity.before) := by
   rw [hc,hs,ht]
   exact pareto_refines _ _ _
 have hkey : CdoRequestNonvacuity.before.readAddrSlot keyringSlot = 0 := by decide +kernel
 have hself : CdoDoesNotRequestItself CdoRequestNonvacuity.before := by unfold CdoDoesNotRequestItself; decide +kernel
 have hrun := run_success_iff.mp h
 exact ⟨CdoRequestNonvacuity.before,t,v,CdoRequestNonvacuity.before_Phase4InvD,href,hkey,hself,hrun,
   cdo_requestWithdraw_preserves_cdoNoReceipts href hkey CdoRequestNonvacuity.before_Phase4InvD hself hrun,
   cdo_requestWithdraw_preserves_foreign_stampRange href hkey CdoRequestNonvacuity.before_Phase4InvD (Ne.symm hself) hrun⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.CdoRequestClosure


namespace ParetoCreditVault.Audit.Verity.Source.Invariant.EpochDepositRunningCE
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps Steps.Witness
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def before := StopPhaseCE.before
def entry (bbEntry : Bool) := if bbEntry then IdleCDOEpochVariant.depositBB ctx 1 else IdleCDOEpochVariant.depositAA ctx 1
def result (bbEntry : Bool) := (entry bbEntry).run before
def after (bbEntry : Bool) := match result bbEntry with | .success _ t => t | .revert _ t => t
attribute [local irreducible] after

theorem before_Phase4InvD : Phase4InvD before := StopPhaseCE.before_Phase4InvD

theorem succeeds (bbEntry : Bool) : okB (result bbEntry) = true := by
  cases bbEntry <;> decide +kernel

theorem actual_success (bbEntry : Bool) : ∃ v, entry bbEntry before = .success v (after bbEntry) := by
  obtain ⟨v,t,h⟩ := ok_of_okB (succeeds bbEntry)
  have ht : after bbEntry = t := by simp [after,h]
  exact ⟨v,by simpa only [ht] using run_success_iff.mp h⟩

theorem before_fields : before.readSlot IdleCDOEpochVariant.isEpochRunning.slot = 1 ∧
    before.storageWords (.contractSlot strat.toNat 218) = 200 ∧
    before.storageWords (.contractSlot strat.toNat 216) = 0 := by decide +kernel

theorem after_fields (bbEntry : Bool) : strategyOf (after bbEntry) = strat ∧
    (after bbEntry).storageWords (.contractSlot strat.toNat 218) = 200 ∧
    (after bbEntry).storageWords (.contractSlot strat.toNat 216) = 1 ∧
    (after bbEntry).readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by
  cases bbEntry <;> decide +kernel

theorem stamp_kept (bbEntry : Bool) (u : Address) :
    (after bbEntry).storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) =
      before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) := by
  obtain ⟨v,h⟩ := actual_success bbEntry
  have hw : CdoWired strat tok aa bb before := by
    simpa only [show strategyOf before = strat from by decide +kernel,
      show tokenOf before = tok from by decide +kernel,
      show aaOf before = aa from by decide +kernel,
      show bbOf before = bb from by decide +kernel] using before_Phase4InvD.1.deployment.cdo
  have hc : before.thisAddress = cdo := by decide +kernel
  have href : RefinesPareto ctx before.thisAddress strat tok := by
    rw [hc]; exact pareto_refines cdo strat tok
  cases bbEntry
  · exact epochDepositAA_frame href hw (by decide +kernel) h _ (by simp [OwnAlias,hc]; decide +kernel) (by rfl)
      (by simp [EpochDepositW,DepositW,AccW,SkimW])
  · exact epochDepositBB_frame href hw (by decide +kernel) h _ (by simp [OwnAlias,hc]; decide +kernel) (by rfl)
      (by simp [EpochDepositW,DepositW,AccW,SkimW])

theorem open_principal_zero (bbEntry : Bool) (u : Address) : openAPR0Principal (after bbEntry) u = 0 := by
  have hr := (before_Phase4InvD.2.stamp_range u).1
  have hs : strategyOf before = strat := by decide +kernel
  rw [hs,before_fields.2.2] at hr
  have hz : before.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0 :=
    Core.Uint256.ext (Nat.eq_zero_of_le_zero hr)
  have hstamp : (after bbEntry).storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0 :=
    (stamp_kept bbEntry u).trans hz
  have hepoch : (after bbEntry).storageWords (.contractSlot strat.toNat IdleCreditVault.epochNumber.slot) = 1 := by
    simpa only [IdleCreditVault.epochNumber] using (after_fields bbEntry).2.2.1
  unfold openAPR0Principal
  apply if_neg
  rw [(after_fields bbEntry).1,hstamp,hepoch]
  decide +kernel

theorem after_not_Phase4InvD (bbEntry : Bool) : ¬ Phase4InvD (after bbEntry) := by
  intro hi
  have h := hi.2.apr0.1 (after_fields bbEntry).2.2.2
  unfold OpenAPR0Accounting at h
  simp only [IdleCreditVault.apr0TotalPrincipal] at h
  simp_rw [open_principal_zero] at h
  rw [Finset.sum_const_zero,(after_fields bbEntry).1,(after_fields bbEntry).2.1] at h
  contradiction

theorem epoch_depositAA_breaks_Phase4InvD : ∃ s t v, Phase4InvD s ∧
    IdleCDOEpochVariant.depositAA ctx 1 s = .success v t ∧ ¬ Phase4InvD t := by
  obtain ⟨v,h⟩ := actual_success false
  exact ⟨before,after false,v,before_Phase4InvD,h,after_not_Phase4InvD false⟩

theorem epoch_depositBB_breaks_Phase4InvD : ∃ s t v, Phase4InvD s ∧
    IdleCDOEpochVariant.depositBB ctx 1 s = .success v t ∧ ¬ Phase4InvD t := by
  obtain ⟨v,h⟩ := actual_success true
  exact ⟨before,after true,v,before_Phase4InvD,h,after_not_Phase4InvD true⟩
end ParetoCreditVault.Audit.Verity.Source.Invariant.EpochDepositRunningCE
