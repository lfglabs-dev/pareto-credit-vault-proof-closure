import ParetoCreditVault.Audit.Verity.Source.G1Apr0
import ParetoCreditVault.Audit.Verity.Source.G1Apr0Witness

set_option autoImplicit false
namespace ParetoCreditVault.Audit.Verity.Source.G1Apr0Nonvacuity
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Invariant InvInterface G1Apr0 Apr0Full Steps Cdo Strategy
open Steps.StopWitness
open ParetoCreditVault.Audit.Common.Exec
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

/-- An open stopped pool based on the merged coherent deposit fixture.
This is a satisfiable support state, not an asserted deployment reachability
trace. Its positive APR0 receipt is produced below by the generated public
strategy request, including the real burn and mint. -/
def before := (DepositNonvacuity.before.writeSlot IdleCDOEpochVariant.epochEndDate.slot 1).writeContractSlot
  3 217 0

abbrev ctx := Steps.Witness.ctx

theorem before_closure : ClosureInvD before := by
  have hi := DefaultPhaseWitness.ordinary_ClosureInvD
  have hphase : Phase4Inv' before := {
    aa := hi.1.1.1.2.aa
    bb := hi.1.1.1.2.bb
    fee := hi.1.1.1.2.fee
    apr0 := hi.1.1.1.2.apr0
    no_orphans := hi.1.1.1.2.no_orphans
    instant_epochs := hi.1.1.1.2.instant_epochs
    reserve := hi.1.1.1.2.reserve
    cdo_no_receipts := hi.1.1.1.2.cdo_no_receipts
    stamp_range := hi.1.1.1.2.stamp_range
    closed_pool := by
      intro he
      have hz : before.readSlot IdleCDOEpochVariant.epochEndDate.slot = 1 := rfl
      rw [hz] at he
      exact False.elim ((by decide +kernel : (1 : Uint256) ≠ 0) he) }
  have htokens (tr : Address) (bal supply : Nat) (h217 : supply ≠ 217)
      (ht : TokenConsistency DepositNonvacuity.before tr bal supply) :
      TokenConsistency before tr bal supply := by
    constructor
    · simpa [before, ContractState.writeSlot, ContractState.writeContractSlot, h217] using ht.balances_le_supply
    · exact (before.storageWords (.contractSlot tr.toNat supply)).isLt
  have ha : AddrKeep DepositNonvacuity.before before := by
    refine ⟨rfl,rfl,?_⟩
    intro k hk
    cases k <;> simp [IsAddrKey] at hk <;>
      simp [before, ContractState.writeContractSlot, ContractState.writeSlot]
    all_goals (rename_i c k; cases k <;> simp [IsAddrKey] at hk <;>
      simp [before, ContractState.writeContractSlot, ContractState.writeSlot])
  have hw : DeploymentWiring before := deployment_of_keep hi.1.1.1.1.deployment ha (by decide +kernel)
  have hal : DeploymentAllowances before := {
    underlying_to_strategy := by simpa [before, strategyOf, tokenOf, ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeSlot, ContractState.writeContractSlot] using hi.1.1.1.1.allowances.underlying_to_strategy
    shares_to_strategy := by simpa [before, strategyOf, tokenOf, ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeSlot, ContractState.writeContractSlot] using hi.1.1.1.1.allowances.shares_to_strategy
    no_reverse_underlying := by simpa [before, strategyOf, tokenOf, ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeSlot, ContractState.writeContractSlot] using hi.1.1.1.1.allowances.no_reverse_underlying }
  have hd : DeployState before := {
    deployment := hw
    underlying := htokens _ _ _ (by decide +kernel) hi.1.1.1.1.underlying
    strategy := htokens _ _ _ (by decide +kernel) hi.1.1.1.1.strategy
    initialized := hi.1.1.1.1.initialized
    allowances := hal }
  have htc (tr : Address) (ht : TokenConsistency DepositNonvacuity.before tr 0 2) :
      TokenConsistency before tr 0 2 := by
    constructor
    · simpa [before, ContractState.writeSlot, ContractState.writeContractSlot] using ht.balances_le_supply
    · exact (before.storageWords (.contractSlot tr.toNat 2)).isLt
  have htr : TrancheConsistency before := ⟨htc _ hi.1.1.2.aa,htc _ hi.1.1.2.bb⟩
  have hr : RunningPaused before := by
    intro hn
    exact False.elim (hn (by decide +kernel))
  have hdefault : DefaultPhase before := by
    have hn : ¬ recoveryFinalized before := by unfold recoveryFinalized; decide +kernel
    have hz : before.readSlot IdleCDOEpochVariant.defaulted.slot = 0 := by decide +kernel
    exact ⟨fun h => False.elim (hn h),fun h => False.elim (hn h),
      fun h => False.elim (h hz),fun h _ => False.elim (h hz)⟩
  exact ⟨⟨⟨⟨hd,⟨hphase,hr,hi.1.1.1.2.tranches_distinct⟩⟩,htr⟩,hdefault⟩,hi.2⟩

def requestInput := strategyView before
def requestOutput := runStagePost (IdleCreditVault.requestWithdraw ctx 1000000 (8 : Address) 1000000) requestInput
def requested := before.exitHop requestOutput before.thisAddress (strategyOf before)

theorem request_check : runStageCheck (IdleCreditVault.requestWithdraw ctx 1000000 (8 : Address) 1000000)
    () requestInput = true := by decide +kernel

theorem requested_closure : ClosureInvD requested := by
  apply strategy_requestWithdraw_preserves_ClosureInvD (amount := 1000000)
    (principal := 1000000) (user := (8 : Address)) (v := ()) (by
    have hc : before.thisAddress = Steps.Witness.cdo := by decide +kernel
    have hs : strategyOf before = Steps.Witness.strat := by decide +kernel
    have ht : tokenOf before = Steps.Witness.tok := by decide +kernel
    rw [hc,hs,ht]; exact pareto_refines _ _ _) before_closure (by decide +kernel)
  exact runStage_success request_check

theorem request_summary : requestOutput.storageWords =
    (strategyWithdrawState requestInput 1000000 (8 : Address) 1000000 1).storageWords := by
  have h := strategy_requestWithdraw_success
    (pareto_refines Steps.Witness.cdo Steps.Witness.strat Steps.Witness.tok)
    1000000 (8 : Address) 1000000 (by decide +kernel : requestInput.sender = Steps.Witness.cdo)
    (by decide +kernel : requestInput.thisAddress ≠ Steps.Witness.cdo)
    (run_success_iff.mpr (runStage_success request_check))
  have hw := congrArg ContractState.storageWords h
  change requestOutput.storageWords = (strategyWithdrawState requestInput 1000000 (8 : Address) 1000000
    (requestInput.storageWords (.contractSlot Steps.Witness.cdo.toNat 290))).storageWords at hw
  have hend : requestInput.storageWords (.contractSlot Steps.Witness.cdo.toNat 290) = 1 := by decide +kernel
  rw [hend] at hw
  exact hw

theorem normal_zero (u : Address) (e : Uint256) : normalReceipt requested u e = 0 := by
  change requestOutput.readMapChain 226 [u.toNat,e.val] 0 = 0
  change requestOutput.storageWords (.mapChain 226 [u.toNat,e.val] 0) = 0
  rw [request_summary]
  let moved := strategyMoveState requestInput 1000000 1000000 (8 : Address)
  let pending := moved.writeSlot 211 (EVM.Uint256.add (requestInput.readSlot 211) 1000000)
  let stamped := mapState pending 215 (8 : Address) (requestInput.readSlot 216)
  change (apr0RequestState stamped 1000000 (8 : Address)).storageWords (.mapChain 226 [u.toNat,e.val] 0) = 0
  rw [apr0RequestState_frame stamped 1000000 (8 : Address) (.mapChain 226 [u.toNat,e.val] 0)
    (by simp) (by simp) (by simp) (by simp) (by simp)]
  change requestInput.readMapChain 226 [u.toNat,e.val] 0 = 0
  exact (DepositNonvacuity.before_receipts_zero.2.1 u e).1

theorem normal_bucket_zero (e : Uint256) : normalEpochBucket requested e = 0 := by
  unfold normalEpochBucket
  simp_rw [normal_zero]
  simp

theorem requested_facts : InvFacts requested := by
  apply closureInvD_facts_partial requested_closure
  · exact RunningEndDate.of_stopped (by decide +kernel)
  · intro _ _
    have hsum := (closureInvD_apr0_accounting requested_closure).1
      (by decide +kernel : requested.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    rw [normal_bucket_zero, Nat.zero_add]
    have hqp : (requested.storageWords (.contractSlot (strategyOf requested).toNat 211)).val =
        (requested.storageWords (.contractSlot (strategyOf requested).toNat 218)).val := by decide +kernel
    exact hqp.trans hsum
  · exact collectedInstantReserveBacking_of_zero_pending (by decide +kernel)

theorem before_normal_zero (u : Address) (e : Uint256) : normalReceipt before u e = 0 := by
  exact (DepositNonvacuity.before_receipts_zero.2.1 u e).1

theorem before_normal_bucket_zero (e : Uint256) : normalEpochBucket before e = 0 := by
  unfold normalEpochBucket
  simp_rw [before_normal_zero]
  simp

theorem before_facts : InvFacts before := by
  apply closureInvD_facts_partial before_closure
  · exact RunningEndDate.of_stopped (by decide +kernel)
  · intro _ _
    have hsum := (closureInvD_apr0_accounting before_closure).1
      (by decide +kernel : before.readSlot IdleCDOEpochVariant.defaulted.slot = 0)
    rw [before_normal_bucket_zero, Nat.zero_add]
    have hqp : (before.storageWords (.contractSlot (strategyOf before).toNat 211)).val =
        (before.storageWords (.contractSlot (strategyOf before).toNat 218)).val := by decide +kernel
    exact hqp.trans hsum
  · exact collectedInstantReserveBacking_of_zero_pending (by decide +kernel)

/-- All boundary-transfer/public-request premises hold together on a real
positive generated strategy request, with InvFacts at both CDO boundaries. -/
theorem public_request_nonvacuous : ∃ s t,
    InvFacts s ∧ InvFacts (s.exitHop t s.thisAddress (strategyOf s)) ∧
    s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 ∧
    (s.exitHop t s.thisAddress (strategyOf s)).readSlot IdleCDOEpochVariant.defaulted.slot = 0 ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    IdleCreditVault.requestWithdraw ctx 1000000 (8 : Address) 1000000 (strategyView s) = .success () t ∧
    principal t (8 : Address) = 1000000 := by
  refine ⟨before,requestOutput,before_facts,requested_facts,by decide +kernel,
    by decide +kernel,?_,runStage_success request_check,by decide +kernel⟩
  have hc : before.thisAddress = Steps.Witness.cdo := by decide +kernel
  have hs : strategyOf before = Steps.Witness.strat := by decide +kernel
  have ht : tokenOf before = Steps.Witness.tok := by decide +kernel
  rw [hc,hs,ht]
  exact pareto_refines _ _ _

/-- The stamp/bucket helper premises hold together on positive old-current
principal, and settlement of that current principal is an actual no-op. -/
theorem helper_steps_nonvacuous : ∃ s t q,
    InvFacts s ∧ s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 ∧
    principal (strategyView s) (8 : Address) = 1000000 ∧
    IdleCreditVault._requestWithdrawApr0 1 (8 : Address) (strategyView s) = .success () t ∧
    IdleCreditVault._settleApr0 (8 : Address) (strategyView s) = .success () q := by
  let call := IdleCreditVault._requestWithdrawApr0 1 (8 : Address)
  have hc : runStageCheck call () (strategyView requested) = true := by decide +kernel
  let settle := IdleCreditVault._settleApr0 (8 : Address)
  have hs : runStageCheck settle () (strategyView requested) = true := by decide +kernel
  refine ⟨requested,runStagePost call (strategyView requested),runStagePost settle (strategyView requested),
    requested_facts,by decide +kernel,by decide +kernel,runStage_success hc,runStage_success hs⟩

def prepareInput := strategyView requested
def prepareProgram := IdleCreditVault.prepareStopEpochWithApr0 ctx 1000000000

theorem positive_prepare_check : Steps.Witness.okB (prepareProgram.run prepareInput) = true := by decide +kernel

theorem allocation_nonvacuous : ∃ s t result,
    InvFacts s ∧ s.readSlot IdleCDOEpochVariant.defaulted.slot = 0 ∧
    RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s) ∧
    (strategyView s).readSlot 218 ≠ 0 ∧
    (apr0PreparationValues (strategyView s) s.thisAddress (strategyOf s) (tokenOf s) 1000000000).1 ≠ 0 ∧
    IdleCreditVault.prepareStopEpochWithApr0 ctx 1000000000 (strategyView s) = .success result t := by
  obtain ⟨v,t,h⟩ := Steps.Witness.ok_of_okB positive_prepare_check
  refine ⟨requested,t,v,requested_facts,by decide +kernel,?_,by decide +kernel,
    by decide +kernel,run_success_iff.mp h⟩
  have hc : requested.thisAddress = Steps.Witness.cdo := by decide +kernel
  have hs : strategyOf requested = Steps.Witness.strat := by decide +kernel
  have ht : tokenOf requested = Steps.Witness.tok := by decide +kernel
  rw [hc,hs,ht]
  exact pareto_refines _ _ _

end ParetoCreditVault.Audit.Verity.Source.G1Apr0Nonvacuity
