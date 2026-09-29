import ParetoCreditVault.Audit.Verity.Source.StepsLinks
import ParetoCreditVault.Audit.Verity.Source.Steps.WithdrawFrame

namespace ParetoCreditVault.Audit.Verity.Source.Steps

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source

/-- Agreement with the deployment's faithful responder on registered calls.
Unregistered calls remain unconstrained. Both returned words and mutable
state transitions agree; this is a wiring condition, not an accounting
invariant. -/
def RefinesPareto (ctx : Contracts.ExecutableCallContext) (cdo strat tok : Address) : Prop :=
  ∀ (site : Compiler.CompilationModel.DenoteExternalCalls.CallSite) (state : ContractState),
    Links.paretoLinks cdo strat tok site.name (Verity.Core.Address.ofNat site.target) ≠ none →
    ctx.adversary.result site state = (Links.paretoCtx cdo strat tok).adversary.result site state ∧
    ctx.adversary.stateTransition site state =
      (Links.paretoCtx cdo strat tok).adversary.stateTransition site state

/-- The canonical deployment responder satisfies refinement. -/
theorem pareto_refines (cdo strat tok : Address) :
    RefinesPareto (Links.paretoCtx cdo strat tok) cdo strat tok := by
  intro site state h
  exact ⟨rfl, rfl⟩

/-- A registered CDO word read under any refining context returns the
parked CDO word in the pre-state. -/
theorem request_linkedWord_read {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    {name : String} {fld : StorageSlot Uint256}
    {inst : Contracts.ExternalResult Uint256} (hinst : ∀ w : Uint256, inst.fromWords [w] = w)
    (hl : Links.paretoLinks cdo strat tok name cdo = some (Links.wordFieldLink fld))
    {e e' : ContractState} {v : Uint256} {sid : Nat} (hne : e.thisAddress ≠ cdo)
    (h : @Contracts.externalStaticCallContractWordsTo Uint256 inst name cdo [].flatten
      ctx.adversary 1 sid e = ContractResult.success v e') :
    v = e.storageWords (.contractSlot cdo.toNat fld.slot) := by
  have hres : ctx.adversary.result
      (Contracts.linkedCallSite name [].flatten 1 .staticcall cdo.toNat 0 [] sid) e =
      .success [(e.storageWords (.contractSlot cdo.toNat fld.slot)).val] := by
    rw [(href _ e (by simpa [Contracts.linkedCallSite, StepsLinks.addr_ofNat_toNat, hl])).1]
    simp only [Links.paretoCtx, Contracts.ExecutableCallContext.withLinks_adversary,
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks,
      Contracts.linkedCallSite, StepsLinks.addr_ofNat_toNat, hl]
    rw [Contract.hopCallView_of_ne _ _ _ hne]
    rfl
  have hv := staticCall_value _ _ _ _ _ _ _ _ _ _ hres h
  rw [hv]
  simp only [List.take, List.map, hinst]
  apply Verity.Core.Uint256.ext
  simp only [Verity.Core.Uint256.val_ofNat]
  exact Nat.mod_eq_of_lt (e.storageWords _).isLt

@[simp] theorem requestInitialized_thisAddress (s : ContractState) :
    (requestInitializedState s).thisAddress = s.thisAddress := by
  unfold requestInitializedState
  split
  · rfl
  · split <;> rfl

@[simp] theorem requestInitialized_readAddrSlot (s : ContractState) (n : Nat) :
    (requestInitializedState s).readAddrSlot n = s.readAddrSlot n := by
  unfold requestInitializedState
  split
  · rfl
  · split <;> simp [ContractState.readAddrSlot]

/-- The generated epoch-end read returns the linked CDO's pre-state word. -/
theorem request_endDate_value {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    {s t : ContractState} {v : Uint256} (hne : s.thisAddress ≠ cdo)
    (h : Strategy.IdleCreditVault._cdoEpochEndDate ctx cdo s = .success v t) :
    v = s.storageWords (.contractSlot cdo.toNat 290) := by
  simp only [Strategy.IdleCreditVault._cdoEpochEndDate] at h
  request_run
  exact request_linkedWord_read href (name := "IIdleCDOEpochVariant.epochEndDate")
    (fld := Cdo.IdleCDOEpochVariant.epochEndDate)
    (fun w => rfl) (by simp [Links.paretoLinks, Links.cdoLinks]) hne (by assumption)

/-- Complete successful strategy request, under deployment wiring and a
context agreeing with the faithful responder on linked calls. The full-state
equality specifies every accounting channel; only journals are abstracted. -/
theorem strategy_requestWithdraw_success {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    (amount : Uint256) (user : Address) (principal : Uint256)
    {s t : ContractState} {v : Unit}
    (hcaller : s.sender = cdo) (hne : s.thisAddress ≠ cdo)
    (h : (Strategy.IdleCreditVault.requestWithdraw ctx amount user principal).run s = .success v t) :
    t = { strategyWithdrawState s amount user principal
        (s.storageWords (.contractSlot cdo.toNat 290)) with
      events := t.events, calls := t.calls, returndata := t.returndata } := by
  obtain ⟨hcallerAddr, endDate, hcase, heffect⟩ := strategy_requestWithdraw_execution ctx amount user principal h
  have hwiring : s.readAddrSlot 205 = cdo := hcallerAddr.symm.trans hcaller
  rcases hcase with hz | hf | hread
  · simpa [strategyWithdrawState, hz] using heffect
  · have hfraw : s.readSlot 225 ≠ 0 := by simpa using hf
    simpa [strategyWithdrawState, hfraw] using heffect
  · obtain ⟨before, after, ⟨c, r, rfl⟩, hread⟩ := hread
    simp only [withCallsRd_readAddrSlot, requestInitialized_readAddrSlot, hwiring] at hread
    have hv := request_endDate_value href
      (s := withCallsRd (requestInitializedState s) c r) (by simpa using hne) hread
    have hi : (requestInitializedState s).storageWords (.contractSlot cdo.toNat 290) =
        s.storageWords (.contractSlot cdo.toNat 290) := by
      apply requestInitializedState_frame <;> simp
    simp only [withCallsRd_storageWords, hi] at hv
    simpa [hv] using heffect

/-- Every key outside the strategy request's explicit write set is preserved. -/
theorem strategy_requestWithdraw_frame {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    (amount : Uint256) (user : Address) (principal : Uint256)
    {s t : ContractState} {v : Unit}
    (hcaller : s.sender = cdo) (hne : s.thisAddress ≠ cdo)
    (h : (Strategy.IdleCreditVault.requestWithdraw ctx amount user principal).run s = .success v t) :
    ∀ k, ¬ StrategyRequestWrites s user k → t.storageWords k = s.storageWords k := by
  intro k hk
  rw [strategy_requestWithdraw_success href amount user principal hcaller hne h]
  exact strategyWithdrawState_frame s amount user principal _ k hk

end ParetoCreditVault.Audit.Verity.Source.Steps
