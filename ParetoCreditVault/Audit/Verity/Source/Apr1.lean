import ParetoCreditVault.Audit.Verity.Source.Gate1Parity
import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariant
import ParetoCreditVault.Audit.Verity.Source.Links
import ParetoCreditVault.Audit.Spec.Predicates
import ParetoCreditVault.Audit.Common.Exec

/-!
APR-1 on the generated model (brief `audit/briefs/guarantee-apr-1.md`).

Owner statement: once an epoch starts, the APR inputs USED for calculations
stay fixed; next-epoch updates cannot alter running-epoch interest.

At pin `2ac4eab34d72478a3914ead646e1834976f37427` (PR #112), the former
public `setApr` is replaced by internal `IdleCreditVault._setApr` (Solidity
L224-236), retaining the running-epoch guard introduced at `440fe500bf`:

```solidity
if (_cdo != address(0)) {
  if (msg.sender != _cdo && msg.sender != manager) { revert NotAllowed(); }
  if (msg.sender != _cdo && IIdleCDOEpochVariant(_cdo).isEpochRunning()) { revert NotAllowed(); }
}
```

The APR input used for calculations is the strategy's `lastApr` word
(slot 206): `IdleCreditVault.getApr` returns it (Gate-1 lemma 1), the CDO's
`_getStrategyApr` reads exactly that word through the bound view hop (Gate-1
lemma 2, `Gate1ParityCdo.lean`), and every interest calculation of the epoch
variant (`_calcInterest`, used by `startEpoch`, `depositDuringEpoch`, and
`_calcInterestWithdrawRequest`) goes through `_getStrategyApr`.

1. REMEDIATION OF CE-APR-1 ON WIRED DEPLOYMENTS (`440fe500bf`) & REMOVAL OF
   PUBLIC `setApr` (`2ac4eab34d`).
   Under the faithful Pareto link table (`Links.paretoCtxAtStrategy s`),
   `_cdoIsEpochRunning` reads `isEpochRunning` from the CDO's parked storage
   world. Consequently:
   * While `epochRunning s` holds on a wired strategy (`idleCDO ≠ 0`,
     `s.thisAddress ≠ idleCDO`), ANY non-CDO caller (including `manager`)
     invoking the internal helper `_setApr` or calling the external entrypoints
     `setAprs` or `setAprsWithBuffer` reverts with
     `"NotAllowed()"` and rolls back (`setApr_nonCdo_running_rolls_back`,
     `setAprs_nonCdo_running_rolls_back`,
     `setAprsWithBuffer_nonCdo_running_rolls_back`), including on the concrete
     `ceState` that previously exhibited `CE-APR-1` (`ce_manager_setApr_reverts_while_running`).
   * **Remediation of `APR-BUFFER-BYPASS-1` (`2ac4eab34d`)**: commit `2ac4eab34d`
     removes the public 1-arg `setApr(uint256)` entrypoint and replaces it with
     internal `_setApr(uint256)` (`FunctionSpec.isInternal = true`, reachable
     externally only after `setAprs` or `setAprsWithBuffer` writes `unscaledApr`).
     The former buffer-bypass theorems (`internal_setApr_buffer_writes_lastApr_preserves_unscaled`,
     `internal_setApr_buffer_witness`) remain valid ONLY as a semantic
     characterization of the internal helper `_setApr` in isolation — not an
     externally reachable vulnerability.
   * **Unwired/stub boundary**: if `idleCDO = zeroAddress` (unwired strategy) or
     if `_setApr` is evaluated against `ExecutableCallContext.stub` (whose default
     boolean stub returns `false` rather than consulting CDO storage), `_setApr`
     can still move `lastApr`; we keep both the faithful wired remediation and
     the stub/internal-helper transition characterisations explicit.

2. THEOREM (`apr_used_stable_under_A7`). Because `_setApr` enforces the
   running-epoch guard on wired deployments, `A7Step` includes the external
   entrypoints `setAprs` and `setAprsWithBuffer` attempted by ANY non-CDO caller
   (including `manager`!) on a wired strategy (`idleCDO ≠ 0`, `thisAddress ≠ idleCDO`),
   plus a conservative over-approximation step (`setAprByNonCdo`) for direct
   internal `_setApr` invocation, alongside `getApr`, owner `setMaxApr` /
   `setManager`, and manager `setCanTransfer(false)`. Along every `A7Step` from
   an `epochRunning` state, `aprUsed` is invariant — without needing an external
   operational ban on mid-epoch manager APR calls.

3. WRITER SURFACE (T4, build-time `#guard` over the generated spec): only
   `initialize`, `internal__setApr`, and `internal_initialize` write `lastApr`,
   no non-internal `setApr` or `_setApr` entrypoint exists on the strategy, only
   `setAprs` / `setAprsWithBuffer` (and their internal shadows) call `_setApr`,
   and no body writes a computed slot or raw Yul.

No `sorry`, no `native_decide`, no project axiom (see `Source/Axioms.lean`).
-/
set_option linter.unusedVariables false

namespace ParetoCreditVault.Audit.Verity.Source.Apr1

open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.Gate1Parity

/-- The epoch variant's `isEpochRunning` word slot (IdleCDOEpochVariant, slot 287 at `440fe500bf`). -/
abbrev cdoIsEpochRunningSlot : Nat := Cdo.IdleCDOEpochVariant.isEpochRunning.slot
/-- The strategy's `canTransfer` word slot (slot 214). -/
abbrev canTransferSlot : Nat := IdleCreditVault.canTransfer.slot

example : cdoIsEpochRunningSlot = 286 ∧ canTransferSlot = 214 := by decide

/-- "An epoch is running": the CDO's `isEpochRunning` word, read from the
strategy's world through the CDO's namespaced `contractSlot` channel at the
`idleCDO` address, is nonzero. -/
abbrev epochRunning (s : ContractState) : Prop :=
  s.storageWords (.contractSlot (s.readAddrSlot idleCDOSlot).toNat cdoIsEpochRunningSlot) ≠ 0

/-- The APR input used for calculations: the strategy's `lastApr` word. -/
abbrev aprUsed (s : ContractState) : Nat := (s.readSlot lastAprSlot).val

/-- The strategy's `unscaledApr` word (slot 217), read by `IdleCDOEpochVariant.requestWithdraw`
when checking `instantWithdrawAprDelta`. -/
abbrev unscaledAprOf (s : ContractState) : Nat := (s.readSlot unscaledAprSlot).val

/-- The post-state of running `c` on `s` under `Contract.run` (a revert
restores `s`). -/
abbrev after {α : Type} (c : Contract α) (s : ContractState) : ContractState :=
  (Contract.run c s).snd

/-- Faithful Pareto link context from the strategy's perspective. -/
abbrev ctxAt (s : ContractState) : Contracts.ExecutableCallContext :=
  Links.paretoCtxAtStrategy s

private theorem addr_ofNat_toNat (a : Address) : Verity.Core.Address.ofNat a.toNat = a := by
  apply Verity.Core.Address.ext
  exact Nat.mod_eq_of_lt a.isLt

/-- Evaluating `_cdoIsEpochRunning` against `Links.paretoCtx cdo strat tok`
when `s.thisAddress ≠ cdo` returns whether the CDO's `isEpochRunning` word is nonzero,
leaving all storage slots and addresses unchanged. -/
theorem cdoIsEpochRunning_paretoCtx (cdo strat tok : Address) (s : ContractState)
    (hne : s.thisAddress ≠ cdo) :
    ∃ s1 : ContractState,
      IdleCreditVault._cdoIsEpochRunning (Links.paretoCtx cdo strat tok) cdo s =
        ContractResult.success
          (s.storageWords (.contractSlot cdo.toNat cdoIsEpochRunningSlot) != 0) s1 ∧
      s1.storageWords = s.storageWords ∧
      s1.storageAddr = s.storageAddr ∧
      s1.sender = s.sender ∧
      s1.thisAddress = s.thisAddress := by
  letI : Contracts.ExternalResult Bool :=
    { fromWord := fun value =>
        @Contracts.ExternalResult.fromWords Bool Contracts.instExternalResultBool [value]
      wordCount := 1
      fromWords := fun words =>
        @Contracts.ExternalResult.fromWords Bool Contracts.instExternalResultBool words }
  have hlink := Links.paretoLinks_isEpochRunning cdo strat tok
  have hhop : Contract.hopCallView cdo (Links.boolFieldLink Cdo.IdleCDOEpochVariant.isEpochRunning []) s =
      ContractResult.success
        [if s.storageWords (.contractSlot cdo.toNat cdoIsEpochRunningSlot) != 0 then (1 : Uint256) else 0]
        { s with returndata := (s.enterHop s.thisAddress cdo).returndata,
                 calls := (s.enterHop s.thisAddress cdo).calls,
                 events := (s.enterHop s.thisAddress cdo).events } := by
    rw [Contract.hopCallView_of_ne _ _ _ hne]
    rfl
  obtain ⟨post, hrun, hsw⟩ :=
    Contracts.externalStaticCallContractWordsTo_withLinks (α := Bool)
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub
      (Links.paretoLinks cdo strat tok)
      "IIdleCDOEpochVariant.isEpochRunning" cdo [] 1 1 s _ _ _ hlink hhop (by simp)
  have hraw : Contracts.externalStaticCallContractWordsTo (α := Bool)
      "IIdleCDOEpochVariant.isEpochRunning" cdo []
      (Links.paretoCtx cdo strat tok).adversary 1 1 s =
      ContractResult.success
        (Contracts.ExternalResult.fromWords (α := Bool)
          ([if s.storageWords (.contractSlot cdo.toNat cdoIsEpochRunningSlot) != 0 then (1 : Uint256) else 0].take 1))
        post := by
    have heq : (Links.paretoCtx cdo strat tok).adversary =
        Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub.withLinks
          (Links.paretoLinks cdo strat tok) := rfl
    rw [heq]
    exact ParetoCreditVault.Audit.Common.Exec.run_success_iff.mp hrun
  have hval : Contracts.ExternalResult.fromWords (α := Bool)
      ([if s.storageWords (.contractSlot cdo.toNat cdoIsEpochRunningSlot) != 0 then (1 : Uint256) else 0].take 1) =
      (s.storageWords (.contractSlot cdo.toNat cdoIsEpochRunningSlot) != 0) := by
    by_cases hw : (s.storageWords (.contractSlot cdo.toNat cdoIsEpochRunningSlot) != 0) = true <;>
      simp [hw, this, Contracts.ExternalResult.fromWords,
        Contracts.instExternalResultBool, show (1 : Uint256) ≠ 0 by decide]
  obtain ⟨calls, rd, hp⟩ := ParetoCreditVault.Audit.Common.Exec.staticCall_frame _ _ _ _ _ _ _ _ _ hraw
  refine ⟨post, ?_, hsw, ?_, ?_, ?_⟩
  all_goals try (rw [hp]; rfl)
  unfold IdleCreditVault._cdoIsEpochRunning
  simp only [_root_.Verity.bind, Bind.bind, _root_.Verity.pure, Pure.pure]
  simp only [List.flatten_nil]
  rw [hraw, hval]

/-! ### 1. Remediation of CE-APR-1 (`440fe500bf`) & Internal `_setApr` Characterization (`2ac4eab34d`) -/

/-- Any non-CDO caller (including `manager`) invoking internal `_setApr`
under `Links.paretoCtx cdo strat tok` while `epochRunning s` holds reverts with
`"NotAllowed()"`. -/
theorem setApr_nonCdo_running_reverts (cdo strat tok : Address) (s : ContractState) (apr : Uint256)
    (hcdo_eq : s.readAddrSlot idleCDOSlot = cdo)
    (hcdo : cdo ≠ zeroAddress)
    (hthis : s.thisAddress ≠ cdo)
    (hsender : s.sender ≠ cdo)
    (hrun : epochRunning s) :
    ∃ s1, IdleCreditVault._setApr (Links.paretoCtx cdo strat tok) apr s =
      ContractResult.revert "NotAllowed()" s1 := by
  have hcdo0 : cdo ≠ 0 := hcdo
  have hrunb : (s.storageWords (.contractSlot cdo.toNat cdoIsEpochRunningSlot) != 0) = true := by
    rw [← hcdo_eq]
    exact bne_iff_ne.mpr hrun
  by_cases hmgr : s.sender = s.readAddrSlot managerSlot
  · obtain ⟨s1, hcall, -⟩ := cdoIsEpochRunning_paretoCtx cdo strat tok s hthis
    refine ⟨s1, ?_⟩
    unfold IdleCreditVault._setApr
    simp only [getStorageAddr, msgSender, _root_.Verity.bind, Bind.bind, _root_.Verity.pure, Pure.pure,
      Contracts.revertCustomError, Contracts.formatCustomError]
    change (let _cdo := s.readAddrSlot idleCDOSlot; _) = _
    rw [hcdo_eq]
    simp [hcdo0, hsender, hmgr, hcall, hrunb, _root_.Verity.bind, Bind.bind, msgSender, getStorageAddr,
      _root_.Verity.pure, Pure.pure]
    simp only [← hmgr, if_neg hsender, _root_.Verity.bind, hcall, hrunb,
      _root_.Verity.require, _root_.Verity.pure, Bool.false_eq_true, if_false]
    simp [Verity.bind, Verity.require]
  · refine ⟨s, ?_⟩
    exact Gate1Parity.setApr_rejected_caller (Links.paretoCtx cdo strat tok) s apr
      (by simpa [hcdo_eq] using hcdo) (by simpa [hcdo_eq] using hsender) hmgr

/-- Under `Contract.run`, any non-CDO invocation of internal `_setApr` during a
running epoch reverts and restores the pre-state `s`. -/
theorem setApr_nonCdo_running_rolls_back (cdo strat tok : Address) (s : ContractState) (apr : Uint256)
    (hcdo_eq : s.readAddrSlot idleCDOSlot = cdo)
    (hcdo : cdo ≠ zeroAddress)
    (hthis : s.thisAddress ≠ cdo)
    (hsender : s.sender ≠ cdo)
    (hrun : epochRunning s) :
    (IdleCreditVault._setApr (Links.paretoCtx cdo strat tok) apr).run s =
      ContractResult.revert "NotAllowed()" s := by
  obtain ⟨s1, hrev⟩ := setApr_nonCdo_running_reverts cdo strat tok s apr hcdo_eq hcdo hthis hsender hrun
  simp [Contract.run, hrev]

/-- `setAprs` attempted by any non-CDO caller (including `manager`) during a
running epoch reverts and rolls back `unscaledApr`. -/
theorem setAprs_nonCdo_running_rolls_back (cdo strat tok : Address) (s : ContractState)
    (newUnscaled newApr : Uint256)
    (hcdo_eq : s.readAddrSlot idleCDOSlot = cdo)
    (hcdo : cdo ≠ zeroAddress)
    (hthis : s.thisAddress ≠ cdo)
    (hsender : s.sender ≠ cdo)
    (hrun : epochRunning s) :
    (IdleCreditVault.setAprs (Links.paretoCtx cdo strat tok) newUnscaled newApr).run s =
      ContractResult.revert "NotAllowed()" s := by
  let sw := s.writeSlot unscaledAprSlot newUnscaled
  have hcdo_sw : sw.readAddrSlot idleCDOSlot = cdo := by
    simpa [sw, ContractState.readAddrSlot] using hcdo_eq
  have hrun_sw : epochRunning sw := by
    unfold epochRunning
    simpa [sw, ContractState.writeSlot, ContractState.readAddrSlot, ContractState.storageAddr] using hrun
  obtain ⟨s1, hrev⟩ :=
    setApr_nonCdo_running_reverts cdo strat tok sw newApr hcdo_sw hcdo hthis hsender hrun_sw
  unfold IdleCreditVault.setAprs
  simp only [Contract.run, _root_.Verity.bind, Bind.bind, setStorage]
  simpa only [sw, unscaledAprSlot, hrev] using
    (show (match IdleCreditVault._setApr (Links.paretoCtx cdo strat tok) newApr sw with
      | .success a s' => ContractResult.success a s'
      | .revert msg _ => ContractResult.revert msg s) = ContractResult.revert "NotAllowed()" s by rw [hrev])

/-- `setAprsWithBuffer` attempted by any non-CDO caller (including `manager`)
during a running epoch reverts on every path (arithmetic panic or `NotAllowed()`)
and rolls back `unscaledApr`. -/
theorem setAprsWithBuffer_nonCdo_running_rolls_back (cdo strat tok : Address) (s : ContractState)
    (newUnscaled duration buffer : Uint256)
    (hcdo_eq : s.readAddrSlot idleCDOSlot = cdo)
    (hcdo : cdo ≠ zeroAddress)
    (hthis : s.thisAddress ≠ cdo)
    (hsender : s.sender ≠ cdo)
    (hrun : epochRunning s) :
    ∃ msg, (IdleCreditVault.setAprsWithBuffer (Links.paretoCtx cdo strat tok)
      newUnscaled duration buffer).run s = ContractResult.revert msg s := by
  let sw := s.writeSlot unscaledAprSlot newUnscaled
  have hcdo_sw : sw.readAddrSlot idleCDOSlot = cdo := by
    simpa [sw, ContractState.readAddrSlot] using hcdo_eq
  have hrun_sw : epochRunning sw := by
    unfold epochRunning
    simpa [sw, ContractState.writeSlot, ContractState.readAddrSlot, ContractState.storageAddr] using hrun
  have hrej := fun apr =>
    setApr_nonCdo_running_reverts cdo strat tok sw apr hcdo_sw hcdo hthis hsender hrun_sw
  have hinner : ∃ m t, (if (duration == 0) = true then
        IdleCreditVault._setApr (Links.paretoCtx cdo strat tok) newUnscaled
      else
        _root_.Verity.bind (Stdlib.Math.addPanic duration buffer) fun period =>
          _root_.Verity.bind (Stdlib.Math.mulPanic newUnscaled period) fun prod =>
            _root_.Verity.bind (Stdlib.Math.divPanic prod duration) fun scaled =>
              IdleCreditVault._setApr (Links.paretoCtx cdo strat tok) scaled) sw =
      ContractResult.revert m t := by
    by_cases hd : (duration == 0) = true
    · obtain ⟨t1, ht1⟩ := hrej newUnscaled
      simp only [hd, if_true]
      exact ⟨_, t1, ht1⟩
    · simp only [hd, if_false, Bool.false_eq_true]
      cases ha : Stdlib.Math.safeAdd duration buffer with
      | none =>
        simp [Stdlib.Math.addPanic, Stdlib.Math.AddPanic.addPanic, ha, _root_.Verity.bind,
          Stdlib.Math.requireSomeUint, _root_.Verity.require, _root_.Verity.pure, Bind.bind, Pure.pure]
      | some period =>
        cases hm : Stdlib.Math.safeMul newUnscaled period with
        | none =>
          simp [Stdlib.Math.addPanic, Stdlib.Math.mulPanic, Stdlib.Math.AddPanic.addPanic,
            Stdlib.Math.MulPanic.mulPanic, ha, hm, _root_.Verity.bind, Stdlib.Math.requireSomeUint,
            _root_.Verity.require, _root_.Verity.pure, Bind.bind, Pure.pure]
        | some prod =>
          cases hv : Stdlib.Math.safeDiv prod duration with
          | none =>
            simp [Stdlib.Math.addPanic, Stdlib.Math.mulPanic, Stdlib.Math.divPanic,
              Stdlib.Math.AddPanic.addPanic, Stdlib.Math.MulPanic.mulPanic, Stdlib.Math.DivPanic.divPanic,
              ha, hm, hv, _root_.Verity.bind, Stdlib.Math.requireSomeUint, _root_.Verity.require,
              _root_.Verity.pure, Bind.bind, Pure.pure]
          | some scaled =>
            obtain ⟨t1, ht1⟩ := hrej scaled
            simp [Stdlib.Math.addPanic, Stdlib.Math.mulPanic, Stdlib.Math.divPanic,
              Stdlib.Math.AddPanic.addPanic, Stdlib.Math.MulPanic.mulPanic, Stdlib.Math.DivPanic.divPanic,
              ha, hm, hv, _root_.Verity.bind, Stdlib.Math.requireSomeUint, _root_.Verity.require,
              _root_.Verity.pure, Bind.bind, Pure.pure, ht1]
  obtain ⟨m, t, h⟩ := hinner
  unfold IdleCreditVault.setAprsWithBuffer
  simp only [Contract.run, _root_.Verity.bind, Bind.bind, setStorage]
  refine ⟨m, ?_⟩
  have hh : (match (if (duration == 0) = true then
        IdleCreditVault._setApr (Links.paretoCtx cdo strat tok) newUnscaled
      else
        _root_.Verity.bind (Stdlib.Math.addPanic duration buffer) fun period =>
          _root_.Verity.bind (Stdlib.Math.mulPanic newUnscaled period) fun prod =>
            _root_.Verity.bind (Stdlib.Math.divPanic prod duration) fun scaled =>
              IdleCreditVault._setApr (Links.paretoCtx cdo strat tok) scaled) sw with
    | .success a s' => ContractResult.success a s'
    | .revert msg _ => ContractResult.revert msg s) = ContractResult.revert m s := by rw [h]
  generalize he : (if (duration == 0) = true then
        IdleCreditVault._setApr (Links.paretoCtx cdo strat tok) newUnscaled
      else
        _root_.Verity.bind (Stdlib.Math.addPanic duration buffer) fun period =>
          _root_.Verity.bind (Stdlib.Math.mulPanic newUnscaled period) fun prod =>
            _root_.Verity.bind (Stdlib.Math.divPanic prod duration) fun scaled =>
              IdleCreditVault._setApr (Links.paretoCtx cdo strat tok) scaled) sw = result at h
  cases result with
  | success a post => cases h
  | «revert» msg post =>
      cases h
      simpa only [sw, unscaledAprSlot, he] using hh

/-- Concrete running-epoch state (strategy at address 2, CDO at address 7 with
`isEpochRunning = 1`, manager at address 9 as caller, `lastApr = 1000`,
`unscaledApr = 1000`, `maxApr = 0`). -/
def ceState : ContractState :=
  let s0 := { Verity.defaultState with thisAddress := (2 : Address), sender := (9 : Address) }
  let s1 := ContractState.writeAddrSlot s0 IdleCreditVault.idleCDO.slot (7 : Address)
  let s2 := ContractState.writeAddrSlot s1 IdleCreditVault.manager.slot (9 : Address)
  let s3 := ContractState.writeSlot s2 IdleCreditVault.lastApr.slot 1000
  let s4 := ContractState.writeSlot s3 IdleCreditVault.unscaledApr.slot 1000
  let s5 := ContractState.writeSlot s4 IdleCreditVault.maxApr.slot 0
  ContractState.writeContractSlot s5 7 cdoIsEpochRunningSlot 1

def ceApr : Uint256 := 5000

theorem ce_epoch_running : epochRunning ceState := by decide

/-- Remediation witness for `CE-APR-1`: on the concrete running-epoch
state under the faithful Pareto link table, an invocation of internal `_setApr`
with `sender = manager` reverts with `"NotAllowed()"` and leaves `aprUsed`
unchanged at `1000`. -/
theorem ce_manager_setApr_reverts_while_running :
    (IdleCreditVault._setApr (ctxAt ceState) ceApr).run ceState =
      ContractResult.revert "NotAllowed()" ceState := by
  exact setApr_nonCdo_running_rolls_back (7 : Address) (2 : Address) (0 : Address)
    ceState ceApr (by decide) (by decide) (by decide) (by decide) ce_epoch_running

/-- **Internal helper characterization (`_setApr` in isolation)**: during the
buffer period (`¬ epochRunning s`), the internal helper `_setApr(apr)` writes
`lastApr` (`aprUsed`) while leaving `unscaledApr` (`unscaledAprOf`) untouched.
At pin `2ac4eab34d`, `_setApr` is `internal` (`FunctionSpec.isInternal = true`,
not an externally callable entrypoint); external callers can reach `_setApr`
only through `setAprs` or `setAprsWithBuffer`, both of which update
`unscaledApr` before calling `_setApr` (remediating `APR-BUFFER-BYPASS-1`). -/
theorem internal_setApr_buffer_writes_lastApr_preserves_unscaled
    (cdo strat tok : Address) (s : ContractState) (apr : Uint256)
    (hcdo_eq : s.readAddrSlot idleCDOSlot = cdo)
    (hcdo : cdo ≠ zeroAddress)
    (hthis : s.thisAddress ≠ cdo)
    (hsender : s.sender = s.readAddrSlot managerSlot)
    (hsender_ne_cdo : s.sender ≠ cdo)
    (hbuf : s.storageWords (.contractSlot cdo.toNat cdoIsEpochRunningSlot) = 0)
    (hapr0 : s.readSlot apr0TotalPrincipalSlot = 0)
    (hcap : s.readSlot maxAprSlot = 0) :
    ∃ s', (IdleCreditVault._setApr (Links.paretoCtx cdo strat tok) apr).run s =
      ContractResult.success () s' ∧
      aprUsed s' = apr.val ∧
      unscaledAprOf s' = unscaledAprOf s := by
  have hcdo0 : cdo ≠ 0 := hcdo
  have hrunf : (s.storageWords (.contractSlot cdo.toNat cdoIsEpochRunningSlot) != 0) = false := by
    simp [hbuf]
  obtain ⟨s1, hcall, hsw, hsa, -, -⟩ := cdoIsEpochRunning_paretoCtx cdo strat tok s hthis
  have hapr0_1 : s1.readSlot IdleCreditVault.apr0TotalPrincipal.slot = 0 := by
    simpa only [apr0TotalPrincipalSlot, ContractState.readSlot, ContractState.storage, hsw] using hapr0
  have hcap1 : s1.readSlot maxAprSlot = 0 := by
    simpa only [ContractState.readSlot, ContractState.storage, hsw] using hcap
  have hunsc1 : s1.readSlot unscaledAprSlot = s.readSlot unscaledAprSlot := by
    simp only [ContractState.readSlot, ContractState.storage, hsw]
  refine ⟨s1.writeSlot lastAprSlot apr, ?_, ?_, ?_⟩
  · unfold IdleCreditVault._setApr
    simp only [Contract.run, getStorageAddr, msgSender, getStorage, setStorage,
      _root_.Verity.bind, Bind.bind, _root_.Verity.pure, Pure.pure,
      Contracts.revertCustomError, Contracts.formatCustomError]
    simp [hcdo_eq, hcdo0, hsender, hsender_ne_cdo, hcall, hrunf, hapr0_1, hcap1,
      _root_.Verity.bind, Bind.bind, getStorageAddr, msgSender, getStorage, setStorage,
      _root_.Verity.pure, Pure.pure]
    simp only [← hsender, if_neg hsender_ne_cdo, _root_.Verity.bind, hcall, hrunf,
      Bool.false_eq_true, if_false, getStorage, hapr0_1, hcap1, beq_self_eq_true, Bool.not_true,
      Bool.and_false, Bool.false_and, _root_.Verity.pure, setStorage]
    simp [Verity.bind, getStorage, hapr0_1, hcap1, maxAprSlot, setStorage, lastAprSlot, Verity.pure]
  · simp [aprUsed, ContractState.readSlot_writeSlot_same]
  · have hne_slots : unscaledAprSlot ≠ lastAprSlot := by decide
    simp [unscaledAprOf, ContractState.readSlot_writeSlot_other s1 hne_slots apr, hunsc1]

/-- Concrete buffer state (`isEpochRunning = 0`, `unscaledApr = 1000`, `lastApr = 1000`). -/
def bufferState : ContractState :=
  ContractState.writeContractSlot ceState 7 cdoIsEpochRunningSlot 0

/-- Concrete witness for the isolated internal helper `_setApr` on `bufferState`:
running `IdleCreditVault._setApr` directly in the buffer sets `lastApr` to `100`
while `unscaledApr` stays `1000`. Not externally reachable at `2ac4eab34d`
because `_setApr` is `internal` and its only callers (`setAprs`,
`setAprsWithBuffer`) write `unscaledApr` first. -/
theorem internal_setApr_buffer_witness :
    ∃ s', (IdleCreditVault._setApr (ctxAt bufferState) 100).run bufferState =
      ContractResult.success () s' ∧
      aprUsed s' = 100 ∧
      unscaledAprOf s' = 1000 := by
  obtain ⟨s', hrun, hapr, hunsc⟩ :=
    internal_setApr_buffer_writes_lastApr_preserves_unscaled
      (7 : Address) (2 : Address) (0 : Address) bufferState 100
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨s', hrun, hapr, hunsc⟩

/-! ### 2. Running-Epoch APR Stability (`apr_used_stable_under_A7`) -/

/-- Success path of `setMaxApr` for the owner: writes `maxApr` (slot 221) only. -/
theorem owner_setMaxApr_run (s : ContractState) (newMax : Uint256)
    (howner : s.sender = s.readAddrSlot ownerSlot) :
    (IdleCreditVault.setMaxApr newMax).run s = ContractResult.success () (s.writeSlot maxAprSlot newMax) := by
  simp [IdleCreditVault.setMaxApr, msgSender, getStorageAddr, getStorage, setStorage, setStorageAddr, _root_.Verity.require, _root_.Verity.pure, _root_.Verity.bind, Bind.bind, Pure.pure, Contract.run, Contracts.revertCustomError, Contracts.formatCustomError, howner]

/-- Success path of `setManager` for the owner: writes the `manager` address
slot (208) only. -/
theorem owner_setManager_run (s : ContractState) (m : Address)
    (howner : s.sender = s.readAddrSlot ownerSlot) :
    (IdleCreditVault.setManager m).run s = ContractResult.success () (s.writeAddrSlot managerSlot m) := by
  simp [IdleCreditVault.setManager, msgSender, getStorageAddr, getStorage, setStorage, setStorageAddr, _root_.Verity.require, _root_.Verity.pure, _root_.Verity.bind, Bind.bind, Pure.pure, Contract.run, Contracts.revertCustomError, Contracts.formatCustomError, howner]

/-- Success path of `setCanTransfer false` for the manager: writes
`canTransfer` (slot 214) only. -/
theorem manager_setCanTransfer_run (s : ContractState)
    (hsender : s.sender = s.readAddrSlot managerSlot) :
    (IdleCreditVault.setCanTransfer false).run s = ContractResult.success () (s.writeSlot canTransferSlot 0) := by
  simp [IdleCreditVault.setCanTransfer, msgSender, getStorageAddr, getStorage, setStorage, setStorageAddr, _root_.Verity.require, _root_.Verity.pure, _root_.Verity.bind, Bind.bind, Pure.pure, Contract.run, Contracts.revertCustomError, Contracts.formatCustomError, hsender]

/-- `aprUsed` after a run whose result is known. -/
theorem aprUsed_after_of_run {α : Type} {c : Contract α} {s : ContractState}
    {r : ContractResult α} (h : Contract.run c s = r) :
    aprUsed (after c s) = aprUsed r.snd := by
  show aprUsed (Contract.run c s).snd = aprUsed r.snd
  rw [h]

/-- A word write to another slot does not move `lastApr`. -/
theorem aprUsed_writeSlot_other (s : ContractState) {n : Nat}
    (h : lastAprSlot ≠ n) (v : Uint256) :
    aprUsed (s.writeSlot n v) = aprUsed s := by
  show ((s.writeSlot n v).readSlot lastAprSlot).val = (s.readSlot lastAprSlot).val
  rw [ContractState.readSlot_writeSlot_other s h v]

/-- An address-slot write does not move `lastApr` (the `.addr` channel is
disjoint from the `.slot` channel). -/
theorem aprUsed_writeAddrSlot (s : ContractState) (n : Nat) (a : Address) :
    aprUsed (s.writeAddrSlot n a) = aprUsed s := by
  show ((s.writeAddrSlot n a).readSlot lastAprSlot).val = (s.readSlot lastAprSlot).val
  simp [ContractState.readSlot]

/-- `setAprsWithBuffer` attempted by a caller that is neither the CDO nor the
manager reverts on every path regardless of call context. -/
theorem setAprsWithBuffer_rejected_caller_rolls_back (ctx : Contracts.ExecutableCallContext)
    (s : ContractState) (newUnscaled duration buffer : Uint256)
    (hcdo : s.readAddrSlot idleCDOSlot ≠ zeroAddress)
    (hsender : s.sender ≠ s.readAddrSlot idleCDOSlot)
    (hmanager : s.sender ≠ s.readAddrSlot managerSlot) :
    ∃ msg, (IdleCreditVault.setAprsWithBuffer ctx newUnscaled duration buffer).run s =
      ContractResult.revert msg s := by
  have h1 : (s.writeSlot IdleCreditVault.unscaledApr.slot newUnscaled).readAddrSlot idleCDOSlot ≠ zeroAddress := by
    simpa [ContractState.readAddrSlot] using hcdo
  have h2 : (s.writeSlot IdleCreditVault.unscaledApr.slot newUnscaled).sender ≠
      (s.writeSlot IdleCreditVault.unscaledApr.slot newUnscaled).readAddrSlot idleCDOSlot := by
    simpa [ContractState.readAddrSlot] using hsender
  have h3 : (s.writeSlot IdleCreditVault.unscaledApr.slot newUnscaled).sender ≠
      (s.writeSlot IdleCreditVault.unscaledApr.slot newUnscaled).readAddrSlot managerSlot := by
    simpa [ContractState.readAddrSlot] using hmanager
  have hrej := fun apr => setApr_rejected_caller ctx _ apr h1 h2 h3
  have hinner : ∃ m t, (if (duration == 0) = true then IdleCreditVault._setApr ctx newUnscaled
      else
        _root_.Verity.bind (Stdlib.Math.addPanic duration buffer) fun period =>
          _root_.Verity.bind (Stdlib.Math.mulPanic newUnscaled period) fun prod =>
            _root_.Verity.bind (Stdlib.Math.divPanic prod duration) fun scaled => IdleCreditVault._setApr ctx scaled)
      (s.writeSlot IdleCreditVault.unscaledApr.slot newUnscaled) = ContractResult.revert m t := by
    by_cases hd : (duration == 0) = true
    · simp only [hd, if_true, hrej]; exact ⟨_, _, rfl⟩
    · simp only [hd, if_false, Bool.false_eq_true]
      cases ha : Stdlib.Math.safeAdd duration buffer with
      | none => simp [Stdlib.Math.addPanic, Stdlib.Math.AddPanic.addPanic, ha, _root_.Verity.bind, Stdlib.Math.requireSomeUint, _root_.Verity.require, _root_.Verity.pure, Bind.bind, Pure.pure]
      | some period =>
        cases hm : Stdlib.Math.safeMul newUnscaled period with
        | none => simp [Stdlib.Math.addPanic, Stdlib.Math.mulPanic, Stdlib.Math.AddPanic.addPanic, Stdlib.Math.MulPanic.mulPanic, ha, hm, _root_.Verity.bind, Stdlib.Math.requireSomeUint, _root_.Verity.require, _root_.Verity.pure, Bind.bind, Pure.pure]
        | some prod =>
          cases hv : Stdlib.Math.safeDiv prod duration with
          | none => simp [Stdlib.Math.addPanic, Stdlib.Math.mulPanic, Stdlib.Math.divPanic, Stdlib.Math.AddPanic.addPanic, Stdlib.Math.MulPanic.mulPanic, Stdlib.Math.DivPanic.divPanic, ha, hm, hv, _root_.Verity.bind, Stdlib.Math.requireSomeUint, _root_.Verity.require, _root_.Verity.pure, Bind.bind, Pure.pure]
          | some scaled => simp [Stdlib.Math.addPanic, Stdlib.Math.mulPanic, Stdlib.Math.divPanic, Stdlib.Math.AddPanic.addPanic, Stdlib.Math.MulPanic.mulPanic, Stdlib.Math.DivPanic.divPanic, ha, hm, hv, _root_.Verity.bind, Stdlib.Math.requireSomeUint, _root_.Verity.require, _root_.Verity.pure, Bind.bind, Pure.pure, hrej]
  obtain ⟨m, t, h⟩ := hinner
  unfold IdleCreditVault.setAprsWithBuffer
  simp only [Contract.run, _root_.Verity.bind, Bind.bind, setStorage]
  rw [h]
  exact ⟨m, rfl⟩

/-- Strategy transitions on the APR surface while an epoch runs (`2ac4eab34d`).
Because `_setApr` enforces `if (msg.sender != _cdo && isEpochRunning) revert NotAllowed()`,
`setAprsByNonCdo`, `setAprsWithBufferByNonCdo`, and the conservative internal
helper over-approximation `setAprByNonCdo` cover ALL non-CDO callers —
INCLUDING `manager`! — on any wired strategy (`idleCDO ≠ 0`,
`thisAddress ≠ idleCDO`) under `ctxAt s`. (The CDO's own `_setScaledApr` call
runs only in `_stopEpoch`, `stopEpochWithDuration`, `finalizeDefault`, and
initialization, i.e. outside a running epoch.) -/
inductive A7Step (s : ContractState) : ContractState → Prop
  /-- Conservative internal-helper over-approximation: direct `_setApr` invocation
  with any non-CDO `sender` (including `manager`) on a wired strategy. Not an
  externally callable entrypoint at `2ac4eab34d` (`FunctionSpec.isInternal = true`). -/
  | setAprByNonCdo (apr : Uint256)
      (hcdo : s.readAddrSlot idleCDOSlot ≠ zeroAddress)
      (hthis : s.thisAddress ≠ s.readAddrSlot idleCDOSlot)
      (hsender : s.sender ≠ s.readAddrSlot idleCDOSlot) :
      A7Step s (after (IdleCreditVault._setApr (ctxAt s) apr) s)
  /-- `setAprs` attempted by ANY non-CDO caller (including `manager`) on a wired strategy. -/
  | setAprsByNonCdo (newUnscaled newApr : Uint256)
      (hcdo : s.readAddrSlot idleCDOSlot ≠ zeroAddress)
      (hthis : s.thisAddress ≠ s.readAddrSlot idleCDOSlot)
      (hsender : s.sender ≠ s.readAddrSlot idleCDOSlot) :
      A7Step s (after (IdleCreditVault.setAprs (ctxAt s) newUnscaled newApr) s)
  /-- `setAprsWithBuffer` attempted by ANY non-CDO caller (including `manager`) on a wired strategy. -/
  | setAprsWithBufferByNonCdo (newUnscaled duration buffer : Uint256)
      (hcdo : s.readAddrSlot idleCDOSlot ≠ zeroAddress)
      (hthis : s.thisAddress ≠ s.readAddrSlot idleCDOSlot)
      (hsender : s.sender ≠ s.readAddrSlot idleCDOSlot) :
      A7Step s (after (IdleCreditVault.setAprsWithBuffer (ctxAt s) newUnscaled duration buffer) s)
  /-- The live reader. -/
  | getAprView : A7Step s (after IdleCreditVault.getApr s)
  /-- `setMaxApr` by the owner (writes the cap only). -/
  | setMaxAprByOwner (newMax : Uint256)
      (howner : s.sender = s.readAddrSlot ownerSlot) :
      A7Step s (after (IdleCreditVault.setMaxApr newMax) s)
  /-- `setManager` by the owner. -/
  | setManagerByOwner (m : Address)
      (howner : s.sender = s.readAddrSlot ownerSlot) :
      A7Step s (after (IdleCreditVault.setManager m) s)
  /-- `setCanTransfer(false)` by the manager. -/
  | setCanTransferByManager
      (hsender : s.sender = s.readAddrSlot managerSlot) :
      A7Step s (after (IdleCreditVault.setCanTransfer false) s)

/-- APR-1 at `2ac4eab34d`: while `epochRunning s` holds, none of the `A7Step`
transitions (including `setAprs`/`setAprsWithBuffer` — and even direct internal
`_setApr` — by `manager`!) changes the APR used for calculations. -/
theorem apr_used_stable_under_A7 :
    ParetoCreditVault.Audit.Spec.CurrentEpochAprStability A7Step epochRunning aprUsed := by
  intro s s' hstep hrun
  cases hstep with
  | setAprByNonCdo apr hcdo hthis hsender =>
    exact aprUsed_after_of_run
      (setApr_nonCdo_running_rolls_back
        (s.readAddrSlot idleCDOSlot) s.thisAddress (s.readAddrSlot IdleCreditVault.token.slot)
        s apr rfl hcdo hthis hsender hrun)
  | setAprsByNonCdo newUnscaled newApr hcdo hthis hsender =>
    exact aprUsed_after_of_run
      (setAprs_nonCdo_running_rolls_back
        (s.readAddrSlot idleCDOSlot) s.thisAddress (s.readAddrSlot IdleCreditVault.token.slot)
        s newUnscaled newApr rfl hcdo hthis hsender hrun)
  | setAprsWithBufferByNonCdo newUnscaled duration buffer hcdo hthis hsender =>
    obtain ⟨msg, h⟩ :=
      setAprsWithBuffer_nonCdo_running_rolls_back
        (s.readAddrSlot idleCDOSlot) s.thisAddress (s.readAddrSlot IdleCreditVault.token.slot)
        s newUnscaled duration buffer rfl hcdo hthis hsender hrun
    exact aprUsed_after_of_run h
  | getAprView =>
    have h : Contract.run IdleCreditVault.getApr s =
        ContractResult.success (s.readSlot lastAprSlot) s := by
      simp [Contract.run, live_getApr_reads_lastApr s]
    exact aprUsed_after_of_run h
  | setMaxAprByOwner newMax howner =>
    have hne : lastAprSlot ≠ maxAprSlot := by decide
    exact (aprUsed_after_of_run (owner_setMaxApr_run s newMax howner)).trans
      (aprUsed_writeSlot_other s hne newMax)
  | setManagerByOwner m howner =>
    exact (aprUsed_after_of_run (owner_setManager_run s m howner)).trans
      (aprUsed_writeAddrSlot s managerSlot m)
  | setCanTransferByManager hsender =>
    have hne : lastAprSlot ≠ canTransferSlot := by decide
    exact (aprUsed_after_of_run (manager_setCanTransfer_run s hsender)).trans
      (aprUsed_writeSlot_other s hne 0)

/-! ### 3. Writer surface of `lastApr` (structural, build-time evaluated) -/

section WriterSurface
open Compiler.CompilationModel

/-- Names of strategy functions whose body satisfies `p`. -/
def functionsWith (p : FunctionSpec → Bool) : List String :=
  (IdleCreditVault.spec.functions.filter p).map (·.name)

/-- The body's printed AST mentions `needle` (used for call-site names). -/
def bodyMentions (needle : String) (f : FunctionSpec) : Bool :=
  decide (((toString (repr f.body)).splitOn needle).length > 1)

/-- Node classifier: computed-slot writes and raw Yul. -/
def dynamicWriteNode : Stmt → Bool
  | Stmt.setStorageWord _ _ _ | Stmt.unsafeYul _ => true
  | _ => false

#guard functionsWith (fun f => (stmtListWrittenFields f.body).contains "lastApr") ==
  ["initialize", "internal__setApr", "internal_initialize"]
#guard functionsWith (fun f => !f.isInternal && (stmtListWrittenFields f.body).contains "lastApr") ==
  ["initialize"]
#guard functionsWith (fun f => !f.isInternal &&
  (f.name == "setApr" || f.name == "_setApr" || f.name == "internal__setApr")) == []
#guard functionsWith (fun f => f.isInternal && f.name == "internal__setApr") ==
  ["internal__setApr"]
#guard functionsWith (bodyMentions "setApr") ==
  ["setAprs", "setAprsWithBuffer", "internal_setAprs", "internal_setAprsWithBuffer"]
#guard functionsWith (fun f => Stmt.anyDeepList dynamicWriteNode f.body) == []

end WriterSurface

end ParetoCreditVault.Audit.Verity.Source.Apr1
