import ParetoCreditVault.Audit.Verity.Source.Links
import ParetoCreditVault.Audit.Common.Exec

/-!
Value lemmas for strategy bodies that read the CDO through the faithful
responder `Links.paretoCtx` (Verity `withLinks`): a strategy-side read of a
CDO public `uint256` field returns the CDO's parked word, and
`prepareStopEpochWithApr0` without APR0 principal (in particular on every
fixed-APR vault, where `unscaledApr ≠ 0`) returns `(interest override or the
CDO's expectedEpochInterest, the CDO's pendingWithdrawFees)` and writes
nothing.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ParetoCreditVault.Audit.Verity.Source.StepsLinks

open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open _root_.Verity

private theorem pair_bind_pure (body : Contract (Uint256 × Uint256)) :
    (do let (a, b) ← body; Pure.pure (a, b)) = body := by
  funext s
  simp only [Bind.bind, _root_.Verity.bind]
  cases body s with
  | success v t => cases v; rfl
  | «revert» msg t => rfl

theorem addr_ofNat_toNat (a : Address) : Verity.Core.Address.ofNat a.toNat = a := by
  apply Verity.Core.Address.ext
  exact Nat.mod_eq_of_lt a.isLt

/-- A strategy-side read of a CDO `uint256` public field through the faithful
responder returns the CDO's parked word. -/
theorem cdoWordField_read_withLinks (base : Contracts.ExecutableCallContext) {cdo strat tok : Address} {name : String} {fld : StorageSlot Uint256}
    {inst : Contracts.ExternalResult Uint256} (hinst : ∀ w : Uint256, inst.fromWords [w] = w)
    (hl : Links.paretoLinks cdo strat tok name cdo = some (Links.wordFieldLink fld))
    {e e' : ContractState} {v : Uint256} {sid : Nat} (hne : e.thisAddress ≠ cdo)
    (h : @Contracts.externalStaticCallContractWordsTo Uint256 inst name cdo [].flatten
      (base.withLinks (Links.paretoLinks cdo strat tok)).adversary 1 sid e = ContractResult.success v e') :
    v = e.storageWords (.contractSlot cdo.toNat fld.slot) := by
  have hres : (base.withLinks (Links.paretoLinks cdo strat tok)).adversary.result
      (Contracts.linkedCallSite name [].flatten 1 .staticcall cdo.toNat 0 [] sid) e =
      .success [(e.storageWords (.contractSlot cdo.toNat fld.slot)).val] := by
    simp only [Links.paretoCtx, Contracts.ExecutableCallContext.withLinks_adversary,
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks, Contracts.linkedCallSite,
      addr_ofNat_toNat, hl]
    rw [Contract.hopCallView_of_ne _ _ _ hne]
    rfl
  have := staticCall_value _ _ _ _ _ _ _ _ _ _ hres h
  rw [this]
  simp only [List.take, List.map, hinst]
  apply Verity.Core.Uint256.ext
  simp only [Verity.Core.Uint256.val_ofNat]
  exact Nat.mod_eq_of_lt (e.storageWords _).isLt

theorem cdoWordField_read {cdo strat tok : Address} {name : String} {fld : StorageSlot Uint256}
    {inst : Contracts.ExternalResult Uint256} (hinst : ∀ w : Uint256, inst.fromWords [w] = w)
    (hl : Links.paretoLinks cdo strat tok name cdo = some (Links.wordFieldLink fld))
    {e e' : ContractState} {v : Uint256} {sid : Nat} (hne : e.thisAddress ≠ cdo)
    (h : @Contracts.externalStaticCallContractWordsTo Uint256 inst name cdo [].flatten
      (Links.paretoCtx cdo strat tok).adversary 1 sid e = ContractResult.success v e') :
    v = e.storageWords (.contractSlot cdo.toNat fld.slot) :=
  cdoWordField_read_withLinks Contracts.ExecutableCallContext.stub hinst hl hne h

/-- A strategy-side read of a CDO `bool` public field through the faithful
responder returns `true` iff the CDO's parked word is nonzero. -/
theorem cdoBoolField_read_withLinks (base : Contracts.ExecutableCallContext) {cdo strat tok : Address} {name : String} {fld : StorageSlot Uint256}
    {inst : Contracts.ExternalResult Bool} (hinst : ∀ w : Uint256, inst.fromWords [w] = (w != 0))
    (hl : Links.paretoLinks cdo strat tok name cdo = some (Links.boolFieldLink fld))
    {e e' : ContractState} {v : Bool} {sid : Nat} (hne : e.thisAddress ≠ cdo)
    (h : @Contracts.externalStaticCallContractWordsTo Bool inst name cdo [].flatten
      (base.withLinks (Links.paretoLinks cdo strat tok)).adversary 1 sid e = ContractResult.success v e') :
    v = (e.storageWords (.contractSlot cdo.toNat fld.slot) != 0) := by
  have hres : (base.withLinks (Links.paretoLinks cdo strat tok)).adversary.result
      (Contracts.linkedCallSite name [].flatten 1 .staticcall cdo.toNat 0 [] sid) e =
      .success [(if e.storageWords (.contractSlot cdo.toNat fld.slot) != 0 then (1 : Uint256) else 0).val] := by
    simp only [Links.paretoCtx, Contracts.ExecutableCallContext.withLinks_adversary,
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks, Contracts.linkedCallSite,
      addr_ofNat_toNat, hl]
    rw [Contract.hopCallView_of_ne _ _ _ hne]
    rfl
  have := staticCall_value _ _ _ _ _ _ _ _ _ _ hres h
  rw [this]
  simp only [List.take, List.map, hinst]
  by_cases hw : (e.storageWords (.contractSlot cdo.toNat fld.slot) != 0) = true <;>
    simp [hw] <;> decide

theorem cdoBoolField_read {cdo strat tok : Address} {name : String} {fld : StorageSlot Uint256}
    {inst : Contracts.ExternalResult Bool} (hinst : ∀ w : Uint256, inst.fromWords [w] = (w != 0))
    (hl : Links.paretoLinks cdo strat tok name cdo = some (Links.boolFieldLink fld))
    {e e' : ContractState} {v : Bool} {sid : Nat} (hne : e.thisAddress ≠ cdo)
    (h : @Contracts.externalStaticCallContractWordsTo Bool inst name cdo [].flatten
      (Links.paretoCtx cdo strat tok).adversary 1 sid e = ContractResult.success v e') :
    v = (e.storageWords (.contractSlot cdo.toNat fld.slot) != 0) :=
  cdoBoolField_read_withLinks Contracts.ExecutableCallContext.stub hinst hl hne h

open ParetoCreditVault.Audit.Verity.Source.Strategy in
theorem prepareStop_noApr0_withLinks (base : Contracts.ExecutableCallContext) {cdo strat tok : Address} {i : Uint256} {e e' : ContractState}
    {v : Uint256 × Uint256}
    (hne : e.thisAddress ≠ cdo) (hcdo : e.readAddrSlot IdleCreditVault.idleCDO.slot = cdo)
    (hfix : e.readSlot IdleCreditVault.unscaledApr.slot ≠ 0 ∨
      e.readSlot IdleCreditVault.apr0TotalPrincipal.slot = 0)
    (h : IdleCreditVault.prepareStopEpochWithApr0 (base.withLinks (Links.paretoLinks cdo strat tok)) i e =
      ContractResult.success v e') :
    e.readSlot IdleCreditVault.apr0TotalPrincipal.slot = 0 ∧ e'.storageWords = e.storageWords ∧
    v = ((if i > 1 then i else e.storageWords (.contractSlot cdo.toNat Cdo.IdleCDOEpochVariant.expectedEpochInterest.slot)),
      e.storageWords (.contractSlot cdo.toNat Cdo.IdleCDOEpochVariant.pendingWithdrawFees.slot)) := by
  simp only [IdleCreditVault.prepareStopEpochWithApr0, pair_bind_pure] at h
  simp only [IdleCreditVault.prepareStopEpochWithApr0Resolved,
    Bool.false_or, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._cdoPendingWithdrawFees, IdleCreditVault._cdoGetContractValue,
    IdleCreditVault._cdoExpectedEpochInterest, IdleCreditVault._cdoFee, bind_assoc_c, pure_bind_c,
    Bool.decide_eq_true] at h
  peel snd s1 h1
  obtain ⟨rfl, e⟩ := msgSender_inv h1; subst s1
  peel cd s2 h2
  obtain ⟨rfl, e⟩ := getStorageAddr_inv h2; subst s2
  peel u1 s3 h3
  split at h3
  · exact absurd h3 revertCustomError_not_success
  obtain ⟨-, e⟩ := pure_success.mp h3; subst s3
  peel cd2 s3 h3
  obtain ⟨rfl, e⟩ := getStorageAddr_inv h3; subst s3
  rw [hcdo] at h
  peel pf s4 h4
  have epf := cdoWordField_read_withLinks base (strat := strat) (tok := tok) (fld := Cdo.IdleCDOEpochVariant.pendingWithdrawFees) (fun w => rfl) (by simp [Links.paretoLinks, Links.cdoLinks]) hne h4
  obtain ⟨c4, r4, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ h4
  peel tvl s5 h5
  obtain ⟨c5, r5, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ h5
  subst epf
  by_cases hi : i > 1
  · simp only [hi, decide_true, if_true] at h
    peel pr s6 h6
    obtain ⟨rfl, e⟩ := getStorage_inv h6; subst s6
    split at h
    · obtain ⟨hv, -⟩ := pure_success.mp h
      rename_i hp
      obtain ⟨-, rfl⟩ := pure_success.mp h
      refine ⟨by simpa using hp, rfl, ?_⟩
      rw [← hv, if_pos hi]
    · peel ua s7 h7
      obtain ⟨rfl, e⟩ := getStorage_inv h7; subst s7
      rename_i hp
      split at h
      · peel u8 s8 h8; exact absurd h8 revertCustomError_not_success
      · rename_i hu
        exfalso
        simp only [bne_iff_ne, ne_eq, Decidable.not_not, beq_iff_eq] at hu hp
        rcases hfix with h' | h'
        · exact h' hu
        · exact hp h'
  · simp only [hi, decide_false, Bool.false_eq_true, if_false] at h
    peel ex s6 h6
    have hne' : (withCallsRd (withCallsRd e c4 r4) c5 r5).thisAddress ≠ cdo := hne
    have eex := cdoWordField_read_withLinks base (strat := strat) (tok := tok) (fld := Cdo.IdleCDOEpochVariant.expectedEpochInterest) (fun w => rfl)
      (Links.paretoLinks_expectedEpochInterest cdo strat tok) hne' h6
    obtain ⟨c6, r6, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ h6
    subst eex
    peel pr s7 h7
    obtain ⟨rfl, e⟩ := getStorage_inv h7; subst s7
    split at h
    · obtain ⟨hv, -⟩ := pure_success.mp h
      rename_i hp
      obtain ⟨-, rfl⟩ := pure_success.mp h
      refine ⟨by simpa using hp, rfl, ?_⟩
      rw [← hv, if_neg hi]; rfl
    · peel ua s8 h8
      obtain ⟨rfl, e⟩ := getStorage_inv h8; subst s8
      rename_i hp
      split at h
      · peel u9 s9 h9; exact absurd h9 revertCustomError_not_success
      · rename_i hu
        exfalso
        simp only [bne_iff_ne, ne_eq, Decidable.not_not, beq_iff_eq] at hu hp
        rcases hfix with h' | h'
        · exact h' hu
        · exact hp h'

open ParetoCreditVault.Audit.Verity.Source.Strategy in
theorem prepareStop_noApr0 {cdo strat tok : Address} {i : Uint256} {e e' : ContractState}
    {v : Uint256 × Uint256}
    (hne : e.thisAddress ≠ cdo) (hcdo : e.readAddrSlot IdleCreditVault.idleCDO.slot = cdo)
    (hfix : e.readSlot IdleCreditVault.unscaledApr.slot ≠ 0 ∨
      e.readSlot IdleCreditVault.apr0TotalPrincipal.slot = 0)
    (h : IdleCreditVault.prepareStopEpochWithApr0 (Links.paretoCtx cdo strat tok) i e =
      ContractResult.success v e') :
    e.readSlot IdleCreditVault.apr0TotalPrincipal.slot = 0 ∧ e'.storageWords = e.storageWords ∧
    v = ((if i > 1 then i else e.storageWords (.contractSlot cdo.toNat Cdo.IdleCDOEpochVariant.expectedEpochInterest.slot)),
      e.storageWords (.contractSlot cdo.toNat Cdo.IdleCDOEpochVariant.pendingWithdrawFees.slot)) :=
  prepareStop_noApr0_withLinks Contracts.ExecutableCallContext.stub hne hcdo hfix h

open ParetoCreditVault.Audit.Verity.Source.Strategy in
theorem prepareStopResolved_noApr0_withLinks (base : Contracts.ExecutableCallContext)
    {cdo strat tok : Address} {i : Uint256} {e e' : ContractState} {v : Uint256 × Uint256}
    (hne : e.thisAddress ≠ cdo) (hcdo : e.readAddrSlot IdleCreditVault.idleCDO.slot = cdo)
    (hfix : e.readSlot IdleCreditVault.unscaledApr.slot ≠ 0 ∨
      e.readSlot IdleCreditVault.apr0TotalPrincipal.slot = 0)
    (h : IdleCreditVault.prepareStopEpochWithApr0Resolved
      (base.withLinks (Links.paretoLinks cdo strat tok)) i false e =
      ContractResult.success v e') :
    e.readSlot IdleCreditVault.apr0TotalPrincipal.slot = 0 ∧ e'.storageWords = e.storageWords ∧
    v = ((if i > 1 then i else e.storageWords (.contractSlot cdo.toNat Cdo.IdleCDOEpochVariant.expectedEpochInterest.slot)),
      e.storageWords (.contractSlot cdo.toNat Cdo.IdleCDOEpochVariant.pendingWithdrawFees.slot)) :=
  prepareStop_noApr0_withLinks base (strat := strat) (tok := tok) hne hcdo hfix (by
    simp only [IdleCreditVault.prepareStopEpochWithApr0,
      _root_.Verity.bind, Bind.bind, Pure.pure, _root_.Verity.pure, h])

open ParetoCreditVault.Audit.Verity.Source.Strategy in
theorem prepareStopResolved_noApr0 {cdo strat tok : Address} {i : Uint256} {e e' : ContractState}
    {v : Uint256 × Uint256}
    (hne : e.thisAddress ≠ cdo) (hcdo : e.readAddrSlot IdleCreditVault.idleCDO.slot = cdo)
    (hfix : e.readSlot IdleCreditVault.unscaledApr.slot ≠ 0 ∨
      e.readSlot IdleCreditVault.apr0TotalPrincipal.slot = 0)
    (h : IdleCreditVault.prepareStopEpochWithApr0Resolved (Links.paretoCtx cdo strat tok) i false e =
      ContractResult.success v e') :
    e.readSlot IdleCreditVault.apr0TotalPrincipal.slot = 0 ∧ e'.storageWords = e.storageWords ∧
    v = ((if i > 1 then i else e.storageWords (.contractSlot cdo.toNat Cdo.IdleCDOEpochVariant.expectedEpochInterest.slot)),
      e.storageWords (.contractSlot cdo.toNat Cdo.IdleCDOEpochVariant.pendingWithdrawFees.slot)) :=
  prepareStopResolved_noApr0_withLinks Contracts.ExecutableCallContext.stub hne hcdo hfix h

/-- A faithful single-address balance link returns the requested account's
word from the runtime target's parked mapping world. -/
theorem balanceField_read_withLinks (base : Contracts.ExecutableCallContext)
    {cdo strat tok target : Address} {name : String} {fld : StorageSlot (Address → Uint256)}
    {arg : Uint256} {inst : Contracts.ExternalResult Uint256}
    (hinst : ∀ w : Uint256, inst.fromWords [w] = w)
    (hl : Links.paretoLinks cdo strat tok name target =
      some (Links.addrArgLink (fun account => getMapping fld account)))
    {s t : ContractState} {v : Uint256} {sid : Nat} (hne : s.thisAddress ≠ target)
    (h : @Contracts.externalStaticCallContractWordsTo Uint256 inst name target [arg]
      (base.withLinks (Links.paretoLinks cdo strat tok)).adversary 1 sid s =
      ContractResult.success v t) :
    v = s.storageWords (.scoped target.toNat (.map fld.slot (Verity.Core.Address.ofNat arg.val))) := by
  have hw : Verity.Core.Uint256.ofNat arg.val = arg := by
    apply Verity.Core.Uint256.ext
    simp only [Verity.Core.Uint256.val_ofNat]
    exact Nat.mod_eq_of_lt arg.isLt
  have hres : (base.withLinks (Links.paretoLinks cdo strat tok)).adversary.result
      (Contracts.linkedCallSite name [arg] 1 .staticcall target.toNat 0 [] sid) s =
      .success [(s.storageWords (.scoped target.toNat
        (.map fld.slot (Verity.Core.Address.ofNat arg.val)))).val] := by
    simp only [Contracts.ExecutableCallContext.withLinks_adversary,
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks,
      Contracts.linkedCallSite, addr_ofNat_toNat, hl, List.map_cons, List.map_nil, hw]
    change (match Contract.hopCallView target
        (Links.addrArgLink (fun account => getMapping fld account)
          [Verity.Core.Uint256.ofNat arg.val]) s with
      | .success words _ =>
          Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.success
            (words.map Verity.Core.Uint256.val)
      | .revert _ _ =>
          Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult.revert []) = _
    rw [hw, Contract.hopCallView_of_ne _ _ _ hne]
    rfl
  have hv := staticCall_value _ _ _ _ _ _ _ _ _ _ hres h
  rw [hv]
  simp only [List.take, List.map, hinst]
  apply Verity.Core.Uint256.ext
  simp only [Verity.Core.Uint256.val_ofNat]
  exact Nat.mod_eq_of_lt (s.storageWords _).isLt

end ParetoCreditVault.Audit.Verity.Source.StepsLinks
