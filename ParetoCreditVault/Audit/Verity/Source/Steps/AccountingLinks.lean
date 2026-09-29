import ParetoCreditVault.Audit.Verity.Source.Steps.RequestLinks

namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source

/-- A linked balance read returns the target's parked balance word. -/
theorem accounting_linkedBalance_read {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok target user : Address} (href : RefinesPareto ctx cdo strat tok)
    {body : Address → Contract Uint256} {balanceSlot : Nat}
    (hbody : ∀ a s, body a s = .success (s.readMap balanceSlot a) s)
    (hl : Links.paretoLinks cdo strat tok "IERC20Upgradeable.balanceOf" target =
      some (Links.addrArgLink body))
    {inst : Contracts.ExternalResult Uint256} (hinst : ∀ w : Uint256, inst.fromWords [w] = w)
    {s t : ContractState} {v : Uint256} {sid : Nat} (hne : s.thisAddress ≠ target)
    (h : @Contracts.externalStaticCallContractWordsTo Uint256 inst
      "IERC20Upgradeable.balanceOf" target [[user.toNat]].flatten ctx.adversary 1 sid s =
        .success v t) :
    v = s.storageWords (.scoped target.toNat (.map balanceSlot user)) := by
  have hu : user.toNat % Core.Uint256.modulus = user.toNat :=
    Nat.mod_eq_of_lt (Nat.lt_trans user.isLt (by decide))
  have hres : ctx.adversary.result
      (Contracts.linkedCallSite "IERC20Upgradeable.balanceOf" [[user.toNat]].flatten
        1 .staticcall target.toNat 0 [] sid) s =
      .success [(s.storageWords (.scoped target.toNat (.map balanceSlot user))).val] := by
    rw [(href _ s (by simpa [Contracts.linkedCallSite, StepsLinks.addr_ofNat_toNat, hl])).1]
    simp only [Links.paretoCtx, Contracts.ExecutableCallContext.withLinks_adversary,
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks,
      Contracts.linkedCallSite, StepsLinks.addr_ofNat_toNat, hl]
    rw [Contract.hopCallView_of_ne _ _ _ hne]
    simp [Links.addrArgLink, Contracts.viewLinkWord, Verity.bind, Verity.pure,
      hu, hbody, ContractState.readMap, ContractState.storageMap, ContractState.enterHop,
      List.flatten,
      StepsLinks.addr_ofNat_toNat]
    exact ContractState.switchSlotWorld_plainNonSlot _ _ _ _ rfl
  have hv := staticCall_value _ _ _ _ _ _ _ _ _ _ hres h
  rw [hv]
  simp only [List.take, List.map, hinst]
  apply Core.Uint256.ext
  simp only [Core.Uint256.val_ofNat]
  exact Nat.mod_eq_of_lt (s.storageWords _).isLt

/-- Strategy-token balance observed by a CDO through its faithful context. -/
theorem accounting_strategyBalance_value {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    {s t : ContractState} {v : Uint256}
    (hne : s.thisAddress ≠ strat) (hst : strat ≠ tok)
    (h : Cdo.IdleCDOCreditVault._contractTokenBalance ctx strat s = .success v t) :
    v = s.storageWords (.scoped strat.toNat (.map 101 s.thisAddress)) ∧ Frame s t := by
  simp only [Cdo.IdleCDOCreditVault._contractTokenBalance] at h
  request_run
  constructor
  · exact accounting_linkedBalance_read href
      (body := Strategy.IdleCreditVault.balanceOf) (fun _ _ => rfl)
      (Links.paretoLinks_balanceOf_strategy _ _ _ hst) (fun _ => rfl) hne (by assumption)
  · exact staticCall_frame (α := Uint256) _ _ _ _ _ _ _ _ _ (by assumption)

/-- Underlying balance observed by a CDO through its faithful context. -/
theorem accounting_tokenBalance_value {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    {s t : ContractState} {v : Uint256} (hne : s.thisAddress ≠ tok)
    (h : Cdo.IdleCDOCreditVault._contractTokenBalance ctx tok s = .success v t) :
    v = s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) ∧ Frame s t := by
  simp only [Cdo.IdleCDOCreditVault._contractTokenBalance] at h
  request_run
  constructor
  · exact accounting_linkedBalance_read href
      (body := Tokens.ERC20.balanceOf) (fun _ _ => rfl)
      (Links.paretoLinks_balanceOf_token _ _ _) (fun _ => rfl) hne (by assumption)
  · exact staticCall_frame (α := Uint256) _ _ _ _ _ _ _ _ _ (by assumption)

end ParetoCreditVault.Audit.Verity.Source.Steps
