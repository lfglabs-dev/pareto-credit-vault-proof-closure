import ParetoCreditVault.Audit.Verity.Source.InvariantEpochStrategyScope

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source Cdo Strategy Steps StepsCdo StepsStrategy
open Steps.Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def trancheWiringFrm : Frm where
  R := fun s t => PlainOnly s t ∧ (∀ n, t.readAddrSlot n = s.readAddrSlot n) ∧ t.thisAddress = s.thisAddress
  I := fun _ => True
  refl := fun _ => ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ => rfl,rfl⟩
  trans := fun h1 h2 => ⟨plainFrm.trans h1.1 h2.1,
    fun n => (h2.2.1 n).trans (h1.2.1 n),h2.2.2.trans h1.2.2⟩

theorem tranche_wiring_body_frame (e : TrancheEpochEntry) : Hoare trancheWiringFrm e.body := by
  cases e <;> simp -zeta only [TrancheEpochEntry.body,
    Tokens.IdleCDOTranche.allowance,
    Tokens.IdleCDOTranche.balanceOf,
    Tokens.IdleCDOTranche.decimals,
    Tokens.IdleCDOTranche.totalSupply,
    Tokens.IdleCDOTranche.approve,
    Tokens.IdleCDOTranche.transfer,
    Tokens.IdleCDOTranche.transferFrom,
    Tokens.IdleCDOTranche.increaseAllowance,
    Tokens.IdleCDOTranche.decreaseAllowance,
    Tokens.IdleCDOTranche.mint,
    Tokens.IdleCDOTranche.burn,
    Tokens.IdleCDOTranche._approve,
    Tokens.IdleCDOTranche._transfer,
    Tokens.IdleCDOTranche._spendAllowance,
    Tokens.IdleCDOTranche._beforeTokenTransfer,
    Tokens.IdleCDOTranche._afterTokenTransfer,
    Tokens.IdleCDOTranche._mint,
    Tokens.IdleCDOTranche._burn, Contracts.emit]
  all_goals repeat' (first
    | epoch_zeta_scalar
    | epoch_guarded_jp
    | funds_structural
    | apply_assumption
    | hoare_step)
  all_goals intros
  all_goals exact ⟨⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ => rfl,rfl⟩,trivial⟩

theorem tranche_exit_preserves_deployment (e : TrancheEpochEntry) (caller tr : Address)
    {s q : ContractState} {v : e.resultType} (hw : DeploymentWiring s)
    (htr : tr = aaOf s ∨ tr = bbOf s)
    (h : e.body (trancheEntryState s tr caller) = .success v q) :
    DeploymentWiring (s.exitHop q s.thisAddress tr) := by
  let t := s.exitHop q s.thisAddress tr
  have hf := (tranche_wiring_body_frame e _ _ _ trivial h).1
  have hk : KeyAgree (fun c => c ≠ s.thisAddress.toNat) (s.enterHop s.thisAddress tr) q :=
    plainOnly_keyAgree hf.1
  have hp := hopCall_plain (A := fun c => c ≠ s.thisAddress.toNat) (fun e => e rfl) hk
  have ha (n : Nat) : t.readAddrSlot n = s.readAddrSlot n :=
    congrArg wordToAddress (hp (.addr n) rfl)
  have hm (x : Address) (hx : s.thisAddress ≠ x) (n : Nat) :
      parkedAddr t x n = parkedAddr s x n := by
    by_cases htx : tr = x
    · subst x
      have hn := hf.2.1 n
      change q.readAddrSlot n = (s.enterHop s.thisAddress tr).readAddrSlot n at hn
      rw [enterHop_readAddrSlot] at hn
      unfold parkedAddr
      rw [← hn]
      simp [t,ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
        StorageKey.isPlainNonSlot, ContractState.readAddrSlot, ContractState.storageAddr]
    · have hkx : KeyAgree (fun c => c ≠ x.toNat) (s.enterHop s.thisAddress tr) q :=
        plainOnly_keyAgree hf.1
      have ho : KeyAgree (fun c => c ≠ x.toNat) s t :=
        keyAgree_trans (keyAgree_trans
          (enterHop_fixed (fun c => c ≠ x.toNat) s _ _ (natne hx)) hkx)
          (exitHop_fixed (fun c => c ≠ x.toNat) s q _ _ (natne htx))
      exact congrArg wordToAddress (ho (.scoped x.toNat (.addr n)) (by simp [Fixed]))
  have hw' : CdoWired (strategyOf s) (tokenOf s) (aaOf s) (bbOf s) t := by
    refine ⟨(ha _).trans hw.cdo.strat_eq,(ha _).trans hw.cdo.stratTok_eq,
      (ha _).trans hw.cdo.tok_eq,(ha _).trans hw.cdo.aa_eq,(ha _).trans hw.cdo.bb_eq,
      hw.cdo.ne_strat,hw.cdo.ne_tok,hw.cdo.ne_aa,hw.cdo.ne_bb,hw.cdo.strat_ne_tok,
      (hm _ hw.cdo.ne_strat _).trans hw.cdo.strat_cdo,
      (hm _ hw.cdo.ne_strat _).trans hw.cdo.strat_tok,hw.cdo.aa_ne_bb⟩
  change DeploymentWiring t
  have hs : strategyOf t = strategyOf s := ha _
  have ht : tokenOf t = tokenOf s := ha _
  have haa : aaOf t = aaOf s := ha _
  have hbb : bbOf t = bbOf s := ha _
  have hthis : t.thisAddress = s.thisAddress := rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [hs,ht,haa,hbb] using hw'
  · simpa only [hs,ht] using (hm _ hw.cdo.ne_strat _).trans hw.strategy_token
  · simpa only [haa,hthis] using (hm _ hw.cdo.ne_aa _).trans hw.aa_minter
  · simpa only [hbb,hthis] using (hm _ hw.cdo.ne_bb _).trans hw.bb_minter
  · exact (hp (.slot _) trivial).trans hw.programmable_zero
  · simpa only [hs,ht,haa,hbb] using hw.tranche_fresh

theorem tranche_preserves_epoch_scope (e : TrancheEpochEntry) (caller tr : Address)
    {s q : ContractState} {v : e.resultType} (hw : DeploymentWiring s)
    (htr : tr = aaOf s ∨ tr = bbOf s) (hi : RunningEndDate s)
    (h : e.body (trancheEntryState s tr caller) = .success v q) :
    DeploymentWiring (s.exitHop q s.thisAddress tr) ∧
    RunningEndDate (s.exitHop q s.thisAddress tr) :=
  ⟨tranche_exit_preserves_deployment e caller tr hw htr h,
   tranche_epoch_preserves_RunningEndDate e caller tr hw htr hi h⟩

theorem tranche_epoch_scope_nonvacuous (isBB : Bool) : ∀ e ∈ EpochTrancheWitness.entries,
    ∃ (s q : ContractState) (v : e.resultType) (a tr : Address),
    DeploymentWiring s ∧ (tr = aaOf s ∨ tr = bbOf s) ∧ RunningEndDate s ∧
    trancheWiringFrm.I (trancheEntryState s tr a) ∧ Hoare trancheWiringFrm e.body ∧
    e.body (trancheEntryState s tr a) = .success v q ∧
    DeploymentWiring (s.exitHop q s.thisAddress tr) ∧
    RunningEndDate (s.exitHop q s.thisAddress tr) := by
  intro e he
  obtain ⟨s,q,v,a,tr,hw,htr,hi,hf,h,hpost⟩ := EpochTrancheWitness.entries_nonvacuous isBB e he
  exact ⟨s,q,v,a,tr,hw,htr,hi,trivial,tranche_wiring_body_frame e,h,
    tranche_preserves_epoch_scope e a tr hw htr hi h⟩

end ParetoCreditVault.Audit.Verity.Source.Invariant
