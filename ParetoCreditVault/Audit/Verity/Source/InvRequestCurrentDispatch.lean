import ParetoCreditVault.Audit.Verity.Source.InvRequestStampCurrent
import ParetoCreditVault.Audit.Verity.Source.InvRequestDispatch

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsStamp
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Strategy Cdo Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Fixed strategy coordinates while the public CDO prefix is composed. -/
def ScopedCurrent (s : ContractState) (strat : Address) : Prop := ∀ u : Address,
  s.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) ≠ 0 →
  s.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) =
    s.storageWords (.contractSlot strat.toNat 216) →
  s.storageWords (.scoped strat.toNat (.map 215 u)) = s.storageWords (.contractSlot strat.toNat 216)

theorem scoped_current_frame {s t : ContractState} {strat : Address}
    (hi : ScopedCurrent s strat)
    (he : t.storageWords (.contractSlot strat.toNat 216) = s.storageWords (.contractSlot strat.toNat 216))
    (hf : ∀ u : Address,
      t.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) =
        s.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) ∧
      t.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) =
        s.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) ∧
      t.storageWords (.scoped strat.toNat (.map 215 u)) = s.storageWords (.scoped strat.toNat (.map 215 u))) :
    ScopedCurrent t strat := by
  intro u hp hs
  rw [(hf u).1] at hp
  rw [(hf u).2.1,he] at hs
  rw [(hf u).2.2,he]
  exact hi u hp hs

theorem scoped_current_enter {s : ContractState} {strat : Address} (hi : ScopedCurrent s strat) :
    ActiveStampCurrent (s.enterHop s.thisAddress strat) := by
  intro u hp hs
  change (s.enterHop s.thisAddress strat).storageWords (.mapChain 219 [u.toNat] 0) ≠ 0 at hp
  change (s.enterHop s.thisAddress strat).storageWords (.mapChain 219 [u.toNat] 1) =
    (s.enterHop s.thisAddress strat).storageWords (.slot 216) at hs
  rw [ClaimCore.enterHop_plainNonSlot s _ _ _ rfl] at hp
  rw [ClaimCore.enterHop_plainNonSlot s _ _ _ rfl,ClaimCore.enterHop_slot] at hs
  change (s.enterHop s.thisAddress strat).storageWords (.map 215 u) =
    (s.enterHop s.thisAddress strat).storageWords (.slot 216)
  rw [ClaimCore.enterHop_plainNonSlot s _ _ _ rfl,ClaimCore.enterHop_slot]
  exact hi u hp hs

theorem scoped_current_hop {s : ContractState} {strat : Address} {f : ContractState → ContractState}
    (hne : s.thisAddress ≠ strat)
    (hi : ActiveStampCurrent (f (s.enterHop s.thisAddress strat))) :
    ScopedCurrent (hopEffect s strat f) strat := by
  intro u hp hs
  unfold hopEffect at hp hs ⊢
  rw [withJ_storageWords,ClaimCore.exitHop_scoped_callee s _ _ _ (natne hne) _ rfl] at hp
  rw [withJ_storageWords,ClaimCore.exitHop_scoped_callee s _ _ _ (natne hne) _ rfl,
    ClaimCore.exitHop_contractSlot_callee s _ _ _ (natne hne)] at hs
  rw [withJ_storageWords,ClaimCore.exitHop_scoped_callee s _ _ _ (natne hne) _ rfl,
    ClaimCore.exitHop_contractSlot_callee s _ _ _ (natne hne)]
  exact hi u hp hs

theorem scoped_current_withdrawOps {s : ContractState} {strat tr : Address} {amt und : Uint256}
    (hne : s.thisAddress ≠ strat) (hi : ScopedCurrent s strat) :
    ScopedCurrent (withdrawOpsState s tr amt und) strat := by
  have hn := natne hne.symm
  have hf (k : StorageKey) (hk : ¬ OwnAlias s.thisAddress.toNat k) (hwf : WfKey k)
      (hno : ¬ (k = .contractSlot tr.toNat 2 ∨ k = .scoped tr.toNat (.map 0 s.sender) ∨
        k = .slot lastNAVAASlot ∨ k = .slot lastNAVBBSlot ∨ k = .slot trancheAPRSplitRatioSlot)) :
      (withdrawOpsState s tr amt und).storageWords k = s.storageWords k :=
    withdrawOps_frame s tr amt und k hk hwf hno
  apply scoped_current_frame hi
  · exact hf _ (by simp [OwnAlias,hn]) (by simp [WfKey]) (by simp)
  · intro u
    exact ⟨hf _ (by simp [OwnAlias,hn]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp),
      hf _ (by simp [OwnAlias,hn]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp),
      hf _ (by simp [OwnAlias,hn]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp)⟩

theorem reqNormal_preserves_current (X : ContractState) (strat tr : Address) (amt und : Uint256)
    (hne : X.thisAddress ≠ strat) (hi : ScopedCurrent X strat) :
    ScopedCurrent (reqNormalState X strat amt und tr) strat := by
  have hp : ScopedCurrent (reqPreState X strat und tr) strat := by
    apply scoped_current_frame hi
    · simp [reqPreState,ContractState.storageWords_writeSlot]
    · intro u; simp [reqPreState,ContractState.storageWords_writeSlot]
  unfold reqNormalState
  apply scoped_current_withdrawOps
  · simpa only [hopEffect_thisAddress,reqPreState_thisAddress] using hne
  · apply scoped_current_hop (by simpa only [reqPreState_thisAddress] using hne)
    exact strategyWithdraw_preserves_current _ _ _ _ _ (scoped_current_enter hp)

theorem instant_preserves_current (s : ContractState) (amount : Uint256) (user : Address)
    (hi : ActiveStampCurrent s) : ActiveStampCurrent (instantRequestState s amount user) := by
  apply activeStampCurrent_of_frame hi
  · exact instantRequestState_frame s amount user (.slot 216) (by simp [InstantRequestWrites])
  · intro u; exact instantRequestState_frame s amount user (.mapChain 219 [u.toNat] 0) (by simp [InstantRequestWrites])
  · intro u; exact instantRequestState_frame s amount user (.mapChain 219 [u.toNat] 1) (by simp [InstantRequestWrites])
  · intro u; exact instantRequestState_frame s amount user (.map 215 u) (by simp [InstantRequestWrites])

theorem reqInstant_preserves_current (X : ContractState) (strat tr : Address) (amt und : Uint256)
    (hne : X.thisAddress ≠ strat) (hi : ScopedCurrent X strat) :
    ScopedCurrent (reqInstantState X strat amt und tr) strat := by
  unfold reqInstantState
  apply scoped_current_withdrawOps (by simpa only [hopEffect_thisAddress] using hne)
  apply scoped_current_hop hne
  exact instant_preserves_current _ _ _ (scoped_current_enter hi)

theorem prelude_preserves_current {s : ContractState}
    (hw : DeploymentWiring s) (hi : StampCurrent s) :
    ScopedCurrent (epochPrelude s (strategyOf s) (tokenOf s)) (strategyOf s) := by
  have hn := natne hw.cdo.ne_strat.symm
  have hf (k : StorageKey) (hk : ¬ OwnAlias s.thisAddress.toNat k) (hwf : WfKey k)
      (ha : ¬ AccW k) (hs : ¬ SkimW s (tokenOf s) k) :
      (epochPrelude s (strategyOf s) (tokenOf s)).storageWords k = s.storageWords k :=
    prelude_frame hw.cdo k hk hwf ha hs
  apply scoped_current_frame hi
  · exact hf _ (by simp [OwnAlias,hn]) (by simp [WfKey]) (by simp [AccW]) (by simp [SkimW])
  · intro u
    exact ⟨hf _ (by simp [OwnAlias,hn]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp [AccW]) (by simp [SkimW]),
      hf _ (by simp [OwnAlias,hn]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp [AccW]) (by simp [SkimW]),
      hf _ (by simp [OwnAlias,hn]) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp [AccW]) (by simp [SkimW])⟩

theorem requestState_preserves_current {s : ContractState} {tr : Address} {amount : Uint256}
    (hw : DeploymentWiring s) (hi : StampCurrent s) :
    ScopedCurrent (requestWithdrawState s (strategyOf s) (tokenOf s) tr amount) (strategyOf s) := by
  have hp := prelude_preserves_current hw hi
  have hn : (epochPrelude s (strategyOf s) (tokenOf s)).thisAddress ≠ strategyOf s := by
    rw [(epochPrelude_keep hw.cdo).this_eq]
    exact hw.cdo.ne_strat
  unfold requestWithdrawState
  dsimp only
  split
  · exact reqInstant_preserves_current _ _ _ _ _ hn hp
  · exact reqNormal_preserves_current _ _ _ _ _ hn hp

/-- Complete actual legacy public request, universal over both tranches and dispatches. -/
theorem cdo_request_preserves_StampCurrent {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {amount v : Uint256} {tr : Address}
    (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hi : ClosureInvD s) (hstamp : StampCurrent s)
    (hkey : s.readAddrSlot keyringSlot = 0)
    (h : IdleCDOEpochVariant.requestWithdraw ctx amount tr s = .success v t) : StampCurrent t := by
  have hw := hi.1.1.1.1.deployment.cdo
  have hj := (cdo_requestWithdraw_success href hw hkey h).2.2.2.1
  have hp := requestState_preserves_current (tr := tr) (amount := amount)
    hi.1.1.1.1.deployment hstamp
  have hs : strategyOf t = strategyOf s := by
    have hf := cdo_requestWithdraw_frame href hw hkey h
    have ha := addrKey_request_frame s (strategyOf s) (tokenOf s) tr (.addr 212) trivial
    exact congrArg wordToAddress (hf _ ha.1 ha.2.1 ha.2.2)
  unfold StampCurrent
  rw [hs]
  intro u hn hc
  rw [hj.sw] at hn hc ⊢
  exact hp u hn hc

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsStamp
