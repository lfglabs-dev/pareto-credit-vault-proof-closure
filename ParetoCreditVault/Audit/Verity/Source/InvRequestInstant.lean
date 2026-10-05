import ParetoCreditVault.Audit.Verity.Source.InvRequestHop
namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Cdo Strategy Steps
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem reqInstant_preserves_scopedStampRange {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amt und : Uint256} {snd : Address} {X t : ContractState} {v : Uint256}
    (hi : APR0StampRange X)
    (hw : CdoWired strat tok aa bb X) (htr : X.thisAddress ≠ tr) (hsnd : snd = X.sender)
    (h : (do
      IdleCDOEpochVariant._strategyRequestInstantWithdraw ctx strat und snd
      IdleCDOEpochVariant._withdrawOps ctx amt und tr
      Pure.pure und : Contract Uint256) X = .success v t) :
    ∀ u : Address,
      (t.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1))).val ≤
        (t.storageWords (.contractSlot strat.toNat 216)).val ∧
      (t.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 0)) = 0 →
        t.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] 1)) = 0) := by
  have hj := (reqInstant_success hw htr hsnd h).2
  let p := hopEffect X strat (fun w => instantRequestState w und X.sender)
  have hn := natne hw.ne_strat
  have hn' := natne hw.ne_strat.symm
  have hm (u : Address) (o : Nat) :
      p.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] o)) =
      X.storageWords (.scoped strat.toNat (.mapChain 219 [u.toNat] o)) := by
    unfold p hopEffect
    rw [withJ_storageWords,ClaimCore.exitHop_scoped_callee X _ _ _ hn _ rfl,
      instantRequestState_frame _ und X.sender _ (by simp [InstantRequestWrites]),
      ClaimCore.enterHop_plainNonSlot X _ _ _ rfl]
  have he : p.storageWords (.contractSlot strat.toNat 216) =
      X.storageWords (.contractSlot strat.toNat 216) := by
    unfold p hopEffect
    rw [withJ_storageWords,ClaimCore.exitHop_contractSlot_callee X _ _ _ hn,
      instantRequestState_frame _ und X.sender _ (by simp [InstantRequestWrites]),
      ClaimCore.enterHop_slot]
  have hf (k : StorageKey) (hk : ¬ OwnAlias X.thisAddress.toNat k) (hwf : WfKey k)
      (hno : ¬ (k = .contractSlot tr.toNat 2 ∨ k = .scoped tr.toNat (.map 0 X.sender) ∨
        k = .slot lastNAVAASlot ∨ k = .slot lastNAVBBSlot ∨ k = .slot trancheAPRSplitRatioSlot)) :
      t.storageWords k = p.storageWords k := by
    rw [hj]
    exact withdrawOps_frame p tr amt und k hk hwf hno
  intro u
  rw [hf _ (by simp [OwnAlias,hn']) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp),
    hf _ (by simp [OwnAlias,hn']) (by simp [WfKey]) (by simp),
    hf _ (by simp [OwnAlias,hn']) (by simp [WfKey,StorageKey.isPlainNonSlot]) (by simp),
    hm u 1,he,hm u 0]
  have hs : strategyOf X = strat := hw.strat_eq
  simpa only [hs] using hi u

end ParetoCreditVault.Audit.Verity.Source.Invariant
