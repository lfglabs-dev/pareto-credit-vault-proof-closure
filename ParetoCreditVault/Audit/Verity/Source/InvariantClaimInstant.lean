import ParetoCreditVault.Audit.Verity.Source.InvariantPreLoss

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
 exact (hi.2.instant_epochs e)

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

