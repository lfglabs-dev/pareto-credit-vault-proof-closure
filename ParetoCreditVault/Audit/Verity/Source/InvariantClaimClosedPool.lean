import ParetoCreditVault.Audit.Verity.Source.InvariantPreLoss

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
 refine ⟨ht, ?_⟩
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
