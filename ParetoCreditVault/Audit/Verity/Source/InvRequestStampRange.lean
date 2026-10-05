import ParetoCreditVault.Audit.Verity.Source.InvRequestStamp

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps APR0Closure
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Stamp induction needs no intermediate APR0 accounting hypothesis.
The actual generated request supplies the non-wrapping principal addition. -/
theorem requestWithdraw_preserves_activeStampRange {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    (amount : Uint256) (user : Address) (principal : Uint256)
    {s t : ContractState} {v : Unit}
    (hr : ActiveStampRange s) (hcaller : s.sender = cdo)
    (hne : s.thisAddress ≠ cdo) (hinit : s.readSlot 231 ≠ 0)
    (h : IdleCreditVault.requestWithdraw ctx amount user principal s = .success v t) :
    ActiveStampRange t := by
  have hj := strategy_requestWithdraw_success href amount user principal hcaller hne (run_success_iff.mpr h)
  by_cases hc : amount = 0 ∨ s.readSlot 225 ≠ 0 ∨ s.readSlot 217 ≠ 0 ∨
      s.storageWords (.contractSlot cdo.toNat 290) = 0
  · apply stampRange_of_frame hr
    · rw [hj]; exact nonAPR_request_slot s amount user principal _ hinit hc _ (by decide +kernel) (by decide +kernel)
    · intro u o _; rw [hj]; exact nonAPR_request_words s amount user principal _ hinit hc u o
  · push_neg at hc
    have hb := public_request_apr0_bounds href amount user principal hcaller hne hinit hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 h
    let endDate := s.storageWords (.contractSlot cdo.toNat 290)
    let b := normalAPR0Basis s amount user principal endDate
    have hrB := normalBasis_preserves_stampRange s amount user principal endDate hr
    have he : (apr0SettledState b user).readMapChain 219 [user.toNat] 0 =
        (apr0SettledState s user).readMapChain 219 [user.toNat] 0 := by
      simp only [b,settlement_principal,normalBasis_words,
        normalBasis_slot s amount user principal endDate 216 (by decide +kernel) (by decide +kernel)]
    have hp : ((apr0SettledState b user).readMapChain 219 [user.toNat] 0).val + amount.val < Core.Uint256.modulus := by
      rw [he]; exact hb.1
    have hd := request_state_preserves_stampRange b amount user hrB hc.1 hp
    have hs : strategyWithdrawState s amount user principal endDate = apr0RequestState b amount user := by
      simp only [strategyWithdrawState,requestInitializedState]
      simp only [bne_iff_ne,if_pos hinit,beq_iff_eq,if_neg hc.1,if_neg (not_ne_iff.mpr hc.2.1)]
      exact normalAPR0_state s amount user principal endDate hc.2.2.1 hc.2.2.2
    rw [hs] at hj
    apply stampRange_of_frame hd
    · rw [hj]; rfl
    · intro u o _; rw [hj]; rfl

namespace InvRequestStampRangeWitness
open Steps.Witness

theorem nonvacuous : ∃ s t, RefinesPareto ctx cdo strat tok ∧ ActiveStampRange s ∧
    s.sender = cdo ∧ s.thisAddress ≠ cdo ∧ s.readSlot 231 ≠ 0 ∧
    (1 : Uint256) ≠ 0 ∧ IdleCreditVault.requestWithdraw ctx 1 user 1 s = .success () t ∧
    ActiveStampRange t := by
  obtain ⟨q,hi,_,_,h,_,_,_,_⟩ := InvRequestStampWitness.request_repairs_obstruction_stamps
  let b := InvClaimsStampCE.before
  let s := b.enterHop b.thisAddress (strategyOf b)
  have hr : ActiveStampRange s := by
    have hek (k : StorageKey) (hk : k.isPlainNonSlot = true) :
        s.storageWords k = b.storageWords (.scoped (strategyOf b).toNat k) :=
      ClaimCore.enterHop_plainNonSlot b _ _ k hk
    have hes : s.readSlot 216 = b.storageWords (.contractSlot (strategyOf b).toNat 216) :=
      ClaimCore.enterHop_slot b _ _ _
    intro u
    dsimp only [ContractState.readMapChain,ContractState.storageMapChain]
    rw [hes,hek _ rfl,hek _ rfl]
    exact hi.1.1.1.2.stamp_range u
  have hc : s.sender = cdo := by decide +kernel
  have hn : s.thisAddress ≠ cdo := by decide +kernel
  have ht : s.readSlot 231 ≠ 0 := by decide +kernel
  exact ⟨s,q,pareto_refines _ _ _,hr,hc,hn,ht,by decide +kernel,h,
    requestWithdraw_preserves_activeStampRange (pareto_refines _ _ _) 1 user 1 hr hc hn ht h⟩

end InvRequestStampRangeWitness
end ParetoCreditVault.Audit.Verity.Source.Invariant
