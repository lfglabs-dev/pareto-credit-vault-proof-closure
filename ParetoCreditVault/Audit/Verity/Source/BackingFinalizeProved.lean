import ParetoCreditVault.Audit.Verity.Source.BackingFinalizePremised
import ParetoCreditVault.Audit.Verity.Source.Recovery1Full

/-!
# B7 (`Pending.BackingFinalize`): `finalizeDefault` preserves `BackingInv` under `0 < supplyAA`

Discharges every field of `BackingFinalizePremised.PreAccountingPremise` from the pre-state:

* `cash_zero`: the skim empties CDO underlying cash, and the recovery transfer either
  credits only the strategy, or debits the CDO when it is the source, in which case the
  generated balance check (`Recovery1Full.success_recovery_source_balance`) forces the
  recovered amount to `0`;
* `bal_lt`: the post-recovery CDO strategy-token balance is `finalActiveNAV = x / 10^18`,
  hence `< 2^255`;
* `aa_live` / `bb_empty`: tranche supplies are framed through the skim and the recovery hop;
  with `supplyBB = 0`, `BackingInv.supplyZero` zeroes the saved BB NAV, so the recovered BB
  NAV is `0`.

Does not import the `InvariantEpochKeyring` chain: the needed hop replay
(`InvFinalizeCdoHop`) and skim frame (`InvFinalizeCdoReserve`) are re-proved locally.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ParetoCreditVault.Audit.Verity.Source.BackingFinalizeProved
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.ClaimCore
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps

/-- The donated-asset skim moves only underlying-token words (local copy of
`InvFinalizeCdoReserve.skimState_keep`). -/
theorem skim_keep (a : ContractState) (tok : Address) (k : StorageKey)
    (hk : ¬ OwnAlias a.thisAddress.toNat k)
    (hp : HopKey (a.readAddrSlot Steps.tokenAddrSlot).toNat k)
    (hw : ∀ x n, toInner a.thisAddress.toNat (a.readAddrSlot Steps.tokenAddrSlot).toNat k ≠ .map n x) :
    (skimState a tok).storageWords k = a.storageWords k := by
  unfold skimState underlyingsToState
  split
  · rfl
  · apply hopEffect_sw k hk hp
    simp only [erc20TransferState,erc20Move,mapState,ContractState.writeMap]
    simp [hw]

theorem skim_contractSlot (a : ContractState) (tok : Address) (c n : Nat)
    (hc : c ≠ a.thisAddress.toNat) :
    (skimState a tok).storageWords (.contractSlot c n) = a.storageWords (.contractSlot c n) := by
  refine skim_keep a tok (.contractSlot c n) (by simpa [OwnAlias] using hc) (by simp [HopKey]) ?_
  intro x m
  simp only [toInner]
  split <;> simp

theorem skim_slot (a : ContractState) (tok : Address) (n : Nat) :
    (skimState a tok).storageWords (.slot n) = a.storageWords (.slot n) :=
  skim_keep a tok (.slot n) (by simp [OwnAlias]) (by simp [HopKey]) (by intro x m; simp [toInner])

/-- Local copy of `BackingFinalize.bbNAV_of_savedBB_zero`. -/
theorem bbNAV_zero {i : ContractState} {c : Address} (amount : Uint256)
    (hb : cdoWord i c 223 = 0) : finalBBNAV i c amount = 0 := by
  simp [finalBBNAV, bbRecoveryBasis, hb, Core.Uint256.zero_mul, Core.Uint256.zero_div]

theorem div_full_lt (x : Uint256) : (x / IdleCreditVault.RECOVERY_FULL).val < 2 ^ 255 := by
  have hR : IdleCreditVault.RECOVERY_FULL = (1000000000000000000 : Uint256) := by decide
  have h18 : (1000000000000000000 : Uint256).val = 1000000000000000000 := rfl
  rw [hR]
  show (Core.Uint256.div x 1000000000000000000).val < _
  unfold Core.Uint256.div
  rw [if_neg (by rw [h18]; decide), Core.Uint256.val_ofNat, h18]
  have hx : x.val < 2 ^ 256 := x.isLt
  calc _ ≤ x.val / 1000000000000000000 := Nat.mod_le _ _
    _ < 2 ^ 255 := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      exact lt_of_lt_of_le hx (by norm_num)

theorem finalActiveNAV_lt (i : ContractState) (C : Address) (amount : Uint256) :
    (finalActiveNAV i C amount).val < 2 ^ 255 := by
  unfold finalActiveNAV
  exact div_full_lt _

/-- Shape of the strategy world after a successful recovery. -/
theorem rfp_shape {E z : ContractState} {source : Address} {amount nav : Uint256}
    (hr : RecoveryFinalPost E z source amount nav) :
    ∃ i : ContractState, (∀ k, i.storageWords k = recoveryInitializedWords E k) ∧
      nav = finalBBNAV i (E.readAddrSlot 205) amount ∧
      z.storageWords (.map 101 (E.readAddrSlot 205)) = finalActiveNAV i (E.readAddrSlot 205) amount ∧
      (∀ c n, c ≠ E.thisAddress.toNat → c ≠ (E.readAddrSlot 204).toNat →
        z.storageWords (.contractSlot c n) = E.storageWords (.contractSlot c n)) := by
  obtain ⟨_,i,m,hi,_,_,hnav,hm,ha,_,hp⟩ := hr.1
  have hu : m.readAddrSlot 204 = E.readAddrSlot 204 := by
    simp [ContractState.readAddrSlot,ContractState.storageAddr,hm,finalRecoveryWords,hi,recoveryInitializedWords]
  refine ⟨i,hi,hnav,?_,?_⟩
  · have hzm : z.storageWords (.map 101 (E.readAddrSlot 205)) =
        m.storageWords (.map 101 (E.readAddrSlot 205)) := by
      rcases hp with ⟨_,rfl⟩ | ⟨_,ht⟩
      · rfl
      · exact ht.hplain _ rfl
    rw [hzm, hm]
    exact finalRecoveryWords_balance i _ amount
  · intro c n h1 h2
    have hzm : z.storageWords (.contractSlot c n) = m.storageWords (.contractSlot c n) := by
      rcases hp with ⟨_,rfl⟩ | ⟨_,ht⟩
      · rfl
      · exact ht.hoc c n (by rw [ha]; exact h1) (by rw [hu]; exact h2)
    rw [hzm, hm]
    simp [finalRecoveryWords, hi, recoveryInitializedWords]

/-- The generated strategy balance check bounds the recovered amount by the source's
underlying balance after the skim. Replays `finalizeDefault_success` up to the hop
(cf. `InvFinalizeCdoHop.finalizeDefault_success_hop`). -/
theorem finalizeDefault_recovery_bound {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {s t : ContractState} {amount : Uint256} {source : Address} {u : Unit}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hI : StepsCdo.CdoInv strat tok s) (hw : CdoWired strat tok aa bb s)
    (h : IdleCDOEpochVariant.finalizeDefault ctx amount source s = .success u t) :
    amount ≤ ubal (skimState s tok) tok source := by
  simp only [IdleCDOEpochVariant.finalizeDefault,IdleCDOEpochVariant._strategyFinalizeDefaultRecovery,
    bind_assoc_c,pure_bind_c] at h
  peel auth a hauth
  have hc := hoare_result (_checkOnlyOwnerOrManager_frame strat tok FinalizeCdoKeep) hauth hI
  have hAuthState := stopEpoch_authorize_state s a (by cases auth; exact hauth)
  obtain ⟨rd,hA⟩ := hAuthState
  have jAuth : Jrnl s a := by rw [hA]; rfl
  have hwA : CdoWired strat tok aa bb a := by
    rw [hA]
    exact hw.withJ' (e := s.events) (c := s.calls) (r := rd)
  have hrefA : RefinesPareto ctx a.thisAddress strat tok := by simpa only [hA] using href
  peel skim d hskim
  have jSkim := skim_success hrefA hwA hskim
  have hk := hoare_result (_skimDonatedAssets_frame strat tok FinalizeCdoKeep ctx) hskim hc.2
  peel target q1 htarget
  obtain ⟨hv,hq1⟩ := getStorageAddr_inv htarget
  subst q1
  have heTarget : target = strat := hv.trans hk.2.strat_eq
  clear hv
  subst target
  peel bbNAV m hrecover
  obtain ⟨z,hz,hm⟩ := (hopCall_success hk.2.this_ne_strat).mp hrecover
  have hthisD : d.thisAddress = s.thisAddress := hk.1.this_eq.trans hc.1.this_eq
  have hdKeep : AddrKeep a d := by
    obtain ⟨e,c,r,hd⟩ := jSkim.exists'
    rw [hd]
    exact (keep_underlyingsTo a _ _ (fun e => hwA.ne_tok (Core.Address.toNat_injective _ _
      (e.trans (congrArg Core.Address.toNat hwA.tok_eq))))).trans (keep_withJ _ e c r)
  have hwD := hwA.of_keep hdKeep
  have hAddrC : (d.enterHop d.thisAddress strat).readAddrSlot 205 = d.thisAddress :=
    (enteredAddr d d.thisAddress strat 205).trans hwD.strat_cdo
  have hAddrU : (d.enterHop d.thisAddress strat).readAddrSlot 204 = tok :=
    (enteredAddr d d.thisAddress strat 204).trans hwD.strat_tok
  have hAddrS : (d.enterHop d.thisAddress strat).thisAddress = strat := rfl
  have hrefR : RefinesPareto ctx ((d.enterHop d.thisAddress strat).readAddrSlot 205)
      (d.enterHop d.thisAddress strat).thisAddress ((d.enterHop d.thisAddress strat).readAddrSlot 204) := by
    rw [hAddrC,hAddrU,hAddrS,hthisD]
    exact href
  have hb := Recovery1Full.success_recovery_source_balance hrefR
    (by simpa only [hAddrS,hAddrC] using hk.2.this_ne_strat.symm)
    (by simpa only [hAddrS,hAddrU] using
      fun e => hw.strat_ne_tok (Core.Address.toNat_injective _ _ e)) hz
  have hUS : tok.toNat ≠ strat.toNat := fun he => hw.strat_ne_tok (Core.Address.toNat_injective _ _ he.symm)
  have hUC : tok.toNat ≠ d.thisAddress.toNat := fun he => hwD.ne_tok (Core.Address.toNat_injective _ _ he.symm)
  rw [hAddrU, enterHop_foreign_ubal source hUS hUC] at hb
  obtain ⟨e,c,r,hae⟩ := jAuth.exists'
  have hdsw : d.storageWords = (skimState s tok).storageWords := by
    rw [jSkim.sw, hae, skimState_withJ]; try rfl
  show amount ≤ (skimState s tok).storageWords _
  rw [← hdsw]
  exact hb

/-- All four pre-accounting premises, for any post-recovery world `z` of the run. -/
theorem preAccounting_of {strat tok aa bb : Address} {s a d z : ContractState}
    {nav amount : Uint256} {source : Address}
    (hw : CdoWired strat tok aa bb s)
    (haT : aa ≠ tok) (haS : aa ≠ strat) (hbT : bb ≠ tok) (hbS : bb ≠ strat)
    (hb : BackingDefs.BackingInv s)
    (haa : 0 < (s.storageWords (.contractSlot aa.toNat 2)).val)
    (hB : amount ≤ ubal (skimState s tok) tok source)
    (ja : Jrnl s a) (jd : Jrnl (skimState a tok) d)
    (hr : RecoveryFinalPost (d.enterHop d.thisAddress strat) z source amount nav) :
    BackingFinalizePremised.preCash (d.exitHop z d.thisAddress strat) tok = 0 ∧
    (BackingFinalizePremised.preBal (d.exitHop z d.thisAddress strat) strat).val < 2 ^ 255 ∧
    0 < ((d.exitHop z d.thisAddress strat).storageWords (.contractSlot aa.toNat 2)).val ∧
    (((d.exitHop z d.thisAddress strat).storageWords (.contractSlot bb.toNat 2)).val = 0 → nav = 0) := by
  obtain ⟨e,c,r,rfl⟩ := ja.exists'
  have hwA : CdoWired strat tok aa bb (withJ s e c r) := hw.withJ'
  have hdKeep : AddrKeep (withJ s e c r) d := by
    obtain ⟨e',c',r',hd⟩ := jd.exists'
    rw [hd]
    exact (keep_underlyingsTo _ _ _ (fun e => hwA.ne_tok (Core.Address.toNat_injective _ _
      (e.trans (congrArg Core.Address.toNat hwA.tok_eq))))).trans (keep_withJ _ e' c' r')
  have hwD := hwA.of_keep hdKeep
  have hdthis : d.thisAddress = s.thisAddress := hdKeep.this_eq
  have hdsw : d.storageWords = (skimState s tok).storageWords := by
    rw [jd.sw, skimState_withJ]; try rfl
  have htokS : s.readAddrSlot Steps.tokenAddrSlot = tok := hw.tok_eq
  have hAddrC : (d.enterHop d.thisAddress strat).readAddrSlot 205 = d.thisAddress :=
    (enteredAddr d d.thisAddress strat 205).trans hwD.strat_cdo
  have hAddrU : (d.enterHop d.thisAddress strat).readAddrSlot 204 = tok :=
    (enteredAddr d d.thisAddress strat 204).trans hwD.strat_tok
  have hUS : tok.toNat ≠ strat.toNat := fun he => hw.strat_ne_tok (Core.Address.toNat_injective _ _ he.symm)
  have hUC : tok.toNat ≠ d.thisAddress.toNat := fun he => hwD.ne_tok (Core.Address.toNat_injective _ _ he.symm)
  have hCS : d.thisAddress ≠ strat := hwD.ne_strat
  obtain ⟨i,hi,hnav,hbal,hcs⟩ := rfp_shape hr
  rw [hAddrC] at hnav hbal
  -- tranche supplies are framed from `s`
  have hsup : ∀ tr : Address, tr ≠ s.thisAddress → tr ≠ strat → tr ≠ tok → ∀ n,
      (d.exitHop z d.thisAddress strat).storageWords (.contractSlot tr.toNat n) =
        s.storageWords (.contractSlot tr.toNat n) := by
    intro tr h1 h2 h3 n
    rw [exit_sw _ _ _ _ (.contractSlot tr.toNat n) (by simp [HopKey])]
    simp only [toInner, if_neg (natne h2)]
    rw [hcs _ _ (natne h2) (by rw [hAddrU]; exact natne h3)]
    have he := enter_sw d d.thisAddress strat (.contractSlot tr.toNat n)
      (by simp only [OwnAlias]; rw [hdthis]; exact natne h1) trivial
    simp only [toInner, if_neg (natne h2)] at he
    rw [he, hdsw, skim_contractSlot _ _ _ _ (natne h1)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- cash_zero
    have h1 : ubal (d.exitHop z d.thisAddress strat) tok d.thisAddress = ubal z tok d.thisAddress :=
      exitHop_foreign_ubal _ hUS hUC
    have h2 := recoveryFinalPost_balances hr d.thisAddress
    rw [hAddrU] at h2
    have hE : ubal (d.enterHop d.thisAddress strat) tok = ubal d tok :=
      funext fun x => enterHop_foreign_ubal x hUS hUC
    rw [hE] at h2
    have hcash : ubal d tok d.thisAddress = 0 := by
      show d.storageWords _ = 0
      rw [hdsw, hdthis]
      exact Pending.skim_cash_word hw hb
    have hBd : amount ≤ ubal d tok source := by
      show amount ≤ d.storageWords _
      rw [hdsw]; exact hB
    show ubal (d.exitHop z d.thisAddress strat) tok d.thisAddress = 0
    rw [h1, h2]
    change xferMap (ubal d tok) source strat amount d.thisAddress = 0
    unfold xferMap
    rw [if_neg hCS]
    by_cases hsrc : d.thisAddress = source
    · rw [if_pos hsrc]
      rw [← hsrc] at hBd ⊢
      rw [hcash] at hBd ⊢
      have ha0 : amount = 0 := Core.Uint256.ext (by
        have := hBd; simp only [Core.Uint256.le_def] at this
        simpa using this)
      rw [ha0]
      exact Core.Uint256.sub_self 0
    · rw [if_neg hsrc]
      exact hcash
  · -- bal_lt
    show ((d.exitHop z d.thisAddress strat).storageWords
      (.scoped strat.toNat (.map 101 d.thisAddress))).val < 2 ^ 255
    rw [exit_sw _ _ _ _ _ (fun _ => rfl)]
    simp only [toInner, ↓reduceIte]
    rw [hbal]
    exact finalActiveNAV_lt _ _ _
  · -- aa_live
    rw [hsup aa (Ne.symm hw.ne_aa) haS haT]
    exact haa
  · -- bb_empty
    intro hz
    rw [hsup bb (Ne.symm hw.ne_bb) hbS hbT] at hz
    have hbbS : s.readAddrSlot IdleCDOCreditVault.BBTranche.slot = bb := hw.bb_eq
    have hsz : (Price1Proof.supplyOf s (s.readAddrSlot IdleCDOCreditVault.BBTranche.slot)).val = 0 := by
      rw [hbbS]; unfold Price1Proof.supplyOf
      rw [if_neg hw.ne_bb]; exact hz
    have hnavB := hb.supplyZero.2 hsz
    have h223 : s.readSlot 223 = 0 := Core.Uint256.ext (by simp only [Core.Uint256.val_zero]; exact hnavB)
    rw [hnav]
    apply bbNAV_zero amount
    show i.storageWords (.contractSlot d.thisAddress.toNat 223) = 0
    rw [hi]
    have hr0 : recoveryInitializedWords (d.enterHop d.thisAddress strat)
        (.contractSlot d.thisAddress.toNat 223) =
        (d.enterHop d.thisAddress strat).storageWords (.contractSlot d.thisAddress.toNat 223) := by
      simp [recoveryInitializedWords]
    rw [hr0]
    have he := enter_sw d d.thisAddress strat (.slot 223) (by simp [OwnAlias]) trivial
    simp only [toInner] at he
    rw [he, hdsw, skim_slot]
    exact h223

/-- B7: `finalizeDefault` preserves `BackingInv` under the live-AA premise. -/
theorem backingFinalize_proved : Pending.BackingFinalize := by
  intro ctx amount source s t hw href hb haa h
  have hI := Invariant.deployment_cdoFrm hw (fun _ => True)
  have hB := finalizeDefault_recovery_bound href hI hw.cdo h
  have haa' : 0 < (s.storageWords (.contractSlot (Invariant.aaOf s).toNat 2)).val := by
    have := haa
    unfold Price1Proof.supplyOf at this
    rw [if_neg hw.cdo.ne_aa] at this
    exact this
  refine BackingFinalizePremised.backingFinalize_prePremised hw href hb ?_ h
  intro a d z bb ja jd hr
  obtain ⟨h1, h2, h3, h4⟩ := preAccounting_of hw.cdo hw.tranche_fresh.1 hw.tranche_fresh.2.1
    hw.tranche_fresh.2.2.1 hw.tranche_fresh.2.2.2 hb haa' hB ja jd hr
  exact ⟨h1, h2, h3, h4⟩

end ParetoCreditVault.Audit.Verity.Source.BackingFinalizeProved
