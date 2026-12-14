import ParetoCreditVault.Audit.Verity.Source.Steps.EpochDeposit

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo

/-- Keys of `depositDuringEpoch` up to (excluding) the transfer of the deposit to the borrower. -/
def DdW1 (s : ContractState) (strat tok tr : Address) (k : StorageKey) : Prop :=
  AccW k ∨ k = .slot expectedEpochInterestSlot ∨ SkimW s tok k ∨
  (k = .scoped tok.toNat (.map 0 s.sender) ∨ k = .scoped tok.toNat (.map 0 s.thisAddress) ∨
    k = .scoped tok.toNat (.map2 1 s.sender s.thisAddress)) ∨
  (k = .contractSlot tr.toNat 2 ∨ k = .scoped tr.toNat (.map 0 s.sender) ∨
    k = .scoped tr.toNat (.map 0 Tokens.IdleCDOTranche.LIQUIDITY_SINK)) ∨
  (k = .contractSlot strat.toNat 103 ∨ k = .scoped strat.toNat (.map 101 s.thisAddress))

/-- Keys the generated `depositDuringEpoch` may change (own-world aliases excluded). -/
def DdW (s : ContractState) (strat tok tr : Address) (k : StorageKey) : Prop :=
  DdW1 s strat tok tr k ∨ k = .scoped tok.toNat (.map 0 (strategyBorrowerValue s strat))

/-- Outside the NAV slots, the expected-interest slot, the token, tranche and strategy keys of the
deposit, the state before the transfer to the borrower is the post-accounting state. -/
theorem ddX4_relU {strat tok aa bb tr : Address} {s : ContractState} (amount : Uint256)
    (hw : CdoWired strat tok aa bb s) (htr : s.thisAddress ≠ tr) (mi enx : Uint256) (k : StorageKey)
    (hk : ¬ OwnAlias s.thisAddress.toNat k) (hwf : WfKey k)
    (hLA : k ≠ .slot lastNAVAASlot) (hLB : k ≠ .slot lastNAVBBSlot) (hEx : k ≠ .slot expectedEpochInterestSlot)
    (hT1 : k ≠ .scoped tok.toNat (.map 0 s.sender)) (hT2 : k ≠ .scoped tok.toNat (.map 0 s.thisAddress))
    (hT3 : k ≠ .scoped tok.toNat (.map2 1 s.sender s.thisAddress))
    (hR1 : k ≠ .contractSlot tr.toNat 2) (hR2 : k ≠ .scoped tr.toNat (.map 0 s.sender))
    (hR3 : k ≠ .scoped tr.toNat (.map 0 Tokens.IdleCDOTranche.LIQUIDITY_SINK))
    (hS1 : k ≠ .contractSlot strat.toNat 103) (hS2 : k ≠ .scoped strat.toNat (.map 101 s.thisAddress)) :
    (hopEffect ((mintSharesState (ddReceived s strat tok amount) tr s.sender mi amount).writeSlot
      expectedEpochInterestSlot enx) strat (fun w => strategyMint w w.sender amount)).storageWords k =
      (epochPrelude s strat tok).storageWords k := by
  have hkU := epochPrelude_keep hw
  have hthis : (epochPrelude s strat tok).thisAddress = s.thisAddress := hkU.this_eq
  have hsend : (epochPrelude s strat tok).sender = s.sender := hkU.sender_eq
  have hwU := hw.of_keep hkU
  have hAB : (epochPrelude s strat tok).thisAddress.toNat ≠
      ((epochPrelude s strat tok).readAddrSlot tokenAddrSlot).toNat := fun e =>
    hwU.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hwU.tok_eq)))
  have hk1 := keep_underlyingsFrom (epochPrelude s strat tok) s.sender (epochPrelude s strat tok).thisAddress amount hAB
  have hthisR : (ddReceived s strat tok amount).thisAddress = s.thisAddress :=
    hk1.this_eq.trans hthis
  have hkR := hkU.trans hk1
  have hkM := hkR.trans (keep_mintShares (ddReceived s strat tok amount) tr s.sender mi amount
    (by rw [hthisR]; exact natne htr))
  have h1 : (ddReceived s strat tok amount).storageWords k = (epochPrelude s strat tok).storageWords k := by
    unfold ddReceived
    have hkk : ¬ OwnAlias (epochPrelude s strat tok).thisAddress.toNat k := by rw [hthis]; exact hk
    rw [underlyingsFrom_frame _ _ _ _ k hkk hwf ?_]
    have htk : (epochPrelude s strat tok).readAddrSlot tokenAddrSlot = tok := hwU.tok_eq
    rw [htk, hthis]
    simp only [not_or]
    exact ⟨hT1, hT2, hT3⟩
  have hkR' : ¬ OwnAlias (ddReceived s strat tok amount).thisAddress.toNat k := by rw [hthisR]; exact hk
  have h2 : (mintSharesState (ddReceived s strat tok amount) tr s.sender mi amount).storageWords k =
      (epochPrelude s strat tok).storageWords k := by
    rw [mintShares_frame _ _ _ _ _ k hkR' hwf ?_]
    · exact h1
    · simp only [not_or]
      exact ⟨hR1, hR2, hR3, hLA, hLB⟩
  have h3 : ((mintSharesState (ddReceived s strat tok amount) tr s.sender mi amount).writeSlot
      expectedEpochInterestSlot enx).storageWords k = (epochPrelude s strat tok).storageWords k := by
    simp only [ContractState.writeSlot]
    rw [if_neg (by simpa using hEx)]
    exact h2
  have hk3this : ((mintSharesState (ddReceived s strat tok amount) tr s.sender mi amount).writeSlot
      expectedEpochInterestSlot enx).thisAddress = s.thisAddress := by
    show (mintSharesState (ddReceived s strat tok amount) tr s.sender mi amount).thisAddress = _
    rw [hkM.this_eq]
  have hk3 : ¬ OwnAlias ((mintSharesState (ddReceived s strat tok amount) tr s.sender mi amount).writeSlot
      expectedEpochInterestSlot enx).thisAddress.toNat k := by rw [hk3this]; exact hk
  refine (hopEffect_sw k hk3 hwf.hop ?_).trans h3
  refine strategyMint_sw _ _ _ _ (fun he => hS1 (toInner_eq_slot hwf he)) (fun he => ?_)
  have := toInner_eq_map he
  rw [this] at hS2
  apply hS2
  simp only [ContractState.enterHop]
  rw [hk3this]

theorem ddX4_frame {strat tok aa bb tr : Address} {s : ContractState} (amount : Uint256)
    (hw : CdoWired strat tok aa bb s) (htr : s.thisAddress ≠ tr) (mi enx : Uint256) (k : StorageKey)
    (hk : ¬ OwnAlias s.thisAddress.toNat k) (hwf : WfKey k) (hn : ¬ DdW1 s strat tok tr k) :
    (hopEffect ((mintSharesState (ddReceived s strat tok amount) tr s.sender mi amount).writeSlot
      expectedEpochInterestSlot enx) strat (fun w => strategyMint w w.sender amount)).storageWords k =
      s.storageWords k := by
  simp only [DdW1, not_or] at hn
  obtain ⟨hA, hEx, hSk, ⟨hT1, hT2, hT3⟩, ⟨hR1, hR2, hR3⟩, hS1, hS2⟩ := hn
  have hA3 : k ≠ .slot lastNAVAASlot := fun he => hA (by simp [AccW, he])
  have hA4 : k ≠ .slot lastNAVBBSlot := fun he => hA (by simp [AccW, he])
  rw [ddX4_relU (tr := tr) amount hw htr mi enx k hk hwf hA3 hA4 hEx hT1 hT2 hT3 hR1 hR2 hR3 hS1 hS2]
  exact prelude_frame hw k hk hwf hA hSk

theorem ddX4_keep {strat tok aa bb tr : Address} {s : ContractState} (amount : Uint256)
    (hw : CdoWired strat tok aa bb s) (htr : s.thisAddress ≠ tr) (mi enx : Uint256) :
    AddrKeep s (hopEffect ((mintSharesState (ddReceived s strat tok amount) tr s.sender mi amount).writeSlot
      expectedEpochInterestSlot enx) strat (fun w => strategyMint w w.sender amount)) := by
  have hkU := epochPrelude_keep hw
  have hwU := hw.of_keep hkU
  have hAB : (epochPrelude s strat tok).thisAddress.toNat ≠
      ((epochPrelude s strat tok).readAddrSlot tokenAddrSlot).toNat := fun e =>
    hwU.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hwU.tok_eq)))
  have hk1 := keep_underlyingsFrom (epochPrelude s strat tok) s.sender (epochPrelude s strat tok).thisAddress amount hAB
  have hthisR : (ddReceived s strat tok amount).thisAddress = s.thisAddress :=
    hk1.this_eq.trans hkU.this_eq
  have hkM := (hkU.trans hk1).trans (keep_mintShares (ddReceived s strat tok amount) tr s.sender mi amount
    (by rw [hthisR]; exact natne htr))
  have hk3 := hkM.trans (AddrKeep.writeSlot _ expectedEpochInterestSlot enx)
  exact hk3.trans (keep_strategyMintHop _ strat amount (by rw [hk3.this_eq]; exact natne hw.ne_strat))

theorem ddState_frame {strat tok aa bb tr : Address} {s : ContractState} (amount : Uint256)
    (hw : CdoWired strat tok aa bb s) (htr : s.thisAddress ≠ tr) (k : StorageKey)
    (hk : ¬ OwnAlias s.thisAddress.toNat k) (hwf : WfKey k) (hn : ¬ DdW s strat tok tr k) :
    (ddState s strat tok tr amount).storageWords k = s.storageWords k := by
  unfold ddState
  split
  · rfl
  · have hn' := hn
    simp only [DdW, not_or] at hn'
    obtain ⟨hn1, hn2⟩ := hn'
    unfold ddTailState
    dsimp only
    generalize hmi : ddMinted (ddReceived s strat tok amount) strat tr amount s.blockTimestamp (supplyAt s tr) = mi
    generalize hen : EVM.Uint256.add ((ddReceived s strat tok amount).readSlot expectedEpochInterestSlot)
      (ddInterest (ddReceived s strat tok amount) strat amount s.blockTimestamp) = enx
    have hkX4 := ddX4_keep (tr := tr) amount hw htr mi enx
    have hwX4 := hw.of_keep hkX4
    -- the borrower is unchanged
    have hkb : ¬ OwnAlias s.thisAddress.toNat (.scoped strat.toNat (.addr 207)) := by
      simp only [OwnAlias]; exact fun e => hw.ne_strat (Verity.Core.Address.toNat_injective _ _ e).symm
    have hb : strategyBorrowerValue (hopEffect ((mintSharesState (ddReceived s strat tok amount) tr s.sender mi amount).writeSlot
        expectedEpochInterestSlot enx) strat (fun w => strategyMint w w.sender amount)) strat =
        strategyBorrowerValue s strat := by
      unfold strategyBorrowerValue
      rw [ddX4_frame amount hw htr mi enx (.scoped strat.toNat (.addr 207)) hkb (by simp [WfKey, StorageKey.isPlainNonSlot])
        (by simp [DdW1, AccW, SkimW])]
    rw [hb]
    have hk4 : ¬ OwnAlias (hopEffect ((mintSharesState (ddReceived s strat tok amount) tr s.sender mi amount).writeSlot
        expectedEpochInterestSlot enx) strat (fun w => strategyMint w w.sender amount)).thisAddress.toNat k := by
      rw [hkX4.this_eq]; exact hk
    rw [underlyingsTo_frame _ _ _ k hk4 hwf ?_]
    · exact ddX4_frame amount hw htr mi enx k hk hwf hn1
    · have htk : (hopEffect ((mintSharesState (ddReceived s strat tok amount) tr s.sender mi amount).writeSlot
          expectedEpochInterestSlot enx) strat (fun w => strategyMint w w.sender amount)).readAddrSlot
          tokenAddrSlot = tok := hwX4.tok_eq
      rw [htk, hkX4.this_eq]
      simp only [DdW1, not_or] at hn1
      exact fun he => he.elim hn1.2.2.2.1.2.1 hn2

theorem depositDuringEpoch_frame {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) :
    ∀ k, ¬ OwnAlias s.thisAddress.toNat k → WfKey k → ¬ DdW s strat tok tr k →
      t.storageWords k = s.storageWords k := by
  intro k hk hwf hn
  obtain ⟨htr, -, -, -, hJ⟩ := depositDuringEpoch_success href hw hkey h
  have hne : s.thisAddress ≠ tr := by
    rcases htr with e | e
    · rw [e]; exact hw.ne_aa
    · rw [e]; exact hw.ne_bb
  rw [hJ.sw]
  exact ddState_frame amount hw hne k hk hwf hn

end ParetoCreditVault.Audit.Verity.Source.Steps
