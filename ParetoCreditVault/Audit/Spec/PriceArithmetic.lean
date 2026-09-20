import ParetoCreditVault.Audit.Spec.Units

/-!
PRICE-1 arithmetic on the independent domain (`Nat`, source units of
`Audit/Spec/Units`). These are facts about the tranche-price formula of the
pinned source (`IdleCDOCreditVault._virtualPriceAux`, L336:
`uint256(int256(_lastTrancheNAV) + _totalTrancheGain) * ONE_TRANCHE_TOKEN / trancheSupply`)
and about the checkpoint relation "saved price times supply is at most tranche
NAV times `ONE_TRANCHE_TOKEN`" (the coherent checkpoint relationship of
`audit/PROPERTIES.md`, not an exact price-times-supply equality).

This module imports only `Audit/Spec/Units`. It does not mention any
implementation body; the connection to the generated model is made by the
witnesses in `Audit/Verity/Source/Price1.lean` and by the brief
`audit/briefs/guarantee-price-1.md`. No theorem here claims PRICE-1.
-/

namespace ParetoCreditVault.Audit.Spec.PriceArithmetic
open ParetoCreditVault.Audit.Spec.Units

/-- Virtual price of a tranche with saved NAV `lastTrancheNAV`, non-negative
gain `gain` and supply `supply` (source L336, the non-loss branch). -/
def virtualPriceOfGain (lastTrancheNAV gain supply : Nat) : Nat :=
  (lastTrancheNAV + gain) * oneTrancheToken / supply

/-- Virtual price after a loss `loss ≤ lastTrancheNAV` (source L336 with a
negative `_totalTrancheGain`). -/
def virtualPriceOfLoss (lastTrancheNAV loss supply : Nat) : Nat :=
  (lastTrancheNAV - loss) * oneTrancheToken / supply

/-- The checkpoint relation between a saved price and the tranche NAV. -/
def SavedPriceCoherent (saved lastTrancheNAV supply : Nat) : Prop :=
  saved * supply ≤ lastTrancheNAV * oneTrancheToken

/-- Non-loss lemma: from a coherent checkpoint, a non-negative gain never
yields a virtual price below the saved price. -/
theorem virtualPrice_ge_saved_of_nonneg_gain
    (saved lastTrancheNAV gain supply : Nat) (hs : 0 < supply)
    (hck : SavedPriceCoherent saved lastTrancheNAV supply) :
    saved ≤ virtualPriceOfGain lastTrancheNAV gain supply := by
  unfold virtualPriceOfGain
  rw [Nat.le_div_iff_mul_le hs]
  exact Nat.le_trans hck (Nat.mul_le_mul_right oneTrancheToken (Nat.le_add_right lastTrancheNAV gain))

/-- Reduction lemma: if the saved price is the floor NAV per share of the
checkpoint and a deduction `loss` (for instance an accrued management fee)
is worth at least one price unit (`supply ≤ loss * ONE_TRANCHE_TOKEN`), the
recomputed price is strictly below the saved price. -/
theorem virtualPrice_lt_saved_of_loss
    (lastTrancheNAV loss supply : Nat) (hs : 0 < supply)
    (hloss : loss ≤ lastTrancheNAV) (hunit : supply ≤ loss * oneTrancheToken) :
    virtualPriceOfLoss lastTrancheNAV loss supply <
      lastTrancheNAV * oneTrancheToken / supply := by
  unfold virtualPriceOfLoss
  rw [Nat.div_lt_iff_lt_mul hs, Nat.sub_mul]
  have hfloor := Nat.lt_div_mul_add (a := lastTrancheNAV * oneTrancheToken) hs
  have hle : loss * oneTrancheToken ≤ lastTrancheNAV * oneTrancheToken :=
    Nat.mul_le_mul_right oneTrancheToken hloss
  generalize lastTrancheNAV * oneTrancheToken = A at hfloor hle ⊢
  generalize loss * oneTrancheToken = B at hle hunit ⊢
  generalize A / supply * supply = P at hfloor ⊢
  omega

/-- Checkpoint preservation under a mint at the saved price: minting
`amount * ONE_TRANCHE_TOKEN / saved` shares against `amount` underlyings
(source `_mintSharesAtCurrPrice`, L344-348, and `_mintShares`, L355-363)
keeps the checkpoint relation. -/
theorem savedPriceCoherent_mint
    (saved lastTrancheNAV supply amount : Nat)
    (hck : SavedPriceCoherent saved lastTrancheNAV supply) :
    SavedPriceCoherent saved (lastTrancheNAV + amount)
      (supply + amount * oneTrancheToken / saved) := by
  unfold SavedPriceCoherent at hck ⊢
  rw [Nat.mul_add, Nat.add_mul]
  exact Nat.add_le_add hck (Nat.mul_div_le (amount * oneTrancheToken) saved)

/-- Checkpoint preservation under a burn at the saved price: burning `shares`
tranche tokens and removing `shares * saved / ONE_TRANCHE_TOKEN` underlyings
(source `_withdrawOps`, L369-382, with `_trancheToUnderlyings`) keeps the
checkpoint relation. -/
theorem savedPriceCoherent_burn
    (saved lastTrancheNAV supply shares : Nat)
    (hck : SavedPriceCoherent saved lastTrancheNAV supply) :
    SavedPriceCoherent saved (lastTrancheNAV - shares * saved / oneTrancheToken)
      (supply - shares) := by
  unfold SavedPriceCoherent at hck ⊢
  rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm saved shares]
  have hq : shares * saved / oneTrancheToken * oneTrancheToken ≤ shares * saved :=
    Nat.div_mul_le_self (shares * saved) oneTrancheToken
  generalize saved * supply = X at hck ⊢
  generalize lastTrancheNAV * oneTrancheToken = N at hck ⊢
  generalize shares * saved / oneTrancheToken * oneTrancheToken = Q at hq ⊢
  generalize shares * saved = Y at hq ⊢
  omega

end ParetoCreditVault.Audit.Spec.PriceArithmetic
