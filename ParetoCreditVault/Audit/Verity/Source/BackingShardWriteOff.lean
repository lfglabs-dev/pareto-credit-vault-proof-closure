import ParetoCreditVault.Audit.Verity.Source.BackingShardAccounting
import ParetoCreditVault.Audit.Verity.Source.BackingShardRequest
import ParetoCreditVault.Audit.Verity.Source.Interest1Stop

/-!
Gen-2 Backing, B4 (`Pending.BackingWriteOff`). WIP.

On base 20f325cc `CdoWired` carries `aa_ne_bb`, so `Pending.BackingWriteOff` needs no
separate tranche-distinctness premise. The accounting step is still an open interface
(`BackingShardAccounting.UpdateAccountingBacking`), used as the hypothesis `hacc`.

Proof plan (open): skim keeps `BackingInv` and zeroes the cash word; `hacc` gives
`BackingInv U`; `_withdrawOps` lowers the tranche NAV by `und` (checked subtraction, so
`und ≤ nav ≤ stratBal`); the strategy burn lowers `stratBal` by the same `und` without
wrap; fees and address slots are framed. `StratBalLeSupply` is not needed: the burn is
a subtraction bounded by the saved NAV.
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingShardWriteOff
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.Invariant
open BackingDefs BackingShardAccounting

/-- Arithmetic core of B4: the NAV and the strategy balance drop by the same `und`. -/
theorem writeOff_backing_arith (navT navO feeGap bal und : Nat)
    (hle : und ≤ navT) (h : navT + navO + feeGap ≤ bal) :
    (navT - und) + navO + feeGap ≤ bal - und := by
  omega

/-- The same, with the tranche order swapped. -/
theorem writeOff_backing_arith' (navO navT feeGap bal und : Nat)
    (hle : und ≤ navT) (h : navO + navT + feeGap ≤ bal) :
    navO + (navT - und) + feeGap ≤ bal - und := by
  omega

/-- No wrap in the strategy burn: `und ≤ stratBal`. -/
theorem writeOff_burn_le (navT navO feeGap bal und : Nat)
    (hle : und ≤ navT) (h : navT + navO + feeGap ≤ bal) : und ≤ bal := by
  omega

/-- Supply-zero core: burning the whole supply converts to the whole saved NAV. -/
theorem writeOff_full_burn (supply nav : Nat) (hs : 0 < supply) :
    supply * nav / supply = nav :=
  Nat.mul_div_cancel_left nav hs

/-- `BackingInv` transfers along any step that keeps addresses, the four accounting
slots, both tranche supplies and the strategy-token balance word. -/
theorem backingInv_of_frame {s u : ContractState} (hb : BackingInv s) (hk : AddrKeep s u)
    (h222 : u.readSlot 222 = s.readSlot 222) (h223 : u.readSlot 223 = s.readSlot 223)
    (h225 : u.readSlot 225 = s.readSlot 225) (h243 : u.readSlot 243 = s.readSlot 243)
    (hsa : Price1Proof.supplyOf u (s.readAddrSlot 214) = Price1Proof.supplyOf s (s.readAddrSlot 214))
    (hsb : Price1Proof.supplyOf u (s.readAddrSlot 215) = Price1Proof.supplyOf s (s.readAddrSlot 215))
    (hst : u.storageWords (.scoped (s.readAddrSlot 213).toNat (.map 101 s.thisAddress)) =
      s.storageWords (.scoped (s.readAddrSlot 213).toNat (.map 101 s.thisAddress))) :
    BackingInv u := by
  have hadr (n : Nat) : u.readAddrSlot n = s.readAddrSlot n :=
    congrArg wordToAddress (hk.keys (.addr n) trivial)
  have h0 := hb.supplyZero
  unfold SupplyZeroImpliesNavZero at h0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hb.fees_le
    simp only [pendingMgmtFeesOf, unclaimedFeesOf, Price1.pendingManagementFeesOf,
      Price1.unclaimedFeesOf] at this ⊢
    show (u.readSlot 243).val ≤ (u.readSlot 225).val
    rw [h243, h225]; exact this
  · have := hb.backing
    simp only [navAAOf, navBBOf, stratBalOf, pendingMgmtFeesOf, unclaimedFeesOf,
      Price1.pendingManagementFeesOf, Price1.unclaimedFeesOf] at this ⊢
    show (u.readSlot 222).val + (u.readSlot 223).val + ((u.readSlot 225).val - (u.readSlot 243).val) ≤
      (u.storageWords (.scoped (u.readAddrSlot 213).toNat (.map 101 u.thisAddress))).val
    rw [h222, h223, h225, h243, hadr, hk.this_eq, hst]
    exact this
  · unfold SupplyZeroImpliesNavZero
    show ((Price1Proof.supplyOf u (u.readAddrSlot 214)).val = 0 → (u.readSlot 222).val = 0) ∧
      ((Price1Proof.supplyOf u (u.readAddrSlot 215)).val = 0 → (u.readSlot 223).val = 0)
    rw [hadr, hadr, hsa, hsb, h222, h223]
    exact h0
  · show u.readAddrSlot 228 ≠ u.thisAddress
    rw [hadr, hk.this_eq]; exact hb.feeReceiver_ne
  · show u.readAddrSlot 101 ≠ u.thisAddress
    rw [hadr, hk.this_eq]; exact hb.owner_ne

theorem backingInv_withJ {s : ContractState} e c r (hb : BackingInv s) : BackingInv (withJ s e c r) :=
  backingInv_of_frame hb (keep_withJ s e c r) rfl rfl rfl rfl rfl rfl rfl

/-- The donated-asset skim keeps `BackingInv`. -/
theorem backingInv_skimState {s : ContractState} {strat tok aa bb : Address}
    (hw : CdoWired strat tok aa bb s) (hb : BackingInv s) : BackingInv (skimState s tok) := by
  have htok : s.readAddrSlot tokenAddrSlot = tok := hw.tok_eq
  have hk : AddrKeep s (skimState s tok) := by
    have := keep_underlyingsTo s (s.readAddrSlot feeReceiverSlot)
      (s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress))) (by rw [htok]; exact natne hw.ne_tok)
    exact this
  have hp (n : Nat) : (skimState s tok).readSlot n = s.readSlot n := by
    unfold skimState
    exact underlyingsTo_frame s _ _ (.slot n) (by simp [OwnAlias]) (by simp [WfKey]) (by simp)
  have hs (tr : Address) : Price1Proof.supplyOf (skimState s tok) tr = Price1Proof.supplyOf s tr := by
    unfold Price1Proof.supplyOf
    rw [hk.this_eq]
    by_cases hne : s.thisAddress = tr
    · rw [if_pos hne, if_pos hne]; exact hp _
    · rw [if_neg hne, if_neg hne]
      unfold skimState
      exact underlyingsTo_frame s _ _ (.contractSlot tr.toNat _)
        (by simp [OwnAlias, natne (Ne.symm hne)]) (by simp [WfKey]) (by simp)
  have h213 : s.readAddrSlot 213 = strat := hw.stratTok_eq
  refine backingInv_of_frame hb hk (hp _) (hp _) (hp _) (hp _) (hs _) (hs _) ?_
  unfold skimState
  refine underlyingsTo_frame s _ _ _ (by simp [OwnAlias, h213, natne hw.ne_strat.symm])
    (by simp [WfKey, StorageKey.isPlainNonSlot]) ?_
  rw [htok, h213]
  simp [natne hw.strat_ne_tok]

end ParetoCreditVault.Audit.Verity.Source.BackingShardWriteOff
