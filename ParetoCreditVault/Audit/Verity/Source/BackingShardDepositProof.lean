import ParetoCreditVault.Audit.Verity.Source.BackingPending
import ParetoCreditVault.Audit.Verity.Source.BackingShardAccounting
import ParetoCreditVault.Audit.Verity.Source.BackingShardAccountingProof
import ParetoCreditVault.Audit.Verity.Source.FeeFloorShardDeposit
import ParetoCreditVault.Audit.Verity.Source.KeyringDeposit
import ParetoCreditVault.Audit.Verity.Source.BackingShardWriteOff
import ParetoCreditVault.Audit.Verity.Source.Fidelity
import ParetoCreditVault.Audit.Verity.Source.ClaimCore

/-!
A-P2 backing, shard B2 (`depositAA` / `depositBB` / `depositDuringEpoch`, base and
keyring planes): `Pending.BackingDeposit` (`backingDeposit_proved_of` conditional on
`BackingShardAccounting.UpdateAccountingBackingNe`, and unconditional
`backingDeposit_proved` via `BackingShardAccountingProof.updateAccounting_backing_ne`).

Proof shape. After the skim and the accounting step (`hacc`), the deposit tail
raises the selected tranche's saved NAV by the received underlying (checked add,
`received ≤ amount`), raises the CDO strategy-token balance by `amount` (the strategy
`_mint` checks the supply add at slot 103; with `StratBalLeSupply` the unchecked
balance add at slot 101 cannot wrap) and leaves fees, the fee receiver and the owner
unchanged. A tranche mint leaves a nonzero supply (`MIN_LIQUIDITY` is locked on the
first mint), so `SupplyZeroImpliesNavZero` survives.

Preservation of the premise. `DeployState.strategy` (`TokenConsistency … 101 103`)
implies `StratBalLeSupply`; folding the premise into `BackingInv` would need every
shard to preserve it, which external strategy-token transfers, burns and direct
mints break (see `deployState_of_parkedKeep`, InvariantDeploymentBase).
-/

namespace ParetoCreditVault.Audit.Verity.Source.BackingShardDepositProof
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open BackingDefs BackingShardAccounting BackingShardWriteOff

/-- Arithmetic core: the deposit effect on the `BackingInv` observations. -/
theorem backingInv_of_effect {u t : ContractState} (hb : BackingInv u) (amt : Nat)
    (hthis : t.thisAddress = u.thisAddress)
    (huf : unclaimedFeesOf t = unclaimedFeesOf u) (hpm : pendingMgmtFeesOf t = pendingMgmtFeesOf u)
    (hnav : navAAOf t + navBBOf t ≤ navAAOf u + navBBOf u + amt)
    (hsb : stratBalOf t = stratBalOf u + amt)
    (hsz : SupplyZeroImpliesNavZero t)
    (hfr : t.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot =
      u.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot)
    (how : t.readAddrSlot IdleCDOEpochVariant._owner.slot =
      u.readAddrSlot IdleCDOEpochVariant._owner.slot) :
    BackingInv t := by
  have h1 := hb.fees_le
  have h2 := hb.backing
  refine ⟨?_, ?_, hsz, ?_, ?_⟩
  · rw [hpm, huf]; exact h1
  · rw [huf, hpm, hsb]; omega
  · rw [hfr, hthis]; exact hb.feeReceiver_ne
  · rw [how, hthis]; exact hb.owner_ne

/-- No-wrap of the strategy balance add under the checked supply add. -/
theorem stratBal_add_noWrap {bal sup amount : Uint256} (hle : bal.val ≤ sup.val)
    (hm : sup.val + amount.val < Core.Uint256.modulus) :
    (EVM.Uint256.add bal amount).val = bal.val + amount.val :=
  Core.Uint256.addNoWrap (by omega)

open ParetoCreditVault.Audit.Verity.Source.Strategy in
open ParetoCreditVault.Audit.Verity.Source.Steps in
open ParetoCreditVault.Audit.Verity.Source.Invariant in
/-- The strategy `deposit` checks the strategy-token supply add (slot 103). -/
theorem strategy_deposit_mint_checked {ctx : Contracts.ExecutableCallContext}
    {amount : Uint256} {u t : ContractState} {v : Uint256}
    (hUT : u.thisAddress ≠ u.readAddrSlot 204) (hpos : amount > 0)
    (h : IdleCreditVault.deposit ctx amount u = .success v t) :
    ((hopEffect u (u.readAddrSlot 204) (fun w =>
      erc20TransferFromState w u.sender u.thisAddress amount)).readSlot 103).val + amount.val
      < Core.Uint256.modulus := by
  unfold IdleCreditVault.deposit at h
  peel _x s1 hown
  obtain ⟨hs1, hsend⟩ := request_onlyCDO_state hown
  obtain rfl := hs1.symm
  peel snd s2 hsender
  obtain ⟨rfl, hs2⟩ := msgSender_inv hsender
  obtain rfl := hs2.symm
  clear hown hsender
  dsimp only at h
  rw [if_pos hpos] at h
  peel ut s3 hut
  obtain ⟨hut', hs3⟩ := getStorageAddr_inv hut
  obtain rfl := hs3.symm
  subst hut'
  peel self s4 hself
  obtain ⟨rfl, hs4⟩ := contractAddress_inv hself
  obtain rfl := hs4.symm
  peel _y s5 hstf
  unfold IdleCreditVault._safeTransferFrom at hstf
  rw [bindM_success] at hstf
  obtain ⟨ok, s6, hhop, hreq⟩ := hstf
  obtain ⟨-, rfl⟩ := require_inv hreq
  have hJ := hopCall_effect hUT (fun u t w hb => (erc20_transferFrom_success hb).2) hhop
  obtain ⟨e1, c1, r1, rfl⟩ := hJ.exists'
  peel _z s7 hmint
  simpa using strategy_mint_checked hmint

open ParetoCreditVault.Audit.Verity.Source.Steps in
theorem jrnl_symm {X t : ContractState} (h : Jrnl X t) : Jrnl t X := by
  obtain ⟨e, c, r, rfl⟩ := h.exists'
  rfl

open ParetoCreditVault.Audit.Verity.Source.Steps in
/-- The epoch accounting step after the skim (and any journal-only guard): with `hacc`, the
epoch prelude keeps `BackingInv` and `StratBalLeSupply`. -/
theorem prelude_step (hacc : UpdateAccountingBackingNe) {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {s out : ContractState} {e : List Event} {c : List ExternalCall}
    {r : List Nat} {flag : Bool}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (hb : BackingInv s) (hsl : Pending.StratBalLeSupply s)
    (h : IdleCDOEpochVariant._updateAccounting ctx (withJ (skimState s tok) e c r) = .success flag out) :
    Jrnl (epochPrelude s strat tok) out ∧ BackingInv (epochPrelude s strat tok) ∧
      Pending.StratBalLeSupply (epochPrelude s strat tok) := by
  have hAB : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat := fun e =>
    hw.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hw.tok_eq)))
  have hkS : AddrKeep s (withJ (skimState s tok) e c r) :=
    (keep_underlyingsTo s _ _ hAB).trans (keep_withJ _ e c r)
  have hwS := hw.of_keep hkS
  have hrefS := href_of_keep href hkS
  have hBS : BackingInv (withJ (skimState s tok) e c r) :=
    backingInv_withJ e c r (backingInv_skimState hw hb)
  have hcash : (withJ (skimState s tok) e c r).storageWords
      (.scoped tok.toNat (.map 0 (withJ (skimState s tok) e c r).thisAddress)) = 0 := by
    rw [hkS.this_eq]; exact Pending.skim_cash_word hw hb
  obtain ⟨hBU, -, -, -⟩ := hacc hrefS hwS hwS.aa_ne_bb hBS hcash h
  obtain ⟨-, -, hJu⟩ := epochUpdateAccounting_success hrefS hwS.ne_strat hwS.ne_tok
    hwS.strat_ne_tok hwS.stratTok_eq hwS.tok_eq h
  rw [updateAccountingState_withJ sdEpoch sdEpoch_withJ] at hJu
  have hJ : Jrnl (epochPrelude s strat tok) out := hJu.of_withJ
  refine ⟨hJ, backingInv_of_jrnl hBU (jrnl_symm hJ), ?_⟩
  have hkU := epochPrelude_keep hw
  have hadr (n : Nat) : (epochPrelude s strat tok).readAddrSlot n = s.readAddrSlot n :=
    congrArg wordToAddress (hkU.keys (.addr n) trivial)
  have h213 : s.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strat := hw.stratTok_eq
  have hs := hsl
  unfold Pending.StratBalLeSupply stratBalOf at hs ⊢
  rw [hadr, hkU.this_eq, h213]
  rw [h213] at hs
  rw [prelude_frame hw _ (by simp only [OwnAlias]; exact natne hw.ne_strat.symm)
      (by simp [WfKey, StorageKey.isPlainNonSlot]) (by simp [AccW]) (by simp [SkimW]),
    prelude_frame hw (.contractSlot strat.toNat 103) (by simp only [OwnAlias]; exact natne hw.ne_strat.symm)
      trivial (by simp [AccW]) (by simp [SkimW])]
  exact hs

/-! ### Received underlying and minted supply -/

theorem received_le (pre post n : Uint256) (h : post = EVM.Uint256.add pre n ∨ post = pre) :
    (EVM.Uint256.sub post pre).val ≤ n.val := by
  rcases h with rfl | rfl
  · have e : EVM.Uint256.sub (EVM.Uint256.add pre n) pre = n := by
      change (pre + n) - pre = n
      rw [Core.Uint256.add_comm, Core.Uint256.sub_add_cancel]
    rw [e]
  · have e : EVM.Uint256.sub post post = 0 := by
      change post - post = 0
      exact Core.Uint256.sub_self _
    rw [e]
    exact Nat.zero_le _

open ParetoCreditVault.Audit.Verity.Source.Steps in
theorem erc20TransferFrom_dst (e : ContractState) (src dst : Address) (n : Uint256) :
    (erc20TransferFromState e src dst n).storageWords (.map 0 dst) =
      EVM.Uint256.add (if dst = src then EVM.Uint256.sub (e.storageWords (.map 0 src)) n
        else e.storageWords (.map 0 dst)) n := by
  unfold erc20TransferFromState erc20Move
  dsimp only
  split <;> by_cases hd : dst = src <;>
    simp [mapState, ContractState.writeMap, ContractState.writeMap2, ContractState.readMap,
      ContractState.storageMap, hd]

open ParetoCreditVault.Audit.Verity.Source.Steps in
/-- The underlying credited by `_transferUnderlyingsFrom` is at most the requested amount
(it is `amount`, or `0` for a self-transfer or a zero amount). -/
theorem depositReceived_le {strat tok aa bb : Address} {u : ContractState}
    (hw : CdoWired strat tok aa bb u) (sender : Address) (amount : Uint256) :
    (depositReceived u tok sender amount).val ≤ amount.val := by
  have htk : u.readAddrSlot tokenAddrSlot = tok := hw.tok_eq
  unfold depositReceived underlyingsFromState
  split
  · exact received_le _ _ _ (Or.inr rfl)
  · rw [htk, hopEffect_sw_val _ _ _ _ (fun _ => rfl)]
    have hT : toInner u.thisAddress.toNat tok.toNat (.scoped tok.toNat (.map 0 u.thisAddress)) =
        .map 0 u.thisAddress := if_pos rfl
    rw [hT, erc20TransferFrom_dst]
    have hE : ∀ x : Address, (u.enterHop u.thisAddress tok).storageWords (.map 0 x) =
        u.storageWords (.scoped tok.toNat (.map 0 x)) :=
      fun x => ClaimCore.enterHop_plainNonSlot _ _ _ (.map 0 x) rfl
    simp only [hE]
    apply received_le
    by_cases hs : u.thisAddress = sender
    · right
      rw [if_pos hs, ← hs]
      exact Core.Uint256.sub_add_cancel_left _ _
    · left
      rw [if_neg hs]

/-- A successful tranche `mint` leaves a positive `_totalSupply`: on the first mint the
`MIN_LIQUIDITY` lock needs `amount ≥ 1000` (`subPanic`), otherwise the supply was positive. -/
theorem tranche_mint_pos (a : Address) (n : Uint256) (s s' : ContractState)
    (h : Tokens.IdleCDOTranche.mint a n s = ContractResult.success () s') :
    0 < (s'.readSlot 2).val := by
  unfold Tokens.IdleCDOTranche.mint at h
  rw [Fidelity.bindM_success] at h
  obtain ⟨_, s1, h1, h⟩ := h
  simp only [Verity.msgSender, ContractResult.success.injEq] at h1
  obtain ⟨-, rfl⟩ := h1
  rw [Fidelity.bindM_success] at h
  obtain ⟨_, s2, h2, h⟩ := h
  simp only [getStorageAddr, ContractResult.success.injEq] at h2
  obtain ⟨-, rfl⟩ := h2
  rw [Fidelity.bindM_success] at h
  obtain ⟨_, s3, h3, h⟩ := h
  obtain ⟨rfl, -⟩ := Fidelity.require_inv h3
  rw [Fidelity.bindM_success] at h
  obtain ⟨sup, s4, h4, h⟩ := h
  simp only [getStorage, ContractResult.success.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  dsimp only at h
  split at h
  · rw [Fidelity.bindM_success] at h
    obtain ⟨_, t1, m1, h⟩ := h
    obtain ⟨e1, -⟩ := Fidelity.tranche_mint_internal _ _ _ _ m1
    rw [Fidelity.bindM_success] at h
    obtain ⟨rest, t2, m2, h⟩ := h
    rw [show Verity.Stdlib.Math.subPanic n _ = Verity.Stdlib.Math.requireSomeUint _ _ from rfl,
      Fidelity.requireSomeUint_success] at m2
    obtain ⟨m2, rfl⟩ := m2
    rw [Fidelity.bindM_success] at h
    obtain ⟨_, t3, m3, h⟩ := h
    rw [Fidelity.pure_success] at m3
    obtain ⟨-, rfl⟩ := m3
    obtain ⟨e2, -⟩ := Fidelity.tranche_mint_internal _ _ _ _ h
    have hmin : (Tokens.IdleCDOTranche.MIN_LIQUIDITY : Verity.Core.Uint256).val = 1000 := rfl
    rw [hmin] at e1
    omega
  · rename_i hz
    rw [Fidelity.bindM_success] at h
    obtain ⟨_, t3, m3, h⟩ := h
    rw [Fidelity.pure_success] at m3
    obtain ⟨-, rfl⟩ := m3
    obtain ⟨e, -⟩ := Fidelity.tranche_mint_internal _ _ _ _ h
    have hne0 : ∀ x : Uint256, ¬ (x == 0) = true → x.val ≠ 0 := by
      intro x hx h0
      apply hx
      have : x = 0 := Verity.Core.Uint256.ext h0
      subst this
      rfl
    have hz0 := hne0 _ hz
    simp only [show Tokens.IdleCDOTranche._totalSupply.slot = 2 from rfl] at hz0
    omega

theorem trancheMint_pos (ctx : Contracts.ExecutableCallContext) (t rcpt : Address)
    (n : Uint256) (s s' : ContractState) (hne : s.thisAddress ≠ t)
    (h : IdleCDOCreditVault._trancheMint ctx t rcpt n s = ContractResult.success () s') :
    0 < (s'.storageWords (.contractSlot t.toNat 2)).val := by
  unfold IdleCDOCreditVault._trancheMint at h
  rw [Contract.hopCall_of_ne _ _ _ hne] at h
  split at h
  · rename_i r hr
    simp only [ContractResult.success.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rw [ContractState.exitHop_contractSlot_callee]
    exact tranche_mint_pos _ _ _ _ hr
  · exact absurd h (by simp)

theorem mintShares_pos (ctx : Contracts.ExecutableCallContext) (t rcpt : Address)
    (n und : Uint256) (s s' : ContractState) (hne : s.thisAddress ≠ t)
    (h : IdleCDOEpochVariant._mintShares ctx t rcpt n und s = ContractResult.success () s') :
    0 < (s'.storageWords (.contractSlot t.toNat 2)).val := by
  unfold IdleCDOEpochVariant._mintShares at h
  rw [Fidelity.bindM_success] at h
  obtain ⟨_, s1, h1, h⟩ := h
  rw [Fidelity.epoch_trancheMint_eq] at h1
  have e1 := trancheMint_pos ctx t rcpt n s s1 hne h1
  have key : ∀ a, s'.storageWords (.contractSlot a 2) = s1.storageWords (.contractSlot a 2) := by
    intro a
    rw [Fidelity.bindM_success] at h
    obtain ⟨A, s2, h2, h⟩ := h
    obtain ⟨-, rfl⟩ := Fidelity.getStorageAddr_inv h2
    split at h <;>
    · rw [Fidelity.bindM_success] at h
      obtain ⟨nav, s3, h3, h⟩ := h
      obtain ⟨-, rfl⟩ := Fidelity.getStorage_inv h3
      rw [Fidelity.bindM_success] at h
      obtain ⟨nx, s4, h4, h⟩ := h
      rw [Fidelity.addU_success] at h4
      obtain ⟨-, rfl⟩ := h4
      rw [Fidelity.setStorage_inv h, Fidelity.writeSlot_contractSlot]
  rw [key]
  exact e1

/-- A successful `_mintSharesAtCurrPrice` leaves the tranche supply positive. -/
theorem mintSharesAtCurrPrice_pos (ctx : Contracts.ExecutableCallContext)
    (amt : Uint256) (rcpt t : Address) (s s' : ContractState)
    (minted : Uint256) (hne : s.thisAddress ≠ t)
    (h : IdleCDOEpochVariant._mintSharesAtCurrPrice ctx amt rcpt t s =
      ContractResult.success minted s') :
    0 < (s'.storageWords (.contractSlot t.toNat 2)).val := by
  unfold IdleCDOEpochVariant._mintSharesAtCurrPrice at h
  rw [Fidelity.bindM_success] at h
  obtain ⟨p, s1, h1, h⟩ := h
  have hs1 : s1.storageWords = s.storageWords ∧ s1.thisAddress = s.thisAddress := by
    rw [Fidelity.epoch_trancheSupply_is_hopCallView, Fidelity.bindM_success] at h1
    obtain ⟨w, q, hq, hp⟩ := h1
    obtain ⟨-, rfl⟩ := Fidelity.pure_success.mp hp
    exact Fidelity.hopCallView_storage _ _ _ _ _ hq
  have finish : ∀ m q, q.storageWords = s.storageWords → q.thisAddress = s.thisAddress →
      (do let _ ← IdleCDOEpochVariant._mintShares ctx t rcpt m amt; Pure.pure m) q =
        ContractResult.success minted s' →
      0 < (s'.storageWords (.contractSlot t.toNat 2)).val := by
    intro m q _ ha hr
    rw [Fidelity.bindM_success] at hr
    obtain ⟨_, r, hm, hr⟩ := hr
    obtain ⟨rfl, rfl⟩ := Fidelity.pure_success.mp hr
    exact mintShares_pos ctx t rcpt m amt q r (by rw [ha]; exact hne) hm
  split at h
  · rw [Fidelity.bindM_success] at h
    obtain ⟨one, s2, h2, h⟩ := h
    obtain ⟨-, eq2⟩ := Fidelity.getStorage_inv h2
    subst s2
    rw [Fidelity.bindM_success] at h
    obtain ⟨sc, s3, h3, h⟩ := h
    obtain ⟨-, eq3⟩ := Fidelity.mulU_success.mp h3
    subst s3
    rw [Fidelity.bindM_success] at h
    obtain ⟨m, s4, h4, h⟩ := h
    obtain ⟨-, eq4⟩ := Fidelity.divU_success.mp h4
    subst s4
    dsimp only at h
    exact finish m s1 hs1.1 hs1.2 h
  · rw [Fidelity.bindM_success] at h
    obtain ⟨nav, s2, h2, h⟩ := h
    unfold IdleCDOEpochVariant._lastSavedNAV at h2
    rw [Fidelity.bindM_success] at h2
    obtain ⟨a, q, hq, h2⟩ := h2
    obtain ⟨-, eqq⟩ := Fidelity.getStorageAddr_inv hq
    subst q
    have hs2 : s2 = s1 := by
      split at h2 <;> obtain ⟨_, r, hr, h2⟩ := Fidelity.bindM_success.mp h2 <;>
        obtain ⟨-, rfl⟩ := Fidelity.getStorage_inv hr <;> exact (Fidelity.pure_success.mp h2).2.symm
    subst s2
    rw [Fidelity.bindM_success] at h
    obtain ⟨sc, s3, h3, h⟩ := h
    obtain ⟨-, eq3⟩ := Fidelity.mulU_success.mp h3
    subst s3
    rw [Fidelity.bindM_success] at h
    obtain ⟨m, s4, h4, h⟩ := h
    obtain ⟨-, eq4⟩ := Fidelity.divU_success.mp h4
    subst s4
    dsimp only at h
    exact finish m s1 hs1.1 hs1.2 h

/-! ### Base `depositCore` tail -/

open ParetoCreditVault.Audit.Verity.Source.Steps in
theorem sds_bal (E : ContractState) (amount : Uint256)
    (hAB : E.thisAddress.toNat ≠ (E.readAddrSlot 204).toNat) (a : Address) (ha : a = E.sender) :
    (strategyDepositState E amount).storageWords (.map 101 a) =
      if amount > 0 then EVM.Uint256.add (E.storageWords (.map 101 a)) amount
      else E.storageWords (.map 101 a) := by
  subst ha
  have hhop : (hopEffect E (E.readAddrSlot 204) (fun w =>
      erc20TransferFromState w E.sender E.thisAddress amount)).storageWords (.map 101 E.sender) =
      E.storageWords (.map 101 E.sender) := by
    unfold hopEffect
    simp only [withJ_storageWords]
    exact ClaimCore.exitHop_plainNonSlot E _ _ _ hAB (erc20TransferFromState_ownWorld _ _ _ _) _ rfl
  unfold strategyDepositState
  dsimp only
  by_cases hp : amount > 0
  · simp only [if_pos hp]
    split <;>
    · simp only [ContractState.storageWords_writeSlot, strategyMint, mapState,
        ContractState.storageWords_writeMap, ContractState.readMap, ContractState.storageMap]
      simp [hhop]
  · simp only [if_neg hp]
    split <;> simp [ContractState.storageWords_writeSlot]

open ParetoCreditVault.Audit.Verity.Source.Steps in
theorem hop_stratBal (W : ContractState) (strat tok : Address) (amount : Uint256)
    (htokW : wordToAddress (W.storageWords (.scoped strat.toNat (.addr 204))) = tok)
    (hst : strat ≠ tok) :
    (hopEffect W strat (fun w => strategyDepositState w amount)).storageWords
        (.scoped strat.toNat (.map 101 W.thisAddress)) =
      if amount > 0 then
        EVM.Uint256.add (W.storageWords (.scoped strat.toNat (.map 101 W.thisAddress))) amount
      else W.storageWords (.scoped strat.toNat (.map 101 W.thisAddress)) := by
  rw [hopEffect_sw_val _ _ _ _ (by intro _; rfl)]
  simp only [toInner, if_pos rfl, if_true]
  have hE : (W.enterHop W.thisAddress strat).storageWords (.map 101 W.thisAddress) =
      W.storageWords (.scoped strat.toNat (.map 101 W.thisAddress)) :=
    ClaimCore.enterHop_plainNonSlot _ _ _ _ rfl
  have hA : (W.enterHop W.thisAddress strat).readAddrSlot 204 = tok := by
    unfold ContractState.readAddrSlot ContractState.storageAddr
    rw [ClaimCore.enterHop_plainNonSlot _ _ _ _ rfl]
    exact htokW
  have hAB : (W.enterHop W.thisAddress strat).thisAddress.toNat ≠
      ((W.enterHop W.thisAddress strat).readAddrSlot 204).toNat := by
    rw [hA]; exact natne hst
  rw [sds_bal _ _ hAB W.thisAddress rfl, hE]

theorem add_val_le (a b : Uint256) : (EVM.Uint256.add a b).val ≤ a.val + b.val := by
  change (Core.Uint256.ofNat (a.val + b.val)).val ≤ _
  rw [Core.Uint256.val_ofNat]
  exact Nat.mod_le _ _

open ParetoCreditVault.Audit.Verity.Source.Steps in
/-- `depositCore` up to (not including) the strategy hop. -/
theorem depositCore_pre_keep {strat tok aa bb tr : Address} {u : ContractState} (amount : Uint256)
    (hwu : CdoWired strat tok aa bb u) (htr : u.thisAddress ≠ tr) :
    AddrKeep u (updateSplitState (depMinted u strat tok tr amount)
      (aaRatioInstant (depMinted u strat tok tr amount))) := by
  have htk : u.readAddrSlot tokenAddrSlot = tok := hwu.tok_eq
  have hAB : u.thisAddress.toNat ≠ (u.readAddrSlot tokenAddrSlot).toNat := by
    rw [htk]; exact natne hwu.ne_tok
  have hku1 := keep_underlyingsFrom u u.sender u.thisAddress amount hAB
  have htrn : (underlyingsFromState u u.sender u.thisAddress amount).thisAddress.toNat ≠ tr.toNat := by
    rw [hku1.this_eq]; exact natne htr
  have hku2 := keep_mintAtPrice (underlyingsFromState u u.sender u.thisAddress amount)
    (depositReceived u tok u.sender amount) u.sender tr htrn
  exact (hku1.trans hku2).trans (keep_updateSplit (depMinted u strat tok tr amount)
    (aaRatioInstant (depMinted u strat tok tr amount)))

open ParetoCreditVault.Audit.Verity.Source.Steps in
/-- Strategy-world keys of the strategy contract survive the pre-hop part of `depositCore`. -/
theorem depositCore_pre_strat {strat tok aa bb tr : Address} {u : ContractState} (amount : Uint256)
    (hwu : CdoWired strat tok aa bb u) (htr : u.thisAddress ≠ tr) (htrS : tr ≠ strat)
    (k : StorageKey) (hk : k = .contractSlot strat.toNat 103 ∨ k = .scoped strat.toNat (.map 101 u.thisAddress)) :
    (updateSplitState (depMinted u strat tok tr amount)
      (aaRatioInstant (depMinted u strat tok tr amount))).storageWords k = u.storageWords k := by
  have htk : u.readAddrSlot tokenAddrSlot = tok := hwu.tok_eq
  have hAB : u.thisAddress.toNat ≠ (u.readAddrSlot tokenAddrSlot).toNat := by
    rw [htk]; exact natne hwu.ne_tok
  have hku1 := keep_underlyingsFrom u u.sender u.thisAddress amount hAB
  have hnS : strat.toNat ≠ u.thisAddress.toNat := natne hwu.ne_strat.symm
  have hnT : strat.toNat ≠ tok.toNat := natne hwu.strat_ne_tok
  have hnR : strat.toNat ≠ tr.toNat := natne htrS.symm
  have hko : ¬ OwnAlias u.thisAddress.toNat k := by
    rcases hk with rfl | rfl <;> simp only [OwnAlias] <;> exact hnS
  have hwf : WfKey k := by
    rcases hk with rfl | rfl <;> simp [WfKey, StorageKey.isPlainNonSlot]
  rw [updateSplit_frame _ _ k (by rcases hk with rfl | rfl <;> simp)]
  unfold depMinted mintAtPriceState
  rw [mintShares_frame _ _ _ _ _ k (by rw [hku1.this_eq]; exact hko) hwf (by
    rcases hk with rfl | rfl <;> simp [hnR, lastNAVAASlot, lastNAVBBSlot])]
  refine underlyingsFrom_frame u _ _ _ k hko hwf ?_
  rw [htk]
  rcases hk with rfl | rfl <;> simp [hnT]

open ParetoCreditVault.Audit.Verity.Source.Steps in
theorem depositCore_stratBal {strat tok aa bb tr : Address} {u : ContractState} (amount : Uint256)
    (hwu : CdoWired strat tok aa bb u) (htr : u.thisAddress ≠ tr) (htrS : tr ≠ strat) :
    (depositCore u strat tok tr u.sender amount).storageWords (.scoped strat.toNat (.map 101 u.thisAddress)) =
      if amount > 0 then
        EVM.Uint256.add (u.storageWords (.scoped strat.toNat (.map 101 u.thisAddress))) amount
      else u.storageWords (.scoped strat.toNat (.map 101 u.thisAddress)) := by
  have hk3 := depositCore_pre_keep amount hwu htr
  have hw3 := hwu.of_keep hk3
  have h := hop_stratBal (updateSplitState (depMinted u strat tok tr amount)
      (aaRatioInstant (depMinted u strat tok tr amount))) strat tok amount hw3.strat_tok hwu.strat_ne_tok
  rw [hk3.this_eq, depositCore_pre_strat amount hwu htr htrS _ (.inr rfl)] at h
  rw [depositCore_eq_tail, h]

set_option maxHeartbeats 4000000 in
open ParetoCreditVault.Audit.Verity.Source.Steps in
/-- `BackingInv` through the base deposit tail, given the two execution facts: the checked
strategy supply add and the positive post-mint tranche supply. -/
theorem backingInv_depositCore {strat tok aa bb tr : Address} {u : ContractState} {amount : Uint256}
    (hb : BackingInv u) (hsl : Pending.StratBalLeSupply u) (hwu : CdoWired strat tok aa bb u)
    (htr : tr = aa ∨ tr = bb) (htrS : tr ≠ strat)
    (hbound : amount > 0 → (u.storageWords (.contractSlot strat.toNat 103)).val + amount.val <
      Core.Uint256.modulus)
    (hpos : 0 < ((depositCore u strat tok tr u.sender amount).storageWords
      (.contractSlot tr.toNat 2)).val) :
    BackingInv (depositCore u strat tok tr u.sender amount) := by
  have hne : u.thisAddress ≠ tr := by
    rcases htr with rfl | rfl
    · exact hwu.ne_aa
    · exact hwu.ne_bb
  have hk := Invariant.depositCore_keep amount hwu hne
  have hadr (n : Nat) : (depositCore u strat tok tr u.sender amount).readAddrSlot n = u.readAddrSlot n :=
    congrArg wordToAddress (hk.keys (.addr n) trivial)
  have hslot (n : Nat) (hn : ¬ DepositCoreW u strat tok tr (.slot n)) :
      (depositCore u strat tok tr u.sender amount).readSlot n = u.readSlot n :=
    depositCore_relU amount hwu hne (.slot n) (by simp [OwnAlias]) (by simp [WfKey]) hn
  have h213 : u.readAddrSlot 213 = strat := hwu.stratTok_eq
  have h214 : u.readAddrSlot 214 = aa := hwu.aa_eq
  have h215 : u.readAddrSlot 215 = bb := hwu.bb_eq
  have hrec := depositReceived_le hwu u.sender amount
  refine backingInv_of_effect hb amount.val hk.this_eq ?_ ?_ ?_ ?_ ?_ (hadr _) (hadr _)
  · show ((depositCore u strat tok tr u.sender amount).readSlot 225).val = (u.readSlot 225).val
    rw [hslot 225 (by simp [DepositCoreW]; decide)]
  · show ((depositCore u strat tok tr u.sender amount).readSlot 243).val = (u.readSlot 243).val
    rw [hslot 243 (by simp [DepositCoreW]; decide)]
  · show ((depositCore u strat tok tr u.sender amount).readSlot lastNAVAASlot).val +
        ((depositCore u strat tok tr u.sender amount).readSlot lastNAVBBSlot).val ≤
      (u.readSlot lastNAVAASlot).val + (u.readSlot lastNAVBBSlot).val + amount.val
    rw [depositCore_lastNAVAA amount hwu hne, depositCore_lastNAVBB amount hwu hne]
    split
    · have := add_val_le (u.readSlot lastNAVAASlot) (depositReceived u tok u.sender amount)
      omega
    · have := add_val_le (u.readSlot lastNAVBBSlot) (depositReceived u tok u.sender amount)
      omega
  · show ((depositCore u strat tok tr u.sender amount).storageWords
        (.scoped ((depositCore u strat tok tr u.sender amount).readAddrSlot 213).toNat
          (.map 101 (depositCore u strat tok tr u.sender amount).thisAddress))).val =
      (u.storageWords (.scoped (u.readAddrSlot 213).toNat (.map 101 u.thisAddress))).val + amount.val
    rw [hadr, hk.this_eq, h213, depositCore_stratBal amount hwu hne htrS]
    split
    · rename_i hp
      have hs := hsl
      unfold Pending.StratBalLeSupply stratBalOf at hs
      change (u.storageWords (.scoped (u.readAddrSlot 213).toNat (.map 101 u.thisAddress))).val ≤
        (u.storageWords (.contractSlot (u.readAddrSlot 213).toNat 103)).val at hs
      rw [h213] at hs
      exact stratBal_add_noWrap hs (hbound hp)
    · rename_i hp
      have : amount.val = 0 := by
        simp only [gt_iff_lt, Core.Uint256.lt_def] at hp
        exact Nat.eq_zero_of_not_pos (by simpa using hp)
      omega
  · have h0 := hb.supplyZero
    unfold SupplyZeroImpliesNavZero at h0 ⊢
    have hsup (X : Address) (hX : u.thisAddress ≠ X) (hXt : X ≠ tr) :
        Price1Proof.supplyOf (depositCore u strat tok tr u.sender amount) X = Price1Proof.supplyOf u X := by
      unfold Price1Proof.supplyOf
      rw [hk.this_eq, if_neg hX, if_neg hX]
      refine depositCore_relU amount hwu hne _ (by simp only [OwnAlias]; exact natne hX.symm)
        (by simp [WfKey]) ?_
      have h2 : Tokens.IdleCDOTranche._totalSupply.slot = 2 := rfl
      simp [DepositCoreW, natne hXt, h2]
    have hsupT : Price1Proof.supplyOf (depositCore u strat tok tr u.sender amount) tr =
        (depositCore u strat tok tr u.sender amount).storageWords (.contractSlot tr.toNat 2) := by
      unfold Price1Proof.supplyOf
      rw [hk.this_eq, if_neg hne]
      rfl
    show ((Price1Proof.supplyOf (depositCore u strat tok tr u.sender amount)
        ((depositCore u strat tok tr u.sender amount).readAddrSlot 214)).val = 0 →
        ((depositCore u strat tok tr u.sender amount).readSlot lastNAVAASlot).val = 0) ∧
      ((Price1Proof.supplyOf (depositCore u strat tok tr u.sender amount)
        ((depositCore u strat tok tr u.sender amount).readAddrSlot 215)).val = 0 →
        ((depositCore u strat tok tr u.sender amount).readSlot lastNAVBBSlot).val = 0)
    change ((Price1Proof.supplyOf u (u.readAddrSlot 214)).val = 0 → (u.readSlot lastNAVAASlot).val = 0) ∧
      ((Price1Proof.supplyOf u (u.readAddrSlot 215)).val = 0 → (u.readSlot lastNAVBBSlot).val = 0) at h0
    rw [hadr, hadr, h214, h215, depositCore_lastNAVAA amount hwu hne, depositCore_lastNAVBB amount hwu hne]
    rw [h214, h215] at h0
    have haT : aaTrancheSlot = 214 := rfl
    rw [haT, h214]
    rcases htr with rfl | rfl
    · have hab : tr ≠ bb := hwu.aa_ne_bb
      refine ⟨fun hz => ?_, fun hz => ?_⟩
      · rw [hsupT] at hz; omega
      · rw [if_pos (beq_self_eq_true _)]
        rw [hsup bb hwu.ne_bb hab.symm] at hz
        exact h0.2 hz
    · have hab : aa ≠ tr := hwu.aa_ne_bb
      refine ⟨fun hz => ?_, fun hz => ?_⟩
      · rw [if_neg (by simpa using hab.symm)]
        rw [hsup aa hwu.ne_aa hab] at hz
        exact h0.1 hz
      · rw [hsupT] at hz; omega

/-! ### Execution facts of the deposit tail and the base entry points -/

open ParetoCreditVault.Audit.Verity.Source.Steps in
theorem strategyDeposit_bound {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {X t : ContractState} {v amount : Uint256} (hw : CdoWired strat tok aa bb X) (hp : amount > 0)
    (h : IdleCDOCreditVault._strategyDeposit ctx strat amount X = .success v t) :
    (X.storageWords (.contractSlot strat.toNat 103)).val + amount.val < Core.Uint256.modulus := by
  unfold IdleCDOCreditVault._strategyDeposit at h
  rw [bindM_success] at h
  obtain ⟨m, sm, hm, -⟩ := h
  obtain ⟨t0, ht0, -⟩ := (hopCall_success hw.ne_strat).mp hm
  have hUT : (X.enterHop X.thisAddress strat).thisAddress ≠
      (X.enterHop X.thisAddress strat).readAddrSlot 204 := by
    show strat ≠ wordToAddress (X.storageWords (.scoped strat.toNat (.addr 204)))
    rw [hw.strat_tok]; exact hw.strat_ne_tok
  have hc := strategy_deposit_mint_checked hUT hp ht0
  rw [hopEffect_readSlot (natne hUT) (erc20TransferFromState_ownWorld _ _ _ _), readSlot_eq_sw,
    ClaimCore.enterHop_slot] at hc
  exact hc

set_option maxHeartbeats 4000000 in
open ParetoCreditVault.Audit.Verity.Source.Steps in
/-- The two execution facts of the epoch deposit tail consumed by `backingInv_depositCore`. -/
theorem epochDepositTail_facts {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amount : Uint256} {u t : ContractState} {v : Uint256} {tk snd : Address}
    (href : RefinesPareto ctx u.thisAddress strat tok) (hw : CdoWired strat tok aa bb u)
    (htr : u.thisAddress ≠ tr) (htrS : tr ≠ strat) (hsnd : snd = u.sender)
    (htk : tk = u.readAddrSlot IdleCDOEpochVariant.token.slot)
    (h : (do
      let _preBal ← IdleCDOEpochVariant._contractTokenBalance ctx tk
      let self ← contractAddress
      IdleCDOEpochVariant._transferUnderlyingsFrom ctx snd self amount
      let _postBal ← IdleCDOEpochVariant._contractTokenBalance ctx tk
      let received ← Stdlib.Math.subPanic _postBal _preBal
      let _minted ← IdleCDOEpochVariant._mintSharesAtCurrPrice ctx received snd tr
      let ratio ← IdleCDOEpochVariant._getAARatio ctx true
      IdleCDOEpochVariant._updateSplitRatio ratio
      let _strategy ← getStorageAddr IdleCDOEpochVariant.strategy
      let _ ← IdleCDOEpochVariant._strategyDeposit ctx _strategy amount
      Pure.pure _minted : Contract Uint256) u = .success v t) :
    (amount > 0 → (u.storageWords (.contractSlot strat.toNat 103)).val + amount.val <
      Core.Uint256.modulus) ∧
    0 < ((depositCore u strat tok tr u.sender amount).storageWords (.contractSlot tr.toNat 2)).val := by
  have e1 : tk = tok := htk.trans hw.tok_eq
  obtain rfl := e1.symm
  subst hsnd
  peel pre s2 hpre
  obtain ⟨hprev, c1, r1, rfl⟩ := accounting_tokenBalance_value href hw.ne_tok hpre
  peel slf s4 hslf
  obtain ⟨rfl, hs4⟩ := contractAddress_inv hslf
  obtain rfl := hs4.symm
  peel _t s5 htf
  have hJ1 := transferUnderlyingsFrom_success (ctx := ctx) (s := withCallsRd u c1 r1) (fun e => hw.ne_tok (e.trans hw.tok_eq)) htf
  have hAB : u.thisAddress.toNat ≠ (u.readAddrSlot tokenAddrSlot).toNat := fun e =>
    hw.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hw.tok_eq)))
  have hJ1' : Jrnl (underlyingsFromState u u.sender u.thisAddress amount) s5 := by
    have e : withCallsRd u c1 r1 = withJ u u.events c1 r1 := rfl
    rw [e, underlyingsFromState_withJ] at hJ1
    exact hJ1.of_withJ
  obtain ⟨e2, c2, r2, rfl⟩ := hJ1'.exists'
  have hk1 := keep_underlyingsFrom u u.sender u.thisAddress amount hAB
  have hw1 := (hw.of_keep hk1)
  peel post s6 hpost
  obtain ⟨hpostv, c3, r3, rfl⟩ := accounting_tokenBalance_value (s := withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2)
    (href_of_keep href hk1) hw1.ne_tok hpost
  astepE rc hrc
  peel mint s7 hmint
  have hk1' : AddrKeep u (withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2) := hk1.trans (keep_withJ _ e2 c2 r2)
  have hthis1 : (withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2).thisAddress = u.thisAddress :=
    hk1'.this_eq
  have hP := mintSharesAtCurrPrice_pos ctx _ _ _
    (withCallsRd (withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2) c3 r3) _ _
    (fun e => htr (hthis1.symm.trans e)) hmint
  obtain ⟨hmv, hJ2⟩ := mintSharesAtCurrPrice_success (ctx := ctx)
    (s := withCallsRd (withJ (underlyingsFromState u u.sender u.thisAddress amount) e2 c2 r2) c3 r3)
    (fun e => htr (hthis1.symm.trans e)) hmint
  simp only [withCallsRd_withJ, mintAtPriceState_withJ] at hJ2
  rw [hJ2.sw, withJ_storageWords] at hP
  obtain ⟨e3, c4, r4, rfl⟩ := hJ2.of_withJ.exists'
  peel ratio s8 hratio
  obtain ⟨hratv, c5, r5, rfl⟩ := getAARatio_instant_value (ctx := ctx) hratio
  peel _u s9 hsplit
  have hJ3 := updateSplitRatio_success hsplit
  simp only [withCallsRd_withJ, updateSplitState_withJ] at hJ3
  obtain ⟨e4, c6, r6, rfl⟩ := hJ3.of_withJ.exists'
  peel stt s10 hstt
  obtain ⟨hstt', hs10⟩ := getStorageAddr_inv hstt
  obtain rfl := hs10.symm
  have htrn : (underlyingsFromState u u.sender u.thisAddress amount).thisAddress.toNat ≠ tr.toNat := fun e =>
    htr (hk1.this_eq.symm.trans (Verity.Core.Address.toNat_injective _ _ e))
  have hk2 := hk1.trans (keep_mintAtPrice _ (depositReceived u tok u.sender amount) u.sender tr htrn)
  have hk3 := hk2.trans (keep_updateSplit _ (aaRatioInstant (mintAtPriceState (underlyingsFromState u u.sender u.thisAddress amount) (depositReceived u tok u.sender amount) u.sender tr)))
  have hrcv : rc = depositReceived u tok u.sender amount := by
    rw [hrc, hpostv, hprev]
    unfold depositReceived
    simp only [withJ_storageWords, withJ_thisAddress, hk1.this_eq, withCallsRd_storageWords]
  subst hrcv
  have hw3 := hw.of_keep hk3
  subst hratv
  have hstv : stt = strat := hstt'.trans hw3.strat_eq
  rw [hstv] at h
  peel dep s11 hdep
  simp only [withCallsRd_sender, aaRatioInstant_withJ] at hdep
  refine ⟨fun hp => ?_, ?_⟩
  · have hb := strategyDeposit_bound hw3.withJ' hp hdep
    simp only [withJ_storageWords] at hb
    have he := depositCore_pre_strat amount hw htr htrS _ (.inl rfl)
    unfold depMinted at he
    rw [he] at hb
    exact hb
  · have hkk : ¬ OwnAlias u.thisAddress.toNat (.contractSlot tr.toNat 2) := by
      simp only [OwnAlias]; exact natne htr.symm
    rw [depositCore_sw_mint amount hw htr _ hkk (by simp [WfKey]) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)]
    exact hP

set_option maxHeartbeats 2000000 in
open ParetoCreditVault.Audit.Verity.Source.Steps in
/-- Base plane: the deployed epoch `_deposit` keeps `BackingInv`. -/
theorem backingInv_epochDeposit (hacc : UpdateAccountingBackingNe)
    {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (htr : tr = aa ∨ tr = bb) (htrS : tr ≠ strat) (hkey : s.readAddrSlot keyringSlot = zeroAddress)
    (hsl : Pending.StratBalLeSupply s) (hb : BackingInv s)
    (h : IdleCDOEpochVariant._deposit ctx amount tr s = .success v t) : BackingInv t := by
  have htrn : s.thisAddress ≠ tr := by
    rcases htr with rfl | rfl
    · exact hw.ne_aa
    · exact hw.ne_bb
  unfold IdleCDOEpochVariant._deposit at h
  rw [if_pos rfl] at h
  peel p sp hp
  obtain ⟨hpv, hs⟩ := getStorage_inv hp
  obtain rfl := hs.symm
  peel _r sr hr
  obtain ⟨hreq, hs2⟩ := require_inv hr
  obtain rfl := hs2.symm
  clear hr hp
  dsimp only at h
  peel snd s2 hsnd
  obtain ⟨rfl, hs3⟩ := msgSender_inv hsnd
  obtain rfl := hs3.symm
  gaddrK kr hkr
  have hkr' : kr = zeroAddress := hkr.trans hkey
  subst hkr'
  rw [if_pos (by simp)] at h
  peelu
  gaddrK fr hfr
  gaddrK tk htk
  have e : tk = tok := htk.trans hw.tok_eq
  obtain rfl := e.symm
  peel donated s3 hdon
  obtain ⟨hdv, c1, r1, rfl⟩ := accounting_tokenBalance_value href hw.ne_tok hdon
  peel _t s4 htu
  have hx := transferUnderlyings_success (ctx := ctx) (s := withCallsRd s c1 r1) (dst := fr) (amount := donated)
    (fun e => hw.ne_tok (e.trans hw.tok_eq)) htu
  have e2 : withCallsRd s c1 r1 = withJ s s.events c1 r1 := rfl
  rw [e2, underlyingsToState_withJ] at hx
  have hsk : Jrnl (skimState s tok) s4 := by
    subst hfr hdv
    exact hx.of_withJ
  obtain ⟨e0, c0, r0, rfl⟩ := hsk.exists'
  have hAB : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat := fun e =>
    hw.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hw.tok_eq)))
  have hkS : AddrKeep s (skimState s tok) := keep_underlyingsTo s _ _ hAB
  have hwS := (hw.of_keep hkS).withJ' (e := e0) (c := c0) (r := r0)
  have hrefS := href_of_keep href (hkS.trans (keep_withJ _ e0 c0 r0))
  by_cases hz : (amount == 0) = true
  · rw [if_pos hz] at h
    obtain ⟨hv, ht⟩ := pure_success.mp h
    rw [← ht]
    exact backingInv_withJ _ _ _ (backingInv_skimState hw hb)
  · rw [if_neg hz] at h
    peelu
    peel _gd s9 hgd
    obtain ⟨e1, c1', r1', rfl⟩ := (frame_jrnl (guarded_frame hrefS hwS hgd)).of_withJ.exists'
    peel acc s10 haccS
    obtain ⟨hJu', hBP, hslP⟩ := prelude_step hacc href hw hb hsl haccS
    obtain ⟨e2', c2, r2, rfl⟩ := hJu'.exists'
    have hkU : AddrKeep s (epochPrelude s strat tok) := epochPrelude_keep hw
    have hwU := (hw.of_keep hkU).withJ' (e := e2') (c := c2) (r := r2)
    have hrefU := href_of_keep href (hkU.trans (keep_withJ _ e2' c2 r2))
    have hsndU : (withJ (epochPrelude s strat tok) e2' c2 r2).sender = s.sender := hkU.sender_eq
    have hthisU : (withJ (epochPrelude s strat tok) e2' c2 r2).thisAddress = s.thisAddress := hkU.this_eq
    have htrU : (withJ (epochPrelude s strat tok) e2' c2 r2).thisAddress ≠ tr :=
      fun e => htrn (hthisU.symm.trans e)
    simp only [IdleCDOEpochVariant._depositInStrategy, bind_assoc_c, pure_bind_c] at h
    obtain ⟨-, hJc⟩ := epochDepositTail_success (ctx := ctx) (tr := tr) (tk := tok) (snd := s.sender)
      hrefU hwU htrU hsndU.symm hwU.tok_eq.symm h
    obtain ⟨hbound, hpos⟩ := epochDepositTail_facts (ctx := ctx) (tr := tr) (tk := tok) (snd := s.sender)
      hrefU hwU htrU htrS hsndU.symm hwU.tok_eq.symm h
    clear h
    rw [depositCore_withJ] at hJc hpos
    have hJc' : Jrnl (depositCore (epochPrelude s strat tok) strat tok tr
        (epochPrelude s strat tok).sender amount) t := hJc.of_withJ
    have hpos' : 0 < ((depositCore (epochPrelude s strat tok) strat tok tr
        (epochPrelude s strat tok).sender amount).storageWords (.contractSlot tr.toNat 2)).val := hpos
    have hbound' : amount > 0 → ((epochPrelude s strat tok).storageWords
        (.contractSlot strat.toNat 103)).val + amount.val < Core.Uint256.modulus := hbound
    have hwP : CdoWired strat tok aa bb (epochPrelude s strat tok) := hw.of_keep hkU
    exact backingInv_of_jrnl (backingInv_depositCore hBP hslP hwP htr htrS hbound' hpos') hJc'

open ParetoCreditVault.Audit.Verity.Source.Steps ParetoCreditVault.Audit.Verity.Source.Invariant in
theorem backingInv_depositAA (hacc : UpdateAccountingBackingNe)
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {s t : ContractState} {v : Uint256}
    (hD : DeploymentWiring s) (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = zeroAddress) (hsl : Pending.StratBalLeSupply s)
    (hb : BackingInv s) (h : IdleCDOEpochVariant.depositAA ctx amount s = .success v t) :
    BackingInv t := by
  have hw := hD.cdo
  have haS := hD.tranche_fresh.2.1
  unfold IdleCDOEpochVariant.depositAA at h
  peel a s1 ha
  obtain ⟨ha', hs1⟩ := getStorageAddr_inv ha
  obtain rfl := hs1.symm
  peel m sm hm
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  have e : a = aaOf s := ha'.trans hw.aa_eq
  subst e
  exact backingInv_epochDeposit hacc href hw (.inl rfl) haS hkey hsl hb hm

open ParetoCreditVault.Audit.Verity.Source.Steps ParetoCreditVault.Audit.Verity.Source.Invariant in
theorem backingInv_depositBB (hacc : UpdateAccountingBackingNe)
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {s t : ContractState} {v : Uint256}
    (hD : DeploymentWiring s) (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = zeroAddress) (hsl : Pending.StratBalLeSupply s)
    (hb : BackingInv s) (h : IdleCDOEpochVariant.depositBB ctx amount s = .success v t) :
    BackingInv t := by
  have hw := hD.cdo
  have hbS := hD.tranche_fresh.2.2.2
  unfold IdleCDOEpochVariant.depositBB at h
  peel en s1 hen
  obtain ⟨hen', hs1⟩ := getStorage_inv hen
  obtain rfl := hs1.symm
  peel _c s2 hc
  unfold IdleCDOEpochVariant._checkNotAuthorized at hc
  have hne : ¬ (en == 0) = true := by
    intro hz
    rw [if_pos hz] at hc
    exact revertCustomError_not_success hc
  rw [if_neg hne] at hc
  obtain ⟨-, rfl⟩ := pure_success.mp hc
  peel b s3 hb'
  obtain ⟨hb'', hs3⟩ := getStorageAddr_inv hb'
  obtain rfl := hs3.symm
  peel m sm hm
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  have e : b = bbOf s := hb''.trans hw.bb_eq
  subst e
  exact backingInv_epochDeposit hacc href hw (.inr rfl) hbS hkey hsl hb hm

/-! ### Mid-epoch deposit (`depositDuringEpoch`), base and keyring planes -/

open ParetoCreditVault.Audit.Verity.Source.Strategy in
open ParetoCreditVault.Audit.Verity.Source.Steps in
open ParetoCreditVault.Audit.Verity.Source.Invariant in
/-- `IdleCreditVault.mintStrategyTokens` checks the strategy-token supply add (slot 103). -/
theorem strategy_mintStrategyTokens_checked {amount : Uint256} {u t : ContractState} {v : Unit}
    (h : IdleCreditVault.mintStrategyTokens amount u = .success v t) :
    (u.readSlot 103).val + amount.val < Core.Uint256.modulus := by
  unfold IdleCreditVault.mintStrategyTokens at h
  peel _x s1 hown
  obtain ⟨hs1, _⟩ := request_onlyCDO_state hown
  obtain rfl := hs1.symm
  peel snd s2 hsender
  obtain ⟨rfl, hs2⟩ := msgSender_inv hsender
  obtain rfl := hs2.symm
  exact strategy_mint_checked h

open ParetoCreditVault.Audit.Verity.Source.Steps in
theorem strategyMintTokens_bound {ctx : Contracts.ExecutableCallContext} {strat tok aa bb : Address}
    {X t : ContractState} {v : Unit} {amount : Uint256} (hw : CdoWired strat tok aa bb X)
    (h : IdleCDOEpochVariant._strategyMintStrategyTokens ctx strat amount X = .success v t) :
    (X.storageWords (.contractSlot strat.toNat 103)).val + amount.val < Core.Uint256.modulus := by
  unfold IdleCDOEpochVariant._strategyMintStrategyTokens at h
  obtain ⟨t0, ht0, -⟩ := (hopCall_success hw.ne_strat).mp h
  have hc := strategy_mintStrategyTokens_checked ht0
  rw [readSlot_eq_sw, ClaimCore.enterHop_slot] at hc
  exact hc

open ParetoCreditVault.Audit.Verity.Source.Steps in
/-- Strategy-world keys (`103` and `map 101 this`) survive `ddX3` from `epochPrelude`. -/
theorem ddX3_strat {strat tok aa bb tr : Address} {s : ContractState} (amount mi enx : Uint256)
    (hw : CdoWired strat tok aa bb s) (_htr : s.thisAddress ≠ tr) (htrS : tr ≠ strat)
    (k : StorageKey)
    (hk : k = .contractSlot strat.toNat 103 ∨ k = .scoped strat.toNat (.map 101 s.thisAddress)) :
    (ddX3 s strat tok tr amount mi enx).storageWords k = (epochPrelude s strat tok).storageWords k := by
  have hkU := epochPrelude_keep hw
  have hwU := hw.of_keep hkU
  have hthis : (epochPrelude s strat tok).thisAddress = s.thisAddress := hkU.this_eq
  have hthisR : (ddReceived s strat tok amount).thisAddress = s.thisAddress :=
    ddReceived_this s strat tok amount hw
  have hnS : strat.toNat ≠ s.thisAddress.toNat := natne hw.ne_strat.symm
  have hnT : strat.toNat ≠ tok.toNat := natne hw.strat_ne_tok
  have hnR : strat.toNat ≠ tr.toNat := natne htrS.symm
  have hko : ¬ OwnAlias s.thisAddress.toNat k := by
    rcases hk with rfl | rfl <;> simp only [OwnAlias] <;> exact hnS
  have hwf : WfKey k := by
    rcases hk with rfl | rfl <;> simp [WfKey, StorageKey.isPlainNonSlot]
  rw [ddX3_sw_X2 _ _ _ _ _ _ _ _ (by rcases hk with rfl | rfl <;> simp)]
  rw [mintShares_frame _ _ _ _ _ k (by rw [hthisR]; exact hko) hwf (by
    rcases hk with rfl | rfl <;> simp [hnR, lastNAVAASlot, lastNAVBBSlot])]
  unfold ddReceived
  refine underlyingsFrom_frame _ _ _ _ k (by rw [hthis]; exact hko) hwf ?_
  have htkU : (epochPrelude s strat tok).readAddrSlot tokenAddrSlot = tok := hwU.tok_eq
  rw [htkU]
  rcases hk with rfl | rfl <;> simp [hnT]

open ParetoCreditVault.Audit.Verity.Source.Steps in
theorem ddX4_stratBal {strat tok aa bb tr : Address} {s : ContractState} (amount mi enx : Uint256)
    (hw : CdoWired strat tok aa bb s) (htr : s.thisAddress ≠ tr) (htrS : tr ≠ strat) :
    (ddX4 s strat tok tr amount mi enx).storageWords (.scoped strat.toNat (.map 101 s.thisAddress)) =
      EVM.Uint256.add
        ((epochPrelude s strat tok).storageWords (.scoped strat.toNat (.map 101 s.thisAddress))) amount := by
  have hk3 := ddX3_keep (tr := tr) amount mi enx hw htr
  unfold ddX4
  set X3 := ddX3 s strat tok tr amount mi enx
  have h1 : (hopEffect X3 strat (fun w => strategyMint w w.sender amount)).storageWords
      (.scoped strat.toNat (.map 101 X3.thisAddress)) =
      (strategyMint (X3.enterHop X3.thisAddress strat)
        (X3.enterHop X3.thisAddress strat).sender amount).storageWords (.map 101 X3.thisAddress) := by
    rw [hopEffect_sw_val _ _ _ _ (by intro _; rfl)]
    simp only [toInner, ite_true]
  have h2 : (strategyMint (X3.enterHop X3.thisAddress strat)
      (X3.enterHop X3.thisAddress strat).sender amount).storageWords (.map 101 X3.thisAddress) =
      EVM.Uint256.add (X3.storageWords (.scoped strat.toNat (.map 101 X3.thisAddress))) amount := by
    have hsnd : (X3.enterHop X3.thisAddress strat).sender = X3.thisAddress := rfl
    rw [hsnd]
    simp only [strategyMint, mapState, ContractState.storageWords_writeMap, ContractState.readMap,
      ContractState.storageMap, ContractState.storageWords_writeSlot, beq_self_eq_true, ite_true,
      show (StorageKey.map 101 X3.thisAddress == StorageKey.slot 103) = false from by simp,
      Bool.false_eq_true, ite_false]
    rw [ClaimCore.enterHop_plainNonSlot (s := X3) (A := X3.thisAddress) (B := strat)
      (.map 101 X3.thisAddress) rfl]
  have h3 := h1.trans h2
  rw [hk3.this_eq] at h3
  rw [h3, ddX3_strat amount mi enx hw htr htrS _ (.inr rfl)]

set_option maxHeartbeats 4000000 in
open ParetoCreditVault.Audit.Verity.Source.Steps in
/-- `BackingInv` through the mid-epoch deposit tail (`ddX4` followed by `underlyingsToState`),
given the checked strategy supply add and the positive post-mint tranche supply. -/
theorem backingInv_ddTail {strat tok aa bb tr : Address} {s : ContractState} {amount mi enx : Uint256}
    (hb : BackingInv (epochPrelude s strat tok))
    (hsl : Pending.StratBalLeSupply (epochPrelude s strat tok))
    (hw : CdoWired strat tok aa bb s)
    (haS : aa ≠ strat) (hbS : bb ≠ strat) (htr : tr = aa ∨ tr = bb)
    (hbound : ((epochPrelude s strat tok).storageWords (.contractSlot strat.toNat 103)).val +
      amount.val < Core.Uint256.modulus)
    (hpos : 0 < ((mintSharesState (ddReceived s strat tok amount) tr s.sender mi amount).storageWords
      (.contractSlot tr.toNat 2)).val) :
    BackingInv (underlyingsToState (ddX4 s strat tok tr amount mi enx)
      (strategyBorrowerValue (ddX4 s strat tok tr amount mi enx) strat) amount) := by
  have hne : s.thisAddress ≠ tr := by
    rcases htr with rfl | rfl
    · exact hw.ne_aa
    · exact hw.ne_bb
  have htrS : tr ≠ strat := by
    rcases htr with rfl | rfl
    · exact haS
    · exact hbS
  set U := epochPrelude s strat tok
  set X4 := ddX4 s strat tok tr amount mi enx
  set T := underlyingsToState X4 (strategyBorrowerValue X4 strat) amount
  have hkU : AddrKeep s U := epochPrelude_keep hw
  have hwU : CdoWired strat tok aa bb U := hw.of_keep hkU
  have hkX4 : AddrKeep s X4 := ddX4_keep' (tr := tr) amount hw hne mi enx
  have hwX4 : CdoWired strat tok aa bb X4 := hw.of_keep hkX4
  have htkX4 : X4.readAddrSlot tokenAddrSlot = tok := hwX4.tok_eq
  have hAB4 : X4.thisAddress.toNat ≠ (X4.readAddrSlot tokenAddrSlot).toNat := by
    rw [htkX4]; exact natne hwX4.ne_tok
  have hkT : AddrKeep s T := hkX4.trans (keep_underlyingsTo X4 _ amount hAB4)
  have hthis : T.thisAddress = U.thisAddress := hkT.this_eq.trans hkU.this_eq.symm
  have hadr (n : Nat) : T.readAddrSlot n = U.readAddrSlot n :=
    congrArg wordToAddress ((hkT.keys (.addr n) trivial).trans (hkU.keys (.addr n) trivial).symm)
  have h213 : U.readAddrSlot 213 = strat := hwU.stratTok_eq
  have h214 : U.readAddrSlot 214 = aa := hwU.aa_eq
  have h215 : U.readAddrSlot 215 = bb := hwU.bb_eq
  have hslot_eq (n : Nat) (h1 : n ≠ lastNAVAASlot) (h2 : n ≠ lastNAVBBSlot)
      (h3 : n ≠ expectedEpochInterestSlot) : T.readSlot n = U.readSlot n := by
    rw [readSlot_eq_sw, readSlot_eq_sw]
    change (underlyingsToState X4 _ amount).storageWords (.slot n) = U.storageWords (.slot n)
    rw [underlyingsTo_slot]
    exact ddX4_relU amount hw hne mi enx (.slot n) (by simp [OwnAlias]) (by simp [WfKey])
      (by simpa using h1) (by simpa using h2) (by simpa using h3)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hnavAA : T.readSlot lastNAVAASlot =
      if tr == s.readAddrSlot aaTrancheSlot then EVM.Uint256.add (U.readSlot lastNAVAASlot) amount
      else U.readSlot lastNAVAASlot := by
    rw [readSlot_eq_sw]
    change (underlyingsToState X4 _ amount).storageWords (.slot lastNAVAASlot) = _
    rw [underlyingsTo_slot,
      ddX4_toX3 amount mi enx hw hne _ (by simp [OwnAlias]) (by simp [WfKey]) (by simp) (by simp),
      ddX3_sw_X2 _ _ _ _ _ _ _ _ (by decide), ← readSlot_eq_sw,
      mintShares_lastNAVAA _ _ _ _ _ (by rw [ddReceived_this s strat tok amount hw]; exact hne),
      readSlot_eq_sw, ddReceived_slot, ← readSlot_eq_sw, ddReceived_aaTranche s strat tok amount hw]
  have hnavBB : T.readSlot lastNAVBBSlot =
      if tr == s.readAddrSlot aaTrancheSlot then U.readSlot lastNAVBBSlot
      else EVM.Uint256.add (U.readSlot lastNAVBBSlot) amount := by
    rw [readSlot_eq_sw]
    change (underlyingsToState X4 _ amount).storageWords (.slot lastNAVBBSlot) = _
    rw [underlyingsTo_slot,
      ddX4_toX3 amount mi enx hw hne _ (by simp [OwnAlias]) (by simp [WfKey]) (by simp) (by simp),
      ddX3_sw_X2 _ _ _ _ _ _ _ _ (by decide), ← readSlot_eq_sw,
      mintShares_lastNAVBB _ _ _ _ _ (by rw [ddReceived_this s strat tok amount hw]; exact hne),
      readSlot_eq_sw, ddReceived_slot, ← readSlot_eq_sw, ddReceived_aaTranche s strat tok amount hw]
  refine backingInv_of_effect hb amount.val hthis ?_ ?_ ?_ ?_ ?_ (hadr _) (hadr _)
  · show (T.readSlot 225).val = (U.readSlot 225).val
    rw [hslot_eq 225 (by decide) (by decide) (by decide)]
  · show (T.readSlot 243).val = (U.readSlot 243).val
    rw [hslot_eq 243 (by decide) (by decide) (by decide)]
  · show (T.readSlot lastNAVAASlot).val + (T.readSlot lastNAVBBSlot).val ≤
      (U.readSlot lastNAVAASlot).val + (U.readSlot lastNAVBBSlot).val + amount.val
    rw [hnavAA, hnavBB]
    split
    · have := add_val_le (U.readSlot lastNAVAASlot) amount; omega
    · have := add_val_le (U.readSlot lastNAVBBSlot) amount; omega
  · show (T.storageWords (.scoped (T.readAddrSlot 213).toNat (.map 101 T.thisAddress))).val =
      (U.storageWords (.scoped (U.readAddrSlot 213).toNat (.map 101 U.thisAddress))).val + amount.val
    rw [hadr, hthis, h213, hkU.this_eq]
    have hTbal : T.storageWords (.scoped strat.toNat (.map 101 s.thisAddress)) =
        X4.storageWords (.scoped strat.toNat (.map 101 s.thisAddress)) := by
      refine underlyingsTo_frame X4 _ amount _ (by rw [hkX4.this_eq]; simp [OwnAlias, natne hw.ne_strat.symm])
        (by simp [WfKey, StorageKey.isPlainNonSlot]) ?_
      rw [htkX4]
      simp [natne hw.strat_ne_tok]
    rw [hTbal, ddX4_stratBal amount mi enx hw hne htrS]
    have hs := hsl
    unfold Pending.StratBalLeSupply stratBalOf at hs
    change (U.storageWords (.scoped (U.readAddrSlot 213).toNat (.map 101 U.thisAddress))).val ≤
      (U.storageWords (.contractSlot (U.readAddrSlot 213).toNat 103)).val at hs
    rw [h213, hkU.this_eq] at hs
    exact stratBal_add_noWrap hs hbound
  · have h0 := hb.supplyZero
    unfold SupplyZeroImpliesNavZero at h0 ⊢
    have hsup_other (X : Address) (hX : s.thisAddress ≠ X) (hXt : X ≠ tr) (hXS : X ≠ strat) :
        Price1Proof.supplyOf T X = Price1Proof.supplyOf U X := by
      unfold Price1Proof.supplyOf
      rw [hkT.this_eq, hkU.this_eq, if_neg hX, if_neg hX]
      have h2 : Tokens.IdleCDOTranche._totalSupply.slot = 2 := rfl
      rw [h2]
      refine (underlyingsTo_frame X4 _ amount _
        (by rw [hkX4.this_eq]; simp [OwnAlias, natne hX.symm]) (by simp [WfKey]) (by simp)).trans ?_
      exact ddX4_relU amount hw hne mi enx (.contractSlot X.toNat 2)
        (by simp [OwnAlias, natne hX.symm]) (by simp [WfKey])
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp [natne hXt]) (by simp) (by simp) (by simp [natne hXS]) (by simp)
    have hsup_tr : (Price1Proof.supplyOf T tr).val =
        ((mintSharesState (ddReceived s strat tok amount) tr s.sender mi amount).storageWords
          (.contractSlot tr.toNat 2)).val := by
      unfold Price1Proof.supplyOf
      rw [hkT.this_eq, if_neg hne]
      have h2 : Tokens.IdleCDOTranche._totalSupply.slot = 2 := rfl
      rw [h2]
      have h1 : T.storageWords (.contractSlot tr.toNat 2) = X4.storageWords (.contractSlot tr.toNat 2) :=
        underlyingsTo_frame X4 _ amount _ (by rw [hkX4.this_eq]; simp [OwnAlias, natne hne.symm])
          (by simp [WfKey]) (by simp)
      have h3 : X4.storageWords (.contractSlot tr.toNat 2) =
          (ddX3 s strat tok tr amount mi enx).storageWords (.contractSlot tr.toNat 2) :=
        ddX4_toX3 amount mi enx hw hne _ (by simp [OwnAlias, natne hne.symm]) (by simp [WfKey])
          (by simp [natne htrS]) (by simp)
      rw [h1, h3, ddX3_sw_X2 _ _ _ _ _ _ _ _ (by simp)]
    show ((Price1Proof.supplyOf T (T.readAddrSlot 214)).val = 0 → (T.readSlot lastNAVAASlot).val = 0) ∧
      ((Price1Proof.supplyOf T (T.readAddrSlot 215)).val = 0 → (T.readSlot lastNAVBBSlot).val = 0)
    change ((Price1Proof.supplyOf U (U.readAddrSlot 214)).val = 0 → (U.readSlot lastNAVAASlot).val = 0) ∧
      ((Price1Proof.supplyOf U (U.readAddrSlot 215)).val = 0 → (U.readSlot lastNAVBBSlot).val = 0) at h0
    rw [hadr, hadr, h214, h215, hnavAA, hnavBB]
    rw [h214, h215] at h0
    have haT : s.readAddrSlot aaTrancheSlot = aa := hw.aa_eq
    rw [haT]
    rcases htr with rfl | rfl
    · refine ⟨fun hz => ?_, fun hz => ?_⟩
      · rw [hsup_tr] at hz; omega
      · rw [if_pos (beq_self_eq_true _)]
        rw [hsup_other bb hw.ne_bb hw.aa_ne_bb.symm hbS] at hz
        exact h0.2 hz
    · refine ⟨fun hz => ?_, fun hz => ?_⟩
      · rw [if_neg (by simpa using hw.aa_ne_bb.symm)]
        rw [hsup_other aa hw.ne_aa hw.aa_ne_bb haS] at hz
        exact h0.1 hz
      · rw [hsup_tr] at hz; omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
open ParetoCreditVault.Audit.Verity.Source.Steps in
/-- Execution facts of the mid-epoch deposit tail (`ddTail`): post-state `Jrnl` for some
`(mi, enx)`, checked strategy-token supply add, and positive post-mint tranche supply. -/
theorem ddTail_facts {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amount now ts : Uint256} {snd : Address} {X t : ContractState} {v : Uint256}
    (hw : CdoWired strat tok aa bb X) (htr : X.thisAddress ≠ tr) (htrS : tr ≠ strat)
    (hsnd : snd = X.sender)
    (h : (do
      let buffer ← getStorage IdleCDOEpochVariant.bufferPeriod
      let _epochEndDate2 ← getStorage IdleCDOEpochVariant.epochEndDate
      let remaining ← Stdlib.Math.subPanic _epochEndDate2 now
      let baseInterest ← IdleCDOEpochVariant._calcInterest amount
      let remainingWithBuffer ← Stdlib.Math.addPanic remaining buffer
      let scaled ← Stdlib.Math.mulPanic baseInterest remainingWithBuffer
      let _epochDuration ← getStorage IdleCDOEpochVariant.epochDuration
      let fullPeriod ← Stdlib.Math.addPanic _epochDuration buffer
      let interest ← Stdlib.Math.divPanic scaled fullPeriod
      let expectedInt0 ← getStorage IdleCDOEpochVariant.expectedEpochInterest
      let pendingFees ← getStorage IdleCDOEpochVariant.pendingWithdrawFees
      let mut expectedInt := 0
      if expectedInt0 > pendingFees then
        let netExpected ← Stdlib.Math.subPanic expectedInt0 pendingFees
        expectedInt := netExpected
      else
        expectedInt := 0
      let expectedFinal ← IdleCDOEpochVariant._projectedTrancheNAV expectedInt 0
      let totalExpectedInt ← Stdlib.Math.addPanic expectedInt interest
      let postProjected ← IdleCDOEpochVariant._projectedTrancheNAV totalExpectedInt amount
      let deltaProjected ← Stdlib.Math.subPanic postProjected expectedFinal
      let numerator ← Stdlib.Math.mulPanic deltaProjected ts
      let _minted ← Stdlib.Math.divPanic numerator expectedFinal
      IdleCDOEpochVariant._mintShares ctx tr snd _minted amount
      let expectedNow ← getStorage IdleCDOEpochVariant.expectedEpochInterest
      let expectedNext ← Stdlib.Math.addPanic expectedNow interest
      setStorage IdleCDOEpochVariant.expectedEpochInterest expectedNext
      let _strategy ← getStorageAddr IdleCDOEpochVariant.strategy
      IdleCDOEpochVariant._strategyMintStrategyTokens ctx _strategy amount
      let b ← IdleCDOEpochVariant._borrower
      IdleCDOEpochVariant._transferUnderlyings ctx b amount
      Pure.pure _minted : Contract Uint256) X = .success v t) :
    (X.storageWords (.contractSlot strat.toNat 103)).val + amount.val < Core.Uint256.modulus ∧
    ∃ mi enx,
      0 < ((mintSharesState X tr X.sender mi amount).storageWords (.contractSlot tr.toNat 2)).val ∧
      Jrnl (underlyingsToState
        (hopEffect ((mintSharesState X tr X.sender mi amount).writeSlot expectedEpochInterestSlot enx)
          strat (fun w => strategyMint w w.sender amount))
        (strategyBorrowerValue
          (hopEffect ((mintSharesState X tr X.sender mi amount).writeSlot expectedEpochInterestSlot enx)
            strat (fun w => strategyMint w w.sender amount)) strat)
        amount) t := by
  subst hsnd
  ggetK buf hbuf
  ggetK eed hed
  astepK rem hrem
  peel bi s1 hbi
  obtain ⟨hbiv, hbij⟩ := calcInterest_value (strat := strat) (by exact hw.ne_strat) (by exact hw.strat_eq) hbi
  obtain ⟨e1, c1, r1, rfl⟩ := hbij.of_withJ.exists'
  astepK rwb hrwb
  astepK scl hscl
  gget ed hed'
  astepK fp hfp
  astepK itr hitr
  gget ei hei
  gget pf hpf
  dsimp only at h
  by_cases hgt : ei > pf
  on_goal 1 =>
    rw [if_pos hgt] at h
    astepK ne hne
    peelu
  on_goal 2 =>
    rw [if_neg hgt] at h
    peelu
  all_goals
    peel ef s5 hef
    obtain ⟨c5, r5, rfl⟩ := (projectedTrancheNAV_value hef).2
    astepK tei htei
    peel pp s6 hpp
    obtain ⟨c6, r6, rfl⟩ := (projectedTrancheNAV_value hpp).2
    astepK dp hdp
    astepK nu hnu
    astepK mi hmi
    peel _m s9 hmint
    have hP := mintShares_pos ctx tr X.sender mi amount _ _ (by exact htr) hmint
    have hJm := mintShares_success (ctx := ctx) (by exact htr) hmint
    have hcallJ (u : ContractState) c r : withCallsRd u c r = withJ u u.events c r := rfl
    simp only [hcallJ, mintSharesState_withJ, withJ_withJ] at hJm
    rw [hJm.sw, withJ_storageWords] at hP
    obtain ⟨e2, c2, r2, rfl⟩ := hJm.of_withJ.exists'
    ggetK en hen
    astepK enx henx
    peel _w s10 hset
    obtain rfl := setStorage_inv hset
    have hk3 : AddrKeep X ((withJ (mintSharesState X tr X.sender mi amount) e2 c2 r2).writeSlot
        IdleCDOEpochVariant.expectedEpochInterest.slot enx) :=
      ((keep_mintShares X tr _ _ _ (natne htr)).trans (keep_withJ _ e2 c2 r2)).trans
        (AddrKeep.writeSlot _ _ _)
    have hw3 := hw.of_keep hk3
    gaddrK st hst
    have hst' : st = strat := hst.trans hw3.strat_eq
    obtain rfl := hst'.symm
    peel _r s11 hmt
    have hbd := strategyMintTokens_bound hw3 hmt
    simp only [ContractState.storageWords_writeSlot, withJ_storageWords,
      show (StorageKey.contractSlot strat.toNat 103 == StorageKey.slot expectedEpochInterestSlot) = false
        from by simp, Bool.false_eq_true, ite_false] at hbd
    rw [mintShares_frame X tr X.sender mi amount (.contractSlot strat.toNat 103)
      (by simp [OwnAlias, natne hw.ne_strat.symm]) (by simp [WfKey])
      (by simp [natne htrS.symm])] at hbd
    have hJmt := strategyMintTokens_hop hw3 hmt
    rw [writeSlot_withJ, hopEffect_withJ (f := fun w => strategyMint w w.sender amount)
      (fun Y e c r => by simp only [withJ_sender, strategyMint_withJ])] at hJmt
    obtain ⟨e3, c3, r3, rfl⟩ := hJmt.of_withJ.exists'
    have hk4 : AddrKeep X (withJ (hopEffect ((mintSharesState X tr X.sender mi amount).writeSlot
        IdleCDOEpochVariant.expectedEpochInterest.slot enx) strat (fun w => strategyMint w w.sender amount))
        e3 c3 r3) :=
      (((keep_mintShares X tr _ _ _ (natne htr)).trans (AddrKeep.writeSlot _ _ _)).trans
        (keep_strategyMintHop _ strat amount (by rw [(((keep_mintShares X tr _ _ _ (natne htr)).trans
          (AddrKeep.writeSlot _ _ _))).this_eq]; exact natne hw.ne_strat))).trans (keep_withJ _ e3 c3 r3)
    have hw4 := hw.of_keep hk4
    peel bo s12 hbo
    obtain ⟨hbov, hboj⟩ := borrower_value (strat := strat) (by exact hw4.ne_strat) (by exact hw4.strat_eq) hbo
    obtain ⟨e4, c4, r4, rfl⟩ := hboj.of_withJ.exists'
    have hw5 := hw.of_keep (hk4.trans (keep_withJ _ e4 c4 r4))
    peel _t s13 htu
    have hJt := transferUnderlyings_success (ctx := ctx)
      (fun e => hw5.ne_tok (e.trans hw5.tok_eq)) htu
    rw [underlyingsToState_withJ] at hJt
    obtain ⟨_, ht⟩ := pure_success.mp h
    have hJt' := hJt.of_withJ
    subst hbov
    rw [strategyBorrowerValue_withJ, underlyingsToState_withJ] at hJt'
    refine ⟨hbd, mi, enx, hP, ?_⟩
    rw [← ht]
    exact hJt'.of_withJ

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
open ParetoCreditVault.Audit.Verity.Source.Steps in
/-- Shared post-gate body of `depositDuringEpoch` (used by both base and keyring planes). -/
theorem dd_afterGate_backing (hacc : UpdateAccountingBackingNe)
    {ctx : Contracts.ExecutableCallContext} {strat tok aa bb tr : Address}
    {amount now : Uint256} {s t : ContractState} {v : Uint256} {ev cg rg}
    (href : RefinesPareto ctx s.thisAddress strat tok)
    (hw : CdoWired strat tok aa bb s) (haS : aa ≠ strat) (hbS : bb ≠ strat)
    (htr : tr = aa ∨ tr = bb) (hsl : Pending.StratBalLeSupply s) (hb : BackingInv s)
    (h : (if (amount == 0) = true then Pure.pure 0
      else do
        let _totalSupply ← IdleCDOEpochVariant._trancheSupply tr
        IdleCDOEpochVariant._checkNotAllowed (_totalSupply == 0)
        IdleCDOEpochVariant._skimDonatedAssets ctx
        IdleCDOEpochVariant._guarded ctx amount
        let _ ← IdleCDOEpochVariant._updateAccounting ctx
        let self ← contractAddress
        IdleCDOEpochVariant._transferUnderlyingsFrom ctx s.sender self amount
        let buffer ← getStorage IdleCDOEpochVariant.bufferPeriod
        let _epochEndDate2 ← getStorage IdleCDOEpochVariant.epochEndDate
        let remaining ← Stdlib.Math.subPanic _epochEndDate2 now
        let baseInterest ← IdleCDOEpochVariant._calcInterest amount
        let remainingWithBuffer ← Stdlib.Math.addPanic remaining buffer
        let scaled ← Stdlib.Math.mulPanic baseInterest remainingWithBuffer
        let _epochDuration ← getStorage IdleCDOEpochVariant.epochDuration
        let fullPeriod ← Stdlib.Math.addPanic _epochDuration buffer
        let interest ← Stdlib.Math.divPanic scaled fullPeriod
        let expectedInt0 ← getStorage IdleCDOEpochVariant.expectedEpochInterest
        let pendingFees ← getStorage IdleCDOEpochVariant.pendingWithdrawFees
        let mut expectedInt := 0
        if expectedInt0 > pendingFees then
          let netExpected ← Stdlib.Math.subPanic expectedInt0 pendingFees
          expectedInt := netExpected
        else
          expectedInt := 0
        let expectedFinal ← IdleCDOEpochVariant._projectedTrancheNAV expectedInt 0
        let totalExpectedInt ← Stdlib.Math.addPanic expectedInt interest
        let postProjected ← IdleCDOEpochVariant._projectedTrancheNAV totalExpectedInt amount
        let deltaProjected ← Stdlib.Math.subPanic postProjected expectedFinal
        let numerator ← Stdlib.Math.mulPanic deltaProjected _totalSupply
        let _minted ← Stdlib.Math.divPanic numerator expectedFinal
        IdleCDOEpochVariant._mintShares ctx tr s.sender _minted amount
        let expectedNow ← getStorage IdleCDOEpochVariant.expectedEpochInterest
        let expectedNext ← Stdlib.Math.addPanic expectedNow interest
        setStorage IdleCDOEpochVariant.expectedEpochInterest expectedNext
        let _strategy ← getStorageAddr IdleCDOEpochVariant.strategy
        IdleCDOEpochVariant._strategyMintStrategyTokens ctx _strategy amount
        let b ← IdleCDOEpochVariant._borrower
        IdleCDOEpochVariant._transferUnderlyings ctx b amount
        Pure.pure _minted : Contract Uint256) (withJ s ev cg rg) = .success v t) :
    BackingInv t := by
  have hne_tr : s.thisAddress ≠ tr := by
    rcases htr with rfl | rfl
    · exact hw.ne_aa
    · exact hw.ne_bb
  have htrS : tr ≠ strat := by
    rcases htr with rfl | rfl
    · exact haS
    · exact hbS
  by_cases hz : (amount == 0) = true
  · rw [if_pos hz] at h
    obtain ⟨_, ht⟩ := pure_success.mp h
    rw [← ht]
    exact backingInv_withJ ev cg rg hb
  · rw [if_neg hz] at h
    peel ts s6 hts
    obtain ⟨_, hts6⟩ := trancheSupply_inv hts
    obtain ⟨c0, r0, rfl⟩ := frame_withJ hts6
    simp only [withJ_withJ] at h
    peel _n s7 hn
    obtain ⟨_, hns⟩ := checkNotAllowed_success hn
    obtain rfl := hns.symm
    peel _sk s8 hskim
    have hJs := skim_success (href_of_keep href (keep_withJ s ev c0 r0)) (hw.withJ') hskim
    rw [skimState_withJ] at hJs
    obtain ⟨e0, c0', r0', rfl⟩ := hJs.of_withJ.exists'
    have hAB : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat := fun e =>
      hw.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hw.tok_eq)))
    have hkS : AddrKeep s (skimState s tok) := keep_underlyingsTo s _ _ hAB
    have hwS := (hw.of_keep hkS).withJ' (e := e0) (c := c0') (r := r0')
    have hrefS := href_of_keep href (hkS.trans (keep_withJ _ e0 c0' r0'))
    peel _gd s9 hgd
    obtain ⟨e1, c1, r1, rfl⟩ := (frame_jrnl (guarded_frame hrefS hwS hgd)).of_withJ.exists'
    peel acc s10 haccS
    obtain ⟨hJu', hBP, hslP⟩ := prelude_step hacc href hw hb hsl haccS
    obtain ⟨e2, c2, r2, rfl⟩ := hJu'.exists'
    have hkU : AddrKeep s (epochPrelude s strat tok) := epochPrelude_keep hw
    have hwU := (hw.of_keep hkU).withJ' (e := e2) (c := c2) (r := r2)
    peel slf s11 hslf
    obtain ⟨hslfv, hs11⟩ := contractAddress_inv hslf
    obtain rfl := hs11.symm
    rw [withJ_thisAddress] at hslfv
    subst hslfv
    peel _tf s12 htf
    have hJ1 := transferUnderlyingsFrom_success (ctx := ctx)
      (fun e => hwU.ne_tok (e.trans hwU.tok_eq)) htf
    rw [underlyingsFromState_withJ] at hJ1
    obtain ⟨e3, c3, r3, rfl⟩ := hJ1.of_withJ.exists'
    have hwU0 := hw.of_keep hkU
    have hABU : (epochPrelude s strat tok).thisAddress.toNat ≠
        ((epochPrelude s strat tok).readAddrSlot tokenAddrSlot).toNat := fun e =>
      hwU0.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hwU0.tok_eq)))
    have hk1 := hkU.trans (keep_underlyingsFrom (epochPrelude s strat tok) s.sender
      (epochPrelude s strat tok).thisAddress amount hABU)
    have hwX := (hw.of_keep hk1).withJ' (e := e3) (c := c3) (r := r3)
    have hthisX : (withJ (underlyingsFromState (epochPrelude s strat tok) s.sender
        (epochPrelude s strat tok).thisAddress amount) e3 c3 r3).thisAddress = s.thisAddress := hk1.this_eq
    have hsndX : s.sender = (withJ (underlyingsFromState (epochPrelude s strat tok) s.sender
        (epochPrelude s strat tok).thisAddress amount) e3 c3 r3).sender := hk1.sender_eq.symm
    obtain ⟨hbd, mi, enx, hpos, hJfin⟩ := ddTail_facts (ctx := ctx) (tr := tr) (amount := amount)
      (now := now) (ts := ts) (snd := s.sender) hwX (by rw [hthisX]; exact hne_tr) htrS hsndX h
    rw [withJ_storageWords] at hbd
    have hbdU : ((epochPrelude s strat tok).storageWords (.contractSlot strat.toNat 103)).val +
        amount.val < Core.Uint256.modulus := by
      have hrf : (underlyingsFromState (epochPrelude s strat tok) s.sender
          (epochPrelude s strat tok).thisAddress amount).storageWords (.contractSlot strat.toNat 103) =
          (epochPrelude s strat tok).storageWords (.contractSlot strat.toNat 103) :=
        underlyingsFrom_frame _ _ _ _ _ (by rw [hkU.this_eq]; simp [OwnAlias, natne hw.ne_strat.symm])
          (by simp [WfKey]) (by simp)
      rw [hrf] at hbd
      exact hbd
    have hpos' : 0 < ((mintSharesState (ddReceived s strat tok amount) tr s.sender mi amount).storageWords
        (.contractSlot tr.toNat 2)).val := by
      rw [withJ_sender, hk1.sender_eq, mintSharesState_withJ, withJ_storageWords] at hpos
      exact hpos
    have hJfin' : Jrnl (underlyingsToState (ddX4 s strat tok tr amount mi enx)
        (strategyBorrowerValue (ddX4 s strat tok tr amount mi enx) strat) amount) t := by
      rw [withJ_sender, hk1.sender_eq, mintSharesState_withJ, writeSlot_withJ,
        hopEffect_withJ (f := fun w => strategyMint w w.sender amount)
          (fun Y e c r => by simp only [withJ_sender, strategyMint_withJ]),
        strategyBorrowerValue_withJ, underlyingsToState_withJ] at hJfin
      exact hJfin.of_withJ
    exact backingInv_of_jrnl (backingInv_ddTail hBP hslP hw haS hbS htr hbdU hpos') hJfin'

open ParetoCreditVault.Audit.Verity.Source.Steps ParetoCreditVault.Audit.Verity.Source.Invariant in
/-- Base plane: `depositDuringEpoch` keeps `BackingInv`. -/
theorem backingInv_depositDuringEpoch (hacc : UpdateAccountingBackingNe)
    {ctx : Contracts.ExecutableCallContext} {amount : Uint256} {tr : Address}
    {s t : ContractState} {v : Uint256}
    (hD : DeploymentWiring s) (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hkey : s.readAddrSlot keyringSlot = zeroAddress) (hsl : Pending.StratBalLeSupply s)
    (hb : BackingInv s)
    (h : IdleCDOEpochVariant.depositDuringEpoch ctx amount tr s = .success v t) : BackingInv t := by
  have hw := hD.cdo
  have haS := hD.tranche_fresh.2.1
  have hbS := hD.tranche_fresh.2.2.2
  unfold IdleCDOEpochVariant.depositDuringEpoch at h
  gaddrK aaT haa
  ggetK e2 h2
  ggetK e3 h3
  have hc1b : (tr != aaT || e2 != 0 || e3 != 0) = false := by
    by_cases hb0 : (tr != aaT || e2 != 0 || e3 != 0) = true
    · rw [if_pos hb0] at h
      peel _rev _sr hrev
      exact absurd hrev revertCustomError_not_success
    · exact Bool.eq_false_iff.mpr hb0
  rw [hc1b] at h
  simp only [Bool.false_eq_true, if_false, pure_bind_c] at h
  have htr0 : tr = aaT := by
    by_cases htr_eq : tr = aaT
    · exact htr_eq
    · have hne_b : (tr != aaT) = true := bne_iff_ne.mpr htr_eq
      simp [hne_b] at hc1b
  have htr : tr = aaOf s ∨ tr = bbOf s := Or.inl (htr0.trans (haa.trans hw.aa_eq))
  gaddrK st hst
  have hst' : st = strategyOf s := hst.trans hw.strat_eq
  rw [hst'] at h
  peel sf s_sf hsf
  obtain ⟨_, hsfj⟩ := isSingleTrancheFixedRate_value hw.ne_strat hsf
  obtain ⟨e_sf, c_sf, r_sf, rfl⟩ := hsfj.exists'
  ggetK e6 h6
  peel now s2 hnow
  obtain ⟨_, hs2⟩ := ParetoCreditVault.Audit.Common.Exec.blockTimestamp_inv hnow
  obtain rfl := hs2.symm
  ggetK eed heed
  peel _g s3 hg
  obtain ⟨_, hs3⟩ := checkNotAllowed_success hg
  obtain rfl := hs3.symm
  peel snd s4 hsnd
  obtain ⟨rfl, hs4⟩ := msgSender_inv hsnd
  obtain rfl := hs4.symm
  peel al s5 hal
  obtain ⟨hal1, hal2⟩ := isWalletAllowed_true (by simpa using hkey) hal
  obtain rfl := hal2.symm
  subst hal1
  rw [if_pos rfl] at h
  exact dd_afterGate_backing hacc (ev := e_sf) (cg := c_sf) (rg := r_sf) href hw haS hbS htr hsl hb h

/-! ### Keyring plane: `depositAA`, `depositBB`, `depositDuringEpoch` -/

set_option maxHeartbeats 2500000 in
open ParetoCreditVault.Audit.Verity.Source.Steps in
/-- Keyring plane: `_deposit` keeps `BackingInv`. -/
theorem backingInv_epochDeposit_keyring (hacc : UpdateAccountingBackingNe)
    {ctx : Contracts.ExecutableCallContext} {allowed : Keyring.Allowed} {fails : Keyring.Reverts}
    {strat tok aa bb tr : Address} {amount : Uint256} {s t : ContractState} {v : Uint256}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : CdoWired strat tok aa bb s)
    (htr : tr = aa ∨ tr = bb) (htrS : tr ≠ strat)
    (hsl : Pending.StratBalLeSupply s) (hb : BackingInv s)
    (h : IdleCDOEpochVariantKeyring._deposit (Keyring.context ctx allowed fails) amount tr s =
      .success v t) : BackingInv t := by
  let kctx := Keyring.context ctx allowed fails
  have hrefK := Keyring.context_refines href allowed fails
  have htrn : s.thisAddress ≠ tr := by
    rcases htr with rfl | rfl
    · exact hw.ne_aa
    · exact hw.ne_bb
  unfold IdleCDOEpochVariantKeyring._deposit at h
  rw [if_pos rfl] at h
  peel p sp hp
  obtain ⟨hpv, hs⟩ := getStorage_inv hp
  obtain rfl := hs.symm
  peel _r sr hr
  obtain ⟨hreq, hs2⟩ := require_inv hr
  obtain rfl := hs2.symm
  clear hr hp
  dsimp only at h
  peel snd s2 hsnd
  obtain ⟨rfl, hs3⟩ := msgSender_inv hsnd
  obtain rfl := hs3.symm
  gaddrK kr hkr
  by_cases hkz : kr = zeroAddress
  on_goal 1 =>
    subst hkz
    rw [if_pos (by simp)] at h
    peelu
    let cg := s.calls
    let rg := s.returndata
  on_goal 2 =>
    rw [if_neg (by simpa using hkz)] at h
    ggetK policy hpolicy
    peel al sa hcall
    obtain ⟨_, hframe⟩ := Keyring.credential_success ctx allowed fails kr policy s.sender hcall
    obtain ⟨cg, rg, rfl⟩ := hframe
    have ht : al = true := by
      cases he : al
      · rw [he, if_neg (by decide)] at h
        peel err se herr
        exact absurd herr revertCustomError_not_success
      · rfl
    rw [ht, if_pos rfl] at h
    peelu
  all_goals
    gaddrK fr hfr
    gaddrK tk htk
    have e : tk = tok := htk.trans hw.tok_eq
    obtain rfl := e.symm
    peel donated s3 hdon
    obtain ⟨hdv, c1, r1, rfl⟩ := accounting_tokenBalance_value (s := withCallsRd s cg rg) hrefK hw.ne_tok hdon
    peel _t s4 htu
    have hx := transferUnderlyings_success (ctx := kctx) (s := withCallsRd s c1 r1) (dst := fr) (amount := donated)
      (fun e => hw.ne_tok (e.trans hw.tok_eq)) htu
    have e2 : withCallsRd s c1 r1 = withJ s s.events c1 r1 := rfl
    rw [e2, underlyingsToState_withJ] at hx
    have hsk : Jrnl (skimState s tok) s4 := by
      subst hfr hdv
      exact hx.of_withJ
    obtain ⟨e0, c0, r0, rfl⟩ := hsk.exists'
    have hAB : s.thisAddress.toNat ≠ (s.readAddrSlot tokenAddrSlot).toNat := fun e =>
      hw.ne_tok (Verity.Core.Address.toNat_injective _ _ (e.trans (congrArg Verity.Core.Address.toNat hw.tok_eq)))
    have hkS : AddrKeep s (skimState s tok) := keep_underlyingsTo s _ _ hAB
    have hwS := (hw.of_keep hkS).withJ' (e := e0) (c := c0) (r := r0)
    have hrefS := href_of_keep hrefK (hkS.trans (keep_withJ _ e0 c0 r0))
    by_cases hz : (amount == 0) = true
    · rw [if_pos hz] at h
      obtain ⟨hv, ht⟩ := pure_success.mp h
      rw [← ht]
      exact backingInv_withJ _ _ _ (backingInv_skimState hw hb)
    · rw [if_neg hz] at h
      peelu
      peel _gd s9 hgd
      obtain ⟨e1, c1', r1', rfl⟩ := (frame_jrnl (guarded_frame hrefS hwS hgd)).of_withJ.exists'
      peel acc s10 haccS
      obtain ⟨hJu', hBP, hslP⟩ := prelude_step hacc hrefK hw hb hsl haccS
      obtain ⟨e2', c2, r2, rfl⟩ := hJu'.exists'
      have hkU : AddrKeep s (epochPrelude s strat tok) := epochPrelude_keep hw
      have hwU := (hw.of_keep hkU).withJ' (e := e2') (c := c2) (r := r2)
      have hrefU := href_of_keep hrefK (hkU.trans (keep_withJ _ e2' c2 r2))
      have hsndU : (withJ (epochPrelude s strat tok) e2' c2 r2).sender = s.sender := hkU.sender_eq
      have hthisU : (withJ (epochPrelude s strat tok) e2' c2 r2).thisAddress = s.thisAddress := hkU.this_eq
      have htrU : (withJ (epochPrelude s strat tok) e2' c2 r2).thisAddress ≠ tr :=
        fun e => htrn (hthisU.symm.trans e)
      rw [show IdleCDOEpochVariantKeyring._depositInStrategy = IdleCDOEpochVariant._depositInStrategy from rfl] at h
      simp only [Keyring.shared_balance, Keyring.shared_transferFrom, Keyring.shared_mint,
        Keyring.shared_ratio, Keyring.shared_split, IdleCDOEpochVariant._depositInStrategy,
        bind_assoc_c, pure_bind_c] at h
      obtain ⟨-, hJc⟩ := epochDepositTail_success (ctx := kctx) (tr := tr) (tk := tok) (snd := s.sender)
        hrefU hwU htrU hsndU.symm hwU.tok_eq.symm h
      obtain ⟨hbound, hpos⟩ := epochDepositTail_facts (ctx := kctx) (tr := tr) (tk := tok) (snd := s.sender)
        hrefU hwU htrU htrS hsndU.symm hwU.tok_eq.symm h
      clear h
      rw [depositCore_withJ] at hJc hpos
      have hJc' : Jrnl (depositCore (epochPrelude s strat tok) strat tok tr
          (epochPrelude s strat tok).sender amount) t := hJc.of_withJ
      have hpos' : 0 < ((depositCore (epochPrelude s strat tok) strat tok tr
          (epochPrelude s strat tok).sender amount).storageWords (.contractSlot tr.toNat 2)).val := hpos
      have hbound' : amount > 0 → ((epochPrelude s strat tok).storageWords
          (.contractSlot strat.toNat 103)).val + amount.val < Core.Uint256.modulus := hbound
      have hwP : CdoWired strat tok aa bb (epochPrelude s strat tok) := hw.of_keep hkU
      exact backingInv_of_jrnl (backingInv_depositCore hBP hslP hwP htr htrS hbound' hpos') hJc'

open ParetoCreditVault.Audit.Verity.Source.Steps ParetoCreditVault.Audit.Verity.Source.Invariant in
/-- Keyring plane: `depositAA` keeps `BackingInv`. -/
theorem backingInv_depositAA_keyring (hacc : UpdateAccountingBackingNe)
    {ctx : Contracts.ExecutableCallContext} {allowed : Keyring.Allowed} {fails : Keyring.Reverts}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (hD : DeploymentWiring s) (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hsl : Pending.StratBalLeSupply s) (hb : BackingInv s)
    (h : IdleCDOEpochVariantKeyring.depositAA (Keyring.context ctx allowed fails) amount s =
      .success v t) : BackingInv t := by
  have hw := hD.cdo
  have haS := hD.tranche_fresh.2.1
  unfold IdleCDOEpochVariantKeyring.depositAA at h
  peel a s1 ha
  obtain ⟨ha', hs1⟩ := getStorageAddr_inv ha
  obtain rfl := hs1.symm
  peel m sm hm
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  have e : a = aaOf s := ha'.trans hw.aa_eq
  subst e
  exact backingInv_epochDeposit_keyring hacc href hw (.inl rfl) haS hsl hb hm

open ParetoCreditVault.Audit.Verity.Source.Steps ParetoCreditVault.Audit.Verity.Source.Invariant in
/-- Keyring plane: `depositBB` keeps `BackingInv`. -/
theorem backingInv_depositBB_keyring (hacc : UpdateAccountingBackingNe)
    {ctx : Contracts.ExecutableCallContext} {allowed : Keyring.Allowed} {fails : Keyring.Reverts}
    {amount : Uint256} {s t : ContractState} {v : Uint256}
    (hD : DeploymentWiring s) (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hsl : Pending.StratBalLeSupply s) (hb : BackingInv s)
    (h : IdleCDOEpochVariantKeyring.depositBB (Keyring.context ctx allowed fails) amount s =
      .success v t) : BackingInv t := by
  have hw := hD.cdo
  have hbS := hD.tranche_fresh.2.2.2
  unfold IdleCDOEpochVariantKeyring.depositBB at h
  peel en s1 hen
  obtain ⟨hen', hs1⟩ := getStorage_inv hen
  obtain rfl := hs1.symm
  peel _c s2 hc
  unfold IdleCDOEpochVariantKeyring._checkNotAuthorized at hc
  have hne : ¬ (en == 0) = true := by
    intro hz
    rw [if_pos hz] at hc
    exact revertCustomError_not_success hc
  rw [if_neg hne] at hc
  obtain ⟨-, rfl⟩ := pure_success.mp hc
  peel b s3 hb'
  obtain ⟨hb'', hs3⟩ := getStorageAddr_inv hb'
  obtain rfl := hs3.symm
  peel m sm hm
  obtain ⟨rfl, rfl⟩ := pure_success.mp h
  have e : b = bbOf s := hb''.trans hw.bb_eq
  subst e
  exact backingInv_epochDeposit_keyring hacc href hw (.inr rfl) hbS hsl hb hm

open ParetoCreditVault.Audit.Verity.Source.Steps ParetoCreditVault.Audit.Verity.Source.Invariant in
/-- Keyring plane: `depositDuringEpoch` keeps `BackingInv`. -/
theorem backingInv_depositDuringEpoch_keyring (hacc : UpdateAccountingBackingNe)
    {ctx : Contracts.ExecutableCallContext} {allowed : Keyring.Allowed} {fails : Keyring.Reverts}
    {amount : Uint256} {tr : Address} {s t : ContractState} {v : Uint256}
    (hD : DeploymentWiring s) (href : RefinesPareto ctx s.thisAddress (strategyOf s) (tokenOf s))
    (hsl : Pending.StratBalLeSupply s) (hb : BackingInv s)
    (h : IdleCDOEpochVariantKeyring.depositDuringEpoch (Keyring.context ctx allowed fails) amount tr s =
      .success v t) : BackingInv t := by
  have hw := hD.cdo
  have haS := hD.tranche_fresh.2.1
  have hbS := hD.tranche_fresh.2.2.2
  have hrefK := Keyring.context_refines href allowed fails
  unfold IdleCDOEpochVariantKeyring.depositDuringEpoch at h
  gaddrK aaT haa
  ggetK e2 h2
  ggetK e3 h3
  have hc1b : (tr != aaT || e2 != 0 || e3 != 0) = false := by
    by_cases hb0 : (tr != aaT || e2 != 0 || e3 != 0) = true
    · rw [if_pos hb0] at h
      peel _rev _sr hrev
      exact absurd hrev revertCustomError_not_success
    · exact Bool.eq_false_iff.mpr hb0
  rw [hc1b] at h
  simp only [Bool.false_eq_true, if_false, pure_bind_c] at h
  have htr0 : tr = aaT := by
    by_cases htr_eq : tr = aaT
    · exact htr_eq
    · have hne_b : (tr != aaT) = true := bne_iff_ne.mpr htr_eq
      simp [hne_b] at hc1b
  have htr : tr = aaOf s ∨ tr = bbOf s := Or.inl (htr0.trans (haa.trans hw.aa_eq))
  gaddrK st hst
  have hst' : st = strategyOf s := hst.trans hw.strat_eq
  rw [hst'] at h
  rw [show IdleCDOEpochVariantKeyring._isSingleTrancheFixedRate = IdleCDOEpochVariant._isSingleTrancheFixedRate from rfl] at h
  peel sf s_sf hsf
  obtain ⟨_, hsfj⟩ := isSingleTrancheFixedRate_value hw.ne_strat hsf
  obtain ⟨e_sf, c_sf, r_sf, rfl⟩ := hsfj.exists'
  ggetK e6 h6
  peel now s2 hnow
  obtain ⟨_, hs2⟩ := ParetoCreditVault.Audit.Common.Exec.blockTimestamp_inv hnow
  obtain rfl := hs2.symm
  ggetK eed heed
  peel _g s3 hg
  obtain ⟨_, hs3⟩ := checkNotAllowed_success hg
  obtain rfl := hs3.symm
  peel snd s4 hsnd
  obtain ⟨rfl, hs4⟩ := msgSender_inv hsnd
  obtain rfl := hs4.symm
  peel al s5 hal
  obtain ⟨_, cg, rg, hhal⟩ := Keyring.wallet_success ctx allowed fails s.sender hal
  rw [withCallsRd_withJ] at hhal
  subst hhal
  have htal : al = true := by
    cases he : al
    · rw [he, if_neg (by decide)] at h
      peel err se herr
      exact absurd herr revertCustomError_not_success
    · rfl
  rw [htal, if_pos rfl] at h
  exact dd_afterGate_backing hacc (ev := e_sf) (cg := cg) (rg := rg) hrefK hw haS hbS htr hsl hb h

/-- B2 (`Pending.BackingDeposit`), conditional on `UpdateAccountingBackingNe`. -/
theorem backingDeposit_proved_of (hacc : UpdateAccountingBackingNe) : Pending.BackingDeposit :=
  ⟨fun hD href hkey hsl hb h => backingInv_depositAA hacc hD href hkey hsl hb h,
   fun hD href hkey hsl hb h => backingInv_depositBB hacc hD href hkey hsl hb h,
   fun hD href hkey hsl hb h => backingInv_depositDuringEpoch hacc hD href hkey hsl hb h,
   fun hD href hsl hb h => backingInv_depositAA_keyring hacc hD href hsl hb h,
   fun hD href hsl hb h => backingInv_depositBB_keyring hacc hD href hsl hb h,
   fun hD href hsl hb h => backingInv_depositDuringEpoch_keyring hacc hD href hsl hb h⟩

/-- B2 (`Pending.BackingDeposit`), discharged via B0 (`updateAccounting_backing_ne`). -/
theorem backingDeposit_proved : Pending.BackingDeposit :=
  backingDeposit_proved_of BackingShardAccountingProof.updateAccounting_backing_ne

end ParetoCreditVault.Audit.Verity.Source.BackingShardDepositProof
