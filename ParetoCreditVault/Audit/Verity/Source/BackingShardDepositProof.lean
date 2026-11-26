import ParetoCreditVault.Audit.Verity.Source.BackingPending
import ParetoCreditVault.Audit.Verity.Source.BackingShardAccounting
import ParetoCreditVault.Audit.Verity.Source.FeeFloorShardDeposit
import ParetoCreditVault.Audit.Verity.Source.BackingShardWriteOff
import ParetoCreditVault.Audit.Verity.Source.Fidelity
import ParetoCreditVault.Audit.Verity.Source.ClaimCore

/-!
A-P2 backing, shard B2 (`depositAA` / `depositBB` / `depositDuringEpoch`, base and
keyring planes): `Pending.BackingDeposit` from the accounting-step statement
`BackingShardAccounting.UpdateAccountingBackingNe` (taken as a hypothesis until it lands).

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

end ParetoCreditVault.Audit.Verity.Source.BackingShardDepositProof
