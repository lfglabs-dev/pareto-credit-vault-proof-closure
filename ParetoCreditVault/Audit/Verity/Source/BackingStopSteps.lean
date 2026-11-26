import ParetoCreditVault.Audit.Verity.Source.BackingAccountingCash
import ParetoCreditVault.Audit.Verity.Source.BackingStop
import ParetoCreditVault.Audit.Verity.Source.BackingShardStop
import ParetoCreditVault.Audit.Verity.Source.Steps.StopValues
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossBurn
import ParetoCreditVault.Audit.Verity.Source.Steps.StopLossCollect
import ParetoCreditVault.Audit.Verity.Source.Steps.EpochDeposit

/-!
Step-level storage & backing effect lemmas for Gen-2 Backing B6 (`stopEpoch` and
`stopEpochWithDuration`).

Each helper establishes the exact effect on `StopW` (wiring + `isProgrammableBorrower = 0`),
`tokenBalOf`, `stratBalOf`, `navAAOf`, `navBBOf`, `unclaimedFeesOf`, `pendingMgmtFeesOf`,
and `SupplyZeroImpliesNavZero` for one atomic step of `stopS0..stopS7`.
-/

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

namespace ParetoCreditVault.Audit.Verity.Source.BackingStopSteps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy
open ParetoCreditVault.Audit.Verity.Source.Steps
open ParetoCreditVault.Audit.Verity.Source.StepsCdo
open ParetoCreditVault.Audit.Verity.Source.BackingDefs
open ParetoCreditVault.Audit.Verity.Source.BackingAccountingCash
open ParetoCreditVault.Audit.Verity.Source.BackingShardWriteOff

/-! ### 1. Arithmetic word helpers -/

theorem uint256_add_val_of_le {a b : Uint256} (h : a.val + b.val ≤ Core.MAX_UINT256) :
    (EVM.Uint256.add a b).val = a.val + b.val := by
  show (Core.Uint256.add a b).val = a.val + b.val
  unfold Core.Uint256.add
  rw [Core.Uint256.val_ofNat]
  have hlt : a.val + b.val < Core.Uint256.modulus := by
    have : Core.MAX_UINT256 + 1 = Core.Uint256.modulus := by decide
    omega
  exact Nat.mod_eq_of_lt hlt

theorem uint256_sub_val_of_le {a b : Uint256} (h : b.val ≤ a.val) :
    (EVM.Uint256.sub a b).val = a.val - b.val := by
  show (Core.Uint256.sub a b).val = a.val - b.val
  unfold Core.Uint256.sub
  rw [if_pos (show b.val ≤ a.val from h), Core.Uint256.val_ofNat]
  have ha : a.val < Core.Uint256.modulus := a.isLt
  exact Nat.mod_eq_of_lt (by omega)

/-! ### 2. Wiring invariant and preservation frame -/

/-- Minimal deployment wiring carried across every segment of `_stopEpoch`. -/
structure StopW (strat tok aa bb : Address) (s : ContractState) : Prop where
  wired : CdoWired strat tok aa bb s
  strat_token : wordToAddress (s.storageWords (.scoped strat.toNat (.addr IdleCreditVault.token.slot))) = tok
  pb0 : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0
  aa_ne_tok : aa ≠ tok
  aa_ne_strat : aa ≠ strat
  bb_ne_tok : bb ≠ tok
  bb_ne_strat : bb ≠ strat

theorem StopW.of_deployment {s : ContractState} (h : Invariant.DeploymentWiring s) :
    StopW (Invariant.strategyOf s) (Invariant.tokenOf s) (Invariant.aaOf s) (Invariant.bbOf s) s where
  wired := h.cdo
  strat_token := h.strategy_token
  pb0 := h.programmable_zero
  aa_ne_tok := h.tranche_fresh.1
  aa_ne_strat := h.tranche_fresh.2.1
  bb_ne_tok := h.tranche_fresh.2.2.1
  bb_ne_strat := h.tranche_fresh.2.2.2

theorem StopW.toStopInv {strat tok aa bb : Address} {s : ContractState}
    (h : StopW strat tok aa bb s) : StopInv strat tok aa s where
  base := {
    strat_eq := h.wired.strat_eq
    tok_eq := h.wired.tok_eq
    this_ne_strat := h.wired.ne_strat
    this_ne_tok := h.wired.ne_tok
    tok_ne_strat := h.wired.strat_ne_tok.symm
    wired := ⟨by
      rw [h.strat_token]; exact natne h.wired.ne_tok.symm, by
      change (wordToAddress (s.storageWords (.scoped strat.toNat (.addr 204)))).toNat ≠ _
      rw [h.wired.strat_tok]; exact natne h.wired.ne_tok.symm⟩
    pb0 := h.pb0
  }
  aa_eq := h.wired.aa_eq
  this_ne_aa := h.wired.ne_aa
  aa_ne_strat := h.aa_ne_strat

theorem StopW.of_keep {strat tok aa bb : Address} {s t : ContractState}
    (h : StopW strat tok aa bb s) (hk : AddrKeep s t)
    (hpb : t.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot =
      s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot) :
    StopW strat tok aa bb t where
  wired := h.wired.of_keep hk
  strat_token := by
    rw [← h.strat_token]
    exact congrArg wordToAddress (hk.keys (.scoped strat.toNat (.addr IdleCreditVault.token.slot))
      (fun e => h.wired.ne_strat (Core.Address.toNat_injective _ _ e.symm)))
  pb0 := hpb.trans h.pb0
  aa_ne_tok := h.aa_ne_tok
  aa_ne_strat := h.aa_ne_strat
  bb_ne_tok := h.bb_ne_tok
  bb_ne_strat := h.bb_ne_strat

theorem StopW.of_jrnl {strat tok aa bb : Address} {X t : ContractState}
    (h : StopW strat tok aa bb X) (hj : Jrnl X t) : StopW strat tok aa bb t :=
  h.of_keep ((AddrKeep.refl X).of_jrnl hj) (stopJrnl_readSlot hj _)

/-- Full backing & cash observation agreement between two states. -/
structure BackFrame (s t : ContractState) : Prop where
  this_eq : t.thisAddress = s.thisAddress
  addr_eq : ∀ n, t.readAddrSlot n = s.readAddrSlot n
  pb_eq : t.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot =
    s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot
  navAA_eq : navAAOf t = navAAOf s
  navBB_eq : navBBOf t = navBBOf s
  uf_eq : unclaimedFeesOf t = unclaimedFeesOf s
  pmf_eq : pendingMgmtFeesOf t = pendingMgmtFeesOf s
  stratBal_eq : stratBalOf t = stratBalOf s
  tokBal_eq : tokenBalOf t = tokenBalOf s
  supAA_eq : Price1Proof.supplyOf t (t.readAddrSlot IdleCDOCreditVault.AATranche.slot) =
    Price1Proof.supplyOf s (s.readAddrSlot IdleCDOCreditVault.AATranche.slot)
  supBB_eq : Price1Proof.supplyOf t (t.readAddrSlot IdleCDOCreditVault.BBTranche.slot) =
    Price1Proof.supplyOf s (s.readAddrSlot IdleCDOCreditVault.BBTranche.slot)
  strat_tok_eq : ∀ a n, a ≠ s.thisAddress →
    t.storageWords (.scoped a.toNat (.addr n)) = s.storageWords (.scoped a.toNat (.addr n))

theorem BackFrame.refl (s : ContractState) : BackFrame s s :=
  ⟨rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem BackFrame.trans {a b c : ContractState} (h1 : BackFrame a b) (h2 : BackFrame b c) :
    BackFrame a c where
  this_eq := h2.this_eq.trans h1.this_eq
  addr_eq := fun n => (h2.addr_eq n).trans (h1.addr_eq n)
  pb_eq := h2.pb_eq.trans h1.pb_eq
  navAA_eq := h2.navAA_eq.trans h1.navAA_eq
  navBB_eq := h2.navBB_eq.trans h1.navBB_eq
  uf_eq := h2.uf_eq.trans h1.uf_eq
  pmf_eq := h2.pmf_eq.trans h1.pmf_eq
  stratBal_eq := h2.stratBal_eq.trans h1.stratBal_eq
  tokBal_eq := h2.tokBal_eq.trans h1.tokBal_eq
  supAA_eq := h2.supAA_eq.trans h1.supAA_eq
  supBB_eq := h2.supBB_eq.trans h1.supBB_eq
  strat_tok_eq := fun x n hx =>
    (h2.strat_tok_eq x n (by rw [h1.this_eq]; exact hx)).trans (h1.strat_tok_eq x n hx)

theorem BackFrame.stopW {strat tok aa bb : Address} {s t : ContractState}
    (hf : BackFrame s t) (hw : StopW strat tok aa bb s) : StopW strat tok aa bb t where
  wired := {
    strat_eq := (hf.addr_eq _).trans hw.wired.strat_eq
    stratTok_eq := (hf.addr_eq _).trans hw.wired.stratTok_eq
    tok_eq := (hf.addr_eq _).trans hw.wired.tok_eq
    aa_eq := (hf.addr_eq _).trans hw.wired.aa_eq
    bb_eq := (hf.addr_eq _).trans hw.wired.bb_eq
    ne_strat := by rw [hf.this_eq]; exact hw.wired.ne_strat
    ne_tok := by rw [hf.this_eq]; exact hw.wired.ne_tok
    ne_aa := by rw [hf.this_eq]; exact hw.wired.ne_aa
    ne_bb := by rw [hf.this_eq]; exact hw.wired.ne_bb
    strat_ne_tok := hw.wired.strat_ne_tok
    strat_cdo := by
      rw [hf.this_eq, hf.strat_tok_eq strat 205 hw.wired.ne_strat.symm]
      exact hw.wired.strat_cdo
    strat_tok := by
      rw [hf.strat_tok_eq strat 204 hw.wired.ne_strat.symm]
      exact hw.wired.strat_tok
    aa_ne_bb := hw.wired.aa_ne_bb
  }
  strat_token := by
    rw [hf.strat_tok_eq strat IdleCreditVault.token.slot hw.wired.ne_strat.symm]
    exact hw.strat_token
  pb0 := hf.pb_eq.trans hw.pb0
  aa_ne_tok := hw.aa_ne_tok
  aa_ne_strat := hw.aa_ne_strat
  bb_ne_tok := hw.bb_ne_tok
  bb_ne_strat := hw.bb_ne_strat

theorem BackFrame.backingInv {s t : ContractState} (hf : BackFrame s t) (hb : BackingInv s) :
    BackingInv t where
  fees_le := by rw [hf.pmf_eq, hf.uf_eq]; exact hb.fees_le
  backing := by rw [hf.navAA_eq, hf.navBB_eq, hf.uf_eq, hf.pmf_eq, hf.stratBal_eq]; exact hb.backing
  supplyZero := ⟨fun h0 => by rw [hf.navAA_eq]; exact hb.navAA_zero (hf.supAA_eq ▸ h0),
    fun h0 => by rw [hf.navBB_eq]; exact hb.navBB_zero (hf.supBB_eq ▸ h0)⟩
  feeReceiver_ne := by rw [hf.addr_eq, hf.this_eq]; exact hb.feeReceiver_ne
  owner_ne := by rw [hf.addr_eq, hf.this_eq]; exact hb.owner_ne

theorem BackFrame.of_storage {s t : ContractState}
    (ht : t.thisAddress = s.thisAddress) (hsw : t.storageWords = s.storageWords) :
    BackFrame s t := by
  have hslot (n : Nat) : t.readSlot n = s.readSlot n := by
    simp [ContractState.readSlot, ContractState.storage, hsw]
  have hadr (n : Nat) : t.readAddrSlot n = s.readAddrSlot n := by
    simp [ContractState.readAddrSlot, ContractState.storageAddr, hsw]
  have hsup (a : Address) : Price1Proof.supplyOf t a = Price1Proof.supplyOf s a := by
    unfold Price1Proof.supplyOf
    rw [ht]
    split
    · exact hslot _
    · rw [hsw]
  exact ⟨ht, hadr, hslot _, congrArg Core.Uint256.val (hslot _), congrArg Core.Uint256.val (hslot _),
    congrArg Core.Uint256.val (hslot _), congrArg Core.Uint256.val (hslot _),
    by simp [stratBalOf, hadr, ht, hsw], by simp [tokenBalOf, hadr, ht, hsw],
    by rw [hadr]; exact hsup _, by rw [hadr]; exact hsup _, fun _ _ _ => by rw [hsw]⟩

theorem BackFrame.of_jrnl {X t : ContractState} (hj : Jrnl X t) : BackFrame X t := by
  obtain ⟨e, c, r, rfl⟩ := hj.exists'
  exact BackFrame.of_storage rfl rfl

theorem BackFrame.of_writeSlot {s : ContractState} (n : Nat) (v : Uint256)
    (h1 : n ≠ 222) (h2 : n ≠ 223) (h3 : n ≠ 225) (h4 : n ≠ 243) (h5 : n ≠ 2)
    (h6 : n ≠ IdleCDOEpochVariant.isProgrammableBorrower.slot) :
    BackFrame s (s.writeSlot n v) := by
  have hsup (a : Address) : Price1Proof.supplyOf (s.writeSlot n v) a = Price1Proof.supplyOf s a := by
    unfold Price1Proof.supplyOf
    rw [ContractState.thisAddress_writeSlot]
    split
    · exact ContractState.readSlot_writeSlot_other s (Ne.symm h5) v
    · simp [ContractState.storageWords_writeSlot]
  refine ⟨rfl, fun m => by simp [ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeSlot],
    ContractState.readSlot_writeSlot_other s (Ne.symm h6) v,
    congrArg Core.Uint256.val (ContractState.readSlot_writeSlot_other s (Ne.symm h1) v),
    congrArg Core.Uint256.val (ContractState.readSlot_writeSlot_other s (Ne.symm h2) v),
    congrArg Core.Uint256.val (ContractState.readSlot_writeSlot_other s (Ne.symm h3) v),
    congrArg Core.Uint256.val (ContractState.readSlot_writeSlot_other s (Ne.symm h4) v),
    by simp [stratBalOf, ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeSlot],
    by simp [tokenBalOf, ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeSlot],
    by simp only [ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeSlot]; exact hsup _,
    by simp only [ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeSlot]; exact hsup _,
    fun _ _ _ => by simp [ContractState.writeSlot]⟩

theorem BackFrame.of_withCallsRd {s : ContractState} (c : List ExternalCall) (r : List Nat) :
    BackFrame s (withCallsRd s c r) := BackFrame.of_storage rfl rfl

theorem BackFrame.of_withEvent {s : ContractState} (e : Event) :
    BackFrame s (withEvent s e) := BackFrame.of_storage rfl rfl

theorem BackFrame.of_viewRet {s t : ContractState} :
    BackFrame s (viewRet s t) := BackFrame.of_storage rfl rfl

/-! ### 3. Low-level ERC-20 and Tranche side conditions -/

theorem erc20_transfer_le {dst : Address} {amount : Uint256} {u t : ContractState} {v : Bool}
    (h : Tokens.ERC20.transfer dst amount u = .success v t) :
    amount.val ≤ (u.readMap 0 u.sender).val := by
  simp only [Tokens.ERC20.transfer, Tokens.ERC20._transfer, Tokens.ERC20._beforeTokenTransfer,
    Tokens.ERC20._afterTokenTransfer, Contracts.emit, bind_assoc_c, pure_bind_c] at h
  peel ow s1 h1; obtain ⟨rfl, rfl⟩ := msgSender_inv h1
  peel r1 s2 h2; obtain ⟨-, rfl⟩ := require_inv h2
  peel r2 s3 h3; obtain ⟨-, rfl⟩ := require_inv h3
  peel fb s4 h4; obtain ⟨rfl, rfl⟩ := getMapping_inv h4
  peel r3 s5 h5; obtain ⟨hr3, rfl⟩ := require_inv h5
  simpa [Tokens.ERC20._balances] using hr3

theorem erc20_transferFrom_le {src dst : Address} {amount : Uint256} {u t : ContractState} {v : Bool}
    (h : Tokens.ERC20.transferFrom src dst amount u = .success v t) :
    amount.val ≤ (u.readMap 0 src).val := by
  simp only [Tokens.ERC20.transferFrom, Tokens.ERC20._spendAllowance, Tokens.ERC20._approve,
    Tokens.ERC20._transfer, Tokens.ERC20._beforeTokenTransfer, Tokens.ERC20._afterTokenTransfer,
    Contracts.emit, bind_assoc_c, pure_bind_c, ite_bind_c] at h
  peel sp s1 h1; obtain ⟨rfl, rfl⟩ := msgSender_inv h1
  peel ca s2 h2; obtain ⟨rfl, rfl⟩ := getMapping2_inv h2
  split at h
  · peel r0 s3 h3; obtain ⟨-, rfl⟩ := require_inv h3
    peel r1 s4 h4; obtain ⟨-, rfl⟩ := require_inv h4
    peel r2 s5 h5; obtain ⟨-, rfl⟩ := require_inv h5
    peel wm s6 h6; obtain rfl := setMapping2_inv h6
    peel args s7 h7
    have hs7 : s7 = s5.writeMap2 Tokens.ERC20._allowances.slot src s5.sender
        (EVM.Uint256.sub (s5.readMap2 Tokens.ERC20._allowances.slot src s5.sender) amount) := by
      simp [List.mapM, List.mapM.loop, Contracts.EventArg.toWord, Verity.bind, Bind.bind,
        Verity.pure, Pure.pure] at h7
      exact h7.2.symm
    subst hs7
    peel em s7' h7'
    have hs7' : s7'.storageWords = (s5.writeMap2 Tokens.ERC20._allowances.slot src s5.sender
        (EVM.Uint256.sub (s5.readMap2 Tokens.ERC20._allowances.slot src s5.sender) amount)).storageWords := by
      simp [emitEvent] at h7'; rw [← h7']
    peel r3 s8 h8; obtain ⟨-, h8e⟩ := require_inv h8; subst s8
    peel r4 s9 h9; obtain ⟨-, h9e⟩ := require_inv h9; subst s9
    peel fb s10 h10; obtain ⟨hfb', h10e⟩ := getMapping_inv h10; subst s10; subst fb
    peel r5 s11 h11; obtain ⟨hr5, h11e⟩ := require_inv h11
    have hfb : s7'.readMap Tokens.ERC20._balances.slot src = s5.readMap 0 src := by
      simp [ContractState.readMap, ContractState.storageMap, hs7', ContractState.writeMap2,
        Tokens.ERC20._balances]
    rw [hfb] at hr5
    simpa using hr5
  · peel r3 s8 h8; obtain ⟨-, rfl⟩ := require_inv h8
    peel r4 s9 h9; obtain ⟨-, rfl⟩ := require_inv h9
    peel fb s10 h10; obtain ⟨rfl, rfl⟩ := getMapping_inv h10
    peel r5 s11 h11; obtain ⟨hr5, rfl⟩ := require_inv h11
    simpa [Tokens.ERC20._balances] using hr5

theorem erc20_mint_supply_ge {a : Address} {amount : Uint256} {u t : ContractState} {x : Unit}
    (h : Tokens.IdleCDOTranche._mint a amount u = .success x t) :
    (t.readSlot 2).val = (u.readSlot 2).val + amount.val := by
  simp only [Tokens.IdleCDOTranche._mint, Tokens.IdleCDOTranche._beforeTokenTransfer,
    Tokens.IdleCDOTranche._afterTokenTransfer, Contracts.emit, bind_assoc_c, pure_bind_c] at h
  peel r1 s1 h1; obtain ⟨-, hs1⟩ := require_inv h1; subst s1
  peel sup s2 h2; obtain ⟨hsup, hs2⟩ := getStorage_inv h2; subst s2; subst sup
  peel nsup s3 h3; obtain ⟨ha, hs3⟩ := addU_success.mp h3; subst s3
  peel ws s4 h4; have hs4 := setStorage_inv h4; subst s4
  peel bal s5 h5; obtain ⟨hbal, hs5⟩ := getMapping_inv h5; subst s5; subst bal
  peel wm s6 h6; have hs6 := setMapping_inv h6; subst s6
  peel args s7 h7
  have hs7 : s7.storageWords = (mapState (u.writeSlot Tokens.IdleCDOTranche._totalSupply.slot nsup)
      Tokens.IdleCDOTranche._balances.slot a
      (EVM.Uint256.add (u.readMap Tokens.IdleCDOTranche._balances.slot a) amount)).storageWords := by
    simp [List.mapM, List.mapM.loop, Contracts.EventArg.toWord, Verity.bind, Bind.bind,
      Verity.pure, Pure.pure] at h7
    rw [← h7.2]
  peel em s8 h8
  have hs8 : s8.storageWords = s7.storageWords := by
    simp [emitEvent] at h8; rw [← h8]
  obtain ⟨-, hfin⟩ := pure_success.mp h; subst t
  have hv := (safeAddU_some ha).1
  have hr : s8.readSlot 2 = nsup := by
    simp [ContractState.readSlot, ContractState.storage, hs8, hs7, mapState, ContractState.writeMap,
      ContractState.writeSlot, Tokens.IdleCDOTranche._totalSupply]
  rw [hr, hv]; rfl

theorem tranche_mint_pos {a : Address} {amount : Uint256} {u t : ContractState} {x : Unit}
    (h : Tokens.IdleCDOTranche.mint a amount u = .success x t) :
    0 < (t.readSlot 2).val := by
  unfold Tokens.IdleCDOTranche.mint at h
  peel snd s1 h1; obtain ⟨rfl, rfl⟩ := msgSender_inv h1
  peel mnt s2 h2; obtain ⟨rfl, rfl⟩ := getStorageAddr_inv h2
  peel req s3 h3; obtain ⟨-, rfl⟩ := require_inv h3
  peel sup s4 h4; obtain ⟨rfl, rfl⟩ := getStorage_inv h4
  by_cases hz : (s4.readSlot Tokens.IdleCDOTranche._totalSupply.slot == 0) = true
  · rw [if_pos hz] at h
    peel m1 s5 hm1
    have h1s := erc20_mint_supply_ge hm1
    peel rst s6 hrst; obtain ⟨-, rfl⟩ := subU_success.mp hrst
    peelu
    have h2s := erc20_mint_supply_ge h
    have hmin : (Tokens.IdleCDOTranche.MIN_LIQUIDITY).val = 1000 := by decide
    omega
  · rw [if_neg hz] at h
    peelu
    have h2s := erc20_mint_supply_ge h
    have hne : (s4.readSlot 2).val ≠ 0 := by
      intro h0
      apply hz
      simp only [beq_iff_eq]
      exact Core.Uint256.ext h0
    omega

/-! ### 4. Token movement lemmas (`_transferUnderlyings`, `_transferFeeUnderlyings`, `getFundsFromBorrower`, `collectWithdrawFunds`) -/

private theorem erc20Move_src_ne_dst (w : ContractState) (src dst : Address) (amt : Uint256)
    (hne : dst ≠ src) :
    (erc20Move w src dst amt).storageWords (.map 0 src) = EVM.Uint256.sub (w.readMap 0 src) amt := by
  unfold erc20Move
  simp only [mapState, ContractState.storageWords_writeMap]
  rw [if_neg (by simpa using hne.symm), if_pos (by simp)]

private theorem erc20Move_dst_ne_src (w : ContractState) (src dst : Address) (amt : Uint256)
    (hne : dst ≠ src) :
    (erc20Move w src dst amt).storageWords (.map 0 dst) = EVM.Uint256.add (w.readMap 0 dst) amt := by
  unfold erc20Move
  simp only [mapState, ContractState.storageWords_writeMap, ContractState.readMap,
    ContractState.storageMap]
  rw [if_pos (by simp), if_neg (by simpa using hne)]

private theorem erc20TransferFromState_bal (w : ContractState) (src dst a : Address) (amt : Uint256) :
    (erc20TransferFromState w src dst amt).storageWords (.map 0 a) =
      (erc20Move w src dst amt).storageWords (.map 0 a) := by
  unfold erc20TransferFromState
  dsimp only
  split
  · rfl
  · unfold erc20Move
    simp [mapState, ContractState.storageWords_writeMap, ContractState.readMap,
      ContractState.storageMap, ContractState.writeMap2]

/-- Effect of `_transferUnderlyings ctx dst amount` when `dst ≠ thisAddress`. -/
theorem transferUnderlyings_effect {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb dst : Address} {amount : Uint256} {s t : ContractState}
    (hw : StopW strat tok aa bb s) (hdst : dst ≠ s.thisAddress)
    (h : IdleCDOEpochVariant._transferUnderlyings ctx dst amount s = .success () t) :
    StopW strat tok aa bb t ∧
      t.thisAddress = s.thisAddress ∧
      (∀ n, t.readAddrSlot n = s.readAddrSlot n) ∧
      navAAOf t = navAAOf s ∧ navBBOf t = navBBOf s ∧
      unclaimedFeesOf t = unclaimedFeesOf s ∧ pendingMgmtFeesOf t = pendingMgmtFeesOf s ∧
      stratBalOf t = stratBalOf s ∧
      SupplyZeroImpliesNavZero t = SupplyZeroImpliesNavZero s ∧
      amount.val ≤ tokenBalOf s ∧
      tokenBalOf t = tokenBalOf s - amount.val := by
  have hneTok : s.thisAddress ≠ s.readAddrSlot tokenAddrSlot := by
    rw [show s.readAddrSlot tokenAddrSlot = tok from hw.wired.tok_eq]; exact hw.wired.ne_tok
  have hj : Jrnl (underlyingsToState s dst amount) t :=
    transferUnderlyings_success (ctx := ctx) hneTok h
  have hle : amount.val ≤ tokenBalOf s := by
    unfold IdleCDOEpochVariant._transferUnderlyings at h
    by_cases hz : (amount == 0) = true
    · have ha0 : amount.val = 0 := congrArg Core.Uint256.val (beq_iff_eq.mp hz)
      omega
    · rw [if_neg hz] at h
      peel tk s1 htk; obtain ⟨htk', hs1⟩ := getStorageAddr_inv htk; subst s1; subst tk
      unfold IdleCDOEpochVariant._safeTransfer at h
      peel ok s2 hhop; obtain ⟨-, hs2⟩ := require_inv h
      obtain ⟨u, hu, -⟩ := (hopCall_success hneTok).mp hhop
      have hl := erc20_transfer_le hu
      have hbal : (s.enterHop s.thisAddress (s.readAddrSlot tokenAddrSlot)).readMap 0
          (s.enterHop s.thisAddress (s.readAddrSlot tokenAddrSlot)).sender =
          s.storageWords (.scoped (s.readAddrSlot tokenAddrSlot).toNat (.map 0 s.thisAddress)) := by
        show ((s.enterHop s.thisAddress (s.readAddrSlot tokenAddrSlot)).storageWords (.map 0 s.thisAddress)) = _
        exact ClaimCore.enterHop_plainNonSlot s s.thisAddress _ (.map 0 s.thisAddress) rfl
      rw [hbal] at hl
      exact hl
  have hk : AddrKeep s t :=
    (keep_underlyingsTo s dst amount (natne hneTok)).of_jrnl hj
  have hsw (k : StorageKey) (hk1 : ¬ OwnAlias s.thisAddress.toNat k) (hk2 : WfKey k)
      (hk3 : ¬ (k = .scoped tok.toNat (.map 0 s.thisAddress) ∨ k = .scoped tok.toNat (.map 0 dst))) :
      t.storageWords k = s.storageWords k := by
    rw [hj.sw]
    exact underlyingsTo_frame s dst amount k hk1 hk2 (by rwa [show s.readAddrSlot tokenAddrSlot = tok from hw.wired.tok_eq])
  have hslot (n : Nat) : t.readSlot n = s.readSlot n := by
    rw [readSlot_eq_sw, readSlot_eq_sw]
    exact hsw (.slot n) (by simp [OwnAlias]) trivial (by simp)
  have hadr (n : Nat) : t.readAddrSlot n = s.readAddrSlot n :=
    congrArg wordToAddress (hk.keys (.addr n) trivial)
  have hsup (tr : Address) (hne : s.thisAddress ≠ tr) :
      Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr := by
    unfold Price1Proof.supplyOf
    rw [hk.this_eq, if_neg hne, if_neg hne]
    exact hsw (.contractSlot tr.toNat 2) (by simpa [OwnAlias] using natne hne.symm) trivial (by simp)
  have htok : tokenBalOf t = tokenBalOf s - amount.val := by
    show (t.storageWords (.scoped (t.readAddrSlot 207).toNat (.map 0 t.thisAddress))).val =
      (s.storageWords (.scoped (s.readAddrSlot 207).toNat (.map 0 s.thisAddress))).val - amount.val
    rw [hadr, hk.this_eq, hj.sw]
    unfold underlyingsToState
    by_cases hz : (amount == 0) = true
    · rw [if_pos hz]
      have ha0 : amount.val = 0 := congrArg Core.Uint256.val (beq_iff_eq.mp hz)
      omega
    · rw [if_neg hz]
      have hval := hopEffect_sw_val s (s.readAddrSlot tokenAddrSlot)
        (fun w => erc20TransferState w dst amount)
        (.scoped (s.readAddrSlot tokenAddrSlot).toNat (.map 0 s.thisAddress)) (WfKey.hop rfl)
      change ((hopEffect s (s.readAddrSlot tokenAddrSlot)
        (fun w => erc20TransferState w dst amount)).storageWords
          (.scoped (s.readAddrSlot tokenAddrSlot).toNat (.map 0 s.thisAddress))).val = _
      rw [hval]
      simp only [toInner, beq_self_eq_true, ↓reduceIte, StorageKey.isPlainNonSlot, erc20TransferState]
      rw [show (s.enterHop s.thisAddress (s.readAddrSlot tokenAddrSlot)).sender = s.thisAddress from rfl]
      rw [erc20Move_src_ne_dst _ _ _ _ hdst]
      have hin : (s.enterHop s.thisAddress (s.readAddrSlot tokenAddrSlot)).readMap 0 s.thisAddress =
          s.storageWords (.scoped (s.readAddrSlot tokenAddrSlot).toNat (.map 0 s.thisAddress)) :=
        ClaimCore.enterHop_plainNonSlot s s.thisAddress _ (.map 0 s.thisAddress) rfl
      show (EVM.Uint256.sub ((s.enterHop s.thisAddress (s.readAddrSlot tokenAddrSlot)).readMap 0 s.thisAddress) amount).val = _
      rw [hin]
      exact uint256_sub_val_of_le hle
  refine ⟨hw.of_keep hk (hslot _), hk.this_eq, hadr,
    congrArg Core.Uint256.val (hslot 222), congrArg Core.Uint256.val (hslot 223),
    congrArg Core.Uint256.val (hslot 225), congrArg Core.Uint256.val (hslot 243), ?_, ?_, hle, htok⟩
  · show (t.storageWords (.scoped (t.readAddrSlot 213).toNat (.map 101 t.thisAddress))).val =
      (s.storageWords (.scoped (s.readAddrSlot 213).toNat (.map 101 s.thisAddress))).val
    rw [hadr, hk.this_eq, hw.wired.stratTok_eq]
    exact congrArg Core.Uint256.val
      (hsw _ (by simpa [OwnAlias] using natne hw.wired.ne_strat.symm) rfl (by simp))
  · unfold SupplyZeroImpliesNavZero
    rw [hadr, hadr, show s.readAddrSlot IdleCDOCreditVault.AATranche.slot = aa from hw.wired.aa_eq,
      show s.readAddrSlot IdleCDOCreditVault.BBTranche.slot = bb from hw.wired.bb_eq,
      hsup aa hw.wired.ne_aa, hsup bb hw.wired.ne_bb]
    simp only [navAAOf, navBBOf, hslot]

/-- Effect of `_transferFeeUnderlyings ctx amount` when `feeReceiver ≠ cdo` and `owner ≠ cdo`. -/
theorem transferFeeUnderlyings_effect {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {s t : ContractState}
    (hw : StopW strat tok aa bb s)
    (hfr : s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ≠ s.thisAddress)
    (hown : s.readAddrSlot IdleCDOEpochVariant._owner.slot ≠ s.thisAddress)
    (h : IdleCDOEpochVariant._transferFeeUnderlyings ctx amount s = .success () t) :
    StopW strat tok aa bb t ∧
      t.thisAddress = s.thisAddress ∧
      (∀ n, t.readAddrSlot n = s.readAddrSlot n) ∧
      navAAOf t = navAAOf s ∧ navBBOf t = navBBOf s ∧
      unclaimedFeesOf t = unclaimedFeesOf s ∧ pendingMgmtFeesOf t = pendingMgmtFeesOf s ∧
      stratBalOf t = stratBalOf s ∧
      SupplyZeroImpliesNavZero t = SupplyZeroImpliesNavZero s ∧
      amount.val ≤ tokenBalOf s ∧
      tokenBalOf t = tokenBalOf s - amount.val := by
  unfold IdleCDOEpochVariant._transferFeeUnderlyings at h
  peel frAmt s1 h1
  obtain ⟨-, rfl⟩ := stopFeeReceiverAmount_value h1
  peel fr s2 h2; obtain ⟨rfl, rfl⟩ := getStorageAddr_inv h2
  peel u1 s3 h3
  obtain ⟨hw3, ht3, ha3, hA3, hB3, huf3, hpm3, hsb3, hsz3, hle3, htb3⟩ :=
    transferUnderlyings_effect hw hfr h3
  unfold IdleCDOEpochVariant.owner at h
  peel ow s4 h4; obtain ⟨rfl, rfl⟩ := getStorageAddr_inv h4
  peel rest s5 h5; obtain ⟨hsub, rfl⟩ := subU_success.mp h5
  obtain ⟨hfrLe, hrestVal⟩ := safeSubU_some hsub
  have hown3 : s5.readAddrSlot IdleCDOEpochVariant._owner.slot ≠ s5.thisAddress := by
    rw [ha3, ht3]; exact hown
  obtain ⟨hw4, ht4, ha4, hA4, hB4, huf4, hpm4, hsb4, hsz4, hle4, htb4⟩ :=
    transferUnderlyings_effect hw3 hown3 h
  refine ⟨hw4, ht4.trans ht3, fun n => (ha4 n).trans (ha3 n),
    hA4.trans hA3, hB4.trans hB3, huf4.trans huf3, hpm4.trans hpm3, hsb4.trans hsb3,
    hsz4.trans hsz3, by omega, by omega⟩

/-- Effect of `(getFundsFromBorrower ctx amount).selfCall` from a zero-cash CDO state:
it preserves `StopW` and `BackingInv` fields and sets `tokenBalOf t = amount.val`. -/
theorem getFundsFromBorrower_effect {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {s t : ContractState}
    (hw : StopW strat tok aa bb s) (hcash : tokenBalOf s = 0)
    (h : (IdleCDOEpochVariant.getFundsFromBorrower ctx amount).selfCall s = .success () t) :
    StopW strat tok aa bb t ∧
      t.thisAddress = s.thisAddress ∧
      (∀ n, t.readAddrSlot n = s.readAddrSlot n) ∧
      navAAOf t = navAAOf s ∧ navBBOf t = navBBOf s ∧
      unclaimedFeesOf t = unclaimedFeesOf s ∧ pendingMgmtFeesOf t = pendingMgmtFeesOf s ∧
      stratBalOf t = stratBalOf s ∧
      SupplyZeroImpliesNavZero t = SupplyZeroImpliesNavZero s ∧
      tokenBalOf t = amount.val := by
  obtain ⟨q, hq, rfl⟩ := selfCall_success.mp h
  have h := hq
  clear hq
  unfold IdleCDOEpochVariant.getFundsFromBorrower at h
  peel snd s1 h1; obtain ⟨rfl, rfl⟩ := msgSender_inv h1
  peel self s2 h2; obtain ⟨rfl, rfl⟩ := contractAddress_inv h2
  peel c s3 h3; obtain ⟨-, rfl⟩ := stopEpoch_checkNotAllowed_success _ _ _ h3
  peel b s4 h4
  obtain ⟨-, hj4⟩ := borrower_value (strat := strat)
    (s := { s with sender := s.thisAddress, msgValue := 0, returndata := [] })
    hw.wired.ne_strat hw.wired.strat_eq h4
  obtain ⟨e4, c4, r4, hs4⟩ := hj4.exists'
  subst s4
  set s0 : ContractState := withJ { s with sender := s.thisAddress, msgValue := 0, returndata := [] } e4 c4 r4
  have hneTok : s0.thisAddress ≠ s0.readAddrSlot tokenAddrSlot := by
    change s.thisAddress ≠ s.readAddrSlot tokenAddrSlot
    rw [show s.readAddrSlot tokenAddrSlot = tok from hw.wired.tok_eq]; exact hw.wired.ne_tok
  have hj : Jrnl (underlyingsFromState s0 b s.thisAddress amount) q :=
    transferUnderlyingsFrom_success (ctx := ctx) hneTok h
  have hthisS0 : s0.thisAddress = s.thisAddress := rfl
  have hk_inner : AddrKeep s0 q := (keep_underlyingsFrom s0 b s.thisAddress amount (natne hneTok)).of_jrnl hj
  have hk : AddrKeep s { q with sender := s.sender, thisAddress := s.thisAddress, msgValue := s.msgValue } :=
    ⟨rfl, rfl, fun k hk' => by
      change q.storageWords k = s.storageWords k
      exact hk_inner.keys k hk'⟩
  have hsw (k : StorageKey) (hk1 : ¬ OwnAlias s.thisAddress.toNat k) (hk2 : WfKey k)
      (hk3 : ¬ (k = .scoped tok.toNat (.map 0 b) ∨ k = .scoped tok.toNat (.map 0 s.thisAddress) ∨
        k = .scoped tok.toNat (.map2 1 b s.thisAddress))) :
      q.storageWords k = s.storageWords k := by
    rw [hj.sw]
    exact underlyingsFrom_frame s0 b s.thisAddress amount k hk1 hk2
      (by simpa only [hthisS0, show s0.readAddrSlot tokenAddrSlot = tok from hw.wired.tok_eq] using hk3)
  have hslot (n : Nat) :
      ({ q with sender := s.sender, thisAddress := s.thisAddress, msgValue := s.msgValue } : ContractState).readSlot n =
        s.readSlot n := by
    change q.storageWords (.slot n) = s.storageWords (.slot n)
    exact hsw (.slot n) (by simp [OwnAlias]) trivial (by simp)
  have hadr (n : Nat) :
      ({ q with sender := s.sender, thisAddress := s.thisAddress, msgValue := s.msgValue } : ContractState).readAddrSlot n =
        s.readAddrSlot n :=
    congrArg wordToAddress (hk.keys (.addr n) trivial)
  have hsup (tr : Address) (hne : s.thisAddress ≠ tr) :
      Price1Proof.supplyOf { q with sender := s.sender, thisAddress := s.thisAddress, msgValue := s.msgValue } tr =
        Price1Proof.supplyOf s tr := by
    unfold Price1Proof.supplyOf
    rw [if_neg hne, if_neg hne]
    exact hsw (.contractSlot tr.toNat 2) (by simpa [OwnAlias] using natne hne.symm) trivial (by simp)
  have htok : tokenBalOf { q with sender := s.sender, thisAddress := s.thisAddress, msgValue := s.msgValue } =
      amount.val := by
    show (q.storageWords (.scoped (q.readAddrSlot 207).toNat (.map 0 s.thisAddress))).val = amount.val
    have h207 : q.readAddrSlot 207 = tok := (hadr 207).trans hw.wired.tok_eq
    rw [h207, hj.sw]
    unfold underlyingsFromState
    have hc : (s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress))).val = 0 := by
      simpa [tokenBalOf, show s.readAddrSlot IdleCDOCreditVault.token.slot = tok from hw.wired.tok_eq] using hcash
    by_cases hz : (amount == 0) = true
    · rw [if_pos hz]
      have ha0 : amount.val = 0 := congrArg Core.Uint256.val (beq_iff_eq.mp hz)
      exact hc.trans ha0.symm
    · rw [if_neg hz]
      have hne_b : s.thisAddress ≠ b := by
        intro heq
        subst heq
        unfold IdleCDOEpochVariant._transferUnderlyingsFrom at h
        rw [if_neg hz] at h
        peel tk' s5 htk'; obtain ⟨htk', hs5⟩ := getStorageAddr_inv htk'; subst s5; subst tk'
        unfold IdleCDOEpochVariant._safeTransferFrom at h
        peel ok' s6 hhop'; obtain ⟨-, hs6⟩ := require_inv h
        obtain ⟨u', hu', -⟩ := (hopCall_success hneTok).mp hhop'
        have hl := erc20_transferFrom_le hu'
        have hbal : (s0.enterHop s0.thisAddress (s0.readAddrSlot tokenAddrSlot)).readMap 0 s.thisAddress =
            s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) := by
          rw [show s0.readAddrSlot tokenAddrSlot = tok from hw.wired.tok_eq]
          exact ClaimCore.enterHop_plainNonSlot s0 s0.thisAddress tok (.map 0 s.thisAddress) rfl
        rw [hbal] at hl
        have ha0 : amount = 0 := Core.Uint256.ext (by simp only [Core.Uint256.val_zero]; omega)
        exact hz (beq_iff_eq.mpr ha0)
      have hs0tok : s0.readAddrSlot tokenAddrSlot = tok := hw.wired.tok_eq
      rw [hs0tok]
      have hval := hopEffect_sw_val s0 tok
        (fun w => erc20TransferFromState w b s.thisAddress amount)
        (.scoped tok.toNat (.map 0 s.thisAddress)) (WfKey.hop rfl)
      rw [hval]
      simp only [toInner, beq_self_eq_true, ↓reduceIte, StorageKey.isPlainNonSlot]
      rw [erc20TransferFromState_bal, erc20Move_dst_ne_src _ _ _ _ hne_b]
      have hin : (s0.enterHop s0.thisAddress tok).readMap 0 s.thisAddress =
          s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) :=
        ClaimCore.enterHop_plainNonSlot s0 s0.thisAddress tok (.map 0 s.thisAddress) rfl
      rw [hin]
      have h0 : s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) = 0 := Core.Uint256.ext hc
      rw [h0, uint256_add_val_of_le (by
        have hlt : amount.val < 2 ^ 256 := amount.isLt
        have hm : Core.MAX_UINT256 = 2 ^ 256 - 1 := by decide
        have hz0 : (0 : Uint256).val = 0 := rfl
        rw [hz0, hm]
        omega)]
      simp only [Core.Uint256.val_zero, Nat.zero_add]
  refine ⟨hw.of_keep hk (hslot _), rfl, hadr,
    congrArg Core.Uint256.val (hslot 222), congrArg Core.Uint256.val (hslot 223),
    congrArg Core.Uint256.val (hslot 225), congrArg Core.Uint256.val (hslot 243), ?_, ?_, htok⟩
  · show (q.storageWords (.scoped (q.readAddrSlot 213).toNat (.map 101 s.thisAddress))).val =
      (s.storageWords (.scoped (s.readAddrSlot 213).toNat (.map 101 s.thisAddress))).val
    have h213 : q.readAddrSlot 213 = strat := (hadr 213).trans hw.wired.stratTok_eq
    rw [h213, hw.wired.stratTok_eq]
    exact congrArg Core.Uint256.val
      (hsw _ (by simpa [OwnAlias] using natne hw.wired.ne_strat.symm) rfl (by simp))
  · unfold SupplyZeroImpliesNavZero
    rw [hadr, hadr, show s.readAddrSlot IdleCDOCreditVault.AATranche.slot = aa from hw.wired.aa_eq,
      show s.readAddrSlot IdleCDOCreditVault.BBTranche.slot = bb from hw.wired.bb_eq,
      hsup aa hw.wired.ne_aa, hsup bb hw.wired.ne_bb]
    simp only [navAAOf, navBBOf, hslot]

/-- Effect of `_strategyCollectWithdrawFunds ctx strat amount` (both normal and loss-adjusted paths). -/
theorem collectWithdrawFunds_effect {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {s t : ContractState}
    (hw : StopW strat tok aa bb s)
    (h : IdleCDOEpochVariant._strategyCollectWithdrawFunds ctx strat amount s = .success () t) :
    StopW strat tok aa bb t ∧
      t.thisAddress = s.thisAddress ∧
      (∀ n, t.readAddrSlot n = s.readAddrSlot n) ∧
      navAAOf t = navAAOf s ∧ navBBOf t = navBBOf s ∧
      unclaimedFeesOf t = unclaimedFeesOf s ∧ pendingMgmtFeesOf t = pendingMgmtFeesOf s ∧
      stratBalOf t = stratBalOf s ∧
      SupplyZeroImpliesNavZero t = SupplyZeroImpliesNavZero s ∧
      amount.val ≤ tokenBalOf s ∧
      tokenBalOf t = tokenBalOf s - amount.val := by
  have hSI := hw.toStopInv
  have hUT : strat ≠ stratTok s strat IdleCreditVault.underlyingToken.slot := by
    change strat ≠ wordToAddress (s.storageWords (.scoped strat.toNat (.addr 204)))
    rw [hw.wired.strat_tok]; exact hw.wired.strat_ne_tok
  have hj := stopLossCollectHop_success hSI hUT h
  have hk : AddrKeep s t := (keep_stopLossCollectHop amount hSI hUT).of_jrnl hj
  have hle : amount.val ≤ tokenBalOf s := by
    by_cases hz : (amount != 0) = true
    · change Contract.hopCall strat (IdleCreditVault.collectWithdrawFunds ctx amount) s = .success () t at h
      obtain ⟨post, hp, -⟩ := (hopCall_success hw.wired.ne_strat).mp h
      have h := hp
      clear hp
      rw [lossCollect_cps_segments] at h
      peel u1 s1 h1; have hs1 := stopEpoch_onlyCdo_state _ _ _ h1; subst s1
      peel b s2 h2; obtain ⟨rfl, rfl⟩ := getStorage_inv h2
      obtain ⟨u, rfl, htr⟩ := lossCollectBasisCps_success h
      have h := htr
      clear htr
      unfold lossCollectTransfer at h
      rw [if_pos hz] at h
      peel tk s3 h3; obtain ⟨rfl, rfl⟩ := getStorageAddr_inv h3
      peel cd s4 h4; obtain ⟨rfl, rfl⟩ := getStorageAddr_inv h4
      peel slf s5 h5; obtain ⟨rfl, rfl⟩ := contractAddress_inv h5
      unfold IdleCreditVault._safeTransferFrom at h
      peel ok s6 hhop; obtain ⟨-, rfl⟩ := require_inv h
      have hkB := keep_lossCollectBasisState (s.enterHop s.thisAddress strat) amount
      have htk_eq : (lossCollectBasisState (s.enterHop s.thisAddress strat) amount).readAddrSlot
          IdleCreditVault.underlyingToken.slot = tok := by
        change wordToAddress ((lossCollectBasisState (s.enterHop s.thisAddress strat) amount).storageWords (.addr 204)) = tok
        rw [hkB.keys (.addr 204) trivial]
        exact hw.wired.strat_tok
      have hcd_eq : (lossCollectBasisState (s.enterHop s.thisAddress strat) amount).readAddrSlot
          IdleCreditVault.idleCDO.slot = s.thisAddress := by
        change wordToAddress ((lossCollectBasisState (s.enterHop s.thisAddress strat) amount).storageWords (.addr 205)) = s.thisAddress
        rw [hkB.keys (.addr 205) trivial]
        exact hw.wired.strat_cdo
      have hthis_eq : (lossCollectBasisState (s.enterHop s.thisAddress strat) amount).thisAddress = strat := hkB.this_eq
      rw [htk_eq, hcd_eq] at hhop
      obtain ⟨utok, hutok, -⟩ := (hopCall_success (by rw [hthis_eq]; exact hw.wired.strat_ne_tok)).mp hhop
      have hlt := erc20_transferFrom_le hutok
      have hbal : ((lossCollectBasisState (s.enterHop s.thisAddress strat) amount).enterHop strat tok).readMap 0 s.thisAddress =
          s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) := by
        have h1' : ((lossCollectBasisState (s.enterHop s.thisAddress strat) amount).enterHop strat tok).storageWords (.map 0 s.thisAddress) =
            (lossCollectBasisState (s.enterHop s.thisAddress strat) amount).storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) :=
          ClaimCore.enterHop_plainNonSlot _ strat tok (.map 0 s.thisAddress) rfl
        have h2' : (lossCollectBasisState (s.enterHop s.thisAddress strat) amount).storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) =
            (s.enterHop s.thisAddress strat).storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) := by
          unfold lossCollectBasisState lossRecoveryCommitState
          dsimp only
          split <;> simp [ContractState.writeSlot, ContractState.writeMapUint]
        have h3' : (s.enterHop s.thisAddress strat).storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) =
            s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) :=
          ContractState.switchSlotWorld_scoped_other s s.thisAddress.toNat strat.toNat tok.toNat
            (.map 0 s.thisAddress) (natne hw.wired.ne_tok.symm)
        exact h1'.trans (h2'.trans h3')
      rw [hthis_eq] at hlt
      rw [hbal] at hlt
      simpa [tokenBalOf, show s.readAddrSlot IdleCDOCreditVault.token.slot = tok from hw.wired.tok_eq] using hlt
    · have ha0 : amount = 0 := by simpa [bne_iff_ne] using hz
      rw [ha0]; exact Nat.zero_le _
  have hloss_sw (e : ContractState) (p : StorageKey) (hp : ¬ OwnAlias e.thisAddress.toNat p) (hwf : WfKey p)
      (h1 : p ≠ .slot IdleCreditVault.pendingWithdraws.slot)
      (h2 : ∀ ep, p ≠ .mapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot ep)
      (h3 : p ≠ .scoped (e.readAddrSlot 204).toNat (.map 0 (e.readAddrSlot 205)))
      (h4 : p ≠ .scoped (e.readAddrSlot 204).toNat (.map 0 e.thisAddress))
      (h5 : p ≠ .scoped (e.readAddrSlot 204).toNat (.map2 1 (e.readAddrSlot 205) e.thisAddress)) :
      (lossCollectState e amount).storageWords p = e.storageWords p := by
    unfold lossCollectState lossTransferState
    have hbSw : (lossCollectBasisState e amount).storageWords p = e.storageWords p := by
      unfold lossCollectBasisState lossRecoveryCommitState
      dsimp only
      split
      · simp [ContractState.writeSlot, ContractState.writeMapUint, h1, h2]
      · simp [ContractState.writeSlot, h1]
    have hkB := keep_lossCollectBasisState e amount
    have ha204 : (lossCollectBasisState e amount).readAddrSlot IdleCreditVault.underlyingToken.slot =
        e.readAddrSlot 204 :=
      congrArg wordToAddress (hkB.keys (.addr 204) trivial)
    have ha205 : (lossCollectBasisState e amount).readAddrSlot IdleCreditVault.idleCDO.slot =
        e.readAddrSlot 205 :=
      congrArg wordToAddress (hkB.keys (.addr 205) trivial)
    split
    · rw [hopEffect_sw p (by rw [hkB.this_eq]; exact hp) hwf.hop ?_, hbSw]
      rw [hkB.this_eq, ha204, ha205]
      exact erc20TransferFromState_sw _ _ _ _ _
        (fun he => h3 (toInner_eq_map he)) (fun he => h4 (toInner_eq_map he))
        (fun he => h5 (toInner_eq_map2 he))
    · exact hbSw
  have hsw (k : StorageKey) (hk1 : ¬ OwnAlias s.thisAddress.toNat k) (hk2 : WfKey k)
      (h1 : k ≠ .contractSlot strat.toNat IdleCreditVault.pendingWithdraws.slot)
      (h2 : ∀ ep, k ≠ .scoped strat.toNat (.mapUint IdleCreditVault.lossRecoveryPriceByEpoch.slot ep))
      (h3 : k ≠ .scoped tok.toNat (.map 0 s.thisAddress))
      (h4 : k ≠ .scoped tok.toNat (.map 0 strat))
      (h5 : k ≠ .scoped tok.toNat (.map2 1 s.thisAddress strat)) :
      t.storageWords k = s.storageWords k := by
    rw [hj.sw]
    unfold stopLossCollectHopState
    refine hopEffect_sw k hk1 hk2.hop ?_
    have hthisE : (s.enterHop s.thisAddress strat).thisAddress = strat := rfl
    have h204 : (s.enterHop s.thisAddress strat).readAddrSlot 204 = tok := hw.wired.strat_tok
    have h205 : (s.enterHop s.thisAddress strat).readAddrSlot 205 = s.thisAddress := hw.wired.strat_cdo
    refine hloss_sw _ _ (toInner_not_alias (natne hw.wired.ne_strat) hk2 hk1) (toInner_wf hk2)
      (fun he => h1 (toInner_eq_slot hk2 he))
      (fun ep he => ?_)
      (fun he => h3 (by rw [h204, h205] at he; exact toInner_eq_scoped hk2 (natne hw.wired.ne_tok.symm) he))
      (fun he => h4 (by rw [h204, hthisE] at he; exact toInner_eq_scoped hk2 (natne hw.wired.ne_tok.symm) he))
      (fun he => h5 (by rw [h204, h205, hthisE] at he; exact toInner_eq_scoped hk2 (natne hw.wired.ne_tok.symm) he))
    rcases k with m | ⟨c, m⟩ | m | m | ⟨m, x⟩ | ⟨m, x⟩ | ⟨m, x, y⟩ | ⟨m, ks, o⟩ | ⟨m, ks⟩ | ⟨c, k'⟩ <;>
      (try simp only [toInner] at he) <;> (try split at he) <;> simp_all
  have hslot (n : Nat) : t.readSlot n = s.readSlot n := by
    rw [readSlot_eq_sw, readSlot_eq_sw]
    exact hsw (.slot n) (by simp [OwnAlias]) trivial (by simp) (fun _ => by simp) (by simp) (by simp) (by simp)
  have hadr (n : Nat) : t.readAddrSlot n = s.readAddrSlot n :=
    congrArg wordToAddress (hk.keys (.addr n) trivial)
  have hsup (tr : Address) (hne : s.thisAddress ≠ tr) (hns : tr ≠ strat) :
      Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr := by
    unfold Price1Proof.supplyOf
    rw [hk.this_eq, if_neg hne, if_neg hne]
    exact hsw (.contractSlot tr.toNat 2) (by simpa [OwnAlias] using natne hne.symm) trivial
      (by intro he; exact hns (Core.Address.toNat_injective _ _ (by injection he)))
      (fun _ => by simp) (by simp) (by simp) (by simp)
  have htok : tokenBalOf t = tokenBalOf s - amount.val := by
    show (t.storageWords (.scoped (t.readAddrSlot 207).toNat (.map 0 t.thisAddress))).val =
      (s.storageWords (.scoped (s.readAddrSlot 207).toNat (.map 0 s.thisAddress))).val - amount.val
    rw [hadr, hk.this_eq, hw.wired.tok_eq, hj.sw]
    unfold stopLossCollectHopState
    rw [hopEffect_sw_val s strat _ (.scoped tok.toNat (.map 0 s.thisAddress)) (WfKey.hop rfl)]
    have hti : toInner s.thisAddress.toNat strat.toNat (.scoped tok.toNat (.map 0 s.thisAddress)) =
        .scoped tok.toNat (.map 0 s.thisAddress) := by
      simp [toInner, natne hw.wired.strat_ne_tok.symm]
    rw [hti]
    unfold lossCollectState lossTransferState
    set E := lossCollectBasisState (s.enterHop s.thisAddress strat) amount
    have hkB := keep_lossCollectBasisState (s.enterHop s.thisAddress strat) amount
    have hE204 : E.readAddrSlot IdleCreditVault.underlyingToken.slot = tok := by
      change wordToAddress (E.storageWords (.addr 204)) = tok
      rw [hkB.keys (.addr 204) trivial]; exact hw.wired.strat_tok
    have hE205 : E.readAddrSlot IdleCreditVault.idleCDO.slot = s.thisAddress := by
      change wordToAddress (E.storageWords (.addr 205)) = s.thisAddress
      rw [hkB.keys (.addr 205) trivial]; exact hw.wired.strat_cdo
    have hEthis : E.thisAddress = strat := hkB.this_eq
    have hEsw : E.storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) =
        s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) := by
      have h1' : E.storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) =
          (s.enterHop s.thisAddress strat).storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) := by
        unfold E lossCollectBasisState lossRecoveryCommitState
        dsimp only
        split <;> simp [ContractState.writeSlot, ContractState.writeMapUint]
      exact h1'.trans (ContractState.switchSlotWorld_scoped_other s s.thisAddress.toNat strat.toNat
        tok.toNat (.map 0 s.thisAddress) (natne hw.wired.ne_tok.symm))
    by_cases hz : (amount != 0) = true
    · rw [if_pos hz, hE204, hE205, hEthis]
      rw [hopEffect_sw_val E tok _ (.scoped tok.toNat (.map 0 s.thisAddress)) (WfKey.hop rfl)]
      simp only [toInner, beq_self_eq_true, ↓reduceIte, StorageKey.isPlainNonSlot]
      rw [erc20TransferFromState_bal, erc20Move_src_ne_dst _ _ _ _ hw.wired.ne_strat.symm]
      have hin : (E.enterHop E.thisAddress tok).readMap 0 s.thisAddress =
          s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) :=
        (ClaimCore.enterHop_plainNonSlot E E.thisAddress tok (.map 0 s.thisAddress) rfl).trans hEsw
      rw [hin]
      exact uint256_sub_val_of_le (by
        simpa [tokenBalOf, show s.readAddrSlot IdleCDOCreditVault.token.slot = tok from hw.wired.tok_eq] using hle)
    · rw [if_neg hz, hEsw]
      have ha0 : amount = 0 := by simpa [bne_iff_ne] using hz
      rw [ha0]; simp
  refine ⟨hw.of_keep hk (hslot _), hk.this_eq, hadr,
    congrArg Core.Uint256.val (hslot 222), congrArg Core.Uint256.val (hslot 223),
    congrArg Core.Uint256.val (hslot 225), congrArg Core.Uint256.val (hslot 243), ?_, ?_, hle, htok⟩
  · show (t.storageWords (.scoped (t.readAddrSlot 213).toNat (.map 101 t.thisAddress))).val =
      (s.storageWords (.scoped (s.readAddrSlot 213).toNat (.map 101 s.thisAddress))).val
    rw [hadr, hk.this_eq, hw.wired.stratTok_eq]
    exact congrArg Core.Uint256.val
      (hsw _ (by simpa [OwnAlias] using natne hw.wired.ne_strat.symm) rfl
        (by simp) (fun _ => by simp) (by simp) (by simp) (by simp))
  · unfold SupplyZeroImpliesNavZero
    rw [hadr, hadr, show s.readAddrSlot IdleCDOCreditVault.AATranche.slot = aa from hw.wired.aa_eq,
      show s.readAddrSlot IdleCDOCreditVault.BBTranche.slot = bb from hw.wired.bb_eq,
      hsup aa hw.wired.ne_aa hw.aa_ne_strat, hsup bb hw.wired.ne_bb hw.bb_ne_strat]
    simp only [navAAOf, navBBOf, hslot]

/-! ### 5. Strategy mint, burn, deposit, and AA tranche mint lemmas -/

/-- Effect of `_strategyMintStrategyTokens ctx strat amount`: preserves `StopW`,
`tokenBalOf`, `navAAOf`, `navBBOf`, `unclaimedFeesOf`, `pendingMgmtFeesOf`, `SupplyZeroImpliesNavZero`. -/
theorem strategyMintTokens_effect {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount : Uint256} {s t : ContractState}
    (hw : StopW strat tok aa bb s)
    (h : IdleCDOEpochVariant._strategyMintStrategyTokens ctx strat amount s = .success () t) :
    StopW strat tok aa bb t ∧
      t.thisAddress = s.thisAddress ∧
      (∀ n, t.readAddrSlot n = s.readAddrSlot n) ∧
      navAAOf t = navAAOf s ∧ navBBOf t = navBBOf s ∧
      unclaimedFeesOf t = unclaimedFeesOf s ∧ pendingMgmtFeesOf t = pendingMgmtFeesOf s ∧
      tokenBalOf t = tokenBalOf s ∧
      SupplyZeroImpliesNavZero t = SupplyZeroImpliesNavZero s := by
  have hj := strategyMintTokens_hop hw.wired h
  have hk : AddrKeep s t := (keep_strategyMintHop s strat amount (natne hw.wired.ne_strat)).of_jrnl hj
  have hsw (k : StorageKey) (hk1 : ¬ OwnAlias s.thisAddress.toNat k) (hk2 : WfKey k)
      (h1 : k ≠ .contractSlot strat.toNat 103)
      (h2 : k ≠ .scoped strat.toNat (.map 101 s.thisAddress)) :
      t.storageWords k = s.storageWords k := by
    rw [hj.sw]
    refine hopEffect_sw k hk1 hk2.hop ?_
    exact strategyMint_sw _ _ _ _ (fun he => h1 (toInner_eq_slot hk2 he))
      (fun he => h2 (toInner_eq_map he))
  have hslot (n : Nat) : t.readSlot n = s.readSlot n := by
    rw [readSlot_eq_sw, readSlot_eq_sw]
    exact hsw (.slot n) (by simp [OwnAlias]) trivial (by simp) (by simp)
  have hadr (n : Nat) : t.readAddrSlot n = s.readAddrSlot n :=
    congrArg wordToAddress (hk.keys (.addr n) trivial)
  have hsup (tr : Address) (hne : s.thisAddress ≠ tr) :
      Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr := by
    unfold Price1Proof.supplyOf
    rw [hk.this_eq, if_neg hne, if_neg hne]
    exact hsw (.contractSlot tr.toNat 2) (by simpa [OwnAlias] using natne hne.symm) trivial
      (by simp) (by simp)
  refine ⟨hw.of_keep hk (hslot _), hk.this_eq, hadr,
    congrArg Core.Uint256.val (hslot 222), congrArg Core.Uint256.val (hslot 223),
    congrArg Core.Uint256.val (hslot 225), congrArg Core.Uint256.val (hslot 243), ?_, ?_⟩
  · show (t.storageWords (.scoped (t.readAddrSlot 207).toNat (.map 0 t.thisAddress))).val =
      (s.storageWords (.scoped (s.readAddrSlot 207).toNat (.map 0 s.thisAddress))).val
    rw [hadr, hk.this_eq, hw.wired.tok_eq]
    exact congrArg Core.Uint256.val
      (hsw _ (by simpa [OwnAlias] using natne hw.wired.ne_tok.symm) rfl (by simp) (by simp))
  · unfold SupplyZeroImpliesNavZero
    rw [hadr, hadr, show s.readAddrSlot IdleCDOCreditVault.AATranche.slot = aa from hw.wired.aa_eq,
      show s.readAddrSlot IdleCDOCreditVault.BBTranche.slot = bb from hw.wired.bb_eq,
      hsup aa hw.wired.ne_aa, hsup bb hw.wired.ne_bb]
    simp only [navAAOf, navBBOf, hslot]

/-- Effect of `_strategyBurnStrategyTokens ctx strat loss`: preserves `StopW`,
`tokenBalOf`, `SupplyZeroImpliesNavZero`, `feeReceiver`, `_owner`. -/
theorem strategyBurnTokens_effect {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {loss : Uint256} {s t : ContractState}
    (hw : StopW strat tok aa bb s)
    (h : IdleCDOEpochVariant._strategyBurnStrategyTokens ctx strat loss s = .success () t) :
    StopW strat tok aa bb t ∧
      t.thisAddress = s.thisAddress ∧
      (∀ n, t.readAddrSlot n = s.readAddrSlot n) ∧
      tokenBalOf t = tokenBalOf s ∧
      SupplyZeroImpliesNavZero t = SupplyZeroImpliesNavZero s := by
  have hj := stopLossBurn_success hw.wired.ne_strat h
  have hburn_keep (u : ContractState) (a : Address) (n : Uint256) :
      AddrKeep u (strategyBurn u a n) :=
    (AddrKeep.mapState _ _ _ _).trans (AddrKeep.writeSlot _ _ _)
  have hk : AddrKeep s t := (AddrKeep.hop (natne hw.wired.ne_strat) (hburn_keep _ _ _)).of_jrnl hj
  have hburn_sw (e : ContractState) (a : Address) (n : Uint256) (p : StorageKey)
      (h1 : p ≠ .slot 103) (h2 : p ≠ .map 101 a) :
      (strategyBurn e a n).storageWords p = e.storageWords p := by
    unfold strategyBurn
    simp [mapState, ContractState.writeMap, ContractState.writeSlot, h1, h2]
  have hsw (k : StorageKey) (hk1 : ¬ OwnAlias s.thisAddress.toNat k) (hk2 : WfKey k)
      (h1 : k ≠ .contractSlot strat.toNat 103)
      (h2 : k ≠ .scoped strat.toNat (.map 101 s.thisAddress)) :
      t.storageWords k = s.storageWords k := by
    rw [hj.sw]
    unfold stopLossBurnState
    refine hopEffect_sw k hk1 hk2.hop ?_
    exact hburn_sw _ _ _ _ (fun he => h1 (toInner_eq_slot hk2 he))
      (fun he => h2 (toInner_eq_map he))
  have hslot (n : Nat) : t.readSlot n = s.readSlot n := by
    rw [readSlot_eq_sw, readSlot_eq_sw]
    exact hsw (.slot n) (by simp [OwnAlias]) trivial (by simp) (by simp)
  have hadr (n : Nat) : t.readAddrSlot n = s.readAddrSlot n :=
    congrArg wordToAddress (hk.keys (.addr n) trivial)
  have hsup (tr : Address) (hne : s.thisAddress ≠ tr) :
      Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr := by
    unfold Price1Proof.supplyOf
    rw [hk.this_eq, if_neg hne, if_neg hne]
    exact hsw (.contractSlot tr.toNat 2) (by simpa [OwnAlias] using natne hne.symm) trivial
      (by simp) (by simp)
  refine ⟨hw.of_keep hk (hslot _), hk.this_eq, hadr, ?_, ?_⟩
  · show (t.storageWords (.scoped (t.readAddrSlot 207).toNat (.map 0 t.thisAddress))).val =
      (s.storageWords (.scoped (s.readAddrSlot 207).toNat (.map 0 s.thisAddress))).val
    rw [hadr, hk.this_eq, hw.wired.tok_eq]
    exact congrArg Core.Uint256.val
      (hsw _ (by simpa [OwnAlias] using natne hw.wired.ne_tok.symm) rfl (by simp) (by simp))
  · unfold SupplyZeroImpliesNavZero
    rw [hadr, hadr, show s.readAddrSlot IdleCDOCreditVault.AATranche.slot = aa from hw.wired.aa_eq,
      show s.readAddrSlot IdleCDOCreditVault.BBTranche.slot = bb from hw.wired.bb_eq,
      hsup aa hw.wired.ne_aa, hsup bb hw.wired.ne_bb]
    simp only [navAAOf, navBBOf, hslot]

/-- Effect of `_mintSharesAtCurrPrice ctx amount dest aa`:
adds `amount` to `navAAOf` without wrap, forces `0 < supplyOf aa`, and frames all other
backing slots, `stratBalOf`, `tokenBalOf`, `supplyOf bb`, and `StopW`. -/
theorem mintSharesAtCurrPrice_aa_effect {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb dst : Address} {amount : Uint256} {s t : ContractState} {v : Uint256}
    (hw : StopW strat tok aa bb s)
    (h : IdleCDOEpochVariant._mintSharesAtCurrPrice ctx amount dst aa s = .success v t) :
    StopW strat tok aa bb t ∧
      t.thisAddress = s.thisAddress ∧
      (∀ n, t.readAddrSlot n = s.readAddrSlot n) ∧
      navAAOf t = navAAOf s + amount.val ∧
      navBBOf t = navBBOf s ∧
      unclaimedFeesOf t = unclaimedFeesOf s ∧
      pendingMgmtFeesOf t = pendingMgmtFeesOf s ∧
      stratBalOf t = stratBalOf s ∧
      tokenBalOf t = tokenBalOf s ∧
      0 < (Price1Proof.supplyOf t aa).val ∧
      Price1Proof.supplyOf t bb = Price1Proof.supplyOf s bb := by
  obtain ⟨hv, hj⟩ := mintSharesAtCurrPrice_success (ctx := ctx) hw.wired.ne_aa h
  have hside : navAAOf s + amount.val ≤ Core.MAX_UINT256 ∧ 0 < (Price1Proof.supplyOf t aa).val := by
    unfold IdleCDOEpochVariant._mintSharesAtCurrPrice at h
    peel sup s1 hsup
    obtain ⟨rfl, c1, r1, rfl⟩ := trancheSupply_inv hsup
    have hms_extract {sh : Uint256} {s_pre : ContractState} {u_res : Unit}
        (h_pre : s_pre.storageWords = s.storageWords ∧ s_pre.thisAddress = s.thisAddress)
        (hms : IdleCDOEpochVariant._mintShares ctx aa dst sh amount s_pre = .success u_res t) :
        navAAOf s + amount.val ≤ Core.MAX_UINT256 ∧ 0 < (Price1Proof.supplyOf t aa).val := by
      have h := hms
      clear hms
      unfold IdleCDOEpochVariant._mintShares at h
      peel m s2 hm
      unfold IdleCDOEpochVariant._trancheMint at hm
      obtain ⟨um, hum, rfl⟩ := (hopCall_success (by rw [h_pre.2]; exact hw.wired.ne_aa)).mp hm
      have hpos := tranche_mint_pos hum
      have hJ := tranche_mint_success hum
      have hOW := trancheMintState_ownWorld (s_pre.enterHop s_pre.thisAddress aa) dst sh
      have hne_pre : s_pre.thisAddress ≠ aa := by rw [h_pre.2]; exact hw.wired.ne_aa
      peel aa' s3 haa'; obtain ⟨rfl, rfl⟩ := getStorageAddr_inv haa'
      have haa_eq : (s_pre.exitHop um s_pre.thisAddress aa).readAddrSlot IdleCDOEpochVariant.AATranche.slot = aa := by
        have h1' : (s_pre.exitHop um s_pre.thisAddress aa).readAddrSlot IdleCDOEpochVariant.AATranche.slot =
            (hopEffect s_pre aa (fun w => trancheMintState w dst sh)).readAddrSlot IdleCDOEpochVariant.AATranche.slot := by
          unfold hopEffect ContractState.readAddrSlot ContractState.storageAddr
          rw [hJ]; rfl
        rw [h1', hopEffect_readAddrSlot (natne hne_pre) hOW]
        show wordToAddress (s_pre.storageWords (.addr IdleCDOEpochVariant.AATranche.slot)) = aa
        rw [h_pre.1]; exact hw.wired.aa_eq
      rw [haa_eq, beq_self_eq_true, if_pos rfl] at h
      peel nv s4 hnv; obtain ⟨rfl, rfl⟩ := getStorage_inv hnv
      peel nx s5 hnx; obtain ⟨hadd, rfl⟩ := addU_success.mp hnx
      obtain rfl := setStorage_inv h
      have hnv_eq : (s_pre.exitHop um s_pre.thisAddress aa).readSlot lastNAVAASlot = s.readSlot lastNAVAASlot := by
        have h1' : (s_pre.exitHop um s_pre.thisAddress aa).readSlot lastNAVAASlot =
            (hopEffect s_pre aa (fun w => trancheMintState w dst sh)).readSlot lastNAVAASlot := by
          unfold hopEffect ContractState.readSlot ContractState.storage
          rw [hJ]; rfl
        rw [h1', hopEffect_readSlot (natne hne_pre) hOW]
        show s_pre.storageWords (.slot lastNAVAASlot) = s.storageWords (.slot lastNAVAASlot)
        rw [h_pre.1]
      refine ⟨?_, ?_⟩
      · have hm2 := (safeAddU_some hadd).2
        change ((s_pre.exitHop um s_pre.thisAddress aa).readSlot lastNAVAASlot).val + amount.val ≤ _ at hm2
        rw [hnv_eq] at hm2
        exact hm2
      · unfold Price1Proof.supplyOf
        rw [ContractState.thisAddress_writeSlot]
        have hthis_exit : (s_pre.exitHop um s_pre.thisAddress aa).thisAddress = s.thisAddress := h_pre.2
        rw [hthis_exit, if_neg hw.wired.ne_aa]
        simp only [ContractState.storageWords_writeSlot, reduceCtorEq, beq_iff_eq, if_false]
        rw [ContractState.exitHop_contractSlot_callee]
        exact hpos
    by_cases hz : (supplyAt s aa == 0) = true
    · rw [if_pos hz] at h
      peel ot s2 h2; obtain ⟨rfl, rfl⟩ := getStorage_inv h2
      peel sc s3 h3; obtain ⟨-, rfl⟩ := mulU_success.mp h3
      peel m s4 h4; obtain ⟨-, rfl⟩ := divU_success.mp h4
      repeat peelu
      peel u s5 h5; obtain ⟨-, rfl⟩ := pure_success.mp h
      exact hms_extract (s_pre := withCallsRd s c1 r1) ⟨rfl, rfl⟩ h5
    · rw [if_neg hz] at h
      peel nv s2 h2; obtain ⟨-, rfl⟩ := lastSavedNAV_value h2
      peel pr s3 h3; obtain ⟨-, rfl⟩ := mulU_success.mp h3
      peel m s4 h4; obtain ⟨-, rfl⟩ := divU_success.mp h4
      repeat peelu
      peel u s5 h5; obtain ⟨-, rfl⟩ := pure_success.mp h
      exact hms_extract (s_pre := withCallsRd s c1 r1) ⟨rfl, rfl⟩ h5
  have hk : AddrKeep s t := (keep_mintShares s aa dst (mintedValue s amount aa) amount (natne hw.wired.ne_aa)).of_jrnl hj
  have hadr (n : Nat) : t.readAddrSlot n = s.readAddrSlot n :=
    congrArg wordToAddress (hk.keys (.addr n) trivial)
  have hsw (k : StorageKey) (hk1 : ¬ OwnAlias s.thisAddress.toNat k) (hk2 : WfKey k)
      (hn : ¬ (k = .contractSlot aa.toNat 2 ∨ k = .scoped aa.toNat (.map 0 dst) ∨
        k = .scoped aa.toNat (.map 0 Tokens.IdleCDOTranche.LIQUIDITY_SINK) ∨
        k = .slot lastNAVAASlot ∨ k = .slot lastNAVBBSlot)) :
      t.storageWords k = s.storageWords k := by
    rw [hj.sw]
    exact mintShares_frame s aa dst (mintedValue s amount aa) amount k hk1 hk2 hn
  have hslot_other (n : Nat) (h1 : n ≠ lastNAVAASlot) (h2 : n ≠ lastNAVBBSlot) :
      t.readSlot n = s.readSlot n := by
    rw [readSlot_eq_sw, readSlot_eq_sw]
    exact hsw (.slot n) (by simp [OwnAlias]) trivial (by simp [h1, h2])
  have hnavAA : navAAOf t = navAAOf s + amount.val := by
    show (t.readSlot lastNAVAASlot).val = (s.readSlot lastNAVAASlot).val + amount.val
    rw [stopJrnl_readSlot hj]
    unfold mintAtPriceState
    rw [mintShares_lastNAVAA s aa dst _ amount hw.wired.ne_aa]
    rw [show s.readAddrSlot aaTrancheSlot = aa from hw.wired.aa_eq, beq_self_eq_true, if_pos rfl]
    exact uint256_add_val_of_le hside.1
  have hnavBB : navBBOf t = navBBOf s := by
    show (t.readSlot lastNAVBBSlot).val = (s.readSlot lastNAVBBSlot).val
    rw [stopJrnl_readSlot hj]
    unfold mintAtPriceState
    rw [mintShares_lastNAVBB s aa dst _ amount hw.wired.ne_aa]
    rw [show s.readAddrSlot aaTrancheSlot = aa from hw.wired.aa_eq, beq_self_eq_true, if_pos rfl]
  refine ⟨hw.of_keep hk (hslot_other _ (by decide) (by decide)), hk.this_eq, hadr,
    hnavAA, hnavBB,
    congrArg Core.Uint256.val (hslot_other 225 (by decide) (by decide)),
    congrArg Core.Uint256.val (hslot_other 243 (by decide) (by decide)), ?_, ?_, hside.2, ?_⟩
  · show (t.storageWords (.scoped (t.readAddrSlot 213).toNat (.map 101 t.thisAddress))).val =
      (s.storageWords (.scoped (s.readAddrSlot 213).toNat (.map 101 s.thisAddress))).val
    rw [hadr, hk.this_eq, hw.wired.stratTok_eq]
    exact congrArg Core.Uint256.val
      (hsw _ (by simpa [OwnAlias] using natne hw.wired.ne_strat.symm) rfl (by simp))
  · show (t.storageWords (.scoped (t.readAddrSlot 207).toNat (.map 0 t.thisAddress))).val =
      (s.storageWords (.scoped (s.readAddrSlot 207).toNat (.map 0 s.thisAddress))).val
    rw [hadr, hk.this_eq, hw.wired.tok_eq]
    exact congrArg Core.Uint256.val
      (hsw _ (by simpa [OwnAlias] using natne hw.wired.ne_tok.symm) rfl
        (by simp [natne hw.aa_ne_tok.symm]))
  · unfold Price1Proof.supplyOf
    rw [hk.this_eq, if_neg hw.wired.ne_bb, if_neg hw.wired.ne_bb]
    exact hsw (.contractSlot bb.toNat 2) (by simpa [OwnAlias] using natne hw.wired.ne_bb.symm)
      trivial (by simp [natne hw.wired.aa_ne_bb.symm])

/-- Effect of `_strategyDeposit ctx strat amount` when `stratBalOf s + amount.val ≤ MAX_UINT256`. -/
theorem strategyDeposit_effect {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {amount v : Uint256} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : StopW strat tok aa bb s)
    (hnoWrap : stratBalOf s + amount.val ≤ Core.MAX_UINT256)
    (h : IdleCDOEpochVariant._strategyDeposit ctx strat amount s = .success v t) :
    StopW strat tok aa bb t ∧
      t.thisAddress = s.thisAddress ∧
      (∀ n, t.readAddrSlot n = s.readAddrSlot n) ∧
      navAAOf t = navAAOf s ∧ navBBOf t = navBBOf s ∧
      unclaimedFeesOf t = unclaimedFeesOf s ∧ pendingMgmtFeesOf t = pendingMgmtFeesOf s ∧
      SupplyZeroImpliesNavZero t = SupplyZeroImpliesNavZero s ∧
      stratBalOf t = stratBalOf s + amount.val ∧
      amount.val ≤ tokenBalOf s ∧
      tokenBalOf t = tokenBalOf s - amount.val := by
  obtain ⟨-, hj⟩ := strategyDeposit_success href hw.wired h
  have hUT : (s.enterHop s.thisAddress strat).thisAddress.toNat ≠
      ((s.enterHop s.thisAddress strat).readAddrSlot 204).toNat := by
    change strat.toNat ≠ (wordToAddress (s.storageWords (.scoped strat.toNat (.addr 204)))).toNat
    rw [hw.wired.strat_tok]; exact natne hw.wired.strat_ne_tok
  have hk : AddrKeep s t :=
    (AddrKeep.hop (natne hw.wired.ne_strat) (keep_strategyDeposit _ amount hUT)).of_jrnl hj
  have hle : amount.val ≤ tokenBalOf s := by
    by_cases hpos : amount > 0
    · unfold IdleCDOEpochVariant._strategyDeposit at h
      peel m s1 hm; obtain ⟨-, rfl⟩ := pure_success.mp h
      obtain ⟨u, hu, -⟩ := (hopCall_success hw.wired.ne_strat).mp hm
      have h := hu
      clear hu
      unfold IdleCreditVault.deposit at h
      peel o s2 ho; obtain ⟨hs2, -⟩ := request_onlyCDO_state ho; subst s2
      peel snd s3 hsnd; obtain ⟨hsnd', hs3⟩ := msgSender_inv hsnd; subst s3; subst snd
      rw [if_pos hpos] at h
      peel ut s4 hut; obtain ⟨hut', hs4⟩ := getStorageAddr_inv hut; subst s4; subst ut
      peel slf s5 hslf; obtain ⟨hslf', hs5⟩ := contractAddress_inv hslf; subst s5; subst slf
      peel tr s6 htr
      have h := htr
      clear htr
      unfold IdleCreditVault._safeTransferFrom at h
      peel ok s7 hhop; obtain ⟨-, rfl⟩ := require_inv h
      have h204 : (s.enterHop s.thisAddress strat).readAddrSlot IdleCreditVault.underlyingToken.slot = tok :=
        hw.wired.strat_tok
      rw [h204] at hhop
      obtain ⟨utok, hutok, -⟩ := (hopCall_success hw.wired.strat_ne_tok).mp hhop
      have hlt := erc20_transferFrom_le hutok
      have hbal : ((s.enterHop s.thisAddress strat).enterHop strat tok).readMap 0 s.thisAddress =
          s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) := by
        have h1' : ((s.enterHop s.thisAddress strat).enterHop strat tok).storageWords (.map 0 s.thisAddress) =
            (s.enterHop s.thisAddress strat).storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) :=
          ClaimCore.enterHop_plainNonSlot _ strat tok (.map 0 s.thisAddress) rfl
        exact h1'.trans (ContractState.switchSlotWorld_scoped_other s s.thisAddress.toNat strat.toNat
          tok.toNat (.map 0 s.thisAddress) (natne hw.wired.ne_tok.symm))
      rw [show (s.enterHop s.thisAddress strat).thisAddress = strat from rfl,
        show (s.enterHop s.thisAddress strat).sender = s.thisAddress from rfl] at hlt
      rw [hbal] at hlt
      simpa [tokenBalOf, show s.readAddrSlot IdleCDOCreditVault.token.slot = tok from hw.wired.tok_eq] using hlt
    · have ha0 : amount.val = 0 := by
        have : ¬ (0 < amount.val) := hpos
        omega
      omega
  have hsw (k : StorageKey) (hk1 : ¬ OwnAlias s.thisAddress.toNat k) (hk2 : WfKey k)
      (h1 : k ≠ .contractSlot strat.toNat 213) (h2 : k ≠ .contractSlot strat.toNat 216)
      (h3 : k ≠ .contractSlot strat.toNat 103) (h4 : k ≠ .scoped strat.toNat (.map 101 s.thisAddress))
      (h5 : k ≠ .scoped tok.toNat (.map 0 s.thisAddress))
      (h6 : k ≠ .scoped tok.toNat (.map 0 strat))
      (h7 : k ≠ .scoped tok.toNat (.map2 1 s.thisAddress strat)) :
      t.storageWords k = s.storageWords k := by
    rw [hj.sw]
    refine hopEffect_sw k hk1 hk2.hop ?_
    have h204 : (s.enterHop s.thisAddress strat).readAddrSlot 204 = tok := hw.wired.strat_tok
    refine strategyDepositState_sw _ amount _
      (toInner_not_alias (natne hw.wired.ne_strat) hk2 hk1) (toInner_wf hk2)
      (fun he => h1 (toInner_eq_slot hk2 he))
      (fun he => h2 (toInner_eq_slot hk2 he))
      (fun he => h3 (toInner_eq_slot hk2 he))
      (fun he => h4 (toInner_eq_map he))
      (fun he => h5 (by rw [h204] at he; exact toInner_eq_scoped hk2 (natne hw.wired.ne_tok.symm) he))
      (fun he => h6 (by rw [h204] at he; exact toInner_eq_scoped hk2 (natne hw.wired.ne_tok.symm) he))
      (fun he => h7 (by rw [h204] at he; exact toInner_eq_scoped hk2 (natne hw.wired.ne_tok.symm) he))
  have hslot (n : Nat) : t.readSlot n = s.readSlot n := by
    rw [readSlot_eq_sw, readSlot_eq_sw]
    exact hsw (.slot n) (by simp [OwnAlias]) trivial
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hadr (n : Nat) : t.readAddrSlot n = s.readAddrSlot n :=
    congrArg wordToAddress (hk.keys (.addr n) trivial)
  have hsup (tr : Address) (hne : s.thisAddress ≠ tr) :
      Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr := by
    unfold Price1Proof.supplyOf
    rw [hk.this_eq, if_neg hne, if_neg hne]
    exact hsw (.contractSlot tr.toNat 2) (by simpa [OwnAlias] using natne hne.symm) trivial
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hstratBal : stratBalOf t = stratBalOf s + amount.val := by
    show (t.storageWords (.scoped (t.readAddrSlot 213).toNat (.map 101 t.thisAddress))).val =
      (s.storageWords (.scoped (s.readAddrSlot 213).toNat (.map 101 s.thisAddress))).val + amount.val
    rw [hadr, hk.this_eq, hw.wired.stratTok_eq, hj.sw]
    rw [hopEffect_sw_val s strat _ (.scoped strat.toNat (.map 101 s.thisAddress)) (WfKey.hop rfl)]
    simp only [toInner, beq_self_eq_true, ↓reduceIte, StorageKey.isPlainNonSlot]
    unfold strategyDepositState
    dsimp only
    have hfin (u1 : ContractState) :
        (if u1.storageWords (.contractSlot ((s.enterHop s.thisAddress strat).readAddrSlot 205).toNat 286) != 0 then
          (u1.writeSlot 213 0).writeSlot 216 (EVM.Uint256.add (u1.readSlot 216) 1)
        else u1.writeSlot 213 (EVM.Uint256.add (u1.readSlot 213) amount)).storageWords (.map 101 s.thisAddress) =
        u1.storageWords (.map 101 s.thisAddress) := by
      split <;> simp [ContractState.writeSlot]
    rw [hfin]
    have hin : (s.enterHop s.thisAddress strat).storageWords (.map 101 s.thisAddress) =
        s.storageWords (.scoped strat.toNat (.map 101 s.thisAddress)) :=
      ClaimCore.enterHop_plainNonSlot s s.thisAddress strat (.map 101 s.thisAddress) rfl
    by_cases hpos : amount > 0
    · rw [if_pos hpos]
      unfold strategyMint
      have hsendE : (s.enterHop s.thisAddress strat).sender = s.thisAddress := rfl
      have hthisE : (s.enterHop s.thisAddress strat).thisAddress = strat := rfl
      simp only [hsendE, hthisE, mapState, ContractState.storageWords_writeMap, beq_self_eq_true,
        ↓reduceIte, ContractState.readMap, ContractState.storageMap, ContractState.storageWords_writeSlot,
        reduceCtorEq, if_false]
      have hhop_map : (hopEffect (s.enterHop s.thisAddress strat)
          ((s.enterHop s.thisAddress strat).readAddrSlot 204)
          (fun w => erc20TransferFromState w s.thisAddress strat amount)).storageWords (.map 101 s.thisAddress) =
          (s.enterHop s.thisAddress strat).storageWords (.map 101 s.thisAddress) := by
        refine hopEffect_sw (.map 101 s.thisAddress) (by simp [OwnAlias]) trivial ?_
        exact erc20TransferFromState_sw _ _ _ _ _ (by simp [toInner]) (by simp [toInner]) (by simp [toInner])
      rw [hhop_map, hin]
      exact uint256_add_val_of_le (by
        simpa [stratBalOf, show s.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strat from hw.wired.stratTok_eq] using hnoWrap)
    · rw [if_neg hpos, hin]
      have ha0 : amount.val = 0 := by have : ¬ (0 < amount.val) := hpos; omega
      omega
  have htokBal : tokenBalOf t = tokenBalOf s - amount.val := by
    show (t.storageWords (.scoped (t.readAddrSlot 207).toNat (.map 0 t.thisAddress))).val =
      (s.storageWords (.scoped (s.readAddrSlot 207).toNat (.map 0 s.thisAddress))).val - amount.val
    rw [hadr, hk.this_eq, hw.wired.tok_eq, hj.sw]
    rw [hopEffect_sw_val s strat _ (.scoped tok.toNat (.map 0 s.thisAddress)) (WfKey.hop rfl)]
    have hti : toInner s.thisAddress.toNat strat.toNat (.scoped tok.toNat (.map 0 s.thisAddress)) =
        .scoped tok.toNat (.map 0 s.thisAddress) := by
      simp [toInner, natne hw.wired.strat_ne_tok.symm]
    rw [hti]
    unfold strategyDepositState
    dsimp only
    have hfin (u1 : ContractState) :
        (if u1.storageWords (.contractSlot ((s.enterHop s.thisAddress strat).readAddrSlot 205).toNat 286) != 0 then
          (u1.writeSlot 213 0).writeSlot 216 (EVM.Uint256.add (u1.readSlot 216) 1)
        else u1.writeSlot 213 (EVM.Uint256.add (u1.readSlot 213) amount)).storageWords
          (.scoped tok.toNat (.map 0 s.thisAddress)) =
        u1.storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) := by
      split <;> simp [ContractState.writeSlot]
    rw [hfin]
    have hin : (s.enterHop s.thisAddress strat).storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) =
        s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) :=
      ContractState.switchSlotWorld_scoped_other s s.thisAddress.toNat strat.toNat
        tok.toNat (.map 0 s.thisAddress) (natne hw.wired.ne_tok.symm)
    by_cases hpos : amount > 0
    · rw [if_pos hpos]
      rw [strategyMint_sw _ _ _ _ (by simp) (by simp)]
      have h204 : (s.enterHop s.thisAddress strat).readAddrSlot 204 = tok := hw.wired.strat_tok
      have hsendE : (s.enterHop s.thisAddress strat).sender = s.thisAddress := rfl
      have hthisE : (s.enterHop s.thisAddress strat).thisAddress = strat := rfl
      rw [h204]
      rw [hopEffect_sw_val _ tok _ (.scoped tok.toNat (.map 0 s.thisAddress)) (WfKey.hop rfl)]
      simp only [toInner, beq_self_eq_true, ↓reduceIte, StorageKey.isPlainNonSlot, hsendE, hthisE]
      rw [erc20TransferFromState_bal, erc20Move_src_ne_dst _ _ _ _ hw.wired.ne_strat.symm]
      have hin2 : ((s.enterHop s.thisAddress strat).enterHop strat tok).readMap 0 s.thisAddress =
          s.storageWords (.scoped tok.toNat (.map 0 s.thisAddress)) :=
        (ClaimCore.enterHop_plainNonSlot _ strat tok (.map 0 s.thisAddress) rfl).trans hin
      rw [hin2]
      exact uint256_sub_val_of_le (by
        simpa [tokenBalOf, show s.readAddrSlot IdleCDOCreditVault.token.slot = tok from hw.wired.tok_eq] using hle)
    · rw [if_neg hpos, hin]
      have ha0 : amount.val = 0 := by have : ¬ (0 < amount.val) := hpos; omega
      omega
  refine ⟨hw.of_keep hk (hslot _), hk.this_eq, hadr,
    congrArg Core.Uint256.val (hslot 222), congrArg Core.Uint256.val (hslot 223),
    congrArg Core.Uint256.val (hslot 225), congrArg Core.Uint256.val (hslot 243), ?_,
    hstratBal, hle, htokBal⟩
  unfold SupplyZeroImpliesNavZero
  rw [hadr, hadr, show s.readAddrSlot IdleCDOCreditVault.AATranche.slot = aa from hw.wired.aa_eq,
    show s.readAddrSlot IdleCDOCreditVault.BBTranche.slot = bb from hw.wired.bb_eq,
    hsup aa hw.wired.ne_aa, hsup bb hw.wired.ne_bb]
  simp only [navAAOf, navBBOf, hslot]

/-! ### 6. `_forceUpdateAccounting` from zero cash and pure-frame stop helpers -/

theorem forceUpdateAccounting_backing_of_cashZero {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {s t : ContractState}
    (href : RefinesPareto ctx s.thisAddress strat tok) (hw : StopW strat tok aa bb s)
    (hsz : SupplyZeroImpliesNavZero s)
    (hfr : s.readAddrSlot IdleCDOEpochVariant.feeReceiver.slot ≠ s.thisAddress)
    (hown : s.readAddrSlot IdleCDOEpochVariant._owner.slot ≠ s.thisAddress)
    (hcash : tokenBalOf s = 0)
    (h : IdleCDOEpochVariant._forceUpdateAccounting ctx s = .success () t) :
    BackingInv t ∧ StopW strat tok aa bb t := by
  unfold IdleCDOEpochVariant._forceUpdateAccounting at h
  peel was s1 h1; obtain ⟨hwas, hs1⟩ := getStorage_inv h1; subst s1
  peel w s2 h2; obtain rfl := setStorage_inv h2
  have hf1 := BackFrame.of_writeSlot (s := s) IdleCDOEpochVariant.skipDefaultCheck.slot 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw2 := hf1.stopW hw
  peel sh s3 h3
  have hsz2 : SupplyZeroImpliesNavZero (s.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1) := by
    unfold SupplyZeroImpliesNavZero at hsz ⊢
    rw [hf1.supAA_eq, hf1.supBB_eq, hf1.navAA_eq, hf1.navBB_eq]; exact hsz
  have hfr2 : (s.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1).readAddrSlot
      IdleCDOEpochVariant.feeReceiver.slot ≠
      (s.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1).thisAddress := by
    rw [hf1.addr_eq, hf1.this_eq]; exact hfr
  have hown2 : (s.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1).readAddrSlot
      IdleCDOEpochVariant._owner.slot ≠
      (s.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1).thisAddress := by
    rw [hf1.addr_eq, hf1.this_eq]; exact hown
  have href2 : RefinesPareto ctx (s.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1).thisAddress strat tok :=
    href
  obtain ⟨hc3, -, htok3, -, -, hk3⟩ := updateAccounting_cash_core href2 hw2.wired hw2.wired.aa_ne_bb
    hsz2 hfr2 hown2 h3
  have hb3 : BackingInv s3 := hc3.to_backingInv (htok3.trans (hf1.tokBal_eq.trans hcash))
  have hpb3 : s3.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot =
      (s.writeSlot IdleCDOEpochVariant.skipDefaultCheck.slot 1).readSlot
        IdleCDOEpochVariant.isProgrammableBorrower.slot := by
    obtain ⟨-, -, hjU⟩ := epochUpdateAccounting_success href2 hw2.wired.ne_strat hw2.wired.ne_tok
      hw2.wired.strat_ne_tok hw2.wired.stratTok_eq hw2.wired.tok_eq h3
    rw [stopJrnl_readSlot hjU, readSlot_eq_sw, readSlot_eq_sw]
    exact updateAccounting_sw sdEpoch sdEpoch_sw _ strat tok _ (by
      unfold AccW; decide)
  have hw3 := hw2.of_keep hk3 hpb3
  split at h
  · obtain ⟨-, rfl⟩ := pure_success.mp h
    exact ⟨hb3, hw3⟩
  · obtain rfl := setStorage_inv h
    have hf4 := BackFrame.of_writeSlot (s := s3) IdleCDOEpochVariant.skipDefaultCheck.slot was
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨hf4.backingInv hb3, hf4.stopW hw3⟩

/-- `_setScaledApr` only writes strategy slots `unscaledApr` and `lastApr`. -/
theorem setScaledApr_backFrame {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {apr : Uint256} {s t : ContractState}
    (hw : StopW strat tok aa bb s)
    (h : IdleCDOEpochVariant._setScaledApr ctx apr s = .success () t) :
    BackFrame s t := by
  simp only [IdleCDOEpochVariant._setScaledApr,
    IdleCDOEpochVariant._strategySetAprsWithBuffer, bind_assoc_c, pure_bind_c] at h
  peel st s1 h1; obtain ⟨rfl, rfl⟩ := getStorageAddr_inv h1
  peel d s2 h2; obtain ⟨rfl, rfl⟩ := getStorage_inv h2
  peel b s3 h3; obtain ⟨rfl, rfl⟩ := getStorage_inv h3
  rw [show s3.readAddrSlot IdleCDOEpochVariant.strategy.slot = strat from hw.wired.strat_eq] at h
  obtain ⟨r, hr, rfl⟩ := (hopCall_success hw.wired.ne_strat).mp h
  obtain ⟨scaled, calls, rd, -, rfl⟩ := stopEpoch_setAprsWithBuffer_success ctx _ _ _ _ _ hr
  have hsw (k : StorageKey) (hk1 : ¬ OwnAlias s3.thisAddress.toNat k) (hk2 : WfKey k)
      (h1 : k ≠ .contractSlot strat.toNat IdleCreditVault.unscaledApr.slot)
      (h2 : k ≠ .contractSlot strat.toNat IdleCreditVault.lastApr.slot) :
      (s3.exitHop (withCallsRd (((s3.enterHop s3.thisAddress strat).writeSlot IdleCreditVault.unscaledApr.slot apr).writeSlot
        IdleCreditVault.lastApr.slot scaled) calls rd) s3.thisAddress strat).storageWords k = s3.storageWords k := by
    change (hopEffect s3 strat (fun e => (e.writeSlot IdleCreditVault.unscaledApr.slot apr).writeSlot
      IdleCreditVault.lastApr.slot scaled)).storageWords k = s3.storageWords k
    refine hopEffect_sw k hk1 hk2.hop ?_
    have h1' : toInner s3.thisAddress.toNat strat.toNat k ≠ .slot IdleCreditVault.unscaledApr.slot :=
      fun he => h1 (toInner_eq_slot hk2 he)
    have h2' : toInner s3.thisAddress.toNat strat.toNat k ≠ .slot IdleCreditVault.lastApr.slot :=
      fun he => h2 (toInner_eq_slot hk2 he)
    simp [ContractState.writeSlot, h1', h2']
  have hslot (n : Nat) :
      (s3.exitHop (withCallsRd (((s3.enterHop s3.thisAddress strat).writeSlot IdleCreditVault.unscaledApr.slot apr).writeSlot
        IdleCreditVault.lastApr.slot scaled) calls rd) s3.thisAddress strat).readSlot n = s3.readSlot n := by
    rw [readSlot_eq_sw, readSlot_eq_sw]
    exact hsw (.slot n) (by simp [OwnAlias]) trivial (by simp) (by simp)
  have hadr (n : Nat) :
      (s3.exitHop (withCallsRd (((s3.enterHop s3.thisAddress strat).writeSlot IdleCreditVault.unscaledApr.slot apr).writeSlot
        IdleCreditVault.lastApr.slot scaled) calls rd) s3.thisAddress strat).readAddrSlot n = s3.readAddrSlot n := by
    show wordToAddress _ = wordToAddress _
    rw [hsw (.addr n) (by simp [OwnAlias]) trivial (by simp) (by simp)]
  have hsup (tr : Address) (hne : s3.thisAddress ≠ tr) :
      Price1Proof.supplyOf (s3.exitHop (withCallsRd (((s3.enterHop s3.thisAddress strat).writeSlot IdleCreditVault.unscaledApr.slot apr).writeSlot
        IdleCreditVault.lastApr.slot scaled) calls rd) s3.thisAddress strat) tr = Price1Proof.supplyOf s3 tr := by
    unfold Price1Proof.supplyOf
    rw [show (s3.exitHop _ s3.thisAddress strat).thisAddress = s3.thisAddress from rfl,
      if_neg hne, if_neg hne]
    exact hsw (.contractSlot tr.toNat 2) (by simpa [OwnAlias] using natne hne.symm) trivial
      (by intro he; injection he with _ h2; exact absurd h2 (by decide))
      (by intro he; injection he with _ h2; exact absurd h2 (by decide))
  refine ⟨rfl, hadr, hslot _,
    congrArg Core.Uint256.val (hslot 222), congrArg Core.Uint256.val (hslot 223),
    congrArg Core.Uint256.val (hslot 225), congrArg Core.Uint256.val (hslot 243), ?_, ?_, ?_, ?_, ?_⟩
  · unfold stratBalOf
    rw [show (s3.exitHop _ s3.thisAddress strat).thisAddress = s3.thisAddress from rfl,
      hadr, show s3.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strat from hw.wired.stratTok_eq]
    exact congrArg Core.Uint256.val
      (hsw (.scoped strat.toNat (.map 101 s3.thisAddress))
        (by simpa [OwnAlias] using natne hw.wired.ne_strat.symm) rfl (by simp) (by simp))
  · unfold tokenBalOf
    rw [show (s3.exitHop _ s3.thisAddress strat).thisAddress = s3.thisAddress from rfl,
      hadr, show s3.readAddrSlot IdleCDOCreditVault.token.slot = tok from hw.wired.tok_eq]
    exact congrArg Core.Uint256.val
      (hsw (.scoped tok.toNat (.map 0 s3.thisAddress))
        (by simpa [OwnAlias] using natne hw.wired.ne_tok.symm) rfl (by simp) (by simp))
  · rw [hadr, show s3.readAddrSlot IdleCDOCreditVault.AATranche.slot = aa from hw.wired.aa_eq]
    exact hsup aa hw.wired.ne_aa
  · rw [hadr, show s3.readAddrSlot IdleCDOCreditVault.BBTranche.slot = bb from hw.wired.bb_eq]
    exact hsup bb hw.wired.ne_bb
  · intro a n ha
    exact hsw (.scoped a.toNat (.addr n)) (by simpa [OwnAlias] using natne ha) rfl (by simp) (by simp)

/-- `_unpause` only writes `_paused`. -/
theorem unpause_backFrame {s t : ContractState}
    (h : IdleCDOEpochVariant._unpause s = .success () t) : BackFrame s t := by
  simp only [IdleCDOEpochVariant._unpause, IdleCDOEpochVariant._msgSender, Contracts.emit,
    if_true, bind_assoc_c, pure_bind_c] at h
  peel p s0 h0; obtain ⟨rfl, rfl⟩ := getStorage_inv h0
  peel r s0' h0'; obtain ⟨-, rfl⟩ := require_inv h0'
  peel w s1 h1; obtain rfl := setStorage_inv h1
  peel snd s2 h2; obtain ⟨rfl, rfl⟩ := msgSender_inv h2
  peel args s3 h3
  have hs3 : s3.storageWords = (s0'.writeSlot IdleCDOEpochVariant._paused.slot 0).storageWords ∧
      s3.thisAddress = s0'.thisAddress := by
    simp [List.mapM, List.mapM.loop, Contracts.EventArg.toWord, Verity.bind, Bind.bind,
      Verity.pure, Pure.pure] at h3
    rw [← h3.2]; exact ⟨rfl, rfl⟩
  simp [emitEvent] at h
  have ht : t.storageWords = (s0'.writeSlot IdleCDOEpochVariant._paused.slot 0).storageWords ∧
      t.thisAddress = s0'.thisAddress := by
    rw [← h]; exact hs3
  exact (BackFrame.of_writeSlot IdleCDOEpochVariant._paused.slot 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (BackFrame.of_storage ht.2 ht.1)

/-- `_updateSplitRatio` only writes `trancheAPRSplitRatio`. -/
theorem updateSplitRatio_backFrame {r : Uint256} {s t : ContractState}
    (h : IdleCDOEpochVariant._updateSplitRatio r s = .success () t) : BackFrame s t := by
  have hj := updateSplitRatio_success h
  have hsw (k : StorageKey) (hk : k ≠ .slot trancheAPRSplitRatioSlot) :
      t.storageWords k = s.storageWords k := by
    rw [hj.sw]; exact updateSplit_frame s r k hk
  have hslot (n : Nat) (hn : n ≠ trancheAPRSplitRatioSlot) : t.readSlot n = s.readSlot n := by
    rw [readSlot_eq_sw, readSlot_eq_sw]; exact hsw (.slot n) (by simp [hn])
  have hadr (n : Nat) : t.readAddrSlot n = s.readAddrSlot n := by
    show wordToAddress _ = wordToAddress _; rw [hsw (.addr n) (by simp)]
  have hthis : t.thisAddress = s.thisAddress := ((AddrKeep.refl _).of_jrnl hj).this_eq.trans (keep_updateSplit s r).this_eq
  have hsup (tr : Address) : Price1Proof.supplyOf t tr = Price1Proof.supplyOf s tr := by
    unfold Price1Proof.supplyOf
    rw [hthis]
    split
    · exact hslot 2 (by decide)
    · exact hsw (.contractSlot tr.toNat 2) (by simp)
  refine ⟨hthis, hadr, hslot _ (by decide),
    congrArg Core.Uint256.val (hslot 222 (by decide)),
    congrArg Core.Uint256.val (hslot 223 (by decide)),
    congrArg Core.Uint256.val (hslot 225 (by decide)),
    congrArg Core.Uint256.val (hslot 243 (by decide)), ?_, ?_, ?_, ?_, fun _ _ _ => hsw _ (by simp)⟩
  · show (_ : Uint256).val = _; rw [hadr, hthis]; exact congrArg Core.Uint256.val (hsw _ (by simp))
  · show (_ : Uint256).val = _; rw [hadr, hthis]; exact congrArg Core.Uint256.val (hsw _ (by simp))
  · rw [hadr]; exact hsup _
  · rw [hadr]; exact hsup _

/-- `_strategyPrepareStopEpochWithApr0Resolved` only writes strategy scalar slots and `mapUint`,
never touching `map 101`, `tok`, `aa`/`bb` supplies, CDO slots, or any address slot. -/
private def prepRel (s t : ContractState) : Prop :=
  t.thisAddress = s.thisAddress ∧
  (∀ k, (∀ n, k ≠ .slot n) → (∀ m u, k ≠ .mapUint m u) → t.storageWords k = s.storageWords k)

private def prepFrm : Frm where
  R := prepRel
  I := fun _ => True
  refl := fun _ => ⟨rfl, fun _ _ _ => rfl⟩
  trans := fun h1 h2 => ⟨h2.1.trans h1.1, fun k h1' h2' => (h2.2 k h1' h2').trans (h1.2 k h1' h2')⟩

private theorem prep_body_frame (ctx : Contracts.ExecutableCallContext) (i : Uint256) (res : Bool) :
    Hoare prepFrm (IdleCreditVault.prepareStopEpochWithApr0Resolved ctx i res) := by
  have hw_slot (n : Nat) (v : Uint256) : ∀ s, prepFrm.I s → prepFrm.R s (s.writeSlot n v) ∧ prepFrm.I (s.writeSlot n v) :=
    fun _ _ => ⟨⟨rfl, fun k hk _ => by simp [ContractState.writeSlot, hk]⟩, trivial⟩
  have hw_mu (m : Nat) (u v : Uint256) : ∀ s, prepFrm.I s → prepFrm.R s (s.writeMapUint m u v) ∧ prepFrm.I (s.writeMapUint m u v) :=
    fun _ _ => ⟨⟨rfl, fun k _ hk => by simp [ContractState.writeMapUint, hk]⟩, trivial⟩
  have hw_calls : ∀ s c r, prepFrm.I s → prepFrm.R s (withCallsRd s c r) ∧ prepFrm.I (withCallsRd s c r) :=
    fun _ _ _ _ => ⟨⟨rfl, fun _ _ _ => rfl⟩, trivial⟩
  simp -zeta only [IdleCreditVault.prepareStopEpochWithApr0Resolved, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._cdoPendingWithdrawFees, IdleCreditVault._cdoGetContractValue,
    IdleCreditVault._cdoExpectedEpochInterest, IdleCreditVault._cdoFee]
  repeat' (first
    | exact hw_slot _ _
    | exact hw_mu _ _ _
    | exact hw_calls
    | apply_assumption
    | hoare_jp
    | hoare_step)

theorem prepareStopEpoch_backFrame {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {i : Uint256} {res : Bool} {v : Uint256 × Uint256}
    {s t : ContractState} (hw : StopW strat tok aa bb s)
    (h : IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved ctx strat i res s = .success v t) :
    BackFrame s t := by
  simp only [IdleCDOEpochVariant._strategyPrepareStopEpochWithApr0Resolved] at h
  peel pair s1 h1
  rcases pair with ⟨a, b⟩
  obtain ⟨-, rfl⟩ := pure_success.mp h
  obtain ⟨post, hp, rfl⟩ := (hopCall_success hw.wired.ne_strat).mp h1
  have hr := (prep_body_frame ctx i res _ _ _ trivial hp).1
  have hsw (k : StorageKey) (hk1 : ¬ OwnAlias s.thisAddress.toNat k) (hk2 : WfKey k)
      (h1' : ∀ n, k ≠ .contractSlot strat.toNat n)
      (h2' : ∀ m u, k ≠ .scoped strat.toNat (.mapUint m u)) :
      (s.exitHop post s.thisAddress strat).storageWords k = s.storageWords k := by
    have hp_eq := hr.2 (toInner s.thisAddress.toNat strat.toNat k)
      (fun n he => h1' n (toInner_eq_slot hk2 he))
      (fun m u he => by
        rcases k with m' | ⟨c, m'⟩ | m' | m' | ⟨m', x⟩ | ⟨m', x⟩ | ⟨m', x, y⟩ | ⟨m', ks, o⟩ | ⟨m', ks⟩ | ⟨c, k'⟩ <;>
          (try simp only [toInner] at he) <;> (try split at he) <;> simp_all [h2'])
    have heq : (s.exitHop post s.thisAddress strat).storageWords k =
        (hopEffect s strat (fun _ => post)).storageWords k := rfl
    rw [heq]
    exact hopEffect_sw k hk1 hk2.hop hp_eq
  have hslot (n : Nat) : (s.exitHop post s.thisAddress strat).readSlot n = s.readSlot n := by
    rw [readSlot_eq_sw, readSlot_eq_sw]
    exact hsw (.slot n) (by simp [OwnAlias]) trivial (fun _ => by simp) (fun _ _ => by simp)
  have hadr (n : Nat) : (s.exitHop post s.thisAddress strat).readAddrSlot n = s.readAddrSlot n := by
    show wordToAddress _ = wordToAddress _
    rw [hsw (.addr n) (by simp [OwnAlias]) trivial (fun _ => by simp) (fun _ _ => by simp)]
  have hsup (tr : Address) (hne : s.thisAddress ≠ tr) (hns : tr ≠ strat) :
      Price1Proof.supplyOf (s.exitHop post s.thisAddress strat) tr = Price1Proof.supplyOf s tr := by
    unfold Price1Proof.supplyOf
    rw [show (s.exitHop post s.thisAddress strat).thisAddress = s.thisAddress from rfl,
      if_neg hne, if_neg hne]
    exact hsw (.contractSlot tr.toNat 2) (by simpa [OwnAlias] using natne hne.symm) trivial
      (fun n he => by exact hns (Core.Address.toNat_injective _ _ (by injection he)))
      (fun _ _ => by simp)
  refine ⟨rfl, hadr, hslot _,
    congrArg Core.Uint256.val (hslot 222), congrArg Core.Uint256.val (hslot 223),
    congrArg Core.Uint256.val (hslot 225), congrArg Core.Uint256.val (hslot 243), ?_, ?_, ?_, ?_, ?_⟩
  · unfold stratBalOf
    rw [show (s.exitHop post s.thisAddress strat).thisAddress = s.thisAddress from rfl,
      hadr, show s.readAddrSlot IdleCDOCreditVault.strategyToken.slot = strat from hw.wired.stratTok_eq]
    exact congrArg Core.Uint256.val
      (hsw (.scoped strat.toNat (.map 101 s.thisAddress))
        (by simpa [OwnAlias] using natne hw.wired.ne_strat.symm) rfl (fun _ => by simp) (fun _ _ => by simp))
  · unfold tokenBalOf
    rw [show (s.exitHop post s.thisAddress strat).thisAddress = s.thisAddress from rfl,
      hadr, show s.readAddrSlot IdleCDOCreditVault.token.slot = tok from hw.wired.tok_eq]
    exact congrArg Core.Uint256.val
      (hsw (.scoped tok.toNat (.map 0 s.thisAddress))
        (by simpa [OwnAlias] using natne hw.wired.ne_tok.symm) rfl (fun _ => by simp) (fun _ _ => by simp))
  · rw [hadr, show s.readAddrSlot IdleCDOCreditVault.AATranche.slot = aa from hw.wired.aa_eq]
    exact hsup aa hw.wired.ne_aa hw.aa_ne_strat
  · rw [hadr, show s.readAddrSlot IdleCDOCreditVault.BBTranche.slot = bb from hw.wired.bb_eq]
    exact hsup bb hw.wired.ne_bb hw.bb_ne_strat
  · intro a n ha
    exact hsw (.scoped a.toNat (.addr n)) (by simpa [OwnAlias] using natne ha) rfl
      (fun _ => by simp) (fun _ _ => by simp)

/-- `_accrueManagementFee` preserves `BackingInv`, `StopW`, and `tokenBalOf`. -/
theorem accrueManagementFee_stop {ctx : Contracts.ExecutableCallContext}
    {strat tok aa bb : Address} {s t : ContractState}
    (hw : StopW strat tok aa bb s) (hb : BackingInv s)
    (h : IdleCDOEpochVariant._accrueManagementFee ctx s = .success () t) :
    BackingInv t ∧ StopW strat tok aa bb t ∧ tokenBalOf t = tokenBalOf s := by
  have hb' := BackingStop.accrueManagementFee_backing hb h
  obtain ⟨nav, np, nf, u, c, r, -, -, -, rfl⟩ := stopEpoch_accrue_success ctx h
  have hk : AddrKeep s
      ((((withCallsRd s c r).writeSlot IdleCDOEpochVariant.pendingManagementFees.slot np).writeSlot
        IdleCDOEpochVariant.unclaimedFees.slot nf).writeSlot
        IdleCDOEpochVariant.latestHarvestBlock.slot s.blockTimestamp) :=
    ((AddrKeep.refl s).of_jrnl (jrnl_withJ s s.events c r)).trans
      ((AddrKeep.writeSlot _ _ _).trans ((AddrKeep.writeSlot _ _ _).trans (AddrKeep.writeSlot _ _ _)))
  have hpb : ((((withCallsRd s c r).writeSlot IdleCDOEpochVariant.pendingManagementFees.slot np).writeSlot
      IdleCDOEpochVariant.unclaimedFees.slot nf).writeSlot
      IdleCDOEpochVariant.latestHarvestBlock.slot s.blockTimestamp).readSlot
      IdleCDOEpochVariant.isProgrammableBorrower.slot =
      s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot := by
    rw [ContractState.readSlot_writeSlot_other _ (by decide),
      ContractState.readSlot_writeSlot_other _ (by decide),
      ContractState.readSlot_writeSlot_other _ (by decide)]
    rfl
  refine ⟨hb', hw.of_keep hk hpb, ?_⟩
  simp [tokenBalOf, ContractState.readAddrSlot, ContractState.storageAddr, ContractState.writeSlot]

end ParetoCreditVault.Audit.Verity.Source.BackingStopSteps
