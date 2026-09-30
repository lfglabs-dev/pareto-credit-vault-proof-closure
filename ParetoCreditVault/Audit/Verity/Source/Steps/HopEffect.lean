import ParetoCreditVault.Audit.Verity.Source.Steps.UpdateAccounting
import ParetoCreditVault.Audit.Verity.Source.ClaimCore

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace ParetoCreditVault.Audit.Verity.Source.Steps
open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.Cdo

/-- `X` with a replaced journal (events, call log, returndata). -/
def withJ (X : ContractState) (e : List Event) (c : List ExternalCall) (r : List Nat) : ContractState :=
  { X with events := e, calls := c, returndata := r }

@[simp] theorem withJ_withJ (X : ContractState) (e c r e' c' r') :
    withJ (withJ X e c r) e' c' r' = withJ X e' c' r' := rfl
@[simp] theorem withJ_storageWords (X : ContractState) e c r : (withJ X e c r).storageWords = X.storageWords := rfl
@[simp] theorem withJ_thisAddress (X : ContractState) e c r : (withJ X e c r).thisAddress = X.thisAddress := rfl
@[simp] theorem withJ_sender (X : ContractState) e c r : (withJ X e c r).sender = X.sender := rfl
@[simp] theorem withJ_blockTimestamp (X : ContractState) e c r : (withJ X e c r).blockTimestamp = X.blockTimestamp := rfl
@[simp] theorem withJ_readSlot (X : ContractState) e c r n : (withJ X e c r).readSlot n = X.readSlot n := rfl
@[simp] theorem withJ_readAddrSlot (X : ContractState) e c r n : (withJ X e c r).readAddrSlot n = X.readAddrSlot n := rfl
@[simp] theorem withJ_readMap (X : ContractState) e c r n a : (withJ X e c r).readMap n a = X.readMap n a := rfl
@[simp] theorem withJ_readMap2 (X : ContractState) e c r n a b : (withJ X e c r).readMap2 n a b = X.readMap2 n a b := rfl
@[simp] theorem withJ_readMapUint (X : ContractState) e c r n a : (withJ X e c r).readMapUint n a = X.readMapUint n a := rfl
@[simp] theorem withJ_readMapChain (X : ContractState) e c r n ks o : (withJ X e c r).readMapChain n ks o = X.readMapChain n ks o := rfl
@[simp] theorem writeSlot_withJ (X : ContractState) e c r n v : (withJ X e c r).writeSlot n v = withJ (X.writeSlot n v) e c r := rfl
@[simp] theorem writeAddrSlot_withJ (X : ContractState) e c r n v : (withJ X e c r).writeAddrSlot n v = withJ (X.writeAddrSlot n v) e c r := rfl
@[simp] theorem writeMap_withJ (X : ContractState) e c r n a v : (withJ X e c r).writeMap n a v = withJ (X.writeMap n a v) e c r := rfl
@[simp] theorem writeMap2_withJ (X : ContractState) e c r n a b v : (withJ X e c r).writeMap2 n a b v = withJ (X.writeMap2 n a b v) e c r := rfl
@[simp] theorem writeMapUint_withJ (X : ContractState) e c r n a v : (withJ X e c r).writeMapUint n a v = withJ (X.writeMapUint n a v) e c r := rfl
@[simp] theorem writeMapChain_withJ (X : ContractState) e c r n ks o v : (withJ X e c r).writeMapChain n ks o v = withJ (X.writeMapChain n ks o v) e c r := rfl
@[simp] theorem mapState_withJ (X : ContractState) e c r n a v : mapState (withJ X e c r) n a v = withJ (mapState X n a v) e c r := rfl
@[simp] theorem withCallsRd_withJ (X : ContractState) e c r c' r' : withCallsRd (withJ X e c r) c' r' = withJ X e c' r' := rfl
@[simp] theorem withEvent_withJ' (X : ContractState) e c r ev : withEvent (withJ X e c r) ev = withJ X (e ++ [ev]) c r := rfl

/-- The state after a committing hop into `callee` whose body acts on the entered
state by `f` (callee coordinates). -/
def hopEffect (s : ContractState) (callee : Address) (f : ContractState → ContractState) :
    ContractState :=
  withJ (s.exitHop (f (s.enterHop s.thisAddress callee)) s.thisAddress callee) s.events s.calls s.returndata

theorem hopCall_effect' {α : Type} {callee : Address} {body : Contract α}
    {f : ContractState → ContractState} {v : α} {s s' : ContractState}
    (hne : s.thisAddress ≠ callee)
    (hb : ∀ t w, body (s.enterHop s.thisAddress callee) = .success w t →
      t = { f (s.enterHop s.thisAddress callee) with events := t.events, calls := t.calls, returndata := t.returndata })
    (h : Contract.hopCall callee body s = .success v s') :
    Jrnl (hopEffect s callee f) s' := by
  obtain ⟨t, ht, rfl⟩ := (hopCall_success hne).mp h
  have := hb _ _ ht
  unfold Jrnl hopEffect
  rw [this]
  rfl

theorem hopCall_effect {α : Type} {callee : Address} {body : Contract α}
    {f : ContractState → ContractState} {v : α} {s s' : ContractState}
    (hne : s.thisAddress ≠ callee)
    (hb : ∀ u t w, body u = .success w t →
      t = { f u with events := t.events, calls := t.calls, returndata := t.returndata })
    (h : Contract.hopCall callee body s = .success v s') :
    Jrnl (hopEffect s callee f) s' := by
  obtain ⟨t, ht, rfl⟩ := (hopCall_success hne).mp h
  have := hb _ _ _ ht
  unfold Jrnl hopEffect
  rw [this]
  rfl



theorem Jrnl.exists' {X t : ContractState} (h : Jrnl X t) : ∃ e c r, t = withJ X e c r :=
  ⟨t.events, t.calls, t.returndata, h⟩

theorem jrnl_withJ (X : ContractState) e c r : Jrnl X (withJ X e c r) := rfl

/-- A journal-blind state function commutes with journal replacement through a hop. -/
theorem hopEffect_withJ {f : ContractState → ContractState} (hf : ∀ X e c r, f (withJ X e c r) = withJ (f X) e c r)
    (X : ContractState) e c r (callee : Address) :
    hopEffect (withJ X e c r) callee f = withJ (hopEffect X callee f) e c r := by
  unfold hopEffect
  have : (withJ X e c r).enterHop (withJ X e c r).thisAddress callee = withJ (X.enterHop X.thisAddress callee) e c [] := rfl
  rw [this, hf]
  rfl

/-- ERC-20 balance move (`_transfer`), sequential so `from = dst` nets dst zero. -/
def erc20Move (u : ContractState) (src dst : Address) (amount : Uint256) : ContractState :=
  let b1 := mapState u 0 src (EVM.Uint256.sub (u.readMap 0 src) amount)
  mapState b1 0 dst (EVM.Uint256.add (b1.readMap 0 dst) amount)

/-- Post-state (callee coordinates) of `ERC20.transferFrom`, the caller being `u.sender`. -/
def erc20TransferFromState (u : ContractState) (src dst : Address) (amount : Uint256) : ContractState :=
  let cur := u.readMap2 1 src u.sender
  erc20Move (if cur == Tokens.ERC20.MAX_UINT256 then u
    else u.writeMap2 1 src u.sender (EVM.Uint256.sub cur amount)) src dst amount

theorem erc20_transferFrom_success {src dst : Address} {amount : Uint256}
    {u t : ContractState} {v : Bool}
    (h : Tokens.ERC20.transferFrom src dst amount u = .success v t) :
    v = true ∧ t = { erc20TransferFromState u src dst amount with
      events := t.events, calls := t.calls, returndata := t.returndata } := by
  simp only [Tokens.ERC20.transferFrom, Tokens.ERC20._spendAllowance, Tokens.ERC20._approve,
    Tokens.ERC20._transfer, Tokens.ERC20._beforeTokenTransfer, Tokens.ERC20._afterTokenTransfer,
    Contracts.emit, bind_assoc_c, pure_bind_c, ite_bind_c] at h
  request_run
  all_goals refine ⟨rfl, ?_⟩
  all_goals simp_all [erc20TransferFromState, erc20Move, Tokens.ERC20._allowances, Tokens.ERC20._balances]
  all_goals simp [withEvent, withCallsRd]


/-- Post-state (callee coordinates) of `ERC20.transfer`, the owner being `u.sender`. -/
def erc20TransferState (u : ContractState) (dst : Address) (amount : Uint256) : ContractState :=
  erc20Move u u.sender dst amount

theorem erc20_transfer_success {dst : Address} {amount : Uint256}
    {u t : ContractState} {v : Bool}
    (h : Tokens.ERC20.transfer dst amount u = .success v t) :
    v = true ∧ t = { erc20TransferState u dst amount with
      events := t.events, calls := t.calls, returndata := t.returndata } := by
  simp only [Tokens.ERC20.transfer, Tokens.ERC20._transfer, Tokens.ERC20._beforeTokenTransfer,
    Tokens.ERC20._afterTokenTransfer, Contracts.emit, bind_assoc_c, pure_bind_c, ite_bind_c] at h
  request_run
  all_goals refine ⟨rfl, ?_⟩
  all_goals simp_all [erc20TransferState, erc20Move, Tokens.ERC20._balances]
  all_goals simp [withEvent, withCallsRd]

/-- ERC-20 `_mint` (supply first, then the balance). -/
def erc20Mint (u : ContractState) (a : Address) (amount : Uint256) : ContractState :=
  let u1 := u.writeSlot 2 (EVM.Uint256.add (u.readSlot 2) amount)
  mapState u1 0 a (EVM.Uint256.add (u1.readMap 0 a) amount)

/-- ERC-20 `_burn` (balance first, then the supply). -/
def erc20Burn (u : ContractState) (a : Address) (amount : Uint256) : ContractState :=
  let u1 := mapState u 0 a (EVM.Uint256.sub (u.readMap 0 a) amount)
  u1.writeSlot 2 (EVM.Uint256.sub (u1.readSlot 2) amount)

/-- Post-state (tranche coordinates) of `IdleCDOTranche.mint`, including the
first-deposit liquidity lock. -/
def trancheMintState (u : ContractState) (a : Address) (amount : Uint256) : ContractState :=
  if u.readSlot 2 == 0 then
    erc20Mint (erc20Mint u Tokens.IdleCDOTranche.LIQUIDITY_SINK Tokens.IdleCDOTranche.MIN_LIQUIDITY)
      a (EVM.Uint256.sub amount Tokens.IdleCDOTranche.MIN_LIQUIDITY)
  else erc20Mint u a amount

theorem tranche_mint_success {a : Address} {amount : Uint256} {u t : ContractState} {x : Unit}
    (h : Tokens.IdleCDOTranche.mint a amount u = .success x t) :
    t = { trancheMintState u a amount with
      events := t.events, calls := t.calls, returndata := t.returndata } := by
  simp only [Tokens.IdleCDOTranche.mint, Tokens.IdleCDOTranche._mint,
    Tokens.IdleCDOTranche._beforeTokenTransfer, Tokens.IdleCDOTranche._afterTokenTransfer,
    Contracts.emit, bind_assoc_c, pure_bind_c, ite_bind_c] at h
  request_run
  all_goals simp_all [trancheMintState, erc20Mint, Tokens.IdleCDOTranche._totalSupply,
    Tokens.IdleCDOTranche._balances]
  all_goals simp [withEvent, withCallsRd]
  all_goals try assumption

theorem tranche_burn_success {a : Address} {amount : Uint256} {u t : ContractState} {x : Unit}
    (h : Tokens.IdleCDOTranche.burn a amount u = .success x t) :
    t = { erc20Burn u a amount with
      events := t.events, calls := t.calls, returndata := t.returndata } := by
  simp only [Tokens.IdleCDOTranche.burn, Tokens.IdleCDOTranche._burn,
    Tokens.IdleCDOTranche._beforeTokenTransfer, Tokens.IdleCDOTranche._afterTokenTransfer,
    Contracts.emit, bind_assoc_c, pure_bind_c, ite_bind_c] at h
  request_run
  all_goals simp_all [erc20Burn, Tokens.IdleCDOTranche._totalSupply,
    Tokens.IdleCDOTranche._balances]
  all_goals simp [withEvent, withCallsRd]
  all_goals try assumption


theorem Jrnl.exists {X t : ContractState} (h : Jrnl X t) :
    ∃ e c r, t = { X with events := e, calls := c, returndata := r } :=
  ⟨t.events, t.calls, t.returndata, h⟩

/-- Strategy-token `_mint` (supply first, then the balance). -/
def strategyMint (u : ContractState) (a : Address) (amount : Uint256) : ContractState :=
  let u1 := u.writeSlot 103 (EVM.Uint256.add (u.readSlot 103) amount)
  mapState u1 101 a (EVM.Uint256.add (u1.readMap 101 a) amount)

open ParetoCreditVault.Audit.Verity.Source.Strategy in
theorem strategy_mintStrategyTokens_success {amount : Uint256} {u t : ContractState} {x : Unit}
    (h : IdleCreditVault.mintStrategyTokens amount u = .success x t) :
    u.sender = u.readAddrSlot 205 ∧ t = { strategyMint u u.sender amount with
      events := t.events, calls := t.calls, returndata := t.returndata } := by
  simp only [IdleCreditVault.mintStrategyTokens, IdleCreditVault._onlyIdleCDO,
    IdleCreditVault._mint, IdleCreditVault._beforeTokenTransfer, IdleCreditVault._afterTokenTransfer,
    Contracts.emit, bind_assoc_c, pure_bind_c, ite_bind_c] at h
  request_run
  all_goals refine ⟨?_, ?_⟩
  all_goals simp_all [strategyMint, IdleCreditVault._totalSupply, IdleCreditVault._balances, IdleCreditVault.idleCDO]
  all_goals simp [withEvent, withCallsRd]
  all_goals try assumption


/-- A registered CDO bool read under any refining context returns the parked CDO word's truth value. -/
theorem linkedBool_read {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    {name : String} {fld : StorageSlot Uint256}
    (hl : Links.paretoLinks cdo strat tok name cdo = some (Links.boolFieldLink fld))
    {e e' : ContractState} {v : Bool} {sid : Nat} (hne : e.thisAddress ≠ cdo)
    (h : @Contracts.externalStaticCallContractWordsTo Bool inferInstance name cdo [].flatten
      ctx.adversary 1 sid e = ContractResult.success v e') :
    v = (e.storageWords (.contractSlot cdo.toNat fld.slot) != 0) := by
  have hres : ctx.adversary.result
      (Contracts.linkedCallSite name [].flatten 1 .staticcall cdo.toNat 0 [] sid) e =
      .success [(if e.storageWords (.contractSlot cdo.toNat fld.slot) != 0 then (1 : Uint256) else 0).val] := by
    rw [(href _ e (by simpa [Contracts.linkedCallSite, StepsLinks.addr_ofNat_toNat, hl])).1]
    simp only [Links.paretoCtx, Contracts.ExecutableCallContext.withLinks_adversary,
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks,
      Contracts.linkedCallSite, StepsLinks.addr_ofNat_toNat, hl]
    rw [Contract.hopCallView_of_ne _ _ _ hne]
    rfl
  have hv := staticCall_value _ _ _ _ _ _ _ _ _ _ hres h
  rw [hv]
  by_cases hw : e.storageWords (.contractSlot cdo.toNat fld.slot) = 0
  · simp [hw, Contracts.ExternalResult.fromWords, Contracts.ExternalResult.fromWord]
  · have h1 : ((1 : Uint256) != 0) = true := by decide
    simp [hw, Contracts.ExternalResult.fromWords, Contracts.ExternalResult.fromWord, h1]


open ParetoCreditVault.Audit.Verity.Source.Strategy in
theorem strategy_mint_success {a : Address} {amount : Uint256} {u t : ContractState} {x : Unit}
    (h : IdleCreditVault._mint a amount u = .success x t) :
    Jrnl (strategyMint u a amount) t := by
  simp only [IdleCreditVault._mint, IdleCreditVault._beforeTokenTransfer,
    IdleCreditVault._afterTokenTransfer, Contracts.emit, bind_assoc_c, pure_bind_c] at h
  request_run
  all_goals simp_all [strategyMint, IdleCreditVault._totalSupply, IdleCreditVault._balances, Jrnl]
  all_goals simp [withEvent, withCallsRd]

open ParetoCreditVault.Audit.Verity.Source.Strategy in
/-- Post-state (strategy coordinates) of `IdleCreditVault.deposit`. -/
def strategyDepositState (u : ContractState) (amount : Uint256) : ContractState :=
  let u1 := if amount > 0 then
      strategyMint (hopEffect u (u.readAddrSlot 204) (fun w =>
        erc20TransferFromState w u.sender u.thisAddress amount)) u.sender amount
    else u
  if u1.storageWords (.contractSlot (u.readAddrSlot 205).toNat 286) != 0 then
    (u1.writeSlot 213 0).writeSlot 216 (EVM.Uint256.add (u1.readSlot 216) 1)
  else u1.writeSlot 213 (EVM.Uint256.add (u1.readSlot 213) amount)

open ParetoCreditVault.Audit.Verity.Source.Strategy in
theorem strategy_cdoIsEpochRunning_value {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    {s t : ContractState} {v : Bool} (hne : s.thisAddress ≠ cdo)
    (h : IdleCreditVault._cdoIsEpochRunning ctx cdo s = .success v t) :
    v = (s.storageWords (.contractSlot cdo.toNat 286) != 0) ∧ Frame s t := by
  simp only [IdleCreditVault._cdoIsEpochRunning] at h
  request_run
  refine ⟨?_, staticCall_frame (α := Bool) _ _ _ _ _ _ _ _ _ (by assumption)⟩
  exact linkedBool_read href (name := "IIdleCDOEpochVariant.isEpochRunning")
    (fld := Cdo.IdleCDOEpochVariant.isEpochRunning) (by simp [Links.paretoLinks, Links.cdoLinks])
    hne (by assumption)



@[simp] theorem strategyMint_readAddrSlot (u : ContractState) (a : Address) (amt : Uint256) (n : Nat) :
    (strategyMint u a amt).readAddrSlot n = u.readAddrSlot n := by
  simp [strategyMint, readAddrSlot_writeSlot]

@[simp] theorem strategyMint_thisAddress (u : ContractState) (a : Address) (amt : Uint256) :
    (strategyMint u a amt).thisAddress = u.thisAddress := rfl

open ParetoCreditVault.Audit.Verity.Source.ClaimCore in
theorem ownWorld_writeSlot (e : ContractState) (n : Nat) (v : Uint256) : OwnWorld e (e.writeSlot n v) :=
  ⟨fun c m => by simp [ContractState.writeSlot], fun c k => by simp [ContractState.writeSlot]⟩

open ParetoCreditVault.Audit.Verity.Source.ClaimCore in
theorem ownWorld_mapState (e : ContractState) (n : Nat) (a : Address) (v : Uint256) :
    OwnWorld e (mapState e n a v) :=
  ⟨fun c m => by simp [mapState, ContractState.writeMap], fun c k => by simp [mapState, ContractState.writeMap]⟩

open ParetoCreditVault.Audit.Verity.Source.ClaimCore in
theorem ownWorld_writeMap2 (e : ContractState) (n : Nat) (a b : Address) (v : Uint256) :
    OwnWorld e (e.writeMap2 n a b v) :=
  ⟨fun c m => by simp [ContractState.writeMap2], fun c k => by simp [ContractState.writeMap2]⟩

open ParetoCreditVault.Audit.Verity.Source.ClaimCore in
theorem erc20Move_ownWorld (u : ContractState) (a b : Address) (amt : Uint256) :
    OwnWorld u (erc20Move u a b amt) :=
  ownWorld_trans (ownWorld_mapState _ _ _ _) (ownWorld_mapState _ _ _ _)

open ParetoCreditVault.Audit.Verity.Source.ClaimCore in
theorem erc20TransferFromState_ownWorld (u : ContractState) (a b : Address) (amt : Uint256) :
    OwnWorld u (erc20TransferFromState u a b amt) := by
  unfold erc20TransferFromState
  dsimp only
  split
  · exact erc20Move_ownWorld _ _ _ _
  · exact ownWorld_trans (ownWorld_writeMap2 _ _ _ _ _) (erc20Move_ownWorld _ _ _ _)

open ParetoCreditVault.Audit.Verity.Source.ClaimCore in
theorem hopEffect_readSlot {s : ContractState} {callee : Address} {f : ContractState → ContractState}
    (hAB : s.thisAddress.toNat ≠ callee.toNat) (hw : OwnWorld (s.enterHop s.thisAddress callee) (f (s.enterHop s.thisAddress callee)))
    (n : Nat) : (hopEffect s callee f).readSlot n = s.readSlot n :=
  exitHop_slot s _ s.thisAddress callee hAB hw n

open ParetoCreditVault.Audit.Verity.Source.ClaimCore in
theorem hopEffect_readAddrSlot {s : ContractState} {callee : Address} {f : ContractState → ContractState}
    (hAB : s.thisAddress.toNat ≠ callee.toNat) (hw : OwnWorld (s.enterHop s.thisAddress callee) (f (s.enterHop s.thisAddress callee)))
    (n : Nat) : (hopEffect s callee f).readAddrSlot n = s.readAddrSlot n := by
  have := exitHop_plainNonSlot s _ s.thisAddress callee hAB hw (.addr n) rfl
  unfold ContractState.readAddrSlot ContractState.storageAddr hopEffect
  simp only [withJ_storageWords]
  rw [this]

@[simp] theorem hopEffect_thisAddress (s : ContractState) (callee : Address) (f : ContractState → ContractState) :
    (hopEffect s callee f).thisAddress = s.thisAddress := rfl
@[simp] theorem hopEffect_sender (s : ContractState) (callee : Address) (f : ContractState → ContractState) :
    (hopEffect s callee f).sender = s.sender := rfl



theorem jrnl_of_eq' {X Y : ContractState} (h : X = Y) (e c r) : Jrnl X (withJ Y e c r) := by
  subst h; rfl

theorem jrnl_of_eq'' {X Y : ContractState} (h : X = Y) (c r) : Jrnl X (withCallsRd Y c r) := by
  subst h; rfl

theorem erc20TransferFromState_withJ (X : ContractState) e c r (a b : Address) (n : Uint256) :
    erc20TransferFromState (withJ X e c r) a b n = withJ (erc20TransferFromState X a b n) e c r := by
  unfold erc20TransferFromState; simp only [withJ_readMap2, withJ_sender]; split <;> simp [erc20Move]

@[simp] theorem strategyMint_withJ (X : ContractState) e c r a n :
    strategyMint (withJ X e c r) a n = withJ (strategyMint X a n) e c r := by
  simp [strategyMint]

open ParetoCreditVault.Audit.Verity.Source.Strategy in
theorem strategy_deposit_success {ctx : Contracts.ExecutableCallContext}
    {cdo strat tok : Address} (href : RefinesPareto ctx cdo strat tok)
    {amount : Uint256} {u t : ContractState} {v : Uint256}
    (hcdo : u.readAddrSlot 205 = cdo) (hne : u.thisAddress ≠ cdo)
    (hUT : u.thisAddress ≠ u.readAddrSlot 204)
    (h : IdleCreditVault.deposit ctx amount u = .success v t) :
    u.sender = cdo ∧ v = amount ∧ Jrnl (strategyDepositState u amount) t := by
  unfold IdleCreditVault.deposit at h
  peel _x s1 hown
  obtain ⟨hs1, hsend⟩ := request_onlyCDO_state hown
  obtain rfl := hs1.symm
  peel snd s2 hsender
  obtain ⟨rfl, hs2⟩ := msgSender_inv hsender
  obtain rfl := hs2.symm
  clear hown hsender
  dsimp only at h
  have hUT' : u.thisAddress.toNat ≠ (u.readAddrSlot 204).toNat := fun e =>
    hUT (Verity.Core.Address.toNat_injective _ _ e)
  by_cases hpos : amount > 0
  · rw [if_pos hpos] at h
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
    have hJ2 := strategy_mint_success hmint
    obtain ⟨e2, c2, r2, rfl⟩ := hJ2.exists'
    peel cd s8 hcd
    obtain ⟨hcd', hs8⟩ := getStorageAddr_inv hcd
    obtain rfl := hs8.symm
    have hOW := erc20TransferFromState_ownWorld (u.enterHop u.thisAddress (u.readAddrSlot 204)) u.sender u.thisAddress amount
    have hra := hopEffect_readAddrSlot (f := fun w => erc20TransferFromState w u.sender u.thisAddress amount) hUT' hOW 205
    have hcd2 : cd = cdo := by
      rw [hcd']; simp only [withJ_readAddrSlot, strategyMint_readAddrSlot]; exact hra.trans hcdo
    subst hcd2
    peel run s9 hrun
    obtain ⟨hrv, c3, r3, rfl⟩ := strategy_cdoIsEpochRunning_value href (by simpa using hne) hrun
    refine ⟨hsend.trans hcdo, ?_⟩
    by_cases hr : run = true
    · rw [if_pos hr] at h
      peel y1 s10 hy1
      obtain rfl := setStorage_inv hy1
      peel en s11 hen
      obtain ⟨hen', hs11⟩ := getStorage_inv hen
      obtain rfl := hs11.symm
      astepE nx hnx
      peel y2 s12 hy2
      obtain rfl := setStorage_inv hy2
      obtain ⟨hv, rfl⟩ := pure_success.mp h
      refine ⟨hv.symm, ?_⟩
      subst hen' hnx
      rw [hrv] at hr
      simp only [withCallsRd_withJ, writeSlot_withJ, strategyMint_withJ, withJ_withJ, withJ_readSlot]
      refine jrnl_of_eq' ?_ _ _ _
      simp only [strategyDepositState, if_pos hpos]
      rw [hcdo, if_pos (by simpa using hr), ContractState.readSlot_writeSlot_other _ (by decide)]
      rfl
    · rw [if_neg hr] at h
      peel te s10 hte
      obtain ⟨hte', hs10⟩ := getStorage_inv hte
      obtain rfl := hs10.symm
      astepE nx hnx
      peel y2 s12 hy2
      obtain rfl := setStorage_inv hy2
      obtain ⟨hv, rfl⟩ := pure_success.mp h
      refine ⟨hv.symm, ?_⟩
      subst hte' hnx
      rw [hrv] at hr
      simp only [withCallsRd_withJ, writeSlot_withJ, strategyMint_withJ, withJ_withJ, withJ_readSlot]
      refine jrnl_of_eq' ?_ _ _ _
      simp only [strategyDepositState, if_pos hpos]
      rw [hcdo, if_neg (by simpa using hr)]
      rfl
  · rw [if_neg hpos] at h
    peelu
    peel cd s8 hcd
    obtain ⟨hcd', hs8⟩ := getStorageAddr_inv hcd
    obtain rfl := hs8.symm
    have hcd2 : cd = cdo := hcd'.trans hcdo
    subst hcd2
    peel run s9 hrun
    obtain ⟨hrv, c3, r3, rfl⟩ := strategy_cdoIsEpochRunning_value href hne hrun
    refine ⟨hsend.trans hcdo, ?_⟩
    by_cases hr : run = true
    · rw [if_pos hr] at h
      peel y1 s10 hy1
      obtain rfl := setStorage_inv hy1
      peel en s11 hen
      obtain ⟨hen', hs11⟩ := getStorage_inv hen
      obtain rfl := hs11.symm
      astepE nx hnx
      peel y2 s12 hy2
      obtain rfl := setStorage_inv hy2
      obtain ⟨hv, rfl⟩ := pure_success.mp h
      refine ⟨hv.symm, ?_⟩
      subst hen' hnx
      rw [hrv] at hr
      simp only [request_calls_slot, withCallsRd_readSlot]
      refine jrnl_of_eq'' ?_ _ _
      simp only [strategyDepositState, if_neg hpos]
      rw [hcdo, if_pos (by simpa using hr), ContractState.readSlot_writeSlot_other _ (by decide)]
      rfl
    · rw [if_neg hr] at h
      peel te s10 hte
      obtain ⟨hte', hs10⟩ := getStorage_inv hte
      obtain rfl := hs10.symm
      astepE nx hnx
      peel y2 s12 hy2
      obtain rfl := setStorage_inv hy2
      obtain ⟨hv, rfl⟩ := pure_success.mp h
      refine ⟨hv.symm, ?_⟩
      subst hte' hnx
      rw [hrv] at hr
      simp only [request_calls_slot, withCallsRd_readSlot]
      refine jrnl_of_eq'' ?_ _ _
      simp only [strategyDepositState, if_neg hpos]
      rw [hcdo, if_neg (by simpa using hr)]
      rfl


set_option hygiene false in
/-- `ggetK x hx`: like `gget` but keeps the older state name. -/
macro "ggetK " x:ident hx:ident : tactic => `(tactic|
  (rw [bindM_success] at h; obtain ⟨$x, _, hs, h⟩ := h;
   obtain ⟨$hx, hs'⟩ := getStorage_inv hs; obtain rfl := hs'.symm; clear hs))

set_option hygiene false in
/-- `gaddrK x hx`: like `gaddr` but keeps the older state name. -/
macro "gaddrK " x:ident hx:ident : tactic => `(tactic|
  (rw [bindM_success] at h; obtain ⟨$x, _, hs, h⟩ := h;
   obtain ⟨$hx, hs'⟩ := getStorageAddr_inv hs; obtain rfl := hs'.symm; clear hs))

end ParetoCreditVault.Audit.Verity.Source.Steps
