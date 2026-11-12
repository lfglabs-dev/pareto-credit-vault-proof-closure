import ParetoCreditVault.Audit.Verity.Source.InitializationMinterFrame

/-! Authoritative allowance rows through generated deployment. These are
observations and frame proofs of generated bodies, not execution replacements. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
namespace ParetoCreditVault.Audit.Verity.Source.InitializationAllowanceFrame
open _root_.Verity
open _root_.Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source

/-- A fixed allowance row in every world's authoritative map2 channel. -/
def ValueProfile (n : Nat) (account spender : Address) (values : Nat → Uint256)
    (s : ContractState) : Prop :=
  s.storageWords (.map2 n account spender) = values s.thisAddress.toNat ∧
  ∀ c, c ≠ s.thisAddress.toNat →
    s.storageWords (.scoped c (.map2 n account spender)) = values c

def valueFrm (n : Nat) (account spender : Address) (values : Nat → Uint256) : Frm where
  R := fun s t => t.thisAddress = s.thisAddress
  I := ValueProfile n account spender values
  refl := fun _ => rfl
  trans := fun h₁ h₂ => h₂.trans h₁

variable {n : Nat} {account spender : Address} {values : Nat → Uint256}

theorem profile_context {s t : ContractState} (h : ValueProfile n account spender values s)
    (hw : t.storageWords = s.storageWords) (ht : t.thisAddress = s.thisAddress) :
    ValueProfile n account spender values t := by
  simp only [ValueProfile, hw, ht]; exact h

theorem profile_writeSlot (s : ContractState) (fieldIndex : Nat) (v : Uint256)
    (h : ValueProfile n account spender values s) :
    ValueProfile n account spender values (s.writeSlot fieldIndex v) := by
  constructor
  · simpa [ContractState.writeSlot] using h.1
  · intro c hc; simpa [ContractState.writeSlot] using h.2 c hc

theorem profile_writeAddr (s : ContractState) (fieldIndex : Nat) (v : Address)
    (h : ValueProfile n account spender values s) :
    ValueProfile n account spender values (s.writeAddrSlot fieldIndex v) := by
  constructor
  · simpa [ContractState.writeAddrSlot] using h.1
  · intro c hc; simpa [ContractState.writeAddrSlot] using h.2 c hc

theorem profile_writeMap2 (s : ContractState) (fieldIndex : Nat) (a b : Address) (v : Uint256)
    (hn : fieldIndex ≠ n ∨ a ≠ account ∨ b ≠ spender)
    (h : ValueProfile n account spender values s) :
    ValueProfile n account spender values (s.writeMap2 fieldIndex a b v) := by
  constructor
  · rcases hn with hn | ha | hb
    · simpa [ContractState.writeMap2, Ne.symm hn] using h.1
    · simpa [ContractState.writeMap2, Ne.symm ha] using h.1
    · simpa [ContractState.writeMap2, Ne.symm hb] using h.1
  · intro c hc; simpa [ContractState.writeMap2] using h.2 c hc

/-- A generated map2 write changes the matching row in the current world. -/
theorem profile_install (s : ContractState) (v : Uint256)
    (h : ValueProfile n account spender values s) :
    ValueProfile n account spender
      (fun c => if c = s.thisAddress.toNat then v else values c)
      (s.writeMap2 n account spender v) := by
  constructor
  · simp [ContractState.writeMap2, ContractState.withStorageWords]
  · intro c hc
    have hc' : c ≠ s.thisAddress.toNat := hc
    simpa [ContractState.writeMap2, hc'] using h.2 c hc'

theorem profile_enter (s : ContractState) (target : Address)
    (hne : s.thisAddress ≠ target) (h : ValueProfile n account spender values s) :
    ValueProfile n account spender values (s.enterHop s.thisAddress target) := by
  have hn : target.toNat ≠ s.thisAddress.toNat := by
    intro he; exact hne (Core.Address.toNat_injective _ _ he.symm)
  constructor
  · exact h.2 target.toNat hn
  · intro c hc
    simp only [ContractState.enterHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot, Bool.and_true]
    split_ifs with he
    · have he' : c = s.thisAddress.toNat := by simpa using he
      rw [he']; exact h.1
    · exact h.2 c (by simpa using he)

theorem profile_exit (snap t : ContractState) (target : Address)
    (hne : snap.thisAddress ≠ target) (ht : t.thisAddress = target)
    (h : ValueProfile n account spender values t) :
    ValueProfile n account spender values (snap.exitHop t snap.thisAddress target) := by
  have hn : snap.thisAddress.toNat ≠ t.thisAddress.toNat := by
    rw [ht]; intro he; exact hne (Core.Address.toNat_injective _ _ he)
  constructor
  · exact h.2 snap.thisAddress.toNat hn
  · intro c hc
    simp only [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot, Bool.and_true]
    split_ifs with he
    · have he' : c = target.toNat := by simpa using he
      rw [he', ← ht]; exact h.1
    · exact h.2 c (by simpa [ht] using he)

theorem profile_hop {α : Type} (body : Contract α) (target : Address)
    (hb : Hoare (valueFrm n account spender values) body) :
    Hoare (valueFrm n account spender values) (Contract.hopCall target body) := by
  intro s v t hi h
  by_cases he : s.thisAddress = target
  · simp only [Contract.hopCall, if_pos he] at h
    obtain ⟨q, hbody, rfl⟩ := selfCall_success.mp h
    have hent : (valueFrm n account spender values).I
        { s with sender := s.thisAddress, msgValue := 0, returndata := [] } := hi
    obtain ⟨hqthis, hq⟩ := hb _ _ _ hent hbody
    exact ⟨rfl, profile_context hq rfl hqthis.symm⟩
  · obtain ⟨q, hbody, rfl⟩ := (hopCall_success he).mp h
    have hz := profile_enter s target he hi
    obtain ⟨hqthis, hq⟩ := hb _ _ _ hz hbody
    exact ⟨rfl, profile_exit s q target he hqthis hq⟩

theorem profile_addr (f : StorageSlot Address) (a : Address) :
    Hoare (valueFrm n account spender values) (setStorageAddr f a) := by
  intro s v t hi h
  obtain rfl := setStorageAddr_inv h
  exact ⟨rfl, profile_writeAddr s f.slot a hi⟩

theorem profile_constructor :
    Hoare (valueFrm n account spender values) Tokens.IdleCDOTranche._constructor := by
  simp only [Tokens.IdleCDOTranche._constructor]
  repeat' first | with_reducible exact profile_addr _ _ | hoare_step

theorem profile_setAprs (ctx : ExecutableCallContext) (apr duration buffer : Uint256) :
    Hoare (valueFrm n account spender values)
      (Strategy.IdleCreditVault.setAprsWithBuffer ctx apr duration buffer) := by
  simp -zeta only [Strategy.IdleCreditVault.setAprsWithBuffer, Strategy.IdleCreditVault._setApr,
    Strategy.IdleCreditVault._cdoIsEpochRunning]
  repeat' hoare_step
  all_goals first
    | exact fun s hi => ⟨rfl, profile_writeSlot s _ _ hi⟩
    | exact fun s c r hi => ⟨rfl, hi⟩

/-- Successful generated underlying approval writes precisely its sender row. -/
theorem approve_observations {s t : ContractState} {a : Address} {w : Uint256} {v : Bool}
    (h : Tokens.ERC20.approve a w s = .success v t) :
    v = true ∧ t.thisAddress = s.thisAddress ∧
    t.storageWords = (s.writeMap2 Tokens.ERC20._allowances.slot s.sender a w).storageWords := by
  simp only [Tokens.ERC20.approve, Tokens.ERC20._approve, bind_assoc_c] at h
  repeat' vstep
  vfinish
  exact ⟨rfl, rfl, rfl⟩

/-- The generated strategy-token approval has its own ERC20 storage layout. -/
theorem strategy_approve_observations {s t : ContractState} {a : Address} {w : Uint256} {v : Bool}
    (h : Strategy.IdleCreditVault.approve a w s = .success v t) :
    v = true ∧ t.thisAddress = s.thisAddress ∧
    t.storageWords = (s.writeMap2 Strategy.ERC20Upgradeable._allowances.slot s.sender a w).storageWords := by
  simp only [Strategy.IdleCreditVault.approve, Strategy.IdleCreditVault._approve, bind_assoc_c] at h
  repeat' vstep
  vfinish
  exact ⟨rfl, rfl, rfl⟩

theorem profile_approve (hn : n ≠ Tokens.ERC20._allowances.slot) (a : Address) (w : Uint256) :
    Hoare (valueFrm n account spender values) (Tokens.ERC20.approve a w) := by
  intro s v t hi h
  obtain ⟨_, ht, hw⟩ := approve_observations h
  exact ⟨ht, profile_context (profile_writeMap2 s _ _ _ _ (Or.inl hn.symm) hi) hw ht⟩

theorem profile_strategy_approve (hn : n ≠ Strategy.ERC20Upgradeable._allowances.slot)
    (a : Address) (w : Uint256) :
    Hoare (valueFrm n account spender values) (Strategy.IdleCreditVault.approve a w) := by
  intro s v t hi h
  obtain ⟨_, ht, hw⟩ := strategy_approve_observations h
  exact ⟨ht, profile_context (profile_writeMap2 s _ _ _ _ (Or.inl hn.symm) hi) hw ht⟩

/-- The ABI adapter retains the precise generated approval write. -/
theorem approval_adapter_observations
    (body : Address → Uint256 → Contract Bool) (approvalSlot : Nat)
    (hb : ∀ {s t : ContractState} {a : Address} {w : Uint256} {v : Bool},
      body a w s = .success v t →
      v = true ∧ t.thisAddress = s.thisAddress ∧
        t.storageWords = (s.writeMap2 approvalSlot s.sender a w).storageWords)
    {args : List Uint256} {s t : ContractState} {words : List Uint256}
    (h : Links.addrWordBoolLink body args s = .success words t) :
    t.thisAddress = s.thisAddress ∧
      ∃ a w, t.storageWords = (s.writeMap2 approvalSlot s.sender a w).storageWords := by
  cases args with
  | nil => cases h
  | cons a rest =>
    cases rest with
    | nil => cases h
    | cons w rest =>
      cases rest with
      | cons _ _ => cases h
      | nil =>
        simp only [Links.addrWordBoolLink] at h
        obtain ⟨v, q, ha, hr⟩ := bind_success.mp h
        obtain ⟨_, rfl⟩ := pure_success.mp hr
        obtain ⟨_, ht, hw⟩ := hb ha
        exact ⟨ht, _, _, hw⟩

/-- Approval of another account (or another map2 field) preserves a row in
every world, even when the approved spender and amount are arbitrary. -/
theorem approval_hop_preserves
    (body : Address → Uint256 → Contract Bool) (approvalSlot : Nat)
    (hb : ∀ {s t : ContractState} {a : Address} {w : Uint256} {v : Bool},
      body a w s = .success v t →
      v = true ∧ t.thisAddress = s.thisAddress ∧
        t.storageWords = (s.writeMap2 approvalSlot s.sender a w).storageWords)
    (target : Address) (args : List Uint256)
    {s t : ContractState} {words : List Uint256}
    (hne : s.thisAddress ≠ target) (hrow : n ≠ approvalSlot ∨ account ≠ s.thisAddress)
    (hi : ValueProfile n account spender values s)
    (h : Contract.hopCall target (Links.addrWordBoolLink body args) s = .success words t) :
    t.thisAddress = s.thisAddress ∧ ValueProfile n account spender values t := by
  obtain ⟨q, hbody, rfl⟩ := (hopCall_success hne).mp h
  obtain ⟨ht, a, w, hw⟩ := approval_adapter_observations body approvalSlot hb hbody
  have hd : approvalSlot ≠ n ∨ (s.enterHop s.thisAddress target).sender ≠ account ∨ a ≠ spender := by
    rcases hrow with hn | ha
    · exact Or.inl hn.symm
    · exact Or.inr (Or.inl ha.symm)
  have hp := profile_writeMap2 (s.enterHop s.thisAddress target) approvalSlot _ a w hd
    (profile_enter s target hne hi)
  have hq := profile_context hp hw ht
  exact ⟨rfl, profile_exit s q target hne ht hq⟩

/-- The selected row is installed by the actual generated approval hop. -/
theorem approval_hop_installs
    (body : Address → Uint256 → Contract Bool) (approvalSlot : Nat)
    (hb : ∀ {s t : ContractState} {a : Address} {w : Uint256} {v : Bool},
      body a w s = .success v t →
      v = true ∧ t.thisAddress = s.thisAddress ∧
        t.storageWords = (s.writeMap2 approvalSlot s.sender a w).storageWords)
    (target : Address) (amount : Uint256)
    {s t : ContractState} {words : List Uint256}
    (hne : s.thisAddress ≠ target) (haccount : account = s.thisAddress)
    (hi : ValueProfile approvalSlot account spender values s)
    (h : Contract.hopCall target
      (Links.addrWordBoolLink body [addressToWord spender, amount]) s = .success words t) :
    t.thisAddress = s.thisAddress ∧
      ValueProfile approvalSlot account spender
        (fun c => if c = target.toNat then amount else values c) t := by
  obtain ⟨q, hbody, rfl⟩ := (hopCall_success hne).mp h
  simp only [Links.addrWordBoolLink] at hbody
  obtain ⟨v, r, ha, hr⟩ := bind_success.mp hbody
  obtain ⟨_, rfl⟩ := pure_success.mp hr
  have hdecode : Core.Address.ofNat (addressToWord spender).val = spender := by
    change wordToAddress (addressToWord spender) = spender
    exact InitializationWiring.address_roundtrip spender
  rw [hdecode] at ha
  obtain ⟨_, ht, hw⟩ := hb ha
  have hp := profile_install (s.enterHop s.thisAddress target) amount
    (profile_enter s target hne hi)
  have hq : ValueProfile approvalSlot account spender
      (fun c => if c = target.toNat then amount else values c) r := by
    apply profile_context hp
    · simpa only [ContractState.enterHop_sender, ← haccount] using hw
    · exact ht
  exact ⟨rfl, profile_exit s r target hne ht hq⟩

/-- The generated standard approval succeeds for nonzero caller and spender. -/
theorem approve_succeeds (a : Address) (w : Uint256) (ha : a ≠ zeroAddress)
    (s : ContractState) (hs : s.sender ≠ zeroAddress) :
    ∃ t, Tokens.ERC20.approve a w s = .success true t := by
  change a ≠ (0 : Address) at ha
  change s.sender ≠ (0 : Address) at hs
  simp [Tokens.ERC20.approve, Tokens.ERC20._approve, msgSender, require,
    Verity.bind, Bind.bind, Verity.pure, Pure.pure, setMapping2, emitEvent, Contracts.emit, EventArg.toWord, List.mapM, List.mapM.loop, hs, ha]

theorem strategy_approve_succeeds (a : Address) (w : Uint256) (ha : a ≠ zeroAddress)
    (s : ContractState) (hs : s.sender ≠ zeroAddress) :
    ∃ t, Strategy.IdleCreditVault.approve a w s = .success true t := by
  change a ≠ (0 : Address) at ha
  change s.sender ≠ (0 : Address) at hs
  simp [Strategy.IdleCreditVault.approve, Strategy.IdleCreditVault._approve, Strategy.IdleCreditVault._msgSender, msgSender, require,
    Verity.bind, Bind.bind, Verity.pure, Pure.pure, setMapping2, emitEvent, Contracts.emit, EventArg.toWord, List.mapM, List.mapM.loop, hs, ha]

/-- Checked addition to the uint256 maximum can only succeed from zero. -/
theorem add_max_observations {current increased : Uint256}
    (h : Verity.Stdlib.Math.safeAdd current Cdo.IdleCDOEpochVariant.DEPLOY_MAX_UINT256 = some increased) :
    current = 0 ∧ increased = Cdo.IdleCDOEpochVariant.DEPLOY_MAX_UINT256 := by
  have hv := safeAddU_some h
  have hm : Cdo.IdleCDOEpochVariant.DEPLOY_MAX_UINT256.val = 2 ^ 256 - 1 := by decide +kernel
  have hb := increased.isLt
  change increased.val < 2 ^ 256 at hb
  rw [hm] at hv
  constructor
  · apply Core.Uint256.ext
    change current.val = 0
    omega
  · apply Core.Uint256.ext
    change increased.val = Cdo.IdleCDOEpochVariant.DEPLOY_MAX_UINT256.val
    rw [hm]
    omega

theorem approval_hop_succeeds
    (body : Address → Uint256 → Contract Bool)
    (hb : ∀ (a : Address) (w : Uint256), a ≠ zeroAddress →
      ∀ s : ContractState, s.sender ≠ zeroAddress → ∃ t, body a w s = .success true t)
    (target a : Address) (amount : Uint256) (s : ContractState)
    (hne : s.thisAddress ≠ target) (hs : s.thisAddress ≠ zeroAddress) (ha : a ≠ zeroAddress) :
    ∃ t, Contract.hopCall target
      (Links.addrWordBoolLink body [addressToWord a, amount]) s = .success [1] t := by
  obtain ⟨q, hq⟩ := hb a amount ha (s.enterHop s.thisAddress target) hs
  refine ⟨s.exitHop q s.thisAddress target, (hopCall_success hne).mpr ⟨q, ?_, rfl⟩⟩
  simp only [Links.addrWordBoolLink]
  have hdecode : Core.Address.ofNat (addressToWord a).val = a := by
    change wordToAddress (addressToWord a) = a
    exact InitializationWiring.address_roundtrip a
  rw [hdecode]
  exact bind_success.mpr ⟨true, q, hq, pure_success.mpr ⟨rfl, rfl⟩⟩

/-- The approval row written in a callee is parked back under its address. -/
theorem approval_hop_row
    (body : Address → Uint256 → Contract Bool) (approvalSlot : Nat)
    (hb : ∀ {s t : ContractState} {a : Address} {w : Uint256} {v : Bool},
      body a w s = .success v t →
      v = true ∧ t.thisAddress = s.thisAddress ∧
        t.storageWords = (s.writeMap2 approvalSlot s.sender a w).storageWords)
    (target a : Address) (amount : Uint256)
    {s t : ContractState} {words : List Uint256} (hne : s.thisAddress ≠ target)
    (h : Contract.hopCall target
      (Links.addrWordBoolLink body [addressToWord a, amount]) s = .success words t) :
    t.thisAddress = s.thisAddress ∧
      t.storageWords (.scoped target.toNat (.map2 approvalSlot s.thisAddress a)) = amount := by
  obtain ⟨q, hbody, rfl⟩ := (hopCall_success hne).mp h
  simp only [Links.addrWordBoolLink] at hbody
  obtain ⟨v, r, ha, hr⟩ := bind_success.mp hbody
  obtain ⟨_, rfl⟩ := pure_success.mp hr
  have hdecode : Core.Address.ofNat (addressToWord a).val = a := by
    change wordToAddress (addressToWord a) = a
    exact InitializationWiring.address_roundtrip a
  rw [hdecode] at ha
  obtain ⟨_, _, hw⟩ := hb ha
  refine ⟨rfl, ?_⟩
  rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
  rw [hw]
  simp [ContractState.writeMap2, ContractState.withStorageWords, ContractState.enterHop_sender]

/-- Verity's linked-call fidelity carries the actual generated approval row
through ABI decoding and call-journal updates. -/
theorem approval_callback_row {α : Type} {inst : ExternalResult α}
    (cdo strategy token aa bb : Address) (decimals : Uint256)
    (body : Address → Uint256 → Contract Bool) (approvalSlot : Nat)
    (hb : ∀ {s t : ContractState} {a : Address} {w : Uint256} {v : Bool},
      body a w s = .success v t →
      v = true ∧ t.thisAddress = s.thisAddress ∧
        t.storageWords = (s.writeMap2 approvalSlot s.sender a w).storageWords)
    (htotal : ∀ (a : Address) (w : Uint256), a ≠ zeroAddress →
      ∀ s : ContractState, s.sender ≠ zeroAddress → ∃ t, body a w s = .success true t)
    (target a : Address) (amount : Uint256) (sid : Nat)
    (hlink : Links.initializationLinks cdo strategy token aa bb decimals
      "IDeploymentERC20.approve" target = some (Links.addrWordBoolLink body))
    {s t : ContractState} {v : α}
    (h : @externalCallContractWordsTo α inst "IDeploymentERC20.approve" target
      [addressToWord a, amount] (Links.initializationCtx cdo strategy token aa bb decimals).adversary
      1 sid s = .success v t)
    (hne : s.thisAddress ≠ target) (hs : s.thisAddress ≠ zeroAddress) (ha : a ≠ zeroAddress) :
    t.thisAddress = s.thisAddress ∧
      t.storageWords (.scoped target.toNat (.map2 approvalSlot s.thisAddress a)) = amount := by
  obtain ⟨q, hhop⟩ := approval_hop_succeeds body htotal target a amount s hne hs ha
  have ho := approval_hop_row body approvalSlot hb target a amount hne hhop
  have hc := @externalCallContractWordsTo_withLinks α inst
    ExecutableCallContext.stub.adversary (Links.initializationLinks cdo strategy token aa bb decimals)
    "IDeploymentERC20.approve" target [addressToWord a, amount] 1 sid s
    (Links.addrWordBoolLink body) [1] q hlink hhop (by simp)
  simp only [Contract.run] at hc
  simp only [Links.initializationCtx, ExecutableCallContext.withLinks_adversary] at h
  rw [h] at hc
  simp only [ContractResult.success.injEq] at hc
  rw [hc.2]
  exact ho

/-- Approval callbacks preserve unrelated rows in every world. -/
theorem approval_callback_preserves {α : Type} {inst : ExternalResult α}
    (cdo strategy token aa bb : Address) (decimals : Uint256)
    (body : Address → Uint256 → Contract Bool) (approvalSlot : Nat)
    (hb : ∀ {s t : ContractState} {a : Address} {w : Uint256} {v : Bool},
      body a w s = .success v t →
      v = true ∧ t.thisAddress = s.thisAddress ∧
        t.storageWords = (s.writeMap2 approvalSlot s.sender a w).storageWords)
    (htotal : ∀ (a : Address) (w : Uint256), a ≠ zeroAddress →
      ∀ s : ContractState, s.sender ≠ zeroAddress → ∃ t, body a w s = .success true t)
    (target a : Address) (amount : Uint256) (sid : Nat)
    (hlink : Links.initializationLinks cdo strategy token aa bb decimals
      "IDeploymentERC20.approve" target = some (Links.addrWordBoolLink body))
    {s t : ContractState} {v : α}
    (h : @externalCallContractWordsTo α inst "IDeploymentERC20.approve" target
      [addressToWord a, amount] (Links.initializationCtx cdo strategy token aa bb decimals).adversary
      1 sid s = .success v t)
    (hne : s.thisAddress ≠ target) (hs : s.thisAddress ≠ zeroAddress) (ha : a ≠ zeroAddress)
    (hrow : n ≠ approvalSlot ∨ account ≠ s.thisAddress)
    (hi : ValueProfile n account spender values s) :
    t.thisAddress = s.thisAddress ∧ ValueProfile n account spender values t := by
  obtain ⟨q, hhop⟩ := approval_hop_succeeds body htotal target a amount s hne hs ha
  have ho := approval_hop_preserves body approvalSlot hb target [addressToWord a, amount] hne hrow hi hhop
  have hc := @externalCallContractWordsTo_withLinks α inst
    ExecutableCallContext.stub.adversary (Links.initializationLinks cdo strategy token aa bb decimals)
    "IDeploymentERC20.approve" target [addressToWord a, amount] 1 sid s
    (Links.addrWordBoolLink body) [1] q hlink hhop (by simp)
  simp only [Contract.run] at hc
  simp only [Links.initializationCtx, ExecutableCallContext.withLinks_adversary] at h
  rw [h] at hc
  simp only [ContractResult.success.injEq] at hc
  rw [hc.2]
  exact ho

/-- Every successful generated unlimited-spend helper installs the maximum
approval in the actual linked token, independently of its initial allowance. -/
theorem allowUnlimitedSpend_row
    (cdo strategy token aa bb : Address) (decimals : Uint256)
    (body : Address → Uint256 → Contract Bool) (approvalSlot : Nat)
    (hb : ∀ {s t : ContractState} {a : Address} {w : Uint256} {v : Bool},
      body a w s = .success v t →
      v = true ∧ t.thisAddress = s.thisAddress ∧
        t.storageWords = (s.writeMap2 approvalSlot s.sender a w).storageWords)
    (htotal : ∀ (a : Address) (w : Uint256), a ≠ zeroAddress →
      ∀ s : ContractState, s.sender ≠ zeroAddress → ∃ t, body a w s = .success true t)
    (target a : Address)
    (hlink : Links.initializationLinks cdo strategy token aa bb decimals
      "IDeploymentERC20.approve" target = some (Links.addrWordBoolLink body))
    {s t : ContractState} {v : Unit}
    (hne : s.thisAddress ≠ target) (hs : s.thisAddress ≠ zeroAddress) (ha : a ≠ zeroAddress)
    (h : Cdo.IdleCDOEpochVariant._allowUnlimitedSpend
      (Links.initializationCtx cdo strategy token aa bb decimals) target a s = .success v t) :
    t.thisAddress = s.thisAddress ∧
      t.storageWords (.scoped target.toNat (.map2 approvalSlot s.thisAddress a)) =
        Cdo.IdleCDOEpochVariant.DEPLOY_MAX_UINT256 := by
  unfold Cdo.IdleCDOEpochVariant._allowUnlimitedSpend at h
  obtain ⟨self, q, hself, h⟩ := bindM_success.mp h
  obtain ⟨rfl, rfl⟩ := contractAddress_inv hself
  obtain ⟨current, q, hquery, h⟩ := bindM_success.mp h
  obtain ⟨_, _, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hquery
  obtain ⟨increased, q, hadd, h⟩ := bindM_success.mp h
  obtain ⟨hsafe, rfl⟩ := addU_success.mp hadd
  have hmax := (add_max_observations hsafe).2
  cases hmax
  obtain ⟨ok, q, happrove, hrequire⟩ := bindM_success.mp h
  obtain ⟨_, rfl⟩ := require_inv hrequire
  simp only [ExternalArg.toWords, List.flatten, List.append_nil, List.cons_append, List.nil_append, addressToWord] at happrove
  have ho := approval_callback_row cdo strategy token aa bb decimals body approvalSlot hb htotal
    target a _ _ hlink happrove
  exact ho hne hs ha

/-- The same generated helper preserves every unrelated allowance row. -/
theorem allowUnlimitedSpend_preserves
    (cdo strategy token aa bb : Address) (decimals : Uint256)
    (body : Address → Uint256 → Contract Bool) (approvalSlot : Nat)
    (hb : ∀ {s t : ContractState} {a : Address} {w : Uint256} {v : Bool},
      body a w s = .success v t →
      v = true ∧ t.thisAddress = s.thisAddress ∧
        t.storageWords = (s.writeMap2 approvalSlot s.sender a w).storageWords)
    (htotal : ∀ (a : Address) (w : Uint256), a ≠ zeroAddress →
      ∀ s : ContractState, s.sender ≠ zeroAddress → ∃ t, body a w s = .success true t)
    (target a : Address)
    (hlink : Links.initializationLinks cdo strategy token aa bb decimals
      "IDeploymentERC20.approve" target = some (Links.addrWordBoolLink body))
    {s t : ContractState} {v : Unit}
    (hne : s.thisAddress ≠ target) (hs : s.thisAddress ≠ zeroAddress) (ha : a ≠ zeroAddress)
    (hrow : n ≠ approvalSlot ∨ account ≠ s.thisAddress)
    (hi : ValueProfile n account spender values s)
    (h : Cdo.IdleCDOEpochVariant._allowUnlimitedSpend
      (Links.initializationCtx cdo strategy token aa bb decimals) target a s = .success v t) :
    t.thisAddress = s.thisAddress ∧ ValueProfile n account spender values t := by
  unfold Cdo.IdleCDOEpochVariant._allowUnlimitedSpend at h
  obtain ⟨self, q, hself, h⟩ := bindM_success.mp h
  obtain ⟨rfl, rfl⟩ := contractAddress_inv hself
  obtain ⟨current, q, hquery, h⟩ := bindM_success.mp h
  obtain ⟨_, _, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hquery
  obtain ⟨increased, q, hadd, h⟩ := bindM_success.mp h
  obtain ⟨_, rfl⟩ := addU_success.mp hadd
  obtain ⟨ok, q, happrove, hrequire⟩ := bindM_success.mp h
  obtain ⟨_, rfl⟩ := require_inv hrequire
  simp only [ExternalArg.toWords, List.flatten, List.append_nil, List.cons_append, List.nil_append, addressToWord] at happrove
  have ho := approval_callback_preserves (n := n) (account := account) (spender := spender) (values := values) cdo strategy token aa bb decimals body approvalSlot hb htotal
    target a _ _ hlink happrove
  exact ho hne hs ha hrow hi

/-- The allowance row in each authoritative world of a state. -/
def observedValues (n : Nat) (account spender : Address) (s : ContractState) (c : Nat) : Uint256 :=
  if c = s.thisAddress.toNat then s.storageWords (.map2 n account spender)
  else s.storageWords (.scoped c (.map2 n account spender))

theorem observed_profile (s : ContractState) :
    ValueProfile n account spender (observedValues n account spender s) s := by
  constructor
  · simp [observedValues]
  · intro c hc; simp [observedValues, hc]

theorem row_observations {α : Type} (p : Contract α)
    (hf : ∀ values, Hoare (valueFrm n account spender values) p)
    {s t : ContractState} {v : α} (h : p s = .success v t) :
    t.thisAddress = s.thisAddress ∧
    t.storageWords (.map2 n account spender) = s.storageWords (.map2 n account spender) ∧
    ∀ c, c ≠ s.thisAddress.toNat →
      t.storageWords (.scoped c (.map2 n account spender)) =
        s.storageWords (.scoped c (.map2 n account spender)) := by
  obtain ⟨ht, hp⟩ := hf (observedValues n account spender s) s v t (observed_profile s) h
  change t.thisAddress = s.thisAddress at ht
  refine ⟨ht, ?_, ?_⟩
  · rw [hp.1, ht]; simp [observedValues]
  · intro c hc
    rw [hp.2 c (by simpa [ht] using hc)]
    simp [observedValues, hc]

theorem profile_view {α : Type} (p : Contract α) (target : Address) :
    Hoare (valueFrm n account spender values) (Contract.hopCallView target p) :=
  Hoare.hopCallView' target p (fun _ _ hi => ⟨rfl, hi⟩)

theorem profile_deploy (aa bb : Address) (args : List Uint256) :
    Hoare (valueFrm n account spender values) (Links.deployTrancheLink aa bb args) := by
  cases args with
  | nil => intro s v t hi h; cases h
  | cons k rest =>
    cases rest with
    | cons _ _ => intro s v t hi h; cases h
    | nil =>
      simp only [Links.deployTrancheLink]
      apply Hoare.ite'
      · apply Hoare.bind' (profile_hop _ _ profile_constructor)
        intro _; exact Hoare.pure' _
      · apply Hoare.ite'
        · apply Hoare.bind' (profile_hop _ _ profile_constructor)
          intro _; exact Hoare.pure' _
        · intro s v t hi h; cases h

/-- ABI fidelity for generated constructor calls also frames all allowance rows. -/
theorem deployment_callback_profile {α : Type} {inst : ExternalResult α}
    (cdo strategy token aa bb : Address) (decimals kind : Uint256)
    (hk : kind = 0 ∨ kind = 1) (sid : Nat)
    {s t : ContractState} {v : α}
    (h : @externalCallContractWordsTo α inst "ITrancheDeployment.deploy" cdo [kind]
      (Links.initializationCtx cdo strategy token aa bb decimals).adversary 1 sid s = .success v t)
    (hi : ValueProfile n account spender values s) :
    t.thisAddress = s.thisAddress ∧ ValueProfile n account spender values t := by
  obtain ⟨post, hhop⟩ := InitializationWiring.hop_total (Links.deployTrancheLink aa bb [kind])
    [addressToWord (if kind = 0 then aa else bb)]
    (InitializationWiring.deploy_link_succeeds aa bb kind hk) cdo s
  have ho := profile_hop _ cdo (profile_deploy aa bb [kind]) s _ post hi hhop
  have hc := @externalCallContractWordsTo_withLinks α inst
    ExecutableCallContext.stub.adversary (Links.initializationLinks cdo strategy token aa bb decimals)
    "ITrancheDeployment.deploy" cdo [kind] 1 sid s (Links.deployTrancheLink aa bb)
    [addressToWord (if kind = 0 then aa else bb)] post
    (by simp [Links.initializationLinks]) hhop (by simp)
  simp only [Contract.run] at hc
  simp only [Links.initializationCtx, ExecutableCallContext.withLinks_adversary] at h
  rw [h] at hc
  simp only [ContractResult.success.injEq] at hc
  rw [hc.2]
  exact ho

theorem deployTranche_profile (cdo strategy token aa bb : Address) (decimals kind : Uint256)
    (hk : kind = 0 ∨ kind = 1) {target : Address} {s t : ContractState} {v : Address}
    (h : Cdo.IdleCDOEpochVariant._deployTranche
      (Links.initializationCtx cdo strategy token aa bb decimals) target kind s = .success v t)
    (htarget : target = cdo) (hi : ValueProfile n account spender values s) :
    t.thisAddress = s.thisAddress ∧ ValueProfile n account spender values t := by
  subst target
  unfold Cdo.IdleCDOEpochVariant._deployTranche at h
  obtain ⟨ret, q, hs, hr⟩ := bindM_success.mp h
  obtain ⟨rfl, rfl⟩ := pure_success.mp hr
  exact deployment_callback_profile cdo strategy token aa bb decimals kind hk _ hs hi

theorem deployTranche_observations (cdo strategy token aa bb : Address) (decimals kind : Uint256)
    (hk : kind = 0 ∨ kind = 1) {target : Address} {s t : ContractState} {v : Address}
    (h : Cdo.IdleCDOEpochVariant._deployTranche
      (Links.initializationCtx cdo strategy token aa bb decimals) target kind s = .success v t)
    (htarget : target = cdo) :
    t.thisAddress = s.thisAddress ∧
    t.storageWords (.map2 n account spender) = s.storageWords (.map2 n account spender) ∧
    ∀ c, c ≠ s.thisAddress.toNat →
      t.storageWords (.scoped c (.map2 n account spender)) =
        s.storageWords (.scoped c (.map2 n account spender)) := by
  apply row_observations _ (fun values => ?_) h
  intro s v t hi h
  exact deployTranche_profile cdo strategy token aa bb decimals kind hk h htarget hi

/-- Underlying approval runs the standard generated ERC20 implementation. -/
theorem underlying_row (cdo strategy token aa bb : Address) (decimals : Uint256)
    {s t : ContractState} {v : Unit}
    (h : Cdo.IdleCDOEpochVariant._allowUnlimitedSpend
      (Links.initializationCtx cdo strategy token aa bb decimals) token strategy s = .success v t)
    (hthis : s.thisAddress = cdo) (hct : cdo ≠ token)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress) :
    t.thisAddress = s.thisAddress ∧
      t.storageWords (.scoped token.toNat (.map2 1 cdo strategy)) = Tokens.ERC20.MAX_UINT256 := by
  have ho := allowUnlimitedSpend_row cdo strategy token aa bb decimals Tokens.ERC20.approve 1
    approve_observations approve_succeeds token strategy
    (by simp [Links.initializationLinks])
    (s := s) (t := t) (v := v) (by rw [hthis]; exact hct) (by rw [hthis]; exact hc0) hs0 h
  have hmax : Cdo.IdleCDOEpochVariant.DEPLOY_MAX_UINT256 = Tokens.ERC20.MAX_UINT256 := by decide +kernel
  simpa only [hthis, hmax] using ho

/-- Share approval runs the generated upgradeable ERC20 implementation. -/
theorem shares_row (cdo strategy token aa bb : Address) (decimals : Uint256)
    {s t : ContractState} {v : Unit}
    (h : Cdo.IdleCDOEpochVariant._allowUnlimitedSpend
      (Links.initializationCtx cdo strategy token aa bb decimals) strategy strategy s = .success v t)
    (hthis : s.thisAddress = cdo) (hcs : cdo ≠ strategy) (hst : strategy ≠ token)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress) :
    t.thisAddress = s.thisAddress ∧
      t.storageWords (.scoped strategy.toNat (.map2 102 cdo strategy)) = Strategy.ERC20Upgradeable.MAX_UINT256 := by
  have ho := allowUnlimitedSpend_row cdo strategy token aa bb decimals Strategy.IdleCreditVault.approve 102
    strategy_approve_observations strategy_approve_succeeds strategy strategy
    (by simp [Links.initializationLinks, hst])
    (s := s) (t := t) (v := v) (by rw [hthis]; exact hcs) (by rw [hthis]; exact hc0) hs0 h
  have hmax : Cdo.IdleCDOEpochVariant.DEPLOY_MAX_UINT256 = Strategy.ERC20Upgradeable.MAX_UINT256 := by decide +kernel
  simpa only [hthis, hmax] using ho

/-- The generated underlying helper preserves all rows it does not approve. -/
theorem underlying_preserves (cdo strategy token aa bb : Address) (decimals : Uint256)
    {s t : ContractState} {v : Unit}
    (h : Cdo.IdleCDOEpochVariant._allowUnlimitedSpend
      (Links.initializationCtx cdo strategy token aa bb decimals) token strategy s = .success v t)
    (hthis : s.thisAddress = cdo) (hct : cdo ≠ token)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress)
    (hrow : n ≠ 1 ∨ account ≠ cdo) (hi : ValueProfile n account spender values s) :
    t.thisAddress = s.thisAddress ∧ ValueProfile n account spender values t := by
  exact allowUnlimitedSpend_preserves cdo strategy token aa bb decimals Tokens.ERC20.approve 1
    approve_observations approve_succeeds token strategy
    (by simp [Links.initializationLinks])
    (by rw [hthis]; exact hct) (by rw [hthis]; exact hc0) hs0 (by simpa [hthis] using hrow) hi h

/-- The generated share helper preserves all rows it does not approve. -/
theorem shares_preserves (cdo strategy token aa bb : Address) (decimals : Uint256)
    {s t : ContractState} {v : Unit}
    (h : Cdo.IdleCDOEpochVariant._allowUnlimitedSpend
      (Links.initializationCtx cdo strategy token aa bb decimals) strategy strategy s = .success v t)
    (hthis : s.thisAddress = cdo) (hcs : cdo ≠ strategy) (hst : strategy ≠ token)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress)
    (hrow : n ≠ 102 ∨ account ≠ cdo) (hi : ValueProfile n account spender values s) :
    t.thisAddress = s.thisAddress ∧ ValueProfile n account spender values t := by
  exact allowUnlimitedSpend_preserves cdo strategy token aa bb decimals Strategy.IdleCreditVault.approve 102
    strategy_approve_observations strategy_approve_succeeds strategy strategy
    (by simp [Links.initializationLinks, hst])
    (by rw [hthis]; exact hcs) (by rw [hthis]; exact hc0) hs0 (by simpa [hthis] using hrow) hi h

def ParkedRow (world : Address) (n : Nat) (account spender : Address) (amount : Uint256)
    (s : ContractState) : Prop :=
  s.storageWords (.scoped world.toNat (.map2 n account spender)) = amount

theorem uniform_point_success {α : Type} (world cdo : Address) (amount : Uint256)
    (p : Contract α) (hp : ∀ values, Hoare (valueFrm n account spender values) p)
    {s t : ContractState} {v : α} (h : p s = .success v t)
    (hthis : s.thisAddress = cdo) (hworld : world ≠ cdo)
    (hr : ParkedRow world n account spender amount s) :
    t.thisAddress = s.thisAddress ∧ ParkedRow world n account spender amount t := by
  obtain ⟨ht, _, hk⟩ := row_observations p hp h
  refine ⟨ht, ?_⟩
  unfold ParkedRow
  rw [hk world.toNat (by rw [hthis]; intro he; exact hworld (Core.Address.toNat_injective _ _ he))]
  exact hr

theorem underlying_point_success (world cdo strategy token aa bb : Address)
    (decimals amount : Uint256) {s t : ContractState} {v : Unit}
    (h : Cdo.IdleCDOEpochVariant._allowUnlimitedSpend
      (Links.initializationCtx cdo strategy token aa bb decimals) token strategy s = .success v t)
    (hthis : s.thisAddress = cdo) (hct : cdo ≠ token)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress)
    (hrow : n ≠ 1 ∨ account ≠ cdo) (hworld : world ≠ cdo)
    (hr : ParkedRow world n account spender amount s) :
    t.thisAddress = s.thisAddress ∧ ParkedRow world n account spender amount t := by
  obtain ⟨ht, hp⟩ := underlying_preserves cdo strategy token aa bb decimals h hthis hct hc0 hs0
    hrow (observed_profile (n := n) (account := account) (spender := spender) s)
  have hn : world.toNat ≠ s.thisAddress.toNat := by
    rw [hthis]; intro he; exact hworld (Core.Address.toNat_injective _ _ he)
  have hk := hp.2 world.toNat (by simpa [ht] using hn)
  simp only [observedValues, if_neg hn] at hk
  exact ⟨ht, hk.trans hr⟩

theorem shares_point_success (world cdo strategy token aa bb : Address)
    (decimals amount : Uint256) {s t : ContractState} {v : Unit}
    (h : Cdo.IdleCDOEpochVariant._allowUnlimitedSpend
      (Links.initializationCtx cdo strategy token aa bb decimals) strategy strategy s = .success v t)
    (hthis : s.thisAddress = cdo) (hcs : cdo ≠ strategy) (hst : strategy ≠ token)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress)
    (hrow : n ≠ 102 ∨ account ≠ cdo) (hworld : world ≠ cdo)
    (hr : ParkedRow world n account spender amount s) :
    t.thisAddress = s.thisAddress ∧ ParkedRow world n account spender amount t := by
  obtain ⟨ht, hp⟩ := shares_preserves cdo strategy token aa bb decimals h hthis hcs hst hc0 hs0
    hrow (observed_profile (n := n) (account := account) (spender := spender) s)
  have hn : world.toNat ≠ s.thisAddress.toNat := by
    rw [hthis]; intro he; exact hworld (Core.Address.toNat_injective _ _ he)
  have hk := hp.2 world.toNat (by simpa [ht] using hn)
  simp only [observedValues, if_neg hn] at hk
  exact ⟨ht, hk.trans hr⟩

-- Preserve both generated helpers as leaves in the enclosing bind chain.
attribute [local irreducible] Cdo.IdleCDOEpochVariant._deployTranche
attribute [local irreducible] Cdo.IdleCDOEpochVariant._allowUnlimitedSpend
open InitializationMinterFrame

set_option hygiene false in
macro "initialize_allowance_observation" install:tactic : tactic => `(tactic| (
  simp only [Cdo.IdleCDOEpochVariant.«initialize», Cdo.IdleCDOEpochVariant._additionalInit,
    Cdo.IdleCDOEpochVariant._transferOwnership, Cdo.IdleCDOEpochVariant.transferOwnership,
    Cdo.IdleCDOEpochVariant._checkIs0, Cdo.IdleCDOEpochVariant._checkAmountTooHigh,
    Cdo.IdleCDOEpochVariant._getStrategyApr, Cdo.IdleCDOEpochVariant._strategyGetApr,
    Cdo.IdleCDOEpochVariant._initStrategySetAprsWithBuffer, ↓reduceIte, bind_assoc_c] at h
  repeat' first
    | (minter_head hs "addPanic"; obtain ⟨_, rfl⟩ := addU_success.mp hs; clear hs)
    | (minter_head hs "subPanic"; obtain ⟨_, rfl⟩ := subU_success.mp hs; clear hs)
    | (minter_head hs "mulPanic"; obtain ⟨_, rfl⟩ := mulU_success.mp hs; clear hs)
    | (minter_head hs "divPanic"; obtain ⟨_, rfl⟩ := divU_success.mp hs; clear hs)
    | (minter_head hs "Pure.pure"; with_reducible (have hp := pure_success.mp hs; clear hs; obtain ⟨hpv, hps⟩ := hp; (try subst hpv); (try subst hps)))
    | (minter_head hs "_allowUnlimitedSpend"; $install; have hthis := hcallThis.trans hthis; clear hs)
    | (minter_head hs "_allowUnlimitedSpend"; guard_hyp hr : _;
       obtain ⟨hcallThis, hr⟩ := underlying_point_success
         (n := rowIndex) (account := cdo) (spender := strategy)
         world cdo strategy token aa bb decimals amount hs hthis hct hc0 hs0
         (Or.inl (by decide)) hworld hr
       have hthis := hcallThis.trans hthis; clear hs)
    | (minter_head hs "_allowUnlimitedSpend"; guard_hyp hr : _;
       obtain ⟨hcallThis, hr⟩ := shares_point_success
         (n := rowIndex) (account := cdo) (spender := strategy)
         world cdo strategy token aa bb decimals amount hs hthis hcs hst hc0 hs0
         (Or.inl (by decide)) hworld hr
       have hthis := hcallThis.trans hthis; clear hs)
    | (minter_head hs "_allowUnlimitedSpend";
       obtain ⟨hcallThis, _⟩ := underlying_preserves (n := 102) (account := cdo) (spender := strategy)
         cdo strategy token aa bb decimals hs hthis hct hc0 hs0 (Or.inl (by decide))
         (observed_profile _)
       have hthis := hcallThis.trans hthis; clear hs)
    | (minter_head hs "_deployTranche";
       obtain ⟨hcallThis, _, _⟩ := deployTranche_observations
         (n := rowIndex) (account := cdo) (spender := strategy)
         cdo strategy token aa bb decimals _ (by first | exact Or.inl rfl | exact Or.inr rfl) hs
         (by first | assumption | simpa only [ContractState.writeSlot, ContractState.writeAddrSlot,
           ContractState.withStorageWords] using hthis)
       have hthis := hcallThis.trans hthis; clear hs)
    | (guard_hyp hs : _; rw [InitializationWiring.strategyToken_view] at hs
       simp only [ContractResult.success.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs)
    | (guard_hyp hs : _; obtain ⟨_, _, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hs; clear hs)
    | (minter_head hs "hopCallView"; guard_hyp hr : _;
       obtain ⟨hcallThis, hr⟩ := uniform_point_success
         (n := rowIndex) (account := cdo) (spender := strategy) world cdo amount _
         (fun _ => profile_view _ _) hs hthis hworld hr
       have hthis := hcallThis.trans hthis; clear hs)
    | (minter_head hs "hopCall"; guard_hyp hr : _;
       obtain ⟨hcallThis, hr⟩ := uniform_point_success
         (n := rowIndex) (account := cdo) (spender := strategy) world cdo amount _
         (fun _ => profile_hop _ _ (profile_setAprs _ _ _ _)) hs hthis hworld hr
       have hthis := hcallThis.trans hthis; clear hs)
    | (guard_hyp hs : _; obtain ⟨rfl, rfl⟩ := pure_success.mp hs)
    | vprim! hs
    | (guard_hyp hs : _; split at hs; first
         | (guard_hyp hs : _; obtain ⟨rfl, rfl⟩ := pure_success.mp hs) | vprim! hs)
    | (rw [bindM_success] at h; obtain ⟨_, _, hs, h⟩ := h)
    | (guard_hyp hs : _; split at hs; vprim hs)
    | (split at h)
    | (vprim! h)
  try vfinish
  all_goals exact hr
))

/-- Successful complete generated CDO initialization establishes maximum
underlying approval and preserves it through the share approval and hook. -/
theorem initialize_underlying_row (cdo strategy token aa bb : Address) (decimals : Uint256)
    (limit : Uint256) (fund owner : Address) (split : Uint256)
    (hct : cdo ≠ token) (hcs : cdo ≠ strategy) (hst : strategy ≠ token)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress)
    {s t : ContractState} {v : Unit} (hthis : s.thisAddress = cdo)
    (h : Cdo.IdleCDOEpochVariant.«initialize»
      (Links.initializationCtx cdo strategy token aa bb decimals)
      limit token fund owner zeroAddress strategy split s = .success v t) :
    ParkedRow token 1 cdo strategy Tokens.ERC20.MAX_UINT256 t := by
  let rowIndex : Nat := 1
  let world := token
  let amount := Tokens.ERC20.MAX_UINT256
  have hworld : world ≠ cdo := hct.symm
  initialize_allowance_observation (obtain ⟨hcallThis, hr⟩ := underlying_row cdo strategy token aa bb decimals hs hthis hct hc0 hs0)

/-- Successful complete generated CDO initialization establishes maximum
share-token approval through its actual generated ERC20 layout. -/
theorem initialize_shares_row (cdo strategy token aa bb : Address) (decimals : Uint256)
    (limit : Uint256) (fund owner : Address) (split : Uint256)
    (hct : cdo ≠ token) (hcs : cdo ≠ strategy) (hst : strategy ≠ token)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress)
    {s t : ContractState} {v : Unit} (hthis : s.thisAddress = cdo)
    (h : Cdo.IdleCDOEpochVariant.«initialize»
      (Links.initializationCtx cdo strategy token aa bb decimals)
      limit token fund owner zeroAddress strategy split s = .success v t) :
    ParkedRow strategy 102 cdo strategy Strategy.ERC20Upgradeable.MAX_UINT256 t := by
  let rowIndex : Nat := 102
  let world := strategy
  let amount := Strategy.ERC20Upgradeable.MAX_UINT256
  have hworld : world ≠ cdo := hcs.symm
  initialize_allowance_observation (obtain ⟨hcallThis, hr⟩ := shares_row cdo strategy token aa bb decimals hs hthis hcs hst hc0 hs0)

/-- The original generated strategy initializer preserves every allowance row. -/
theorem profile_initializeStrategy (ctx : ExecutableCallContext)
    (token owner manager borrower : Address) (name : String) (apr : Uint256) :
    Hoare (valueFrm n account spender values)
      (Strategy.IdleCreditVault.«initialize» ctx token owner manager borrower name apr) := by
  intro s v t hi h
  rcases Initialization.strategy_initialize_observations h with
    ⟨ht, _, _, _, _, _, _, hm, _, hk, _⟩
  refine ⟨ht, ?_, ?_⟩
  · rw [hm, ht]; exact hi.1
  · intro c hc; rw [hk]; exact hi.2 c (by simpa [ht] using hc)

theorem profile_whitelist (cdo : Address) :
    Hoare (valueFrm n account spender values) (Strategy.IdleCreditVault.setWhitelistedCDO cdo) := by
  intro s v t hi h
  obtain ⟨ht, _, _, hk⟩ := Initialization.strategy_whitelist_observations h
  refine ⟨ht, ?_, ?_⟩
  · rw [hk (.map2 n account spender) (by simp), ht]; exact hi.1
  · intro c hc
    rw [hk (.scoped c (.map2 n account spender)) (by simp)]
    exact hi.2 c (by simpa [ht] using hc)

theorem profile_strategySetup (ctx : ExecutableCallContext)
    (strategy token owner manager borrower cdo : Address) (name : String) (apr : Uint256) :
    Hoare (valueFrm n account spender values)
      (Initialization.strategySetup ctx strategy token owner manager borrower cdo name apr) := by
  unfold Initialization.strategySetup
  apply Hoare.bind' (profile_hop _ _ (profile_initializeStrategy _ _ _ _ _ _ _))
  intro _; exact profile_hop _ _ (profile_whitelist _)

theorem profile_success {α : Type} (p : Contract α)
    (hp : Hoare (valueFrm n account spender values) p)
    {s t : ContractState} {v : α} (h : p s = .success v t)
    (hi : ValueProfile n account spender values s) :
    t.thisAddress = s.thisAddress ∧ ValueProfile n account spender values t := hp _ _ _ hi h

set_option hygiene false in
macro "initialize_reverse_observation" : tactic => `(tactic| (
  simp only [Cdo.IdleCDOEpochVariant.«initialize», Cdo.IdleCDOEpochVariant._additionalInit,
    Cdo.IdleCDOEpochVariant._transferOwnership, Cdo.IdleCDOEpochVariant.transferOwnership,
    Cdo.IdleCDOEpochVariant._checkIs0, Cdo.IdleCDOEpochVariant._checkAmountTooHigh,
    Cdo.IdleCDOEpochVariant._getStrategyApr, Cdo.IdleCDOEpochVariant._strategyGetApr,
    Cdo.IdleCDOEpochVariant._initStrategySetAprsWithBuffer, ↓reduceIte, bind_assoc_c] at h
  repeat' first
    | (minter_head hs "addPanic"; obtain ⟨_, rfl⟩ := addU_success.mp hs; clear hs)
    | (minter_head hs "subPanic"; obtain ⟨_, rfl⟩ := subU_success.mp hs; clear hs)
    | (minter_head hs "mulPanic"; obtain ⟨_, rfl⟩ := mulU_success.mp hs; clear hs)
    | (minter_head hs "divPanic"; obtain ⟨_, rfl⟩ := divU_success.mp hs; clear hs)
    | (minter_head hs "Pure.pure"; with_reducible (have hp := pure_success.mp hs; clear hs; obtain ⟨hpv, hps⟩ := hp; (try subst hpv); (try subst hps)))
    | (minter_head hs "_allowUnlimitedSpend";
       obtain ⟨hcallThis, hi⟩ := underlying_preserves cdo strategy token aa bb decimals hs
         hthis hct hc0 hs0 (Or.inr hcs.symm) hi
       have hthis := hcallThis.trans hthis; clear hs)
    | (minter_head hs "_allowUnlimitedSpend";
       obtain ⟨hcallThis, hi⟩ := shares_preserves cdo strategy token aa bb decimals hs
         hthis hcs hst hc0 hs0 (Or.inl (by decide)) hi
       have hthis := hcallThis.trans hthis; clear hs)
    | (minter_head hs "_deployTranche";
       obtain ⟨hcallThis, hi⟩ := deployTranche_profile cdo strategy token aa bb decimals _
         (by first | exact Or.inl rfl | exact Or.inr rfl) hs
         (by first | assumption | simpa only [ContractState.writeSlot, ContractState.writeAddrSlot,
           ContractState.withStorageWords] using hthis) hi
       have hthis := hcallThis.trans hthis; clear hs)
    | (guard_hyp hs : _; rw [InitializationWiring.strategyToken_view] at hs
       simp only [ContractResult.success.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs)
    | (guard_hyp hs : _; obtain ⟨_, _, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hs; clear hs)
    | (minter_head hs "hopCallView";
       obtain ⟨hcallThis, hi⟩ := profile_success _ (profile_view _ _) hs hi
       have hthis := hcallThis.trans hthis; clear hs)
    | (minter_head hs "hopCall";
       obtain ⟨hcallThis, hi⟩ := profile_success _ (profile_hop _ _ (profile_setAprs _ _ _ _)) hs hi
       have hthis := hcallThis.trans hthis; clear hs)
    | (guard_hyp hs : _; obtain ⟨rfl, rfl⟩ := pure_success.mp hs)
    | vprim! hs
    | (guard_hyp hs : _; split at hs; first
         | (guard_hyp hs : _; obtain ⟨rfl, rfl⟩ := pure_success.mp hs) | vprim! hs)
    | (rw [bindM_success] at h; obtain ⟨_, _, hs, h⟩ := h)
    | (guard_hyp hs : _; split at hs; vprim hs)
    | (split at h)
    | (vprim! h)
  try vfinish
  all_goals exact hi
))

/-- Neither generated CDO approval writes the reverse underlying row. -/
theorem initialize_reverse_profile (cdo strategy token aa bb : Address) (decimals : Uint256)
    (limit : Uint256) (fund owner : Address) (split : Uint256)
    (hct : cdo ≠ token) (hcs : cdo ≠ strategy) (hst : strategy ≠ token)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress)
    {s t : ContractState} {v : Unit} (hthis : s.thisAddress = cdo)
    (hi : ValueProfile 1 strategy cdo values s)
    (h : Cdo.IdleCDOEpochVariant.«initialize»
      (Links.initializationCtx cdo strategy token aa bb decimals)
      limit token fund owner zeroAddress strategy split s = .success v t) :
    ValueProfile 1 strategy cdo values t := by
  initialize_reverse_observation

/-- Observing the final CDO world preserves a token row parked in a distinct world. -/
theorem row_observe (world cdo owner : Address) (n : Nat) (account spender : Address)
    (amount : Uint256) (snap q : ContractState)
    (hwc : world ≠ cdo) (hwo : world ≠ owner) (hr : ParkedRow world n account spender amount q) :
    ParkedRow world n account spender amount
      ((snap.exitHop q snap.thisAddress cdo).enterHop owner cdo) := by
  have hcn : world.toNat ≠ cdo.toNat := by
    intro he; exact hwc (Core.Address.toNat_injective _ _ he)
  have hon : world.toNat ≠ owner.toNat := by
    intro he; exact hwo (Core.Address.toNat_injective _ _ he)
  simpa only [ParkedRow, ContractState.exitHop, ContractState.enterHop,
    ContractState.switchSlotWorld, ContractState.withStorageWords,
    StorageKey.isPlainNonSlot, beq_iff_eq, hcn, hon, Bool.false_and,
    Bool.and_true, Bool.false_eq_true, ↓reduceIte] using hr

end ParetoCreditVault.Audit.Verity.Source.InitializationAllowanceFrame
