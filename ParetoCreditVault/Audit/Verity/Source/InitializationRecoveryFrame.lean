import ParetoCreditVault.Audit.Verity.Source.InitializationScalarFrame

/-! Recovery-slot value frame through generated deployment calls. The active
world uses its plain slot and other worlds use parked slots, so the frame
permits arbitrary recovery values and transports them across contract hops. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
namespace ParetoCreditVault.Audit.Verity.Source.InitializationRecoveryFrame
open _root_.Verity
open _root_.Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source

/-- Observe the recovery word in every contract's authoritative storage world. -/
def ValueProfile (values : Nat → Uint256) (s : ContractState) : Prop :=
  s.storageWords (.slot 231) = values s.thisAddress.toNat ∧
  ∀ c, c ≠ s.thisAddress.toNat → s.storageWords (.contractSlot c 231) = values c

def valueFrm (values : Nat → Uint256) : Frm where
  R := fun s t => t.thisAddress = s.thisAddress
  I := ValueProfile values
  refl := fun _ => rfl
  trans := fun h₁ h₂ => h₂.trans h₁

variable {values : Nat → Uint256}

theorem profile_context {s t : ContractState} (h : ValueProfile values s)
    (hw : t.storageWords = s.storageWords) (ht : t.thisAddress = s.thisAddress) :
    ValueProfile values t := by
  simp only [ValueProfile, hw, ht]
  exact h

theorem profile_writeSlot (s : ContractState) (n : Nat) (v : Uint256)
    (hn : n ≠ 231) (h : ValueProfile values s) : ValueProfile values (s.writeSlot n v) := by
  constructor
  · simpa [ContractState.writeSlot, Ne.symm hn] using h.1
  · intro c hc; simpa [ContractState.writeSlot] using h.2 c hc

theorem profile_writeAddr (s : ContractState) (n : Nat) (v : Address)
    (h : ValueProfile values s) : ValueProfile values (s.writeAddrSlot n v) := by
  constructor
  · simpa [ContractState.writeAddrSlot] using h.1
  · intro c hc; simpa [ContractState.writeAddrSlot] using h.2 c hc

theorem profile_writeMap2 (s : ContractState) (n : Nat) (a b : Address) (v : Uint256)
    (h : ValueProfile values s) : ValueProfile values (s.writeMap2 n a b v) := by
  constructor
  · simpa [ContractState.writeMap2] using h.1
  · intro c hc; simpa [ContractState.writeMap2] using h.2 c hc

theorem profile_enter (s : ContractState) (target : Address)
    (hne : s.thisAddress ≠ target) (h : ValueProfile values s) :
    ValueProfile values (s.enterHop s.thisAddress target) := by
  have hn : target.toNat ≠ s.thisAddress.toNat := by
    intro he; exact hne (Core.Address.toNat_injective _ _ he.symm)
  constructor
  · exact h.2 target.toNat hn
  · intro c hc
    change (if c == s.thisAddress.toNat then s.storageWords (.slot 231)
      else s.storageWords (.contractSlot c 231)) = values c
    split_ifs with he
    · have he' : c = s.thisAddress.toNat := by simpa using he
      rw [he']; exact h.1
    · exact h.2 c (by simpa using he)

theorem profile_exit (snap t : ContractState) (target : Address)
    (hne : snap.thisAddress ≠ target) (ht : t.thisAddress = target)
    (h : ValueProfile values t) :
    ValueProfile values (snap.exitHop t snap.thisAddress target) := by
  have hn : snap.thisAddress.toNat ≠ t.thisAddress.toNat := by
    rw [ht]; intro he; exact hne (Core.Address.toNat_injective _ _ he)
  constructor
  · exact h.2 snap.thisAddress.toNat hn
  · intro c hc
    change (if c == target.toNat then t.storageWords (.slot 231)
      else t.storageWords (.contractSlot c 231)) = values c
    split_ifs with he
    · have he' : c = target.toNat := by simpa using he
      rw [he', ← ht]; exact h.1
    · exact h.2 c (by simpa [ht] using he)

theorem profile_calls (s : ContractState) (c : List ExternalCall) (r : List Nat) (h : ValueProfile values s) :
    ValueProfile values (withCallsRd s c r) := h

theorem profile_addr (f : StorageSlot Address) (a : Address) : Hoare (valueFrm values) (setStorageAddr f a) := by
  intro s v t hi h
  obtain rfl := setStorageAddr_inv h
  exact ⟨rfl, profile_writeAddr s f.slot a hi⟩

theorem profile_approve (a : Address) (w : Uint256) : Hoare (valueFrm values) (Tokens.ERC20.approve a w) := by
  simp only [Tokens.ERC20.approve, Tokens.ERC20._approve]
  repeat' hoare_step
  all_goals first
    | exact fun s hi => ⟨rfl, profile_writeMap2 s _ _ _ _ hi⟩
    | exact fun s e hi => ⟨rfl, hi⟩

theorem profile_strategy_approve (a : Address) (w : Uint256) : Hoare (valueFrm values) (Strategy.IdleCreditVault.approve a w) := by
  simp only [Strategy.IdleCreditVault.approve, Strategy.IdleCreditVault._approve]
  repeat' hoare_step
  all_goals first
    | exact fun s hi => ⟨rfl, profile_writeMap2 s _ _ _ _ hi⟩
    | exact fun s e hi => ⟨rfl, hi⟩

theorem profile_constructor : Hoare (valueFrm values) Tokens.IdleCDOTranche._constructor := by
  simp only [Tokens.IdleCDOTranche._constructor]
  repeat' first | with_reducible exact profile_addr _ _ | hoare_step

theorem profile_hop {α : Type} (body : Contract α) (target : Address)
    (hb : Hoare (valueFrm values) body) : Hoare (valueFrm values) (Contract.hopCall target body) := by
  intro s v t hi h
  by_cases he : s.thisAddress = target
  · simp only [Contract.hopCall, if_pos he] at h
    obtain ⟨q, hbody, rfl⟩ := selfCall_success.mp h
    have hent : (valueFrm values).I { s with sender := s.thisAddress, msgValue := 0, returndata := [] } := hi
    obtain ⟨hqthis, hq⟩ := hb _ _ _ hent hbody
    exact ⟨rfl, profile_context hq rfl hqthis.symm⟩
  · obtain ⟨q, hbody, rfl⟩ := (hopCall_success he).mp h
    have hz := profile_enter s target he hi
    obtain ⟨hqthis, hq⟩ := hb _ _ _ hz hbody
    exact ⟨rfl, profile_exit s q target he hqthis hq⟩

theorem profile_viewWord (body : Contract Uint256) (hb : Hoare (valueFrm values) body) (args : List Uint256) :
    Hoare (valueFrm values) (viewLinkWord body args) := by
  simp only [viewLinkWord]
  apply Hoare.bind' hb
  intro _
  exact Hoare.pure' _

theorem profile_adapter (body : Address → Uint256 → Contract Bool)
    (hb : ∀ a w, Hoare (valueFrm values) (body a w)) (args : List Uint256) :
    Hoare (valueFrm values) (Links.addrWordBoolLink body args) := by
  cases args with
  | nil => intro s v t hi h; cases h
  | cons a rest =>
    cases rest with
    | nil => intro s v t hi h; cases h
    | cons b rest =>
      cases rest with
      | cons c rest => intro s v t hi h; cases h
      | nil =>
        simp only [Links.addrWordBoolLink]
        apply Hoare.bind' (hb _ _)
        intro _
        exact Hoare.pure' _

theorem profile_deploy (aa bb : Address) (args : List Uint256) :
    Hoare (valueFrm values) (Links.deployTrancheLink aa bb args) := by
  cases args with
  | nil => intro s v t hi h; cases h
  | cons k rest =>
    cases rest with
    | cons _ _ => intro s v t hi h; cases h
    | nil =>
      simp only [Links.deployTrancheLink]
      apply Hoare.ite'
      · change Hoare (valueFrm values) ((Contract.hopCall aa Tokens.IdleCDOTranche._constructor) >>= fun _ => Pure.pure [addressToWord aa])
        apply Hoare.bind' (profile_hop _ _ profile_constructor)
        intro _
        exact Hoare.pure' _
      · apply Hoare.ite'
        · change Hoare (valueFrm values) ((Contract.hopCall bb Tokens.IdleCDOTranche._constructor) >>= fun _ => Pure.pure [addressToWord bb])
          apply Hoare.bind' (profile_hop _ _ profile_constructor)
          intro _
          exact Hoare.pure' _
        · intro s v t hi h; cases h

theorem profile_twoAddrAdapter (body : Address → Address → Contract Uint256)
    (hb : ∀ a b, Hoare (valueFrm values) (body a b)) (args : List Uint256) :
    Hoare (valueFrm values) (Links.twoAddrWordLink body args) := by
  cases args with
  | nil => intro s v t hi h; cases h
  | cons a rest =>
    cases rest with
    | nil => intro s v t hi h; cases h
    | cons b rest =>
      cases rest with
      | cons _ _ => intro s v t hi h; cases h
      | nil => exact profile_viewWord _ (hb _ _) [a, b]

theorem profile_allowance (a b : Address) : Hoare (valueFrm values) (Tokens.ERC20.allowance a b) := by
  simp only [Tokens.ERC20.allowance]
  repeat' hoare_step

theorem profile_strategy_allowance (a b : Address) : Hoare (valueFrm values) (Strategy.IdleCreditVault.allowance a b) := by
  simp only [Strategy.IdleCreditVault.allowance]
  repeat' hoare_step

theorem profile_wordField (f : StorageSlot Uint256) (args : List Uint256) :
    Hoare (valueFrm values) (Links.wordFieldLink f args) :=
  profile_viewWord _ (Hoare.getStorage' f) args

theorem profile_links (cdo strategy token aa bb : Address) (decimals : Uint256)
    (name : String) (target : Address) (body : List Uint256 → Contract (List Uint256))
    (hl : Links.initializationLinks cdo strategy token aa bb decimals name target = some body)
    (args : List Uint256) : Hoare (valueFrm values) (body args) := by
  simp only [Links.initializationLinks] at hl
  repeat' split at hl
  all_goals first
    | (cases hl; done)
    | (injection hl with hb; subst body; first
        | exact Hoare.pure' _
        | exact profile_wordField _ _
        | exact profile_twoAddrAdapter _ profile_allowance _
        | exact profile_twoAddrAdapter _ profile_strategy_allowance _
        | exact profile_adapter _ profile_approve _
        | exact profile_adapter _ profile_strategy_approve _
        | exact profile_deploy _ _ _)

theorem profile_transition (cdo strategy token aa bb : Address) (decimals : Uint256)
    (site : Compiler.CompilationModel.DenoteExternalCalls.CallSite) (s : ContractState)
    (hi : ValueProfile values s) :
    let t := (Links.initializationCtx cdo strategy token aa bb decimals).adversary.stateTransition site s
    t.thisAddress = s.thisAddress ∧ ValueProfile values t := by
  simp only [Links.initializationCtx, ExecutableCallContext.withLinks_adversary,
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks]
  split
  · rename_i body hk hl
    split
    · rename_i words q hq
      exact profile_hop _ _ (profile_links _ _ _ _ _ _ _ _ _ hl _) _ _ _ hi hq
    · exact ⟨rfl, hi⟩
  · exact ⟨rfl, hi⟩

theorem profile_external {α : Type} [ExternalResult α]
    (name : String) (target : Address) (args : List Uint256)
    (adv : Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel) (arity sid : Nat)
    (hf : ∀ site s, ValueProfile values s →
      (adv.stateTransition site s).thisAddress = s.thisAddress ∧
      ValueProfile values (adv.stateTransition site s)) :
    Hoare (valueFrm values) (externalCallContractWordsTo (α := α) name target args adv arity sid) := by
  intro s v t hi h
  unfold externalCallContractWordsTo at h
  simp only [Contract.run, commonExternalCall_apply] at h
  split at h
  · rename_i rd post heq
    split at h
    · cases h
      simp only [ContractResult.success.injEq] at heq
      obtain ⟨hres, rfl⟩ := heq
      change ((Compiler.CompilationModel.DenoteExternalCalls.denoteCall adv
        (linkedCallSite name args arity .call target.toNat 0 [] sid)
        { world := s, gasRemaining := 0 }).state.world).thisAddress = s.thisAddress ∧
        ValueProfile values ((Compiler.CompilationModel.DenoteExternalCalls.denoteCall adv
        (linkedCallSite name args arity .call target.toNat 0 [] sid)
        { world := s, gasRemaining := 0 }).state.world)
      rw [Compiler.CompilationModel.DenoteExternalCalls.denoteCall_call_success_world _ _ _ _ rfl hres]
      exact hf _ _ hi
    · cases h
  · cases h
  · cases h
  · cases h

theorem profile_setAprs (ctx : ExecutableCallContext) (apr duration buffer : Uint256) :
    Hoare (valueFrm values) (Strategy.IdleCreditVault.setAprsWithBuffer ctx apr duration buffer) := by
  simp -zeta only [Strategy.IdleCreditVault.setAprsWithBuffer, Strategy.IdleCreditVault._setApr,
    Strategy.IdleCreditVault._cdoIsEpochRunning]
  repeat' scalar_step
  all_goals first
    | exact fun s hi => ⟨rfl, by
        apply profile_writeSlot
        · decide
        · exact hi⟩
    | exact fun s c r hi => ⟨rfl, hi⟩

theorem profile_initializeCdo (cdo strategy token aa bb : Address) (decimals : Uint256)
    (limit : Uint256) (fund owner : Address) (split : Uint256) :
    Hoare (valueFrm values) (Cdo.IdleCDOEpochVariant.«initialize»
      (Links.initializationCtx cdo strategy token aa bb decimals)
      limit token fund owner zeroAddress strategy split) := by
  simp -zeta only [Cdo.IdleCDOEpochVariant.«initialize», Cdo.IdleCDOEpochVariant._additionalInit,
    Cdo.IdleCDOEpochVariant._transferOwnership, Cdo.IdleCDOEpochVariant.transferOwnership,
    Cdo.IdleCDOEpochVariant._checkIs0, Cdo.IdleCDOEpochVariant._checkAmountTooHigh,
    Cdo.IdleCDOEpochVariant._allowUnlimitedSpend, Cdo.IdleCDOEpochVariant._deployTranche,
    Cdo.IdleCDOEpochVariant._getStrategyApr, Cdo.IdleCDOEpochVariant._strategyGetApr,
    Cdo.IdleCDOEpochVariant._initStrategySetAprsWithBuffer]
  repeat' first
    | with_reducible exact profile_addr _ _
    | with_reducible exact profile_hop _ _ (profile_setAprs _ _ _ _)
    | scalar_step
  all_goals first
    | exact profile_external _ _ _ _ _ _ (profile_transition cdo strategy token aa bb decimals)
    | exact fun s hi => ⟨rfl, by
        apply profile_writeSlot
        · decide
        · exact hi⟩
    | exact fun s e hi => ⟨rfl, hi⟩
    | exact fun s c r hi => ⟨rfl, hi⟩

/-- Read the recovery word from each world's authoritative channel. -/
def observedValues (s : ContractState) (c : Nat) : Uint256 :=
  if c = s.thisAddress.toNat then s.storageWords (.slot 231)
  else s.storageWords (.contractSlot c 231)

theorem observed_profile (s : ContractState) : ValueProfile (observedValues s) s := by
  constructor
  · simp [observedValues]
  · intro c hc; simp [observedValues, hc]

/-- Convert a value-profile Hoare proof into an ordinary success summary. -/
theorem recovery_observations {α : Type} (p : Contract α)
    (hf : ∀ values, Hoare (valueFrm values) p)
    {s t : ContractState} {v : α} (h : p s = .success v t) :
    t.thisAddress = s.thisAddress ∧ t.readSlot 231 = s.readSlot 231 ∧
      ∀ c, c ≠ s.thisAddress.toNat →
        t.storageWords (.contractSlot c 231) = s.storageWords (.contractSlot c 231) := by
  obtain ⟨ht, hp⟩ := hf (observedValues s) s v t (observed_profile s) h
  change t.thisAddress = s.thisAddress at ht
  refine ⟨ht, ?_, ?_⟩
  · change t.storageWords (.slot 231) = s.storageWords (.slot 231)
    rw [hp.1, ht]; simp [observedValues]
  · intro c hc
    rw [hp.2 c (by simpa [ht] using hc)]
    simp [observedValues, hc]

/-- CDO initialization and its epoch hook preserve every recovery word through
both generated approvals and both generated tranche constructor calls. -/
theorem initializeCdo_recovery (cdo strategy token aa bb : Address) (decimals : Uint256)
    (limit : Uint256) (fund owner : Address) (split : Uint256)
    {s t : ContractState} {v : Unit}
    (h : Contract.hopCall cdo (Cdo.IdleCDOEpochVariant.«initialize»
      (Links.initializationCtx cdo strategy token aa bb decimals)
      limit token fund owner zeroAddress strategy split) s = .success v t) :
    t.thisAddress = s.thisAddress ∧ t.readSlot 231 = s.readSlot 231 ∧
      ∀ c, c ≠ s.thisAddress.toNat →
        t.storageWords (.contractSlot c 231) = s.storageWords (.contractSlot c 231) :=
  recovery_observations _ (fun _ => profile_hop _ _
    (profile_initializeCdo cdo strategy token aa bb decimals limit fund owner split)) h

end ParetoCreditVault.Audit.Verity.Source.InitializationRecoveryFrame
