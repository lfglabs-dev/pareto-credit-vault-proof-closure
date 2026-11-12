import ParetoCreditVault.Audit.Verity.Source.InitializationScalarFrame

/-! APR0 principal frame outside the CDO world. CDO initialization writes
its own slot218 as the split ratio; the strategy's independent slot218 stays
unchanged. The root frame records that CDO writes run in the CDO world. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
namespace ParetoCreditVault.Audit.Verity.Source.InitializationAPR0Frame
open _root_.Verity
open _root_.Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source

/-- Every authoritative APR0 word except the CDO's unrelated split-ratio word. -/
def ValueProfile (cdo : Address) (values : Nat → Uint256) (s : ContractState) : Prop :=
  (s.thisAddress.toNat ≠ cdo.toNat → s.storageWords (.slot 218) = values s.thisAddress.toNat) ∧
  ∀ c, c ≠ cdo.toNat → c ≠ s.thisAddress.toNat →
    s.storageWords (.contractSlot c 218) = values c

def valueFrm (cdo : Address) (values : Nat → Uint256) : Frm where
  R := fun s t => t.thisAddress = s.thisAddress
  I := ValueProfile cdo values
  refl := fun _ => rfl
  trans := fun h₁ h₂ => h₂.trans h₁

/-- The generated CDO initializer runs in the excluded CDO world. -/
def rootFrm (cdo : Address) (values : Nat → Uint256) : Frm where
  R := fun s t => t.thisAddress = s.thisAddress
  I := fun s => s.thisAddress = cdo ∧ ValueProfile cdo values s
  refl := fun _ => rfl
  trans := fun h₁ h₂ => h₂.trans h₁

variable {cdo : Address} {values : Nat → Uint256}

theorem profile_context {s t : ContractState} (h : ValueProfile cdo values s)
    (hw : t.storageWords = s.storageWords) (ht : t.thisAddress = s.thisAddress) :
    ValueProfile cdo values t := by
  simp only [ValueProfile, hw, ht]
  exact h

theorem profile_writeSlot (s : ContractState) (n : Nat) (v : Uint256)
    (hn : n ≠ 218) (h : ValueProfile cdo values s) : ValueProfile cdo values (s.writeSlot n v) := by
  constructor
  · intro hc; simpa [ContractState.writeSlot, Ne.symm hn] using h.1 hc
  · intro c hc hs; simpa [ContractState.writeSlot] using h.2 c hc hs

theorem profile_writeAddr (s : ContractState) (n : Nat) (v : Address)
    (h : ValueProfile cdo values s) : ValueProfile cdo values (s.writeAddrSlot n v) := by
  constructor
  · intro hc; simpa [ContractState.writeAddrSlot] using h.1 hc
  · intro c hc hs; simpa [ContractState.writeAddrSlot] using h.2 c hc hs

theorem profile_writeMap2 (s : ContractState) (n : Nat) (a b : Address) (v : Uint256)
    (h : ValueProfile cdo values s) : ValueProfile cdo values (s.writeMap2 n a b v) := by
  constructor
  · intro hc; simpa [ContractState.writeMap2] using h.1 hc
  · intro c hc hs; simpa [ContractState.writeMap2] using h.2 c hc hs

theorem profile_enter (s : ContractState) (target : Address)
    (hne : s.thisAddress ≠ target) (h : ValueProfile cdo values s) :
    ValueProfile cdo values (s.enterHop s.thisAddress target) := by
  have hn : target.toNat ≠ s.thisAddress.toNat := by
    intro he; exact hne (Core.Address.toNat_injective _ _ he.symm)
  constructor
  · intro hc; exact h.2 target.toNat hc hn
  · intro c hc hs
    change (if c == s.thisAddress.toNat then s.storageWords (.slot 218)
      else s.storageWords (.contractSlot c 218)) = values c
    split_ifs with he
    · have he' : c = s.thisAddress.toNat := by simpa using he
      rw [he']; exact h.1 (by simpa [he'] using hc)
    · exact h.2 c hc (by simpa using he)

theorem profile_exit (snap t : ContractState) (target : Address)
    (hne : snap.thisAddress ≠ target) (ht : t.thisAddress = target)
    (h : ValueProfile cdo values t) :
    ValueProfile cdo values (snap.exitHop t snap.thisAddress target) := by
  have hn : snap.thisAddress.toNat ≠ t.thisAddress.toNat := by
    rw [ht]; intro he; exact hne (Core.Address.toNat_injective _ _ he)
  constructor
  · intro hc; exact h.2 snap.thisAddress.toNat hc hn
  · intro c hc hs
    change (if c == target.toNat then t.storageWords (.slot 218)
      else t.storageWords (.contractSlot c 218)) = values c
    split_ifs with he
    · have he' : c = target.toNat := by simpa using he
      rw [he', ← ht]; exact h.1 (by simpa [ht, he'] using hc)
    · exact h.2 c hc (by simpa [ht] using he)

theorem profile_calls (s : ContractState) (c : List ExternalCall) (r : List Nat) (h : ValueProfile cdo values s) :
    ValueProfile cdo values (withCallsRd s c r) := h

theorem profile_addr (f : StorageSlot Address) (a : Address) : Hoare (valueFrm cdo values) (setStorageAddr f a) := by
  intro s v t hi h
  obtain rfl := setStorageAddr_inv h
  exact ⟨rfl, profile_writeAddr s f.slot a hi⟩

theorem profile_approve (a : Address) (w : Uint256) : Hoare (valueFrm cdo values) (Tokens.ERC20.approve a w) := by
  simp only [Tokens.ERC20.approve, Tokens.ERC20._approve]
  repeat' hoare_step
  all_goals first
    | exact fun s hi => ⟨rfl, profile_writeMap2 s _ _ _ _ hi⟩
    | exact fun s e hi => ⟨rfl, hi⟩

theorem profile_strategy_approve (a : Address) (w : Uint256) : Hoare (valueFrm cdo values) (Strategy.IdleCreditVault.approve a w) := by
  simp only [Strategy.IdleCreditVault.approve, Strategy.IdleCreditVault._approve]
  repeat' hoare_step
  all_goals first
    | exact fun s hi => ⟨rfl, profile_writeMap2 s _ _ _ _ hi⟩
    | exact fun s e hi => ⟨rfl, hi⟩

theorem profile_constructor : Hoare (valueFrm cdo values) Tokens.IdleCDOTranche._constructor := by
  simp only [Tokens.IdleCDOTranche._constructor]
  repeat' first | with_reducible exact profile_addr _ _ | hoare_step

theorem profile_hop {α : Type} (body : Contract α) (target : Address)
    (hb : Hoare (valueFrm cdo values) body) : Hoare (valueFrm cdo values) (Contract.hopCall target body) := by
  intro s v t hi h
  by_cases he : s.thisAddress = target
  · simp only [Contract.hopCall, if_pos he] at h
    obtain ⟨q, hbody, rfl⟩ := selfCall_success.mp h
    have hent : (valueFrm cdo values).I { s with sender := s.thisAddress, msgValue := 0, returndata := [] } := hi
    obtain ⟨hqthis, hq⟩ := hb _ _ _ hent hbody
    exact ⟨rfl, profile_context hq rfl hqthis.symm⟩
  · obtain ⟨q, hbody, rfl⟩ := (hopCall_success he).mp h
    have hz := profile_enter s target he hi
    obtain ⟨hqthis, hq⟩ := hb _ _ _ hz hbody
    exact ⟨rfl, profile_exit s q target he hqthis hq⟩

theorem profile_viewWord (body : Contract Uint256) (hb : Hoare (valueFrm cdo values) body) (args : List Uint256) :
    Hoare (valueFrm cdo values) (viewLinkWord body args) := by
  simp only [viewLinkWord]
  apply Hoare.bind' hb
  intro _
  exact Hoare.pure' _

theorem profile_adapter (body : Address → Uint256 → Contract Bool)
    (hb : ∀ a w, Hoare (valueFrm cdo values) (body a w)) (args : List Uint256) :
    Hoare (valueFrm cdo values) (Links.addrWordBoolLink body args) := by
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
    Hoare (valueFrm cdo values) (Links.deployTrancheLink aa bb args) := by
  cases args with
  | nil => intro s v t hi h; cases h
  | cons k rest =>
    cases rest with
    | cons _ _ => intro s v t hi h; cases h
    | nil =>
      simp only [Links.deployTrancheLink]
      apply Hoare.ite'
      · change Hoare (valueFrm cdo values) ((Contract.hopCall aa Tokens.IdleCDOTranche._constructor) >>= fun _ => Pure.pure [addressToWord aa])
        apply Hoare.bind' (profile_hop _ _ profile_constructor)
        intro _
        exact Hoare.pure' _
      · apply Hoare.ite'
        · change Hoare (valueFrm cdo values) ((Contract.hopCall bb Tokens.IdleCDOTranche._constructor) >>= fun _ => Pure.pure [addressToWord bb])
          apply Hoare.bind' (profile_hop _ _ profile_constructor)
          intro _
          exact Hoare.pure' _
        · intro s v t hi h; cases h

theorem profile_twoAddrAdapter (body : Address → Address → Contract Uint256)
    (hb : ∀ a b, Hoare (valueFrm cdo values) (body a b)) (args : List Uint256) :
    Hoare (valueFrm cdo values) (Links.twoAddrWordLink body args) := by
  cases args with
  | nil => intro s v t hi h; cases h
  | cons a rest =>
    cases rest with
    | nil => intro s v t hi h; cases h
    | cons b rest =>
      cases rest with
      | cons _ _ => intro s v t hi h; cases h
      | nil => exact profile_viewWord _ (hb _ _) [a, b]

theorem profile_allowance (a b : Address) : Hoare (valueFrm cdo values) (Tokens.ERC20.allowance a b) := by
  simp only [Tokens.ERC20.allowance]
  repeat' hoare_step

theorem profile_strategy_allowance (a b : Address) : Hoare (valueFrm cdo values) (Strategy.IdleCreditVault.allowance a b) := by
  simp only [Strategy.IdleCreditVault.allowance]
  repeat' hoare_step

theorem profile_wordField (f : StorageSlot Uint256) (args : List Uint256) :
    Hoare (valueFrm cdo values) (Links.wordFieldLink f args) :=
  profile_viewWord _ (Hoare.getStorage' f) args

theorem profile_links (cdo strategy token aa bb : Address) (decimals : Uint256)
    (name : String) (target : Address) (body : List Uint256 → Contract (List Uint256))
    (hl : Links.initializationLinks cdo strategy token aa bb decimals name target = some body)
    (args : List Uint256) : Hoare (valueFrm cdo values) (body args) := by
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
    (hi : ValueProfile cdo values s) :
    let t := (Links.initializationCtx cdo strategy token aa bb decimals).adversary.stateTransition site s
    t.thisAddress = s.thisAddress ∧ ValueProfile cdo values t := by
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
    (hf : ∀ site s, ValueProfile cdo values s →
      (adv.stateTransition site s).thisAddress = s.thisAddress ∧
      ValueProfile cdo values (adv.stateTransition site s)) :
    Hoare (valueFrm cdo values) (externalCallContractWordsTo (α := α) name target args adv arity sid) := by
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
        ValueProfile cdo values ((Compiler.CompilationModel.DenoteExternalCalls.denoteCall adv
        (linkedCallSite name args arity .call target.toNat 0 [] sid)
        { world := s, gasRemaining := 0 }).state.world)
      rw [Compiler.CompilationModel.DenoteExternalCalls.denoteCall_call_success_world _ _ _ _ rfl hres]
      exact hf _ _ hi
    · cases h
  · cases h
  · cases h
  · cases h

theorem profile_setAprs (ctx : ExecutableCallContext) (apr duration buffer : Uint256) :
    Hoare (valueFrm cdo values) (Strategy.IdleCreditVault.setAprsWithBuffer ctx apr duration buffer) := by
  simp -zeta only [Strategy.IdleCreditVault.setAprsWithBuffer, Strategy.IdleCreditVault._setApr,
    Strategy.IdleCreditVault._cdoIsEpochRunning]
  repeat' hoare_step
  all_goals first
    | exact fun s hi => ⟨rfl, by
        apply profile_writeSlot
        · decide
        · exact hi⟩
    | exact fun s c r hi => ⟨rfl, hi⟩

/-- Lift a context-preserving frame to the CDO's root frame. -/
theorem root_lift {α : Type} {p : Contract α} (hp : Hoare (valueFrm cdo values) p) :
    Hoare (rootFrm cdo values) p := by
  intro s v t hi h
  obtain ⟨ht, hp'⟩ := hp s v t hi.2 h
  change t.thisAddress = s.thisAddress at ht
  exact ⟨ht, ht.trans hi.1, hp'⟩

/-- Any scalar write in the excluded CDO world preserves all other worlds. -/
theorem root_writeSlot (s : ContractState) (n : Nat) (v : Uint256)
    (h : (rootFrm cdo values).I s) : (rootFrm cdo values).I (s.writeSlot n v) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro hc; exact False.elim (hc (congrArg Core.Address.toNat h.1))
  · intro c hc hs; simpa [ContractState.writeSlot] using h.2.2 c hc hs

/-- A hop to the CDO supplies the generated initializer's root context. -/
theorem root_hop {α : Type} (body : Contract α) (hb : Hoare (rootFrm cdo values) body) :
    Hoare (valueFrm cdo values) (Contract.hopCall cdo body) := by
  intro s v t hi h
  by_cases he : s.thisAddress = cdo
  · simp only [Contract.hopCall, if_pos he] at h
    obtain ⟨q, hbody, rfl⟩ := selfCall_success.mp h
    have hent : (rootFrm cdo values).I { s with sender := s.thisAddress, msgValue := 0, returndata := [] } := ⟨he, hi⟩
    obtain ⟨hqthis, hq⟩ := hb _ _ _ hent hbody
    exact ⟨rfl, profile_context hq.2 rfl hqthis.symm⟩
  · obtain ⟨q, hbody, rfl⟩ := (hopCall_success he).mp h
    have hz : (rootFrm cdo values).I (s.enterHop s.thisAddress cdo) :=
      ⟨rfl, profile_enter s cdo he hi⟩
    obtain ⟨hqthis, hq⟩ := hb _ _ _ hz hbody
    exact ⟨rfl, profile_exit s q cdo he hqthis hq.2⟩

theorem root_addr (f : StorageSlot Address) (a : Address) :
    Hoare (rootFrm cdo values) (setStorageAddr f a) := root_lift (profile_addr f a)

theorem root_setAprs (ctx : ExecutableCallContext) (target : Address) (apr duration buffer : Uint256) :
    Hoare (rootFrm cdo values)
      (Contract.hopCall target (Strategy.IdleCreditVault.setAprsWithBuffer ctx apr duration buffer)) :=
  root_lift (profile_hop _ _ (profile_setAprs ctx apr duration buffer))

theorem root_external {α : Type} [ExternalResult α]
    (name : String) (target : Address) (args : List Uint256)
    (adv : Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel) (arity sid : Nat)
    (hf : ∀ site s, ValueProfile cdo values s →
      (adv.stateTransition site s).thisAddress = s.thisAddress ∧
      ValueProfile cdo values (adv.stateTransition site s)) :
    Hoare (rootFrm cdo values)
      (externalCallContractWordsTo (α := α) name target args adv arity sid) :=
  root_lift (profile_external name target args adv arity sid hf)

theorem profile_initializeCdo (cdo strategy token aa bb : Address) (decimals : Uint256)
    (limit : Uint256) (fund owner : Address) (split : Uint256) :
    Hoare (rootFrm cdo values) (Cdo.IdleCDOEpochVariant.«initialize»
      (Links.initializationCtx cdo strategy token aa bb decimals)
      limit token fund owner zeroAddress strategy split) := by
  simp -zeta only [Cdo.IdleCDOEpochVariant.«initialize», Cdo.IdleCDOEpochVariant._additionalInit,
    Cdo.IdleCDOEpochVariant._transferOwnership, Cdo.IdleCDOEpochVariant.transferOwnership,
    Cdo.IdleCDOEpochVariant._checkIs0, Cdo.IdleCDOEpochVariant._checkAmountTooHigh,
    Cdo.IdleCDOEpochVariant._allowUnlimitedSpend, Cdo.IdleCDOEpochVariant._deployTranche,
    Cdo.IdleCDOEpochVariant._getStrategyApr, Cdo.IdleCDOEpochVariant._strategyGetApr,
    Cdo.IdleCDOEpochVariant._initStrategySetAprsWithBuffer]
  repeat' first
    | with_reducible exact root_addr _ _
    | with_reducible exact root_setAprs _ _ _ _ _
    | scalar_step
  all_goals first
    | exact root_external _ _ _ _ _ _ (profile_transition cdo strategy token aa bb decimals)
    | exact fun s hi => ⟨rfl, root_writeSlot s _ _ hi⟩
    | exact fun s e hi => ⟨rfl, hi⟩
    | exact fun s c r hi => ⟨rfl, hi⟩

/-- The generated strategy initializer leaves APR0 total principal untouched. -/
theorem profile_initializeStrategy (ctx : ExecutableCallContext) (token owner manager borrower : Address)
    (name : String) (apr : Uint256) :
    Hoare (valueFrm cdo values) (Strategy.IdleCreditVault.«initialize» ctx token owner manager borrower name apr) := by
  intro s v t hi h
  obtain ⟨ht, _, _, _, _, _, _, _, hc, _, _, _, hp⟩ := Initialization.strategy_initialize_observations h
  refine ⟨ht, ?_, ?_⟩
  · intro hn
    change t.readSlot 218 = _
    rw [hp 218 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), ht]
    exact hi.1 (by simpa [ht] using hn)
  · intro c hn hthis; rw [hc]; exact hi.2 c hn (by simpa [ht] using hthis)

theorem profile_whitelist (target : Address) :
    Hoare (valueFrm cdo values) (Strategy.IdleCreditVault.setWhitelistedCDO target) := by
  intro s v t hi h
  obtain ⟨ht, _, _, hk⟩ := Initialization.strategy_whitelist_observations h
  refine ⟨ht, ?_, ?_⟩
  · intro hn; rw [hk _ (by simp), ht]; exact hi.1 (by simpa [ht] using hn)
  · intro c hn hthis; rw [hk _ (by simp)]; exact hi.2 c hn (by simpa [ht] using hthis)

end ParetoCreditVault.Audit.Verity.Source.InitializationAPR0Frame
