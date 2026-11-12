import ParetoCreditVault.Audit.Verity.Source.Initialization
import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariant

/-! Balance and receipt-ledger mapping frame through generated initialization and all typed
deployment responder branches. Contract hops transport all parked worlds;
no execution body or storage transition is replaced. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
namespace ParetoCreditVault.Audit.Verity.Source.InitializationFrame
open _root_.Verity
open _root_.Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source

set_option hygiene false in
/-- One structural Hoare step (see `Hoare`). Side conditions of writes, events
and static calls are left as goals `∀ s .., F.I s → ..`; hops are left as
leaves `Hoare F (Contract.hopCall ..)`. Address / `this` / sender reads
introduce a hypothesis `ha : ∃ s, F.I s ∧ a = ..`. -/
macro "maps_step" : tactic => `(tactic| first
  | with_reducible exact ParetoCreditVault.Audit.Common.Exec.Hoare.pure' _
  | with_reducible exact ParetoCreditVault.Audit.Common.Exec.Hoare.revert' _ _
  | with_reducible exact ParetoCreditVault.Audit.Common.Exec.Hoare.require' _ _
  | with_reducible exact ParetoCreditVault.Audit.Common.Exec.Hoare.getStorage' _
  | with_reducible exact ParetoCreditVault.Audit.Common.Exec.Hoare.getStorageAddr' _
  | with_reducible exact ParetoCreditVault.Audit.Common.Exec.Hoare.getMapping' _ _
  | with_reducible exact ParetoCreditVault.Audit.Common.Exec.Hoare.getMapping2' _ _ _
  | with_reducible exact ParetoCreditVault.Audit.Common.Exec.Hoare.getMappingUint' _ _
  | with_reducible exact ParetoCreditVault.Audit.Common.Exec.Hoare.msgSender'
  | with_reducible exact ParetoCreditVault.Audit.Common.Exec.Hoare.contractAddress'
  | with_reducible exact ParetoCreditVault.Audit.Common.Exec.Hoare.blockTimestamp'
  | with_reducible exact ParetoCreditVault.Audit.Common.Exec.Hoare.addU' _ _
  | with_reducible exact ParetoCreditVault.Audit.Common.Exec.Hoare.subU' _ _
  | with_reducible exact ParetoCreditVault.Audit.Common.Exec.Hoare.mulU' _ _
  | with_reducible exact ParetoCreditVault.Audit.Common.Exec.Hoare.divU' _ _
  | with_reducible exact ParetoCreditVault.Audit.Common.Exec.Hoare.addI' _ _
  | with_reducible exact ParetoCreditVault.Audit.Common.Exec.Hoare.subI' _ _
  | with_reducible exact ParetoCreditVault.Audit.Common.Exec.Hoare.negI' _
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.bindAddr _ (fun a ha => ?_)
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.bindThis (fun a ha => ?_)
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.bindSender (fun a ha => ?_)
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.bind' ?_ (fun _ => ?_)
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.ite' ?_ ?_
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.setStorage' _ _ ?_
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.setMapping' _ _ _ ?_
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.setMapping2' _ _ _ _ ?_
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.setMappingUint' _ _ _ ?_
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.emitEvent' _ _ _ ?_
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.emit' _ _ ?_ ?_
  | with_reducible exact fun _ h => absurd h List.not_mem_nil
  | refine List.forall_mem_cons.mpr ⟨ParetoCreditVault.Audit.Common.Exec.Hoare.toWord_word_pure _, ?_⟩
  | with_reducible exact ParetoCreditVault.Audit.Common.Exec.Hoare.getMappingN' _ _
  | with_reducible exact ParetoCreditVault.Audit.Common.Exec.Hoare.structMemberAt' _ _ _ _
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.setMappingN' _ _ _ ?_
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.setStructMemberAt' _ _ _ _ _ ?_
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.hopCallView' _ _ ?_
  | with_reducible refine ParetoCreditVault.Audit.Common.Exec.Hoare.static' _ _ _ _ _ _ ?_)

def LedgerKey : StorageKey → Bool
  | .map _ _ | .mapUint _ _ | .mapChain _ _ _ => true
  | _ => false

def MapsZero (s : ContractState) : Prop :=
  (∀ k, LedgerKey k = true → s.storageWords k = 0) ∧
  (∀ c k, LedgerKey k = true → s.storageWords (.scoped c k) = 0)

def mapsFrm : Frm where
  R := fun _ _ => True
  I := MapsZero
  refl := fun _ => trivial
  trans := fun _ _ => trivial

theorem maps_balance_zero (s : ContractState) (h : MapsZero s) (c n : Nat) (u : Address) :
    s.storageWords (.scoped c (.map n u)) = 0 := h.2 c (.map n u) rfl

theorem maps_writeSlot (s : ContractState) (n : Nat) (v : Uint256) (h : MapsZero s) :
    MapsZero (s.writeSlot n v) := by
  constructor
  · intro k hk
    cases k <;> simp [LedgerKey] at hk
    all_goals simpa [ContractState.writeSlot] using h.1 _ (by rfl)
  · intro c k hk
    cases k <;> simp [LedgerKey] at hk
    all_goals simpa [ContractState.writeSlot] using h.2 c _ (by rfl)

theorem maps_writeAddr (s : ContractState) (n : Nat) (v : Address) (h : MapsZero s) :
    MapsZero (s.writeAddrSlot n v) := by
  constructor
  · intro k hk
    cases k <;> simp [LedgerKey] at hk
    all_goals simpa [ContractState.writeAddrSlot] using h.1 _ (by rfl)
  · intro c k hk
    cases k <;> simp [LedgerKey] at hk
    all_goals simpa [ContractState.writeAddrSlot] using h.2 c _ (by rfl)

theorem maps_writeMap2 (s : ContractState) (n : Nat) (a b : Address) (v : Uint256) (h : MapsZero s) :
    MapsZero (s.writeMap2 n a b v) := by
  constructor
  · intro k hk
    cases k <;> simp [LedgerKey] at hk
    all_goals simpa [ContractState.writeMap2] using h.1 _ (by rfl)
  · intro c k hk
    cases k <;> simp [LedgerKey] at hk
    all_goals simpa [ContractState.writeMap2] using h.2 c _ (by rfl)

theorem maps_context (s : ContractState) (c : List ExternalCall) (r : List Nat) (h : MapsZero s) :
    MapsZero (withCallsRd s c r) := h

theorem maps_addr (f : StorageSlot Address) (a : Address) : Hoare mapsFrm (setStorageAddr f a) := by
  intro s v t hi h
  obtain rfl := setStorageAddr_inv h
  exact ⟨trivial, maps_writeAddr s f.slot a hi⟩

theorem maps_approve (a : Address) (w : Uint256) : Hoare mapsFrm (Tokens.ERC20.approve a w) := by
  simp only [Tokens.ERC20.approve, Tokens.ERC20._approve]
  repeat' hoare_step
  all_goals first
    | exact fun s hi => ⟨trivial, maps_writeMap2 s _ _ _ _ hi⟩
    | exact fun s e hi => ⟨trivial, hi⟩

theorem maps_strategy_approve (a : Address) (w : Uint256) : Hoare mapsFrm (Strategy.IdleCreditVault.approve a w) := by
  simp only [Strategy.IdleCreditVault.approve, Strategy.IdleCreditVault._approve]
  repeat' hoare_step
  all_goals first
    | exact fun s hi => ⟨trivial, maps_writeMap2 s _ _ _ _ hi⟩
    | exact fun s e hi => ⟨trivial, hi⟩

theorem maps_constructor : Hoare mapsFrm Tokens.IdleCDOTranche._constructor := by
  simp only [Tokens.IdleCDOTranche._constructor]
  repeat' first | with_reducible exact maps_addr _ _ | hoare_step

theorem maps_switch (s : ContractState) (a b : Nat) (h : MapsZero s) :
    MapsZero (s.switchSlotWorld a b) := by
  constructor
  · intro k hk
    cases k <;> simp [LedgerKey] at hk
    all_goals simpa [ContractState.switchSlotWorld, StorageKey.isPlainNonSlot] using h.2 b _ (by rfl)
  · intro c k hk
    cases k <;> simp [LedgerKey] at hk
    all_goals
      simp only [ContractState.switchSlotWorld, ContractState.withStorageWords, StorageKey.isPlainNonSlot, Bool.and_true]
      split_ifs <;> first | exact h.1 _ (by rfl) | exact h.2 _ _ (by rfl)

theorem maps_enter (s : ContractState) (caller callee : Address) (h : MapsZero s) :
    MapsZero (s.enterHop caller callee) := maps_switch s _ _ h

theorem maps_hop {α : Type} (body : Contract α) (target : Address)
    (hb : Hoare mapsFrm body) : Hoare mapsFrm (Contract.hopCall target body) := by
  intro s v t hi h
  by_cases he : s.thisAddress = target
  · simp only [Contract.hopCall, if_pos he] at h
    obtain ⟨q, hbody, rfl⟩ := selfCall_success.mp h
    have hent : mapsFrm.I { s with sender := s.thisAddress, msgValue := 0, returndata := [] } := hi
    exact ⟨trivial, (hb _ _ _ hent hbody).2⟩
  · obtain ⟨q, hbody, rfl⟩ := (hopCall_success he).mp h
    have hz : MapsZero (s.enterHop s.thisAddress target) := maps_switch s _ _ hi
    have hq := (hb _ _ _ hz hbody).2
    exact ⟨trivial, maps_switch q _ _ hq⟩

theorem maps_viewWord (body : Contract Uint256) (hb : Hoare mapsFrm body) (args : List Uint256) :
    Hoare mapsFrm (viewLinkWord body args) := by
  simp only [viewLinkWord]
  apply Hoare.bind' hb
  intro _
  exact Hoare.pure' _

theorem maps_adapter (body : Address → Uint256 → Contract Bool)
    (hb : ∀ a w, Hoare mapsFrm (body a w)) (args : List Uint256) :
    Hoare mapsFrm (Links.addrWordBoolLink body args) := by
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

theorem maps_deploy (aa bb : Address) (args : List Uint256) :
    Hoare mapsFrm (Links.deployTrancheLink aa bb args) := by
  cases args with
  | nil => intro s v t hi h; cases h
  | cons k rest =>
    cases rest with
    | cons _ _ => intro s v t hi h; cases h
    | nil =>
      simp only [Links.deployTrancheLink]
      apply Hoare.ite'
      · change Hoare mapsFrm ((Contract.hopCall aa Tokens.IdleCDOTranche._constructor) >>= fun _ => Pure.pure [addressToWord aa])
        apply Hoare.bind' (maps_hop _ _ maps_constructor)
        intro _
        exact Hoare.pure' _
      · apply Hoare.ite'
        · change Hoare mapsFrm ((Contract.hopCall bb Tokens.IdleCDOTranche._constructor) >>= fun _ => Pure.pure [addressToWord bb])
          apply Hoare.bind' (maps_hop _ _ maps_constructor)
          intro _
          exact Hoare.pure' _
        · intro s v t hi h; cases h

theorem maps_twoAddrAdapter (body : Address → Address → Contract Uint256)
    (hb : ∀ a b, Hoare mapsFrm (body a b)) (args : List Uint256) :
    Hoare mapsFrm (Links.twoAddrWordLink body args) := by
  cases args with
  | nil => intro s v t hi h; cases h
  | cons a rest =>
    cases rest with
    | nil => intro s v t hi h; cases h
    | cons b rest =>
      cases rest with
      | cons _ _ => intro s v t hi h; cases h
      | nil => exact maps_viewWord _ (hb _ _) [a, b]

theorem maps_allowance (a b : Address) : Hoare mapsFrm (Tokens.ERC20.allowance a b) := by
  simp only [Tokens.ERC20.allowance]
  repeat' hoare_step

theorem maps_strategy_allowance (a b : Address) : Hoare mapsFrm (Strategy.IdleCreditVault.allowance a b) := by
  simp only [Strategy.IdleCreditVault.allowance]
  repeat' hoare_step

theorem maps_wordField (f : StorageSlot Uint256) (args : List Uint256) :
    Hoare mapsFrm (Links.wordFieldLink f args) :=
  maps_viewWord _ (Hoare.getStorage' f) args

theorem maps_links (cdo strategy token aa bb : Address) (decimals : Uint256)
    (name : String) (target : Address) (body : List Uint256 → Contract (List Uint256))
    (hl : Links.initializationLinks cdo strategy token aa bb decimals name target = some body)
    (args : List Uint256) : Hoare mapsFrm (body args) := by
  simp only [Links.initializationLinks] at hl
  repeat' split at hl
  all_goals first
    | (cases hl; done)
    | (injection hl with hb; subst body; first
        | exact Hoare.pure' _
        | exact maps_wordField _ _
        | exact maps_twoAddrAdapter _ maps_allowance _
        | exact maps_twoAddrAdapter _ maps_strategy_allowance _
        | exact maps_adapter _ maps_approve _
        | exact maps_adapter _ maps_strategy_approve _
        | exact maps_deploy _ _ _)

theorem maps_transition (cdo strategy token aa bb : Address) (decimals : Uint256)
    (site : Compiler.CompilationModel.DenoteExternalCalls.CallSite) (s : ContractState)
    (hi : MapsZero s) : MapsZero
      ((Links.initializationCtx cdo strategy token aa bb decimals).adversary.stateTransition site s) := by
  simp only [Links.initializationCtx, ExecutableCallContext.withLinks_adversary,
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks]
  split
  · rename_i body hk hl
    split
    · rename_i words q hq
      exact (maps_hop _ _ (maps_links _ _ _ _ _ _ _ _ _ hl _) _ _ _ hi hq).2
    · exact hi
  · exact hi

theorem maps_external {α : Type} [ExternalResult α]
    (name : String) (target : Address) (args : List Uint256)
    (adv : Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel) (arity sid : Nat)
    (hf : ∀ site s, MapsZero s → MapsZero (adv.stateTransition site s)) :
    Hoare mapsFrm (externalCallContractWordsTo (α := α) name target args adv arity sid) := by
  intro s v t hi h
  unfold externalCallContractWordsTo at h
  simp only [Contract.run, commonExternalCall_apply] at h
  split at h
  · rename_i rd post heq
    split at h
    · cases h
      simp only [ContractResult.success.injEq] at heq
      obtain ⟨hres, rfl⟩ := heq
      refine ⟨trivial, ?_⟩
      change MapsZero ((Compiler.CompilationModel.DenoteExternalCalls.denoteCall adv
        (linkedCallSite name args arity .call target.toNat 0 [] sid)
        { world := s, gasRemaining := 0 }).state.world)
      rw [Compiler.CompilationModel.DenoteExternalCalls.denoteCall_call_success_world _ _ _ _ rfl hres]
      exact hf _ _ hi
    · cases h
  · cases h
  · cases h
  · cases h

theorem maps_initializeStrategy (ctx : ExecutableCallContext) (token owner manager borrower : Address)
    (name : String) (apr : Uint256) :
    Hoare mapsFrm (Strategy.IdleCreditVault.«initialize» ctx token owner manager borrower name apr) := by
  intro s v t hi h
  obtain ⟨_, _, _, _, _, _, hp, _, _, hk, hu, hc, _⟩ := Initialization.strategy_initialize_observations h
  refine ⟨trivial, ?_, ?_⟩
  · intro k hl
    cases k <;> simp [LedgerKey] at hl
    · rw [hp]; exact hi.1 _ (by rfl)
    · rw [hu]; exact hi.1 _ (by rfl)
    · rw [hc]; exact hi.1 _ (by rfl)
  · intro c k hl; rw [hk]; exact hi.2 c k hl

theorem maps_whitelist (cdo : Address) : Hoare mapsFrm (Strategy.IdleCreditVault.setWhitelistedCDO cdo) := by
  intro s v t hi h
  obtain ⟨_, _, _, hk⟩ := Initialization.strategy_whitelist_observations h
  refine ⟨trivial, ?_, ?_⟩
  · intro k hl
    have hn : k ≠ .addr Strategy.IdleCreditVault.idleCDO.slot := by
      intro he; subst k; cases hl
    rw [hk k hn]; exact hi.1 k hl
  · intro c k hl; rw [hk _ (by simp)]; exact hi.2 c k hl

theorem maps_setAprs (ctx : ExecutableCallContext) (apr duration buffer : Uint256) :
    Hoare mapsFrm (Strategy.IdleCreditVault.setAprsWithBuffer ctx apr duration buffer) := by
  simp -zeta only [Strategy.IdleCreditVault.setAprsWithBuffer, Strategy.IdleCreditVault._setApr,
    Strategy.IdleCreditVault._cdoIsEpochRunning]
  repeat' maps_step
  all_goals first
    | exact fun s hi => ⟨trivial, maps_writeSlot s _ _ hi⟩
    | exact fun s c r hi => ⟨trivial, hi⟩

theorem maps_initializeCdo (cdo strategy token aa bb : Address) (decimals : Uint256)
    (limit : Uint256) (fund owner : Address) (split : Uint256) :
    Hoare mapsFrm (Cdo.IdleCDOEpochVariant.«initialize»
      (Links.initializationCtx cdo strategy token aa bb decimals)
      limit token fund owner zeroAddress strategy split) := by
  simp -zeta only [Cdo.IdleCDOEpochVariant.«initialize», Cdo.IdleCDOEpochVariant._additionalInit,
    Cdo.IdleCDOEpochVariant._transferOwnership, Cdo.IdleCDOEpochVariant.transferOwnership,
    Cdo.IdleCDOEpochVariant._checkIs0, Cdo.IdleCDOEpochVariant._checkAmountTooHigh,
    Cdo.IdleCDOEpochVariant._allowUnlimitedSpend, Cdo.IdleCDOEpochVariant._deployTranche,
    Cdo.IdleCDOEpochVariant._getStrategyApr, Cdo.IdleCDOEpochVariant._strategyGetApr,
    Cdo.IdleCDOEpochVariant._initStrategySetAprsWithBuffer]
  repeat' first
    | with_reducible exact maps_addr _ _
    | with_reducible exact maps_hop _ _ (maps_setAprs _ _ _ _)
    | maps_step
  all_goals first
    | exact maps_external _ _ _ _ _ _ (maps_transition cdo strategy token aa bb decimals)
    | exact fun s hi => ⟨trivial, maps_writeSlot s _ _ hi⟩
    | exact fun s e hi => ⟨trivial, hi⟩
    | exact fun s c r hi => ⟨trivial, hi⟩

end ParetoCreditVault.Audit.Verity.Source.InitializationFrame
