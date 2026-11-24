import ParetoCreditVault.Audit.Verity.Source.BackingDefs
import ParetoCreditVault.Audit.Verity.Source.Deployment

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
namespace ParetoCreditVault.Audit.Verity.Source.BackingDeploy
open _root_.Verity
open _root_.Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source

def Protected (n : Nat) : Prop := n ∈ ([222, 223, 225, 243] : List Nat)

def ScalarsZero (s : ContractState) : Prop :=
  (∀ n, Protected n → s.storageWords (.slot n) = 0) ∧
  (∀ c n, Protected n → s.storageWords (.contractSlot c n) = 0)

def scalarFrm : Frm where
  R := fun _ _ => True
  I := ScalarsZero
  refl := fun _ => trivial
  trans := fun _ _ => trivial

theorem scalar_writeSlot (s : ContractState) (n : Nat) (v : Uint256)
    (hn : ¬ Protected n) (h : ScalarsZero s) : ScalarsZero (s.writeSlot n v) := by
  constructor
  · intro k hk
    have hne : k ≠ n := fun he => hn (he ▸ hk)
    simpa [ContractState.writeSlot, hne] using h.1 k hk
  · intro c k hk
    simpa [ContractState.writeSlot] using h.2 c k hk

theorem scalar_writeAddr (s : ContractState) (n : Nat) (v : Address) (h : ScalarsZero s) :
    ScalarsZero (s.writeAddrSlot n v) := by
  constructor
  · intro k hk; simpa [ContractState.writeAddrSlot] using h.1 k hk
  · intro c k hk; simpa [ContractState.writeAddrSlot] using h.2 c k hk

theorem scalar_writeMap2 (s : ContractState) (n : Nat) (a b : Address) (v : Uint256) (h : ScalarsZero s) :
    ScalarsZero (s.writeMap2 n a b v) := by
  constructor
  · intro k hk; simpa [ContractState.writeMap2] using h.1 k hk
  · intro c k hk; simpa [ContractState.writeMap2] using h.2 c k hk

theorem scalar_context (s : ContractState) (c : List ExternalCall) (r : List Nat) (h : ScalarsZero s) :
    ScalarsZero (withCallsRd s c r) := h

theorem scalar_addr (f : StorageSlot Address) (a : Address) : Hoare scalarFrm (setStorageAddr f a) := by
  intro s v t hi h
  obtain rfl := setStorageAddr_inv h
  exact ⟨trivial, scalar_writeAddr s f.slot a hi⟩

theorem scalar_approve (a : Address) (w : Uint256) : Hoare scalarFrm (Tokens.ERC20.approve a w) := by
  simp only [Tokens.ERC20.approve, Tokens.ERC20._approve]
  repeat' hoare_step
  all_goals first
    | exact fun s hi => ⟨trivial, scalar_writeMap2 s _ _ _ _ hi⟩
    | exact fun s e hi => ⟨trivial, hi⟩

theorem scalar_strategy_approve (a : Address) (w : Uint256) : Hoare scalarFrm (Strategy.IdleCreditVault.approve a w) := by
  simp only [Strategy.IdleCreditVault.approve, Strategy.IdleCreditVault._approve]
  repeat' hoare_step
  all_goals first
    | exact fun s hi => ⟨trivial, scalar_writeMap2 s _ _ _ _ hi⟩
    | exact fun s e hi => ⟨trivial, hi⟩

theorem scalar_constructor : Hoare scalarFrm Tokens.IdleCDOTranche._constructor := by
  simp only [Tokens.IdleCDOTranche._constructor]
  repeat' first | with_reducible exact scalar_addr _ _ | hoare_step

theorem scalar_switch (s : ContractState) (a b : Nat) (h : ScalarsZero s) :
    ScalarsZero (s.switchSlotWorld a b) := by
  constructor
  · intro n hn
    simpa [ContractState.switchSlotWorld] using h.2 b n hn
  · intro c n hn
    simp only [ContractState.switchSlotWorld, ContractState.withStorageWords]
    split_ifs <;> first | exact h.1 n hn | exact h.2 c n hn

theorem scalar_enter (s : ContractState) (caller callee : Address) (h : ScalarsZero s) :
    ScalarsZero (s.enterHop caller callee) := scalar_switch s _ _ h

theorem scalar_hop {α : Type} (body : Contract α) (target : Address)
    (hb : Hoare scalarFrm body) : Hoare scalarFrm (Contract.hopCall target body) := by
  intro s v t hi h
  by_cases he : s.thisAddress = target
  · simp only [Contract.hopCall, if_pos he] at h
    obtain ⟨q, hbody, rfl⟩ := selfCall_success.mp h
    have hent : scalarFrm.I { s with sender := s.thisAddress, msgValue := 0, returndata := [] } := hi
    exact ⟨trivial, (hb _ _ _ hent hbody).2⟩
  · obtain ⟨q, hbody, rfl⟩ := (hopCall_success he).mp h
    have hz : ScalarsZero (s.enterHop s.thisAddress target) := scalar_switch s _ _ hi
    have hq := (hb _ _ _ hz hbody).2
    exact ⟨trivial, scalar_switch q _ _ hq⟩

theorem scalar_viewWord (body : Contract Uint256) (hb : Hoare scalarFrm body) (args : List Uint256) :
    Hoare scalarFrm (viewLinkWord body args) := by
  simp only [viewLinkWord]
  apply Hoare.bind' hb
  intro _
  exact Hoare.pure' _

theorem scalar_adapter (body : Address → Uint256 → Contract Bool)
    (hb : ∀ a w, Hoare scalarFrm (body a w)) (args : List Uint256) :
    Hoare scalarFrm (Links.addrWordBoolLink body args) := by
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

theorem scalar_deploy (aa bb : Address) (args : List Uint256) :
    Hoare scalarFrm (Links.deployTrancheLink aa bb args) := by
  cases args with
  | nil => intro s v t hi h; cases h
  | cons k rest =>
    cases rest with
    | cons _ _ => intro s v t hi h; cases h
    | nil =>
      simp only [Links.deployTrancheLink]
      apply Hoare.ite'
      · change Hoare scalarFrm ((Contract.hopCall aa Tokens.IdleCDOTranche._constructor) >>= fun _ => Pure.pure [addressToWord aa])
        apply Hoare.bind' (scalar_hop _ _ scalar_constructor)
        intro _
        exact Hoare.pure' _
      · apply Hoare.ite'
        · change Hoare scalarFrm ((Contract.hopCall bb Tokens.IdleCDOTranche._constructor) >>= fun _ => Pure.pure [addressToWord bb])
          apply Hoare.bind' (scalar_hop _ _ scalar_constructor)
          intro _
          exact Hoare.pure' _
        · intro s v t hi h; cases h

theorem scalar_twoAddrAdapter (body : Address → Address → Contract Uint256)
    (hb : ∀ a b, Hoare scalarFrm (body a b)) (args : List Uint256) :
    Hoare scalarFrm (Links.twoAddrWordLink body args) := by
  cases args with
  | nil => intro s v t hi h; cases h
  | cons a rest =>
    cases rest with
    | nil => intro s v t hi h; cases h
    | cons b rest =>
      cases rest with
      | cons _ _ => intro s v t hi h; cases h
      | nil => exact scalar_viewWord _ (hb _ _) [a, b]

theorem scalar_allowance (a b : Address) : Hoare scalarFrm (Tokens.ERC20.allowance a b) := by
  simp only [Tokens.ERC20.allowance]
  repeat' hoare_step

theorem scalar_strategy_allowance (a b : Address) : Hoare scalarFrm (Strategy.IdleCreditVault.allowance a b) := by
  simp only [Strategy.IdleCreditVault.allowance]
  repeat' hoare_step

theorem scalar_wordField (f : StorageSlot Uint256) (args : List Uint256) :
    Hoare scalarFrm (Links.wordFieldLink f args) :=
  scalar_viewWord _ (Hoare.getStorage' f) args

theorem scalar_links (cdo strategy token aa bb : Address) (decimals : Uint256)
    (name : String) (target : Address) (body : List Uint256 → Contract (List Uint256))
    (hl : Links.initializationLinks cdo strategy token aa bb decimals name target = some body)
    (args : List Uint256) : Hoare scalarFrm (body args) := by
  simp only [Links.initializationLinks] at hl
  repeat' split at hl
  all_goals first
    | (cases hl; done)
    | (injection hl with hb; subst body; first
        | exact Hoare.pure' _
        | exact scalar_wordField _ _
        | exact scalar_twoAddrAdapter _ scalar_allowance _
        | exact scalar_twoAddrAdapter _ scalar_strategy_allowance _
        | exact scalar_adapter _ scalar_approve _
        | exact scalar_adapter _ scalar_strategy_approve _
        | exact scalar_deploy _ _ _)

theorem scalar_transition (cdo strategy token aa bb : Address) (decimals : Uint256)
    (site : Compiler.CompilationModel.DenoteExternalCalls.CallSite) (s : ContractState)
    (hi : ScalarsZero s) : ScalarsZero
      ((Links.initializationCtx cdo strategy token aa bb decimals).adversary.stateTransition site s) := by
  simp only [Links.initializationCtx, ExecutableCallContext.withLinks_adversary,
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks]
  split
  · rename_i body hk hl
    split
    · rename_i words q hq
      exact (scalar_hop _ _ (scalar_links _ _ _ _ _ _ _ _ _ hl _) _ _ _ hi hq).2
    · exact hi
  · exact hi

theorem scalar_external {α : Type} [ExternalResult α]
    (name : String) (target : Address) (args : List Uint256)
    (adv : Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel) (arity sid : Nat)
    (hf : ∀ site s, ScalarsZero s → ScalarsZero (adv.stateTransition site s)) :
    Hoare scalarFrm (externalCallContractWordsTo (α := α) name target args adv arity sid) := by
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
      change ScalarsZero ((Compiler.CompilationModel.DenoteExternalCalls.denoteCall adv
        (linkedCallSite name args arity .call target.toNat 0 [] sid)
        { world := s, gasRemaining := 0 }).state.world)
      rw [Compiler.CompilationModel.DenoteExternalCalls.denoteCall_call_success_world _ _ _ _ rfl hres]
      exact hf _ _ hi
    · cases h
  · cases h
  · cases h
  · cases h

theorem scalar_initializeStrategy (ctx : ExecutableCallContext) (token owner manager borrower : Address)
    (name : String) (apr : Uint256) :
    Hoare scalarFrm (Strategy.IdleCreditVault.«initialize» ctx token owner manager borrower name apr) := by
  intro s v t hi h
  obtain ⟨_, _, _, _, _, _, _, _, hc, _, _, _, hp⟩ := Initialization.strategy_initialize_observations h
  refine ⟨trivial, ?_, ?_⟩
  · intro n hn
    have hprot := hn
    simp [Protected] at hn
    have he := hp n (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    change t.readSlot n = 0
    rw [he]
    exact hi.1 n hprot
  · intro c n hn; rw [hc]; exact hi.2 c n hn

theorem scalar_whitelist (cdo : Address) : Hoare scalarFrm (Strategy.IdleCreditVault.setWhitelistedCDO cdo) := by
  intro s v t hi h
  obtain ⟨_, _, _, hk⟩ := Initialization.strategy_whitelist_observations h
  refine ⟨trivial, ?_, ?_⟩
  · intro n hn; rw [hk _ (by simp)]; exact hi.1 n hn
  · intro c n hn; rw [hk _ (by simp)]; exact hi.2 c n hn

theorem scalar_setAprs (ctx : ExecutableCallContext) (apr duration buffer : Uint256) :
    Hoare scalarFrm (Strategy.IdleCreditVault.setAprsWithBuffer ctx apr duration buffer) := by
  simp -zeta only [Strategy.IdleCreditVault.setAprsWithBuffer, Strategy.IdleCreditVault._setApr,
    Strategy.IdleCreditVault._cdoIsEpochRunning]
  repeat' scalar_step
  all_goals first
    | exact fun s hi => ⟨trivial, by
        apply scalar_writeSlot
        · unfold Protected; decide
        · exact hi⟩
    | exact fun s c r hi => ⟨trivial, hi⟩

theorem scalar_initializeCdo (cdo strategy token aa bb : Address) (decimals : Uint256)
    (limit : Uint256) (fund owner : Address) (split : Uint256) :
    Hoare scalarFrm (Cdo.IdleCDOEpochVariant.«initialize»
      (Links.initializationCtx cdo strategy token aa bb decimals)
      limit token fund owner zeroAddress strategy split) := by
  simp -zeta only [Cdo.IdleCDOEpochVariant.«initialize», Cdo.IdleCDOEpochVariant._additionalInit,
    Cdo.IdleCDOEpochVariant._transferOwnership, Cdo.IdleCDOEpochVariant.transferOwnership,
    Cdo.IdleCDOEpochVariant._checkIs0, Cdo.IdleCDOEpochVariant._checkAmountTooHigh,
    Cdo.IdleCDOEpochVariant._allowUnlimitedSpend, Cdo.IdleCDOEpochVariant._deployTranche,
    Cdo.IdleCDOEpochVariant._getStrategyApr, Cdo.IdleCDOEpochVariant._strategyGetApr,
    Cdo.IdleCDOEpochVariant._initStrategySetAprsWithBuffer]
  repeat' first
    | with_reducible exact scalar_addr _ _
    | with_reducible exact scalar_hop _ _ (scalar_setAprs _ _ _ _)
    | scalar_step
  all_goals first
    | exact scalar_external _ _ _ _ _ _ (scalar_transition cdo strategy token aa bb decimals)
    | exact fun s hi => ⟨trivial, by
        apply scalar_writeSlot
        · unfold Protected; decide
        · exact hi⟩
    | exact fun s e hi => ⟨trivial, hi⟩
    | exact fun s c r hi => ⟨trivial, hi⟩

theorem run_scalars (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String) :
    Hoare scalarFrm (Deployment.run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split) := by
  unfold Deployment.run
  apply Hoare.bind' (scalar_hop _ _ (scalar_initializeStrategy _ _ _ _ _ _ _))
  intro _
  apply Hoare.bind' (scalar_hop _ _ (scalar_whitelist cdo))
  intro _
  exact scalar_hop _ _ (scalar_initializeCdo cdo strategy token aa bb decimals limit fund owner split)

theorem run_scalar_zeros (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Deployment.Fresh s)
    (h : Deployment.run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    ScalarsZero (t.enterHop owner cdo) := by
  have hi : ScalarsZero s := ⟨fun _ _ => hfresh _, fun _ _ _ => hfresh _⟩
  exact scalar_enter t owner cdo ((run_scalars cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name s v t hi h).2)

theorem run_feeReceiver_zero (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Deployment.Fresh s)
    (howner : owner ≠ strategy) (hocdo : owner ≠ cdo) (hcs : cdo ≠ strategy)
    (h : Deployment.run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    (t.enterHop owner cdo).readAddrSlot Cdo.IdleCDOEpochVariant.feeReceiver.slot = zeroAddress := by
  rw [Deployment.run_eq_setup] at h
  obtain ⟨_, middle, hsetup, hcdo⟩ := bindM_success.mp h
  have hdr := InitializationWiring.strategySetup_driver_owner howner hsetup
  have hm := InitializationWiring.strategySetup_this hsetup
  have hn : cdo.toNat ≠ s.thisAddress.toNat := by
    rw [hdr]; exact fun he => hocdo (Core.Address.toNat_injective _ _ he.symm)
  have hs : cdo.toNat ≠ strategy.toNat := fun he => hcs (Core.Address.toNat_injective _ _ he)
  have hframe := InitializationAddressFrame.initializeCdo_addresses (fieldIndex := 228)
    (by simp [InitializationAddressFrame.CdoProtected]) cdo strategy token aa bb decimals limit fund owner split hcdo
  change wordToAddress (t.storageWords (.scoped cdo.toNat (.addr 228))) = zeroAddress
  rw [hframe.2.2 _ (by simpa only [hm] using hn)]
  unfold Initialization.strategySetup at hsetup
  obtain ⟨_, mid, hi, hw⟩ := bindM_success.mp hsetup
  have hd : s.thisAddress ≠ strategy := by rw [hdr]; exact howner
  obtain ⟨first, hinit, rfl⟩ := (hopCall_success hd).mp hi
  obtain ⟨last, hwhite, rfl⟩ := (hopCall_success (show
    (s.exitHop first s.thisAddress strategy).thisAddress ≠ strategy from hd)).mp hw
  obtain ⟨_, _, _, _, _, _, _, _, _, hpark, _⟩ := Initialization.strategy_initialize_observations hinit
  have hwpark := (Initialization.strategy_whitelist_observations hwhite).2.2.2
  let key := StorageKey.scoped cdo.toNat (.addr 228)
  have firstZero : first.storageWords key = 0 :=
    (hpark cdo.toNat (.addr 228)).trans ((Invariant.enterHop_scoped_other s s.thisAddress
      strategy cdo.toNat (.addr 228) hn hs).trans (hfresh key))
  let mid := s.exitHop first s.thisAddress strategy
  have midZero : mid.storageWords key = 0 :=
    (Invariant.exitHop_scoped_other_word s first s.thisAddress strategy cdo.toNat (.addr 228)
      hn hs).trans firstZero
  have lastZero : last.storageWords key = 0 :=
    (hwpark key (by simp [key])).trans ((Invariant.enterHop_scoped_other mid mid.thisAddress
      strategy cdo.toNat (.addr 228) hn hs).trans midZero)
  have postZero := (Invariant.exitHop_scoped_other_word mid last mid.thisAddress strategy
    cdo.toNat (.addr 228) hn hs).trans lastZero
  exact congrArg wordToAddress postZero

attribute [local irreducible] Cdo.IdleCDOEpochVariant._deployTranche

open InitializationWiring in
private theorem initialize_owner_field (cdo strategy token aa bb : Address) (decimals : Uint256)
    (limit : Uint256) (fund owner : Address) (split : Uint256)
    {s t : ContractState} {v : Unit}
    (h : Cdo.IdleCDOEpochVariant.«initialize» (Links.initializationCtx cdo strategy token aa bb decimals)
      limit token fund owner zeroAddress strategy split s = .success v t) :
    t.readAddrSlot Cdo.IdleCDOEpochVariant._owner.slot = owner := by
  initialize_address_observation 101

theorem run_owner_field (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (h : Deployment.run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    (t.enterHop owner cdo).readAddrSlot Cdo.IdleCDOEpochVariant._owner.slot = owner := by
  rw [Deployment.run_eq_setup] at h
  obtain ⟨_, middle, hsetup, hcdo⟩ := bindM_success.mp h
  have hdr := InitializationWiring.strategySetup_driver_owner howner hsetup
  have hm := InitializationWiring.strategySetup_this hsetup
  have hn : middle.thisAddress ≠ cdo := by rw [hm, hdr]; exact hocdo
  obtain ⟨last, hinit, rfl⟩ := (hopCall_success hn).mp hcdo
  change wordToAddress ((middle.exitHop last middle.thisAddress cdo).storageWords
    (.scoped cdo.toNat (.addr Cdo.IdleCDOEpochVariant._owner.slot))) = owner
  rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
  exact initialize_owner_field cdo strategy token aa bb decimals limit fund owner split hinit

theorem run_backingInv (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Deployment.Fresh s)
    (howner : owner ≠ strategy) (hocdo : owner ≠ cdo) (hcs : cdo ≠ strategy)
    (hc0 : cdo ≠ zeroAddress)
    (h : Deployment.run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    BackingDefs.BackingInv (t.enterHop owner cdo) := by
  let after := t.enterHop owner cdo
  have hz : ScalarsZero after := run_scalar_zeros cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh h
  have zeroVal (n : Nat) (hn : Protected n) : (after.storageWords (.slot n)).val = 0 :=
    congrArg Core.Uint256.val (hz.1 n hn)
  have haa : BackingDefs.navAAOf after = 0 := zeroVal 222 (by simp [Protected])
  have hbb : BackingDefs.navBBOf after = 0 := zeroVal 223 (by simp [Protected])
  have hu : BackingDefs.unclaimedFeesOf after = 0 := zeroVal 225 (by simp [Protected])
  have hp : BackingDefs.pendingMgmtFeesOf after = 0 := zeroVal 243 (by simp [Protected])
  change BackingDefs.BackingInv after
  refine ⟨by simp [hp, hu], by simp [haa, hbb, hu, hp], ⟨fun _ => haa, fun _ => hbb⟩, ?_, ?_⟩
  · exact fun he => hc0 (he.symm.trans (run_feeReceiver_zero cdo strategy token aa bb owner
      manager borrower fund decimals apr limit split name hfresh howner hocdo hcs h))
  · exact fun he => hocdo ((run_owner_field cdo strategy token aa bb owner manager borrower fund
      decimals apr limit split name howner hocdo h).symm.trans he)

#print axioms run_backingInv

end ParetoCreditVault.Audit.Verity.Source.BackingDeploy
