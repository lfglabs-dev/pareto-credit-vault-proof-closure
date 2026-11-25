import ParetoCreditVault.Audit.Verity.Source.Initialization
import ParetoCreditVault.Audit.Verity.Source.InitializationFrame
import ParetoCreditVault.Audit.Verity.Source.InitializationScalarFrame
import ParetoCreditVault.Audit.Verity.Source.InitializationRecoveryFrame
import ParetoCreditVault.Audit.Verity.Source.InitializationAPR0Frame
import ParetoCreditVault.Audit.Verity.Source.InitializationWiring
import ParetoCreditVault.Audit.Verity.Source.InitializationMinterFrame
import ParetoCreditVault.Audit.Verity.Source.InitializationAllowanceFrame
import ParetoCreditVault.Audit.Verity.Source.Invariant

/-!
Deployment establishment against the reviewed M4 DeployState. Full DeployState,
Phase4InvD, Inv, Phase4Inv', DeploymentWiring and RecoveryInitialized are proved universally.
The kernel-generated deployment witness applies to these universal theorems. The driver below
composes generated entrypoints through the existing cross-contract hop
semantics; it does not define replacement storage transitions. The owner
configuration transaction is required because initialize does not set idleCDO.
-/
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace ParetoCreditVault.Audit.Verity.Source.Deployment
open _root_.Verity
open _root_.Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Common.Exec InitializationFrame

/-- A fresh global storage world (including every parked contract world). -/
def Fresh (s : ContractState) : Prop := ∀ key, s.storageWords key = 0

/-- Full-address-domain A-TOK-1 follows from zero balances. The supply bound
is the Uint256 bound, with no machine arithmetic or finite-domain truncation. -/
theorem tokenConsistency_of_zero_balances {s : ContractState} {token : Address}
    {balances supply : Nat}
    (h : ∀ u : Address, s.storageWords (.scoped token.toNat (.map balances u)) = 0) :
    Invariant.TokenConsistency s token balances supply := by
  constructor
  · simp only [h, Core.Uint256.val_zero, Finset.sum_const_zero, Nat.zero_le]
  · exact (s.storageWords (.contractSlot token.toNat supply)).isLt

/-- The strategy deployment prefix establishes A-TOK-1 in both token worlds
from every fresh global state. Preservation through CDO initialization is a
separate obligation, so this does not discharge the full A-DEPLOY-1. -/
theorem strategy_setup_tokenConsistency
    {ctx : ExecutableCallContext} {s t : ContractState}
    {strategy token owner manager borrower cdo : Address} {name : String} {apr : Uint256}
    {v : Unit} (hne : s.thisAddress ≠ strategy) (hfresh : Fresh s)
    (h : Initialization.strategySetup ctx strategy token owner manager borrower cdo name apr s = .success v t) :
    Invariant.TokenConsistency t token Tokens.ERC20._balances.slot Tokens.ERC20._totalSupply.slot ∧
    Invariant.TokenConsistency t strategy Strategy.ERC20Upgradeable._balances.slot
      Strategy.ERC20Upgradeable._totalSupply.slot := by
  have hz := Initialization.strategy_setup_zero_balances hne hfresh h
  exact ⟨tokenConsistency_of_zero_balances (hz _ _),
    tokenConsistency_of_zero_balances (hz _ _)⟩

/-- Deployment transactions in source order. The CDO call uses the generated
child initializer, which dispatches its _additionalInit override exactly once.
The driver executes at the deployer/owner address; callee sender = owner. -/
def run (ctx : ExecutableCallContext) (cdo strategy token owner manager borrower fund : Address)
    (borrowerName : String) (apr limit split : Uint256) : Contract Unit := do
  Contract.hopCall strategy
    (Strategy.IdleCreditVault.«initialize» ctx token owner manager borrower borrowerName apr)
  Contract.hopCall strategy (Strategy.IdleCreditVault.setWhitelistedCDO cdo)
  Contract.hopCall cdo
    (Cdo.IdleCDOEpochVariant.«initialize» ctx limit token fund owner zeroAddress strategy split)

/-- The entire generated deployment preserves zero balance mappings in every world. -/
theorem run_maps (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String) :
    ParetoCreditVault.Audit.Common.Exec.Hoare InitializationFrame.mapsFrm
      (run (Links.initializationCtx cdo strategy token aa bb decimals)
        cdo strategy token owner manager borrower fund name apr limit split) := by
  unfold run
  apply Hoare.bind' (maps_hop _ _ (maps_initializeStrategy _ _ _ _ _ _ _))
  intro _
  apply Hoare.bind' (maps_hop _ _ (maps_whitelist cdo))
  intro _
  exact maps_hop _ _ (maps_initializeCdo cdo strategy token aa bb decimals limit fund owner split)

/-- Both A-TOK-1 components established by full generated deployment from
fresh global storage. The sums range over all Fin (2^160) addresses. -/
theorem run_tokenConsistency
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    let after := t.enterHop owner cdo
    Invariant.TokenConsistency after (Invariant.tokenOf after) Tokens.ERC20._balances.slot Tokens.ERC20._totalSupply.slot ∧
    Invariant.TokenConsistency after (Invariant.strategyOf after) Strategy.ERC20Upgradeable._balances.slot Strategy.ERC20Upgradeable._totalSupply.slot := by
  have hi : InitializationFrame.MapsZero s := ⟨fun n u => hfresh _, fun c n u => hfresh _⟩
  have hz := (run_maps cdo strategy token aa bb owner manager borrower fund decimals apr limit split name s v t hi h).2
  have ha : InitializationFrame.MapsZero (t.enterHop owner cdo) := InitializationFrame.maps_switch t _ _ hz
  exact ⟨tokenConsistency_of_zero_balances (fun u => maps_balance_zero _ ha _ _ u), tokenConsistency_of_zero_balances (fun u => maps_balance_zero _ ha _ _ u)⟩

/-- Observe the state of a successful transaction. -/
def resultState (p : Contract Unit) (s : ContractState) : ContractState :=
  match p s with | .success _ t => t | .revert _ _ => s

/-- Apply a universal success theorem to the result-state observer without
normalizing the concrete storage functions produced by execution. -/
theorem resultState_property (p : Contract Unit) (s : ContractState) (P : ContractState → Prop)
    (hp : ∀ v t, p s = .success v t → P t)
    (hs : (match p s with | .success _ _ => true | .revert _ _ => false) = true) :
    P (resultState p s) := by
  unfold resultState
  cases he : p s with
  | success v t => exact hp v t he
  | «revert» msg t => rw [he] at hs; cases hs

/-- The result-state observer preserves a proved mapping invariant on success
and returns the pre-state on failure. -/
theorem resultState_maps (p : Contract Unit) (s : ContractState)
    (hp : Hoare mapsFrm p) (hi : MapsZero s) : MapsZero (resultState p s) := by
  unfold resultState
  cases he : p s with
  | success v t => exact (hp s v t hi he).2
  | «revert» msg t => exact hi

/-- Tracked mapping zeros establish the complete receipt-channel zero predicate. -/
theorem receiptWordsZero_of_maps {s : ContractState} (h : MapsZero s) :
    Invariant.ReceiptWordsZero s :=
  ⟨fun u => ⟨maps_balance_zero _ h _ _ u,
    maps_balance_zero _ h _ _ u, maps_balance_zero _ h _ _ u,
    h.2 _ (.mapChain 219 [u.toNat] 0) rfl,
    h.2 _ (.mapChain 219 [u.toNat] 2) rfl,
    h.2 _ (.mapChain 219 [u.toNat] 3) rfl⟩,
    fun u e => ⟨h.2 _ (.mapChain 226 [u.toNat, e.val] 0) rfl,
      h.2 _ (.mapChain 228 [u.toNat, e.val] 0) rfl⟩,
    fun e => h.2 _ (.mapUint 229 e) rfl⟩

/-- Every successful full fresh deployment establishes zero receipt channels
and the no-orphan-receipt field of the initial invariant. -/
theorem run_receipts
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    let after := t.enterHop owner cdo
    Invariant.ReceiptWordsZero after ∧ Invariant.NoOrphanReceipts after := by
  have hi : MapsZero s := ⟨fun k hk => hfresh _, fun c k hk => hfresh _⟩
  have hz := (run_maps cdo strategy token aa bb owner manager borrower fund decimals apr limit split name s v t hi h).2
  have ha : MapsZero (t.enterHop owner cdo) := maps_enter t _ _ hz
  have hr := receiptWordsZero_of_maps ha
  exact ⟨hr, Invariant.noOrphanReceipts_of_zero hr⟩

/-- All protected scalar slots stay zero through generated deployment. -/
theorem run_scalars (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String) :
    Hoare InitializationScalarFrame.scalarFrm
      (run (Links.initializationCtx cdo strategy token aa bb decimals)
        cdo strategy token owner manager borrower fund name apr limit split) := by
  unfold run
  apply Hoare.bind' (InitializationScalarFrame.scalar_hop _ _
    (InitializationScalarFrame.scalar_initializeStrategy _ _ _ _ _ _ _))
  intro _
  apply Hoare.bind' (InitializationScalarFrame.scalar_hop _ _
    (InitializationScalarFrame.scalar_whitelist cdo))
  intro _
  exact InitializationScalarFrame.scalar_hop _ _
    (InitializationScalarFrame.scalar_initializeCdo cdo strategy token aa bb decimals limit fund owner split)

/-- Zero supplies select the empty-tranche cases; untouched fee and reserve
words establish their bounds without assumptions about address wiring. -/
theorem initial_fields_of_zeros {s : ContractState}
    (hs : InitializationScalarFrame.ScalarsZero s) :
    Invariant.EmptyOrCheckpoint s (Invariant.aaOf s)
      Cdo.IdleCDOEpochVariant.priceAA.slot Cdo.IdleCDOEpochVariant.lastNAVAA.slot ∧
    Invariant.EmptyOrCheckpoint s (Invariant.bbOf s)
      Cdo.IdleCDOEpochVariant.priceBB.slot Cdo.IdleCDOEpochVariant.lastNAVBB.slot ∧
    Invariant.FeeBound s ∧ Invariant.ReserveBound s := by
  refine ⟨Or.inl ?_, Or.inl ?_, ?_, ?_⟩
  · unfold Price1Proof.supplyOf
    split_ifs
    · exact hs.1 2 (by simp [InitializationScalarFrame.Protected])
    · exact hs.2 _ 2 (by simp [InitializationScalarFrame.Protected])
  · unfold Price1Proof.supplyOf
    split_ifs
    · exact hs.1 2 (by simp [InitializationScalarFrame.Protected])
    · exact hs.2 _ 2 (by simp [InitializationScalarFrame.Protected])
  · unfold Invariant.FeeBound
    change (s.storageWords (.slot 227)).val ≤ _
    rw [hs.1 227 (by simp [InitializationScalarFrame.Protected])]
    exact Nat.zero_le _
  · unfold Invariant.ReserveBound
    change (s.storageWords (.contractSlot (Invariant.strategyOf s).toNat 222)).val ≤ _
    rw [hs.2 _ 222 (by simp [InitializationScalarFrame.Protected])]
    exact Nat.zero_le _

/-- Every fresh successful deployment establishes the AA/BB empty-or-checkpoint,
fee, and reserve fields of the initial invariant. This covers all deployment
arguments and states, without a finite-address approximation. -/
theorem run_initialFields
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    let after := t.enterHop owner cdo
    Invariant.EmptyOrCheckpoint after (Invariant.aaOf after)
      Cdo.IdleCDOEpochVariant.priceAA.slot Cdo.IdleCDOEpochVariant.lastNAVAA.slot ∧
    Invariant.EmptyOrCheckpoint after (Invariant.bbOf after)
      Cdo.IdleCDOEpochVariant.priceBB.slot Cdo.IdleCDOEpochVariant.lastNAVBB.slot ∧
    Invariant.FeeBound after ∧ Invariant.ReserveBound after := by
  have hi : InitializationScalarFrame.ScalarsZero s :=
    ⟨fun _ _ => hfresh _, fun _ _ _ => hfresh _⟩
  have hz := (run_scalars cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name s v t hi h).2
  have ha := InitializationScalarFrame.scalar_enter t owner cdo hz
  exact initial_fields_of_zeros ha

/-- Observe protected scalar zeros on the successful result or original state. -/
theorem resultState_scalars (p : Contract Unit) (s : ContractState)
    (hp : Hoare InitializationScalarFrame.scalarFrm p)
    (hi : InitializationScalarFrame.ScalarsZero s) :
    InitializationScalarFrame.ScalarsZero (resultState p s) := by
  unfold resultState
  cases he : p s with
  | success v t => exact (hp s v t hi he).2
  | «revert» msg t => exact hi

/-- Full successful generated deployment sets and preserves the strategy's
recovery flag, including through CDO initialization and the epoch hook. -/
theorem run_recovery_flag
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hne : s.thisAddress ≠ strategy)
    (howner : owner ≠ strategy)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    (t.enterHop owner cdo).storageWords
      (.contractSlot strategy.toNat Strategy.IdleCreditVault.defaultRecoveryInitialized.slot) = 1 := by
  have hb : (Initialization.strategySetup (Links.initializationCtx cdo strategy token aa bb decimals)
      strategy token owner manager borrower cdo name apr >>= fun _ =>
      Contract.hopCall cdo (Cdo.IdleCDOEpochVariant.«initialize»
        (Links.initializationCtx cdo strategy token aa bb decimals)
        limit token fund owner zeroAddress strategy split)) s = .success v t := by
    simpa only [run, Initialization.strategySetup, bind_assoc_c] using h
  obtain ⟨_, middle, hsetup, hcdo⟩ := bindM_success.mp hb
  have hflag := (Initialization.strategy_setup_recovery_and_gate hne hsetup).1
  have hm : middle.thisAddress = s.thisAddress := by
    unfold Initialization.strategySetup at hsetup
    obtain ⟨_, q, hfirst, hlast⟩ := bindM_success.mp hsetup
    obtain ⟨first, _, rfl⟩ := (hopCall_success hne).mp hfirst
    obtain ⟨last, _, rfl⟩ := (hopCall_success (show
      (s.exitHop first s.thisAddress strategy).thisAddress ≠ strategy from hne)).mp hlast
    rfl
  have hr := InitializationRecoveryFrame.initializeCdo_recovery
    cdo strategy token aa bb decimals limit fund owner split hcdo
  have hn : strategy.toNat ≠ middle.thisAddress.toNat := by
    rw [hm]; intro he; exact hne (Core.Address.toNat_injective _ _ he.symm)
  have htflag : t.storageWords (.contractSlot strategy.toNat 231) = 1 := by
    rw [hr.2.2 strategy.toNat hn]; exact hflag
  change (if strategy.toNat == owner.toNat then t.storageWords (.slot 231)
    else t.storageWords (.contractSlot strategy.toNat 231)) = 1
  rw [if_neg]
  · exact htflag
  · intro he
    have he' : strategy.toNat = owner.toNat := by simpa using he
    exact howner (Core.Address.toNat_injective _ _ he'.symm)

/-- APR0 principal values outside the CDO world are preserved by the entire
source-ordered generated deployment. CDO slot218 is its unrelated split ratio. -/
theorem run_apr0Frame (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String) (values : Nat → Uint256) :
    Hoare (InitializationAPR0Frame.valueFrm cdo values)
      (run (Links.initializationCtx cdo strategy token aa bb decimals)
        cdo strategy token owner manager borrower fund name apr limit split) := by
  unfold run
  apply Hoare.bind' (InitializationAPR0Frame.profile_hop _ _
    (InitializationAPR0Frame.profile_initializeStrategy _ _ _ _ _ _ _))
  intro _
  apply Hoare.bind' (InitializationAPR0Frame.profile_hop _ _
    (InitializationAPR0Frame.profile_whitelist cdo))
  intro _
  exact InitializationAPR0Frame.root_hop _
    (InitializationAPR0Frame.profile_initializeCdo cdo strategy token aa bb decimals limit fund owner split)

/-- The actual supplied strategy's APR0 principal total is zero after every
fresh successful generated deployment, including CDO initialization. -/
theorem run_apr0_total_zero
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (hne : s.thisAddress ≠ strategy) (hcdo : strategy ≠ cdo) (howner : owner ≠ strategy)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    (t.enterHop owner cdo).storageWords
      (.contractSlot strategy.toNat Strategy.IdleCreditVault.apr0TotalPrincipal.slot) = 0 := by
  have hi : InitializationAPR0Frame.ValueProfile cdo (fun _ => 0) s :=
    ⟨fun _ => hfresh _, fun _ _ _ => hfresh _⟩
  obtain ⟨ht, hp⟩ := run_apr0Frame cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name (fun _ => 0) s v t hi h
  change t.thisAddress = s.thisAddress at ht
  have hn : strategy.toNat ≠ t.thisAddress.toNat := by
    rw [ht]; intro he; exact hne (Core.Address.toNat_injective _ _ he.symm)
  have hncd : strategy.toNat ≠ cdo.toNat := fun he => hcdo (Core.Address.toNat_injective _ _ he)
  have hz := hp.2 strategy.toNat hncd hn
  change (if strategy.toNat == owner.toNat then t.storageWords (.slot 218)
    else t.storageWords (.contractSlot strategy.toNat 218)) = 0
  rw [if_neg]
  · exact hz
  · intro he
    have he' : strategy.toNat = owner.toNat := by simpa using he
    exact howner (Core.Address.toNat_injective _ _ he'.symm)

/-- Receipt-channel zero discharges the instant epoch identities on their
full address domain, without needing the separate APR0 scalar identity. -/
theorem instantAccounting_of_zero {s : ContractState} (h : Invariant.ReceiptWordsZero s) :
    ∀ e : Uint256,
      (s.storageWords (.scoped (Invariant.strategyOf s).toNat (.mapUint 229 e))).val =
        Invariant.instantEpochBucket s e := by
  intro e
  rw [h.2.2 e]
  change 0 = _
  symm
  apply Finset.sum_eq_zero
  intro u _
  rw [Invariant.instantReceipt, (h.2.1 (Core.Address.ofNat u.val) e).2]
  rfl

/-- Compose every initial Phase4Inv' field once the supplied strategy address is
identified with the generated final strategy field. This intermediate lemma
keeps the wiring fact explicit; run_strategy_field below establishes it. -/
theorem run_initialPhase4Inv'_given_strategy
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (hne : s.thisAddress ≠ strategy) (hcdo : strategy ≠ cdo) (howner : owner ≠ strategy)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t)
    (hstrategy : Invariant.strategyOf (t.enterHop owner cdo) = strategy) :
    Invariant.Phase4Inv' (t.enterHop owner cdo) := by
  obtain ⟨haa, hbb, hfee, hreserve⟩ := run_initialFields
    cdo strategy token aa bb owner manager borrower fund decimals apr limit split name hfresh h
  have hr := (run_receipts cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh h).1
  have hp := run_apr0_total_zero cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh hne hcdo howner h
  rw [← hstrategy] at hp
  have hi : MapsZero s := ⟨fun k hk => hfresh _, fun c k hk => hfresh _⟩
  have hz := (run_maps cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name s v t hi h).2
  have ha := maps_enter t owner cdo hz
  exact ⟨haa, hbb, hfee,
    Invariant.phaseAPR0Accounting_of_identity (Invariant.openAPR0Accounting_of_zero hr hp),
    Invariant.noOrphanReceipts_of_zero hr, instantAccounting_of_zero hr, hreserve,
    Invariant.cdoNoReceipts_of_zero hr,
    Invariant.apr0StampRange_of_zero_stamps (fun u => ha.2 _ (.mapChain 219 [u.toNat] 1) rfl),
    Invariant.closedPoolAPR0_of_zero hr hp⟩

/-- Regroup the source-ordered deployment into the strategy prefix and CDO call. -/
theorem run_eq_setup (ctx : ExecutableCallContext)
    (cdo strategy token owner manager borrower fund : Address) (name : String) (apr limit split : Uint256) :
    run ctx cdo strategy token owner manager borrower fund name apr limit split =
      (Initialization.strategySetup ctx strategy token owner manager borrower cdo name apr >>= fun _ =>
        Contract.hopCall cdo (Cdo.IdleCDOEpochVariant.«initialize»
          ctx limit token fund owner zeroAddress strategy split)) := by
  simp only [run, Initialization.strategySetup, bind_assoc_c]

/-- The deployment owner/driver identification follows from generated owner
assignment and the successful owner-only gate transaction. -/
theorem run_driver_owner
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hne : owner ≠ strategy)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    s.thisAddress = owner := by
  rw [run_eq_setup] at h
  obtain ⟨_, middle, hsetup, _⟩ := bindM_success.mp h
  exact InitializationWiring.strategySetup_driver_owner hne hsetup

/-- Final CDO strategy wiring is established by the generated initializer;
no post-state address-identification hypothesis is needed. -/
theorem run_strategy_field
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.strategyOf (t.enterHop owner cdo) = strategy := by
  rw [run_eq_setup] at h
  obtain ⟨_, middle, hsetup, hcdo⟩ := bindM_success.mp h
  have hdr := InitializationWiring.strategySetup_driver_owner howner hsetup
  have hm := InitializationWiring.strategySetup_this hsetup
  have hn : middle.thisAddress ≠ cdo := by rw [hm, hdr]; exact hocdo
  obtain ⟨last, hinit, rfl⟩ := (hopCall_success hn).mp hcdo
  have hf := InitializationWiring.initialize_strategy_field
    cdo strategy token aa bb decimals limit fund owner split hinit
  change wordToAddress ((middle.exitHop last middle.thisAddress cdo).storageWords
    (.scoped cdo.toNat (.addr Cdo.IdleCDOEpochVariant.strategy.slot))) = strategy
  rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
  exact hf

/-- Generated deployment installs the supplied underlying token in the CDO. -/
theorem run_token_field
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.tokenOf (t.enterHop owner cdo) = token := by
  rw [run_eq_setup] at h
  obtain ⟨_, middle, hsetup, hcdo⟩ := bindM_success.mp h
  have hdr := InitializationWiring.strategySetup_driver_owner howner hsetup
  have hm := InitializationWiring.strategySetup_this hsetup
  have hn : middle.thisAddress ≠ cdo := by rw [hm, hdr]; exact hocdo
  obtain ⟨last, hinit, rfl⟩ := (hopCall_success hn).mp hcdo
  have hf := InitializationWiring.initialize_token_field
    cdo strategy token aa bb decimals limit fund owner split hinit
  change wordToAddress ((middle.exitHop last middle.thisAddress cdo).storageWords
    (.scoped cdo.toNat (.addr Cdo.IdleCDOEpochVariant.token.slot))) = token
  rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
  exact hf

/-- The final CDO share-token field is the generated strategy address. -/
theorem run_share_field
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    (t.enterHop owner cdo).readAddrSlot Cdo.IdleCDOEpochVariant.strategyToken.slot = strategy := by
  rw [run_eq_setup] at h
  obtain ⟨_, middle, hsetup, hcdo⟩ := bindM_success.mp h
  have hdr := InitializationWiring.strategySetup_driver_owner howner hsetup
  have hm := InitializationWiring.strategySetup_this hsetup
  have hn : middle.thisAddress ≠ cdo := by rw [hm, hdr]; exact hocdo
  obtain ⟨last, hinit, rfl⟩ := (hopCall_success hn).mp hcdo
  have hf := InitializationWiring.initialize_share_field
    cdo strategy token aa bb decimals limit fund owner split hinit
  change wordToAddress ((middle.exitHop last middle.thisAddress cdo).storageWords
    (.scoped cdo.toNat (.addr Cdo.IdleCDOEpochVariant.strategyToken.slot))) = strategy
  rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
  exact hf

/-- Complete deployment preserves the installed strategy token, underlying
and CDO caller configuration through all generated initialization effects. -/
theorem run_strategy_config
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (howner : owner ≠ strategy)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.parkedAddr (t.enterHop owner cdo) strategy 201 = token ∧
    Invariant.parkedAddr (t.enterHop owner cdo) strategy 204 = token ∧
    Invariant.parkedAddr (t.enterHop owner cdo) strategy 205 = cdo := by
  rw [run_eq_setup] at h
  obtain ⟨_, middle, hsetup, hcdo⟩ := bindM_success.mp h
  have hdr := InitializationWiring.strategySetup_driver_owner howner hsetup
  have hm := InitializationWiring.strategySetup_this hsetup
  have hne : s.thisAddress ≠ strategy := by rw [hdr]; exact howner
  have hfields := InitializationWiring.strategySetup_token_fields hne hsetup
  have hgate := (Initialization.strategy_setup_recovery_and_gate hne hsetup).2
  have hn : strategy.toNat ≠ middle.thisAddress.toNat := by
    rw [hm, hdr]; intro he; exact howner (Core.Address.toNat_injective _ _ he.symm)
  have keep (n : Nat) (hp : InitializationAddressFrame.CdoProtected n) :
      t.storageWords (.scoped strategy.toNat (.addr n)) =
        middle.storageWords (.scoped strategy.toNat (.addr n)) := by
    exact (InitializationAddressFrame.initializeCdo_addresses hp
      cdo strategy token aa bb decimals limit fund owner split hcdo).2.2 strategy.toNat hn
  have observe (n : Nat) :
      Invariant.parkedAddr (t.enterHop owner cdo) strategy n =
        wordToAddress (t.storageWords (.scoped strategy.toNat (.addr n))) := by
    simp [Invariant.parkedAddr, ContractState.enterHop, ContractState.switchSlotWorld,
      ContractState.withStorageWords, howner.symm, StorageKey.isPlainNonSlot]
  refine ⟨?_, ?_, ?_⟩
  · rw [observe, keep 201 (by simp [InitializationAddressFrame.CdoProtected])]; exact hfields.1
  · rw [observe, keep 204 (by simp [InitializationAddressFrame.CdoProtected])]; exact hfields.2
  · rw [observe, keep 205 (by simp [InitializationAddressFrame.CdoProtected])]; exact hgate

/-- Fresh deployment leaves the excluded programmable-borrower mode zero. -/
theorem run_programmable_zero
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    (t.enterHop owner cdo).readSlot Cdo.IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := by
  have hi : InitializationScalarFrame.ScalarsZero s :=
    ⟨fun n _ => hfresh _, fun c n _ => hfresh _⟩
  have hz := (run_scalars cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name s v t hi h).2
  have ha := InitializationScalarFrame.scalar_enter t owner cdo hz
  exact ha.1 240 (by simp [InitializationScalarFrame.Protected])

/-- The deferred AA creation address is installed by complete deployment. -/
theorem run_aa_field
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.aaOf (t.enterHop owner cdo) = aa := by
  rw [run_eq_setup] at h
  obtain ⟨_, middle, hsetup, hcdo⟩ := bindM_success.mp h
  have hdr := InitializationWiring.strategySetup_driver_owner howner hsetup
  have hm := InitializationWiring.strategySetup_this hsetup
  have hn : middle.thisAddress ≠ cdo := by rw [hm, hdr]; exact hocdo
  obtain ⟨last, hinit, rfl⟩ := (hopCall_success hn).mp hcdo
  have hf := InitializationWiring.initialize_aa_field
    cdo strategy token aa bb decimals limit fund owner split (by rfl) hinit
  change wordToAddress ((middle.exitHop last middle.thisAddress cdo).storageWords
    (.scoped cdo.toNat (.addr Cdo.IdleCDOEpochVariant.AATranche.slot))) = aa
  rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
  exact hf

/-- The deferred BB creation address is installed by complete deployment. -/
theorem run_bb_field
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.bbOf (t.enterHop owner cdo) = bb := by
  rw [run_eq_setup] at h
  obtain ⟨_, middle, hsetup, hcdo⟩ := bindM_success.mp h
  have hdr := InitializationWiring.strategySetup_driver_owner howner hsetup
  have hm := InitializationWiring.strategySetup_this hsetup
  have hn : middle.thisAddress ≠ cdo := by rw [hm, hdr]; exact hocdo
  obtain ⟨last, hinit, rfl⟩ := (hopCall_success hn).mp hcdo
  have hf := InitializationWiring.initialize_bb_field
    cdo strategy token aa bb decimals limit fund owner split (by rfl) hinit
  change wordToAddress ((middle.exitHop last middle.thisAddress cdo).storageWords
    (.scoped cdo.toNat (.addr Cdo.IdleCDOEpochVariant.BBTranche.slot))) = bb
  rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
  exact hf

/-- The actual generated AA constructor minter survives complete deployment. -/
theorem run_aa_minter
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (haa : aa ≠ cdo) (hbb : bb ≠ cdo) (htr : aa ≠ owner)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.parkedAddr (t.enterHop owner cdo) aa Tokens.IdleCDOTranche.minter.slot = cdo := by
  rw [run_eq_setup] at h
  obtain ⟨_, middle, hsetup, hcdo⟩ := bindM_success.mp h
  have hdr := InitializationWiring.strategySetup_driver_owner howner hsetup
  have hm := InitializationWiring.strategySetup_this hsetup
  have hn : middle.thisAddress ≠ cdo := by rw [hm, hdr]; exact hocdo
  obtain ⟨last, hinit, rfl⟩ := (hopCall_success hn).mp hcdo
  have hf := InitializationMinterFrame.initialize_aa_minter
    cdo strategy token aa bb decimals limit fund owner split haa hbb rfl hinit
  exact InitializationMinterFrame.minter_observe aa cdo owner middle last haa htr hf

/-- The actual generated BB constructor minter survives complete deployment. -/
theorem run_bb_minter
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (haa : aa ≠ cdo) (hbb : bb ≠ cdo) (htr : bb ≠ owner)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.parkedAddr (t.enterHop owner cdo) bb Tokens.IdleCDOTranche.minter.slot = cdo := by
  rw [run_eq_setup] at h
  obtain ⟨_, middle, hsetup, hcdo⟩ := bindM_success.mp h
  have hdr := InitializationWiring.strategySetup_driver_owner howner hsetup
  have hm := InitializationWiring.strategySetup_this hsetup
  have hn : middle.thisAddress ≠ cdo := by rw [hm, hdr]; exact hocdo
  obtain ⟨last, hinit, rfl⟩ := (hopCall_success hn).mp hcdo
  have hf := InitializationMinterFrame.initialize_bb_minter
    cdo strategy token aa bb decimals limit fund owner split haa hbb rfl hinit
  exact InitializationMinterFrame.minter_observe bb cdo owner middle last hbb htr hf

/-- Every CDO field and strategy caller/token configuration in CdoWired
follows from generated deployment and distinct deployment addresses. -/
theorem run_cdoWired
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit}
    (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (hcstr : cdo ≠ strategy) (hctok : cdo ≠ token)
    (hcaa : cdo ≠ aa) (hcbb : cdo ≠ bb) (hstok : strategy ≠ token) (hab : aa ≠ bb)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    let after := t.enterHop owner cdo
    Steps.CdoWired (Invariant.strategyOf after) (Invariant.tokenOf after)
      (Invariant.aaOf after) (Invariant.bbOf after) after := by
  have hs := run_strategy_field cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner hocdo h
  have ht := run_token_field cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner hocdo h
  have ha := run_aa_field cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner hocdo h
  have hb := run_bb_field cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner hocdo h
  have hshare := run_share_field cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner hocdo h
  have hconfig := run_strategy_config cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner h
  refine ⟨rfl, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact hshare
  · change cdo ≠ Invariant.strategyOf (t.enterHop owner cdo)
    rw [hs]; exact hcstr
  · change cdo ≠ Invariant.tokenOf (t.enterHop owner cdo)
    rw [ht]; exact hctok
  · change cdo ≠ Invariant.aaOf (t.enterHop owner cdo)
    rw [ha]; exact hcaa
  · change cdo ≠ Invariant.bbOf (t.enterHop owner cdo)
    rw [hb]; exact hcbb
  · rw [hs, ht]; exact hstok
  · change Invariant.parkedAddr (t.enterHop owner cdo)
      (Invariant.strategyOf (t.enterHop owner cdo)) 205 = cdo
    rw [hs]; exact hconfig.2.2
  · change Invariant.parkedAddr (t.enterHop owner cdo)
      (Invariant.strategyOf (t.enterHop owner cdo)) 204 = Invariant.tokenOf (t.enterHop owner cdo)
    rw [hs, ht]; exact hconfig.2.1
  · change Invariant.aaOf (t.enterHop owner cdo) ≠ Invariant.bbOf (t.enterHop owner cdo)
    rw [ha, hb]; exact hab
/-- Every fresh successful generated deployment establishes the complete
reviewed initial Phase4Inv' predicate on the CDO world. All hypotheses are fresh
storage or distinct deployment addresses; owner/driver wiring is derived. -/
theorem run_initialPhase4Inv'
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (howner : owner ≠ strategy) (hocdo : owner ≠ cdo) (hscdo : strategy ≠ cdo)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.Phase4Inv' (t.enterHop owner cdo) := by
  have hdr := run_driver_owner cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner h
  have hs := run_strategy_field cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner hocdo h
  exact run_initialPhase4Inv'_given_strategy cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh (by rw [hdr]; exact howner) hscdo howner h hs

/-- RecoveryInitialized is established in the actual final strategy world,
with its address identified by the generated CDO initializer. -/
theorem run_recoveryInitialized
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.RecoveryInitialized (t.enterHop owner cdo) := by
  have hdr := run_driver_owner cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner h
  have hs := run_strategy_field cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner hocdo h
  have hf := run_recovery_flag cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name (by rw [hdr]; exact howner) howner h
  unfold Invariant.RecoveryInitialized
  rw [hs, hf]
  decide

/-- Every initial receipt-accounting field, including the complete normal
and instant epoch sums, follows from the generated fresh deployment. -/
theorem run_receiptAccounting
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (howner : owner ≠ strategy) (hocdo : owner ≠ cdo) (hscdo : strategy ≠ cdo)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.ReceiptAccounting (t.enterHop owner cdo) := by
  have hdr := run_driver_owner cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner h
  have hs := run_strategy_field cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner hocdo h
  have hr := (run_receipts cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh h).1
  have hp := run_apr0_total_zero cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh (by rw [hdr]; exact howner) hscdo howner h
  rw [← hs] at hp
  exact Invariant.receiptAccounting_of_zero hr hp

/-- Fresh successful generated deployment establishes the entire reviewed
wiring predicate, including the two generated constructor minters. -/
theorem run_deploymentWiring
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (hcstr : cdo ≠ strategy) (hctok : cdo ≠ token)
    (hcaa : cdo ≠ aa) (hcbb : cdo ≠ bb) (hstok : strategy ≠ token)
    (haaowner : aa ≠ owner) (hbbowner : bb ≠ owner)
    (hab : aa ≠ bb)
    (hfaddr : aa ≠ token ∧ aa ≠ strategy ∧ bb ≠ token ∧ bb ≠ strategy)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.DeploymentWiring (t.enterHop owner cdo) := by
  have hs := run_strategy_field cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner hocdo h
  have ht := run_token_field cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner hocdo h
  have ha := run_aa_field cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner hocdo h
  have hb := run_bb_field cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner hocdo h
  refine ⟨run_cdoWired cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner hocdo hcstr hctok hcaa hcbb hstok hab h, ?_, ?_, ?_,
    run_programmable_zero cdo strategy token aa bb owner manager borrower fund
      decimals apr limit split name hfresh h, ?_⟩
  · rw [hs, ht]
    exact (run_strategy_config cdo strategy token aa bb owner manager borrower fund
      decimals apr limit split name howner h).1
  · rw [ha]
    exact run_aa_minter cdo strategy token aa bb owner manager borrower fund
      decimals apr limit split name howner hocdo hcaa.symm hcbb.symm haaowner h
  · rw [hb]
    exact run_bb_minter cdo strategy token aa bb owner manager borrower fund
      decimals apr limit split name howner hocdo hcaa.symm hcbb.symm hbbowner h
  · simpa only [ha, hb, ht, hs] using hfaddr

/-- The full initial Inv follows universally from the generated fresh deployment. -/
theorem run_initialInv
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (hcstr : cdo ≠ strategy) (hctok : cdo ≠ token)
    (hcaa : cdo ≠ aa) (hcbb : cdo ≠ bb) (hstok : strategy ≠ token)
    (haaowner : aa ≠ owner) (hbbowner : bb ≠ owner)
    (hab : aa ≠ bb)
    (hfaddr : aa ≠ token ∧ aa ≠ strategy ∧ bb ≠ token ∧ bb ≠ strategy)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.Inv (t.enterHop owner cdo) := by
  have hw := run_deploymentWiring cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh howner hocdo hcstr hctok hcaa hcbb hstok
    haaowner hbbowner hab hfaddr h
  have hi := run_initialPhase4Inv' cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh howner hocdo hcstr.symm h
  have hr := run_receiptAccounting cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh howner hocdo hcstr.symm h
  exact ⟨hw, hi.aa, hi.bb, hi.fee, hr, hi.reserve⟩

/-- Underlying MAX approval established by full generated deployment. -/
theorem run_underlying_allowance
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (hct : cdo ≠ token) (hcs : cdo ≠ strategy) (hst : strategy ≠ token)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress) (hto : token ≠ owner)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    InitializationAllowanceFrame.ParkedRow token 1 cdo strategy Tokens.ERC20.MAX_UINT256
      (t.enterHop owner cdo) := by
  rw [run_eq_setup] at h
  obtain ⟨_, middle, hsetup, hcdo⟩ := bindM_success.mp h
  have hdr := InitializationWiring.strategySetup_driver_owner howner hsetup
  have hm := InitializationWiring.strategySetup_this hsetup
  have hn : middle.thisAddress ≠ cdo := by rw [hm, hdr]; exact hocdo
  obtain ⟨last, hinit, rfl⟩ := (hopCall_success hn).mp hcdo
  have hf := InitializationAllowanceFrame.initialize_underlying_row
    cdo strategy token aa bb decimals limit fund owner split hct hcs hst hc0 hs0 rfl hinit
  exact InitializationAllowanceFrame.row_observe token cdo owner 1 cdo strategy
    Tokens.ERC20.MAX_UINT256 middle last hct.symm hto hf

/-- Share-token MAX approval established by full generated deployment. -/
theorem run_shares_allowance
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (hct : cdo ≠ token) (hcs : cdo ≠ strategy) (hst : strategy ≠ token)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    InitializationAllowanceFrame.ParkedRow strategy 102 cdo strategy Strategy.ERC20Upgradeable.MAX_UINT256
      (t.enterHop owner cdo) := by
  rw [run_eq_setup] at h
  obtain ⟨_, middle, hsetup, hcdo⟩ := bindM_success.mp h
  have hdr := InitializationWiring.strategySetup_driver_owner howner hsetup
  have hm := InitializationWiring.strategySetup_this hsetup
  have hn : middle.thisAddress ≠ cdo := by rw [hm, hdr]; exact hocdo
  obtain ⟨last, hinit, rfl⟩ := (hopCall_success hn).mp hcdo
  have hf := InitializationAllowanceFrame.initialize_shares_row
    cdo strategy token aa bb decimals limit fund owner split hct hcs hst hc0 hs0 rfl hinit
  exact InitializationAllowanceFrame.row_observe strategy cdo owner 102 cdo strategy
    Strategy.ERC20Upgradeable.MAX_UINT256 middle last hcs.symm howner.symm hf

/-- Fresh generated strategy setup and CDO initialization leave the reverse
underlying allowance zero, including across both transaction/world boundaries. -/
theorem run_reverse_allowance
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (hct : cdo ≠ token) (hcs : cdo ≠ strategy) (hst : strategy ≠ token)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress) (hto : token ≠ owner)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    InitializationAllowanceFrame.ParkedRow token 1 strategy cdo 0 (t.enterHop owner cdo) := by
  rw [run_eq_setup] at h
  obtain ⟨_, middle, hsetup, hcdo⟩ := bindM_success.mp h
  have hdr := InitializationWiring.strategySetup_driver_owner howner hsetup
  have hm := InitializationWiring.strategySetup_this hsetup
  have hn : middle.thisAddress ≠ cdo := by rw [hm, hdr]; exact hocdo
  obtain ⟨last, hinit, rfl⟩ := (hopCall_success hn).mp hcdo
  have hi : InitializationAllowanceFrame.ValueProfile 1 strategy cdo (fun _ => 0) s :=
    ⟨hfresh _, fun c _ => hfresh _⟩
  have hmiddle := (InitializationAllowanceFrame.profile_strategySetup
    (n := 1) (account := strategy) (spender := cdo) (values := fun _ => 0)
    (Links.initializationCtx cdo strategy token aa bb decimals)
    strategy token owner manager borrower cdo name apr s _ middle hi hsetup).2
  change InitializationAllowanceFrame.ValueProfile 1 strategy cdo (fun _ => 0) middle at hmiddle
  have hent := InitializationAllowanceFrame.profile_enter middle cdo hn hmiddle
  have hlast := InitializationAllowanceFrame.initialize_reverse_profile
    cdo strategy token aa bb decimals limit fund owner split hct hcs hst hc0 hs0 rfl hent hinit
  have hlthis := (InitializationAddressFrame.address_observations (fieldIndex := 0) _
    (fun _ => InitializationAddressFrame.profile_initializeCdo (by simp [InitializationAddressFrame.CdoProtected])
      cdo strategy token aa bb decimals limit fund owner split) hinit).1
  have hr : InitializationAllowanceFrame.ParkedRow token 1 strategy cdo 0 last := by
    exact hlast.2 token.toNat (by
      rw [hlthis]; change token.toNat ≠ cdo.toNat
      intro he; exact hct (Core.Address.toNat_injective _ _ he.symm))
  exact InitializationAllowanceFrame.row_observe token cdo owner 1 strategy cdo 0
    middle last hct.symm hto hr

/-- All three reviewed allowance fields follow from successful generated
deployment, with the correct generated ERC20 layouts and actual caller rows. -/
theorem run_deploymentAllowances
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (hct : cdo ≠ token) (hcs : cdo ≠ strategy) (hst : strategy ≠ token)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress) (hto : token ≠ owner)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.DeploymentAllowances (t.enterHop owner cdo) := by
  have ht := run_token_field cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner hocdo h
  have hs := run_strategy_field cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner hocdo h
  constructor
  · rw [ht, hs]
    exact run_underlying_allowance cdo strategy token aa bb owner manager borrower fund
      decimals apr limit split name howner hocdo hct hcs hst hc0 hs0 hto h
  · rw [hs]
    exact run_shares_allowance cdo strategy token aa bb owner manager borrower fund
      decimals apr limit split name howner hocdo hct hcs hst hc0 hs0 h
  · rw [ht, hs]
    exact run_reverse_allowance cdo strategy token aa bb owner manager borrower fund
      decimals apr limit split name hfresh howner hocdo hct hcs hst hc0 hs0 hto h

/-- A-DEPLOY-1: every fresh successful generated deployment establishes the
entire reviewed DeployState, including all full-domain sums and allowance rows.
The scope hypotheses are distinct deployment worlds and nonzero contracts. -/
theorem run_DeployState
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (hcstr : cdo ≠ strategy) (hctok : cdo ≠ token)
    (hcaa : cdo ≠ aa) (hcbb : cdo ≠ bb) (hstok : strategy ≠ token)
    (haaowner : aa ≠ owner) (hbbowner : bb ≠ owner)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress) (hto : token ≠ owner)
    (hab : aa ≠ bb)
    (hfaddr : aa ≠ token ∧ aa ≠ strategy ∧ bb ≠ token ∧ bb ≠ strategy)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.DeployState (t.enterHop owner cdo) := by
  have hw := run_deploymentWiring cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh howner hocdo hcstr hctok hcaa hcbb hstok haaowner hbbowner hab hfaddr h
  have ht := run_tokenConsistency cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh h
  exact ⟨hw, ht.1, ht.2,
    run_recoveryInitialized cdo strategy token aa bb owner manager borrower fund
      decimals apr limit split name howner hocdo h,
    run_deploymentAllowances cdo strategy token aa bb owner manager borrower fund
      decimals apr limit split name hfresh howner hocdo hctok hcstr hstok hc0 hs0 hto h⟩

/-- The deployment theorem also establishes the full initial Phase4InvD. -/
theorem run_initialPhase4InvD
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (hcstr : cdo ≠ strategy) (hctok : cdo ≠ token)
    (hcaa : cdo ≠ aa) (hcbb : cdo ≠ bb) (hstok : strategy ≠ token)
    (haaowner : aa ≠ owner) (hbbowner : bb ≠ owner)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress) (hto : token ≠ owner)
    (hab : aa ≠ bb)
    (hfaddr : aa ≠ token ∧ aa ≠ strategy ∧ bb ≠ token ∧ bb ≠ strategy)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.Phase4InvD (t.enterHop owner cdo) := by
  exact ⟨run_DeployState cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh howner hocdo hcstr hctok hcaa hcbb hstok haaowner hbbowner
    hc0 hs0 hto hab hfaddr h,
    run_initialPhase4Inv' cdo strategy token aa bb owner manager borrower fund
      decimals apr limit split name hfresh howner hocdo hcstr.symm h⟩


namespace Witness
open Initialization.Witness

/-- The deployer driver starts with every plain and parked storage word zero. -/
def fresh : ContractState :=
  { _root_.Verity.defaultState with thisAddress := owner, sender := owner, blockTimestamp := 1000000 }

abbrev fund : Address := 12
abbrev program : Contract Unit := run ctx cdo strategy underlying owner manager borrower fund "Borrower" 0 0 100000

def succeeds : Bool :=
  match program fresh with
  | .success _ _ => true
  | .revert _ _ => false

/-- Kernel success witness for strategy initialization, gate configuration,
CDO initialization, both generated tranche constructors, and the epoch hook. -/
theorem succeeds_true : succeeds = true := by decide +kernel

def driverAfter : ContractState := resultState program fresh

/-- Inspect the CDO's world after the generated deployment transactions. -/
def after : ContractState := driverAfter.enterHop owner cdo

theorem fresh_storage_zero (k : StorageKey) : fresh.storageWords k = 0 := rfl

theorem addresses_distinct : List.Pairwise (· ≠ ·)
    [cdo, strategy, underlying, aa, bb, owner, manager, borrower, fund, zeroAddress] := by
  decide +kernel

/-- Concrete generated deployment wiring, including both constructor minters. -/
theorem after_wiring : Invariant.DeploymentWiring after := by
  constructor
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The universal wiring theorem applies to the kernel success witness. -/
theorem after_wiring_from_run : Invariant.DeploymentWiring after := by
  have hs := succeeds_true
  unfold succeeds at hs
  exact resultState_property program fresh (fun t => Invariant.DeploymentWiring (t.enterHop owner cdo))
    (fun _ _ h => run_deploymentWiring cdo strategy underlying aa bb owner manager borrower fund
      6 0 0 100000 "Borrower" (fun _ => rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h) hs

/-- The full universal initial Inv theorem applies to the same generated run. -/
theorem after_inv_from_run : Invariant.Inv after := by
  have hs := succeeds_true
  unfold succeeds at hs
  exact resultState_property program fresh (fun t => Invariant.Inv (t.enterHop owner cdo))
    (fun _ _ h => run_initialInv cdo strategy underlying aa bb owner manager borrower fund
      6 0 0 100000 "Borrower" (fun _ => rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h) hs

/-- The universal full deployment theorem applies to the concrete generated success. -/
theorem after_deployState_from_run : Invariant.DeployState after := by
  have hs := succeeds_true
  unfold succeeds at hs
  exact resultState_property program fresh (fun t => Invariant.DeployState (t.enterHop owner cdo))
    (fun _ _ h => run_DeployState cdo strategy underlying aa bb owner manager borrower fund
      6 0 0 100000 "Borrower" (fun _ => rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h) hs

/-- The full initial Phase4InvD theorem applies to the same kernel-checked deployment. -/
theorem after_phase4InvD_from_run : Invariant.Phase4InvD after := by
  have hs := succeeds_true
  unfold succeeds at hs
  exact resultState_property program fresh (fun t => Invariant.Phase4InvD (t.enterHop owner cdo))
    (fun _ _ h => run_initialPhase4InvD cdo strategy underlying aa bb owner manager borrower fund
      6 0 0 100000 "Borrower" (fun _ => rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h) hs

/-- Concrete addresses produced by the generated initializer. -/
theorem after_addresses : Invariant.tokenOf after = underlying ∧
    Invariant.strategyOf after = strategy ∧ Invariant.aaOf after = aa ∧
    Invariant.bbOf after = bb := by
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor <;> decide +kernel

theorem after_recovery_initialized : Invariant.RecoveryInitialized after := by
  unfold Invariant.RecoveryInitialized
  rw [after_addresses.2.1]
  decide +kernel

theorem after_allowances : Invariant.DeploymentAllowances after := by
  constructor <;> decide +kernel

/-- Balance mappings in all worlds stay zero through actual generated calls. -/
theorem after_maps_zero : MapsZero after :=
  maps_enter driverAfter owner cdo
    (resultState_maps program fresh
      (run_maps cdo strategy underlying aa bb owner manager borrower fund 6 0 0 100000 "Borrower")
      ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩)

theorem after_underlying_consistent : Invariant.TokenConsistency after (Invariant.tokenOf after)
    Tokens.ERC20._balances.slot Tokens.ERC20._totalSupply.slot :=
  tokenConsistency_of_zero_balances (fun u => maps_balance_zero _ after_maps_zero _ _ u)

theorem after_strategy_consistent : Invariant.TokenConsistency after (Invariant.strategyOf after)
    Strategy.ERC20Upgradeable._balances.slot Strategy.ERC20Upgradeable._totalSupply.slot :=
  tokenConsistency_of_zero_balances (fun u => maps_balance_zero _ after_maps_zero _ _ u)

/-- Full DeployState witness on the result of the generated deployment. -/
theorem after_deployState : Invariant.DeployState after :=
  ⟨after_wiring, after_underlying_consistent, after_strategy_consistent,
    after_recovery_initialized, after_allowances⟩

theorem after_fee : Invariant.FeeBound after := by
  unfold Invariant.FeeBound
  decide +kernel

theorem after_emptyAA : Invariant.EmptyOrCheckpoint after (Invariant.aaOf after)
    Cdo.IdleCDOEpochVariant.priceAA.slot Cdo.IdleCDOEpochVariant.lastNAVAA.slot := by
  left
  rw [after_addresses.2.2.1]
  unfold Price1Proof.supplyOf
  decide +kernel

theorem after_emptyBB : Invariant.EmptyOrCheckpoint after (Invariant.bbOf after)
    Cdo.IdleCDOEpochVariant.priceBB.slot Cdo.IdleCDOEpochVariant.lastNAVBB.slot := by
  left
  rw [after_addresses.2.2.2]
  unfold Price1Proof.supplyOf
  decide +kernel

theorem after_reserve : Invariant.ReserveBound after := by
  unfold Invariant.ReserveBound
  rw [maps_balance_zero _ after_maps_zero]
  rw [after_addresses.2.1]
  decide +kernel

/-- Every receipt channel is zero after actual generated deployment. -/
theorem after_receipts_zero : Invariant.ReceiptWordsZero after :=
  receiptWordsZero_of_maps after_maps_zero

theorem after_apr0_total_zero :
    after.storageWords (.contractSlot (Invariant.strategyOf after).toNat 218) = 0 := by
  rw [after_addresses.2.1]
  decide +kernel

theorem after_receiptAccounting : Invariant.ReceiptAccounting after :=
  Invariant.receiptAccounting_of_zero after_receipts_zero after_apr0_total_zero

theorem after_inv : Invariant.Inv after :=
  ⟨after_wiring, after_emptyAA, after_emptyBB, after_fee, after_receiptAccounting, after_reserve⟩

theorem after_phase4Inv' : Invariant.Phase4Inv' after :=
  ⟨after_emptyAA, after_emptyBB, after_fee,
    Invariant.phaseAPR0Accounting_of_identity
      (Invariant.openAPR0Accounting_of_zero after_receipts_zero after_apr0_total_zero),
    Invariant.noOrphanReceipts_of_zero after_receipts_zero,
    after_receiptAccounting.instant, after_reserve,
    Invariant.cdoNoReceipts_of_zero after_receipts_zero,
    Invariant.apr0StampRange_of_zero_stamps
      (fun u => after_maps_zero.2 _ (.mapChain 219 [u.toNat] 1) rfl),
    Invariant.closedPoolAPR0_of_zero after_receipts_zero after_apr0_total_zero⟩

theorem after_Phase4InvD : Invariant.Phase4InvD after := ⟨after_deployState, after_phase4Inv'⟩

end Witness

end ParetoCreditVault.Audit.Verity.Source.Deployment

namespace ParetoCreditVault.Audit.Verity.Source.Deployment
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source InitializationFrame

/-- Fresh generated deployment establishes M4-5(i)-(iii). Receipt map frames
cover the stamp word as well as the principal word; no epoch-range assumption
is supplied by the caller. -/
theorem run_apr0_domain
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (howner : owner ≠ strategy) (hocdo : owner ≠ cdo) (hscdo : strategy ≠ cdo)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    let after := t.enterHop owner cdo
    Invariant.APR0StampRange after ∧ Invariant.PhaseAPR0Accounting after ∧
      Invariant.ClosedPoolAPR0 after := by
  have hi : MapsZero s := ⟨fun k hk => hfresh _, fun c k hk => hfresh _⟩
  have hz := (run_maps cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name s v t hi h).2
  have ha := maps_enter t owner cdo hz
  have hr := receiptWordsZero_of_maps ha
  have hdr := run_driver_owner cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner h
  have hs := run_strategy_field cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner hocdo h
  have hp := run_apr0_total_zero cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh (by rw [hdr]; exact howner) hscdo howner h
  rw [← hs] at hp
  refine ⟨Invariant.apr0StampRange_of_zero_stamps ?_,
    Invariant.phaseAPR0Accounting_of_identity
      (Invariant.openAPR0Accounting_of_zero hr hp),
    Invariant.closedPoolAPR0_of_zero hr hp⟩
  intro u
  exact ha.2 _ (.mapChain 219 [u.toNat] 1) rfl

/-- Fresh generated deployment has no pending instant funding, so the named
collected-instant-backing domain starts satisfied. Its induction is the
RECOVERY-1/LOSS-1 cash-ledger obligation. -/
theorem run_collectedInstantReserveBacking
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.CollectedInstantReserveBacking (t.enterHop owner cdo) := by
  have hi : InitializationScalarFrame.ScalarsZero s :=
    ⟨fun _ _ => hfresh _, fun _ _ _ => hfresh _⟩
  have hz := (run_scalars cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name s v t hi h).2
  have ha := InitializationScalarFrame.scalar_enter t owner cdo hz
  apply Invariant.collectedInstantReserveBacking_of_zero_pending
  exact ha.2 _ 212 (by simp [InitializationScalarFrame.Protected])

end ParetoCreditVault.Audit.Verity.Source.Deployment


namespace ParetoCreditVault.Audit.Verity.Source.Deployment
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source

theorem run_runningPaused
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.RunningPaused (t.enterHop owner cdo) := by
  have hi : InitializationScalarFrame.ScalarsZero s :=
    ⟨fun _ _ => hfresh _, fun _ _ _ => hfresh _⟩
  have hz := (run_scalars cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name s v t hi h).2
  have ha := InitializationScalarFrame.scalar_enter t owner cdo hz
  have hr0 : (t.enterHop owner cdo).readSlot Cdo.IdleCDOEpochVariant.isEpochRunning.slot = 0 :=
    ha.1 286 (by simp [InitializationScalarFrame.Protected, Cdo.IdleCDOEpochVariant.isEpochRunning])
  intro hr
  exact False.elim (hr hr0)

theorem run_initialInvD
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (howner : owner ≠ strategy) (hocdo : owner ≠ cdo)
    (hcstr : cdo ≠ strategy) (hctok : cdo ≠ token)
    (hcaa : cdo ≠ aa) (hcbb : cdo ≠ bb) (hstok : strategy ≠ token)
    (haaowner : aa ≠ owner) (hbbowner : bb ≠ owner)
    (hc0 : cdo ≠ zeroAddress) (hs0 : strategy ≠ zeroAddress) (hto : token ≠ owner)
    (hab : aa ≠ bb)
    (hfaddr : aa ≠ token ∧ aa ≠ strategy ∧ bb ≠ token ∧ bb ≠ strategy)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.InvD (t.enterHop owner cdo) := by
  have hi := run_initialPhase4InvD cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh howner hocdo hcstr hctok hcaa hcbb hstok haaowner hbbowner
    hc0 hs0 hto hab hfaddr h
  have hr := run_runningPaused cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh h
  have haa := run_aa_field cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner hocdo h
  have hbb := run_bb_field cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name howner hocdo h
  have ht : Invariant.aaOf (t.enterHop owner cdo) ≠ Invariant.bbOf (t.enterHop owner cdo) := by
    rw [haa,hbb]; exact hab
  exact ⟨hi.1, { toPhase4Inv' := hi.2, running_paused := hr, tranches_distinct := ht }⟩

/-- Public fresh-deployment theorem: pairwise-distinct nonzero deployment
addresses discharge every wiring/scope premise of the reviewed predicates. -/
theorem run_fresh_distinct
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (hd : List.Pairwise (· ≠ ·) [cdo, strategy, token, aa, bb, owner, zeroAddress])
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    let after := t.enterHop owner cdo
    Invariant.DeployState after ∧ Invariant.Inv after ∧ Invariant.InvD after := by
  have hn : owner ≠ strategy ∧ owner ≠ cdo ∧ cdo ≠ strategy ∧ cdo ≠ token ∧
      cdo ≠ aa ∧ cdo ≠ bb ∧ strategy ≠ token ∧ aa ≠ owner ∧ bb ≠ owner ∧
      cdo ≠ zeroAddress ∧ strategy ≠ zeroAddress ∧ token ≠ owner ∧ aa ≠ bb := by
    clear h hfresh
    simp only [List.pairwise_cons, List.mem_cons,
      forall_eq_or_imp] at hd
    aesop
  obtain ⟨hos, hoc, hcs, hct, hca, hcb, hst, hao, hbo, hc0, hs0, hto, hab⟩ := hn
  have hfaddr : aa ≠ token ∧ aa ≠ strategy ∧ bb ≠ token ∧ bb ≠ strategy := by
    clear h hfresh
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hd
    aesop
  exact ⟨run_DeployState cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name hfresh hos hoc hcs hct hca hcb hst hao hbo hc0 hs0 hto hab hfaddr h,
    run_initialInv cdo strategy token aa bb owner manager borrower fund
      decimals apr limit split name hfresh hos hoc hcs hct hca hcb hst hao hbo hab hfaddr h,
    run_initialInvD cdo strategy token aa bb owner manager borrower fund
      decimals apr limit split name hfresh hos hoc hcs hct hca hcb hst hao hbo hc0 hs0 hto hab hfaddr h⟩

end ParetoCreditVault.Audit.Verity.Source.Deployment

namespace ParetoCreditVault.Audit.Verity.Source.Deployment.Witness
open Initialization.Witness
open ParetoCreditVault.Audit.Common.Exec

theorem after_InvD : Invariant.InvD after := by
  have hs := succeeds_true
  unfold succeeds at hs
  exact resultState_property program fresh (fun t => Invariant.InvD (t.enterHop owner cdo))
    (fun _ _ h => (run_fresh_distinct cdo strategy underlying aa bb owner manager borrower fund
      6 0 0 100000 "Borrower" (fun _ => rfl) (by decide +kernel) h).2.2) hs


end ParetoCreditVault.Audit.Verity.Source.Deployment.Witness
