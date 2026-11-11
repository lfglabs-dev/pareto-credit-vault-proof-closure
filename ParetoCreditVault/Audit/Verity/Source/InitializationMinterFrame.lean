import ParetoCreditVault.Audit.Verity.Source.InitializationWiring

/-! Tranche minters established by generated constructors and preserved
through the remaining generated initialization calls. The root frame records
the CDO world; minter addresses are decoded from the authoritative words. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 600000
set_option Elab.async false
set_option linter.unusedSimpArgs false
namespace ParetoCreditVault.Audit.Verity.Source.InitializationMinterFrame
open _root_.Verity
open _root_.Contracts hiding Int256 toInt256 toUint256 contractAddress blockTimestamp blockNumber
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source

def Minter (tranche cdo : Address) (s : ContractState) : Prop :=
  wordToAddress (s.storageWords (.scoped tranche.toNat (.addr 5))) = cdo

def rootFrm (tranche cdo : Address) : Frm where
  R := fun s t => t.thisAddress = s.thisAddress
  I := fun s => s.thisAddress = cdo ∧ Minter tranche cdo s
  refl := fun _ => rfl
  trans := fun h₁ h₂ => h₂.trans h₁

/-- A generated constructor hop installs its actual caller as minter and
preserves the minter words of every other parked contract world. -/
theorem constructor_hop {target : Address} {s t : ContractState} {v : Unit}
    (hne : s.thisAddress ≠ target)
    (h : Contract.hopCall target Tokens.IdleCDOTranche._constructor s = .success v t) :
    t.thisAddress = s.thisAddress ∧ Minter target s.thisAddress t ∧
    ∀ other : Address, other ≠ s.thisAddress → other ≠ target →
      t.storageWords (.scoped other.toNat (.addr 5)) = s.storageWords (.scoped other.toNat (.addr 5)) := by
  obtain ⟨q, hb, rfl⟩ := (hopCall_success hne).mp h
  unfold Tokens.IdleCDOTranche._constructor at hb
  obtain ⟨sender, middle, hs, hstore⟩ := bindM_success.mp hb
  obtain ⟨rfl, rfl⟩ := msgSender_inv hs
  obtain rfl := setStorageAddr_inv hstore
  refine ⟨rfl, ?_, ?_⟩
  · unfold Minter
    rw [ContractState.exitHop_scoped_callee _ _ _ _ _ rfl]
    simp [ContractState.writeAddrSlot, Tokens.IdleCDOTranche.minter,
      ContractState.enterHop, ContractState.withStorageWords]
  · intro other ho ht
    have hon : other.toNat ≠ s.thisAddress.toNat := by
      intro he; exact ho (Core.Address.toNat_injective _ _ he)
    have htn : other.toNat ≠ target.toNat := by
      intro he; exact ht (Core.Address.toNat_injective _ _ he)
    simp [ContractState.exitHop, ContractState.enterHop, ContractState.switchSlotWorld,
      ContractState.writeAddrSlot, ContractState.withStorageWords, Tokens.IdleCDOTranche.minter,
      hon, htn, ho, ht]

/-- Once a tranche's minter is installed, either generated tranche
constructor preserves it: a constructor in that world installs the CDO
again, and a constructor in another world leaves its address word alone. -/
theorem root_constructor (tranche cdo target : Address)
    (htr : tranche ≠ cdo) (htarget : target ≠ cdo) :
    Hoare (rootFrm tranche cdo) (Contract.hopCall target Tokens.IdleCDOTranche._constructor) := by
  intro s v t hi h
  have hn : s.thisAddress ≠ target := by rw [hi.1]; exact htarget.symm
  obtain ⟨ht, hm, hk⟩ := constructor_hop hn h
  refine ⟨ht, ht.trans hi.1, ?_⟩
  by_cases he : tranche = target
  · subst target; simpa [hi.1] using hm
  · unfold Minter
    rw [hk tranche (by rw [hi.1]; exact htr) he]
    exact hi.2

/-- A uniform address-word frame supplies the CDO root minter frame. -/
theorem root_uniform {α : Type} (tranche cdo : Address) (htr : tranche ≠ cdo)
    (p : Contract α)
    (hp : ∀ values, Hoare (InitializationAddressFrame.valueFrm 5 values) p) :
    Hoare (rootFrm tranche cdo) p := by
  intro s v t hi h
  obtain ⟨ht, _, hk⟩ := InitializationAddressFrame.address_observations p hp h
  refine ⟨ht, ht.trans hi.1, ?_⟩
  unfold Minter
  rw [hk tranche.toNat (by
    rw [hi.1]; intro he; exact htr (Core.Address.toNat_injective _ _ he))]
  exact hi.2

/-- The self-call used by deferred creation retains the CDO root world. -/
theorem root_self {α : Type} (tranche cdo : Address) (p : Contract α)
    (hp : Hoare (rootFrm tranche cdo) p) :
    Hoare (rootFrm tranche cdo) (Contract.hopCall cdo p) := by
  intro s v t hi h
  simp only [Contract.hopCall, if_pos hi.1] at h
  obtain ⟨q, hb, rfl⟩ := selfCall_success.mp h
  have he : (rootFrm tranche cdo).I
      { s with sender := s.thisAddress, msgValue := 0, returndata := [] } := hi
  obtain ⟨_, hq⟩ := hp _ _ _ he hb
  exact ⟨rfl, hi.1, hq.2⟩

theorem root_deploy_link (tranche cdo aa bb : Address)
    (htr : tranche ≠ cdo) (haa : aa ≠ cdo) (hbb : bb ≠ cdo) (args : List Uint256) :
    Hoare (rootFrm tranche cdo) (Links.deployTrancheLink aa bb args) := by
  cases args with
  | nil => intro s v t hi h; cases h
  | cons kind rest =>
    cases rest with
    | cons _ _ => intro s v t hi h; cases h
    | nil =>
      simp only [Links.deployTrancheLink]
      apply Hoare.ite'
      · apply Hoare.bind' (root_constructor tranche cdo aa htr haa)
        intro _; exact Hoare.pure' _
      · apply Hoare.ite'
        · apply Hoare.bind' (root_constructor tranche cdo bb htr hbb)
          intro _; exact Hoare.pure' _
        · intro s v t hi h; cases h

theorem root_links_hop (tranche cdo strategy token aa bb : Address) (decimals : Uint256)
    (htr : tranche ≠ cdo) (haa : aa ≠ cdo) (hbb : bb ≠ cdo)
    (name : String) (target : Address) (body : List Uint256 → Contract (List Uint256))
    (hl : Links.initializationLinks cdo strategy token aa bb decimals name target = some body)
    (args : List Uint256) : Hoare (rootFrm tranche cdo) (Contract.hopCall target (body args)) := by
  simp only [Links.initializationLinks] at hl
  repeat' split at hl
  all_goals first
    | (cases hl; done)
    | (injection hl with hb; subst body; first
        | exact root_uniform tranche cdo htr _ (fun _ =>
            InitializationAddressFrame.profile_hop _ _ (Hoare.pure' _))
        | exact root_uniform tranche cdo htr _ (fun _ =>
            InitializationAddressFrame.profile_hop _ _ (InitializationAddressFrame.profile_wordField _ _))
        | exact root_uniform tranche cdo htr _ (fun _ =>
            InitializationAddressFrame.profile_hop _ _ (InitializationAddressFrame.profile_twoAddrAdapter _
              InitializationAddressFrame.profile_allowance _))
        | exact root_uniform tranche cdo htr _ (fun _ =>
            InitializationAddressFrame.profile_hop _ _ (InitializationAddressFrame.profile_twoAddrAdapter _
              InitializationAddressFrame.profile_strategy_allowance _))
        | exact root_uniform tranche cdo htr _ (fun _ =>
            InitializationAddressFrame.profile_hop _ _ (InitializationAddressFrame.profile_adapter _
              InitializationAddressFrame.profile_approve _))
        | exact root_uniform tranche cdo htr _ (fun _ =>
            InitializationAddressFrame.profile_hop _ _ (InitializationAddressFrame.profile_adapter _
              InitializationAddressFrame.profile_strategy_approve _))
        | (have he : target = cdo := by assumption
           subst target
           exact root_self tranche cdo _ (root_deploy_link tranche cdo aa bb htr haa hbb args)))

theorem root_transition (tranche cdo strategy token aa bb : Address) (decimals : Uint256)
    (htr : tranche ≠ cdo) (haa : aa ≠ cdo) (hbb : bb ≠ cdo)
    (site : Compiler.CompilationModel.DenoteExternalCalls.CallSite) (s : ContractState)
    (hi : (rootFrm tranche cdo).I s) :
    let t := (Links.initializationCtx cdo strategy token aa bb decimals).adversary.stateTransition site s
    t.thisAddress = s.thisAddress ∧ (rootFrm tranche cdo).I t := by
  simp only [Links.initializationCtx, ExecutableCallContext.withLinks_adversary,
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.withLinks]
  split
  · rename_i body hk hl
    split
    · rename_i words q hq
      exact root_links_hop tranche cdo strategy token aa bb decimals htr haa hbb _ _ _ hl _ _ _ _ hi hq
    · exact ⟨rfl, hi⟩
  · exact ⟨rfl, hi⟩

theorem root_external {α : Type} [ExternalResult α]
    (tranche cdo strategy token aa bb : Address) (decimals : Uint256)
    (htr : tranche ≠ cdo) (haa : aa ≠ cdo) (hbb : bb ≠ cdo)
    (name : String) (target : Address) (args : List Uint256) (arity sid : Nat) :
    Hoare (rootFrm tranche cdo) (externalCallContractWordsTo (α := α) name target args
      (Links.initializationCtx cdo strategy token aa bb decimals).adversary arity sid) := by
  intro s v t hi h
  unfold externalCallContractWordsTo at h
  simp only [Contract.run, commonExternalCall_apply] at h
  split at h
  · rename_i rd post heq
    split at h
    · cases h
      simp only [ContractResult.success.injEq] at heq
      obtain ⟨hres, rfl⟩ := heq
      change ((Compiler.CompilationModel.DenoteExternalCalls.denoteCall
        (Links.initializationCtx cdo strategy token aa bb decimals).adversary
        (linkedCallSite name args arity .call target.toNat 0 [] sid)
        { world := s, gasRemaining := 0 }).state.world).thisAddress = s.thisAddress ∧
        (rootFrm tranche cdo).I ((Compiler.CompilationModel.DenoteExternalCalls.denoteCall
        (Links.initializationCtx cdo strategy token aa bb decimals).adversary
        (linkedCallSite name args arity .call target.toNat 0 [] sid)
        { world := s, gasRemaining := 0 }).state.world)
      rw [Compiler.CompilationModel.DenoteExternalCalls.denoteCall_call_success_world _ _ _ _ rfl hres]
      exact root_transition tranche cdo strategy token aa bb decimals htr haa hbb _ _ hi
    · cases h
  · cases h
  · cases h
  · cases h

theorem root_deployTranche (tranche cdo strategy token aa bb : Address) (decimals : Uint256)
    (htr : tranche ≠ cdo) (haa : aa ≠ cdo) (hbb : bb ≠ cdo)
    (target : Address) (kind : Uint256) :
    Hoare (rootFrm tranche cdo) (Cdo.IdleCDOEpochVariant._deployTranche
      (Links.initializationCtx cdo strategy token aa bb decimals) target kind) := by
  simp only [Cdo.IdleCDOEpochVariant._deployTranche]
  apply Hoare.bind' (root_external tranche cdo strategy token aa bb decimals htr haa hbb _ _ _ _ _)
  intro _; exact Hoare.pure' _

/-- Successful generated creation establishes the selected tranche's minter
without a pre-existing minter hypothesis. -/
theorem deploy_link_minter (cdo aa bb : Address) (kind : Uint256)
    (hk : kind = 0 ∨ kind = 1) (haa : aa ≠ cdo) (hbb : bb ≠ cdo)
    {s t : ContractState} {words : List Uint256} (hthis : s.thisAddress = cdo)
    (h : Links.deployTrancheLink aa bb [kind] s = .success words t) :
    Minter (if kind = 0 then aa else bb) cdo t := by
  rcases hk with rfl | rfl
  · simp only [Links.deployTrancheLink, if_pos rfl] at h ⊢
    obtain ⟨_, q, hc, hr⟩ := bind_success.mp h
    obtain ⟨_, rfl⟩ := pure_success.mp hr
    have hm := (constructor_hop (by rw [hthis]; exact haa.symm) hc).2.1
    simpa [hthis] using hm
  · have h10 : (1 : Uint256) ≠ 0 := by decide +kernel
    simp only [Links.deployTrancheLink, if_neg h10, if_pos rfl] at h ⊢
    obtain ⟨_, q, hc, hr⟩ := bind_success.mp h
    obtain ⟨_, rfl⟩ := pure_success.mp hr
    have hm := (constructor_hop (by rw [hthis]; exact hbb.symm) hc).2.1
    simpa [hthis] using hm

theorem deploy_hop_minter (cdo aa bb : Address) (kind : Uint256)
    (hk : kind = 0 ∨ kind = 1) (haa : aa ≠ cdo) (hbb : bb ≠ cdo)
    {s t : ContractState} {words : List Uint256} (hthis : s.thisAddress = cdo)
    (h : Contract.hopCall cdo (Links.deployTrancheLink aa bb [kind]) s = .success words t) :
    Minter (if kind = 0 then aa else bb) cdo t := by
  simp only [Contract.hopCall, if_pos hthis] at h
  obtain ⟨q, hb, rfl⟩ := selfCall_success.mp h
  have hm := deploy_link_minter cdo aa bb kind hk haa hbb
    (s := { s with sender := s.thisAddress, msgValue := 0, returndata := [] })
    (t := q) hthis hb
  exact hm

theorem deploy_callback_minter {α : Type} {inst : ExternalResult α}
    (cdo strategy token aa bb : Address) (decimals kind : Uint256)
    (hk : kind = 0 ∨ kind = 1) (haa : aa ≠ cdo) (hbb : bb ≠ cdo) (sid : Nat)
    {s t : ContractState} {v : α} (hthis : s.thisAddress = cdo)
    (h : @externalCallContractWordsTo α inst "ITrancheDeployment.deploy" cdo [kind]
      (Links.initializationCtx cdo strategy token aa bb decimals).adversary 1 sid s = .success v t) :
    Minter (if kind = 0 then aa else bb) cdo t := by
  obtain ⟨post, hhop⟩ := InitializationWiring.hop_total (Links.deployTrancheLink aa bb [kind])
    [addressToWord (if kind = 0 then aa else bb)]
    (InitializationWiring.deploy_link_succeeds aa bb kind hk) cdo s
  have hm := deploy_hop_minter cdo aa bb kind hk haa hbb hthis hhop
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
  exact hm

/-- Minter establishment for the actual generated creation helper. -/
theorem deployTranche_minter (cdo strategy token aa bb : Address) (decimals kind : Uint256)
    (hk : kind = 0 ∨ kind = 1) (haa : aa ≠ cdo) (hbb : bb ≠ cdo)
    {target : Address} {s t : ContractState} {v : Address}
    (htarget : target = cdo) (hthis : s.thisAddress = cdo)
    (h : Cdo.IdleCDOEpochVariant._deployTranche
      (Links.initializationCtx cdo strategy token aa bb decimals) target kind s = .success v t) :
    Minter (if kind = 0 then aa else bb) cdo t := by
  subst target
  unfold Cdo.IdleCDOEpochVariant._deployTranche at h
  obtain ⟨ret, q, hs, hr⟩ := bindM_success.mp h
  obtain ⟨rfl, rfl⟩ := pure_success.mp hr
  exact deploy_callback_minter cdo strategy token aa bb decimals kind hk haa hbb _ hthis hs

/-- Success-oriented elimination: infer the executed state before solving
the root hypotheses. -/
theorem root_success {α : Type} (tranche cdo : Address) (p : Contract α)
    (hp : Hoare (rootFrm tranche cdo) p) {s t : ContractState} {v : α}
    (h : p s = .success v t) (hthis : s.thisAddress = cdo) (hm : Minter tranche cdo s) :
    t.thisAddress = s.thisAddress ∧ Minter tranche cdo t := by
  have ho := hp s v t ⟨hthis, hm⟩ h
  exact ⟨ho.1, ho.2.2⟩

/-- Infer the generated ABI decoder from the executed callback before
instantiating its frame; generated private decoders remain authoritative. -/
theorem external_success {α : Type} {inst : ExternalResult α}
    (tranche cdo strategy token aa bb : Address) (decimals : Uint256)
    (htr : tranche ≠ cdo) (haa : aa ≠ cdo) (hbb : bb ≠ cdo)
    (name : String) (target : Address) (args : List Uint256) (arity sid : Nat)
    {s t : ContractState} {v : α}
    (h : @externalCallContractWordsTo α inst name target args
      (Links.initializationCtx cdo strategy token aa bb decimals).adversary arity sid s = .success v t)
    (hthis : s.thisAddress = cdo) (hm : Minter tranche cdo s) :
    t.thisAddress = s.thisAddress ∧ Minter tranche cdo t := by
  have ho := @root_external α inst tranche cdo strategy token aa bb decimals
    htr haa hbb name target args arity sid s v t ⟨hthis, hm⟩ h
  exact ⟨ho.1, ho.2.2⟩

/-- Observing the CDO after its transaction preserves parked tranche minters. -/
theorem minter_observe (tranche cdo owner : Address) (snap q : ContractState)
    (htr : tranche ≠ cdo) (hto : tranche ≠ owner) (hm : Minter tranche cdo q) :
    Minter tranche cdo ((snap.exitHop q snap.thisAddress cdo).enterHop owner cdo) := by
  have htn : tranche.toNat ≠ cdo.toNat := by
    intro he; exact htr (Core.Address.toNat_injective _ _ he)
  have hon : tranche.toNat ≠ owner.toNat := by
    intro he; exact hto (Core.Address.toNat_injective _ _ he)
  simpa only [Minter, ContractState.exitHop, ContractState.enterHop,
    ContractState.switchSlotWorld, ContractState.withStorageWords,
    StorageKey.isPlainNonSlot, beq_iff_eq, htn, hon, Bool.false_and,
    Bool.and_true, Bool.false_eq_true, ↓reduceIte] using hm

theorem creation_success (cdo strategy token aa bb : Address) (decimals kind : Uint256)
    (hk : kind = 0 ∨ kind = 1) (haa : aa ≠ cdo) (hbb : bb ≠ cdo)
    {target : Address} {s t : ContractState} {v : Address}
    (h : Cdo.IdleCDOEpochVariant._deployTranche
      (Links.initializationCtx cdo strategy token aa bb decimals) target kind s = .success v t)
    (htarget : target = cdo) (hthis : s.thisAddress = cdo) :
    Minter (if kind = 0 then aa else bb) cdo t :=
  deployTranche_minter cdo strategy token aa bb decimals kind hk haa hbb htarget hthis h

-- Preserve the generated helper as a leaf in the enclosing bind chain.
attribute [local irreducible] Cdo.IdleCDOEpochVariant._deployTranche

open Lean Meta Elab Tactic in
/-- Select a generated call summary by its syntactic head, before elaborating
its state hypotheses. This avoids reducing a linked call to match a primitive. -/
elab "minter_head " h:ident suffix:str : tactic => withMainContext do
  let fid ← getFVarId h
  let ty ← instantiateMVars (← fid.getType)
  let some (_, lhs, _) := ty.eq? | throwError "expected a success equation"
  let some head := lhs.getAppFn.constName? | throwError "expected a call head"
  unless head.toString.endsWith suffix.getString do throwError "different call head"

set_option hygiene false in
macro "initialize_minter_observation" kind:num : tactic => `(tactic| (
  simp only [Cdo.IdleCDOEpochVariant.«initialize», Cdo.IdleCDOEpochVariant._additionalInit,
    Cdo.IdleCDOEpochVariant._transferOwnership, Cdo.IdleCDOEpochVariant.transferOwnership,
    Cdo.IdleCDOEpochVariant._checkIs0, Cdo.IdleCDOEpochVariant._checkAmountTooHigh,
    Cdo.IdleCDOEpochVariant._allowUnlimitedSpend,
    Cdo.IdleCDOEpochVariant._getStrategyApr, Cdo.IdleCDOEpochVariant._strategyGetApr,
    Cdo.IdleCDOEpochVariant._initStrategySetAprsWithBuffer, ↓reduceIte, bind_assoc_c] at h
  repeat' first
    | (minter_head hs "addPanic"; obtain ⟨_, rfl⟩ := addU_success.mp hs; clear hs)
    | (minter_head hs "subPanic"; obtain ⟨_, rfl⟩ := subU_success.mp hs; clear hs)
    | (minter_head hs "mulPanic"; obtain ⟨_, rfl⟩ := mulU_success.mp hs; clear hs)
    | (minter_head hs "divPanic"; obtain ⟨_, rfl⟩ := divU_success.mp hs; clear hs)
    | (minter_head hs "Pure.pure"; with_reducible (have hp := pure_success.mp hs; clear hs; obtain ⟨hpv, hps⟩ := hp; (try subst hpv); (try subst hps)))
    | (minter_head hs "_deployTranche"; have hm := creation_success cdo strategy token aa bb decimals $kind
         (by first | exact Or.inl rfl | exact Or.inr rfl) haa hbb hs
         (by first | assumption | simpa only [ContractState.writeSlot, ContractState.writeAddrSlot,
           ContractState.withStorageWords] using hthis)
         (by first | assumption | simpa only [ContractState.writeSlot, ContractState.writeAddrSlot,
           ContractState.withStorageWords] using hthis)
       obtain ⟨hcallThis, _, _⟩ := InitializationAddressFrame.address_observations
         (fieldIndex := 0) _ (InitializationWiring.profile_deployTranche 0 (by decide)
           cdo strategy token aa bb decimals _ _) hs
       have hthis := hcallThis.trans hthis
       clear hs
       simp only [show (1 : Uint256) ≠ 0 from by decide +kernel, ↓reduceIte] at hm)
    | (minter_head hs "_deployTranche"; guard_hyp hm : _; obtain ⟨hcallThis, hm⟩ := root_success tranche cdo _
         (root_deployTranche tranche cdo strategy token aa bb decimals htr haa hbb _ _) hs
         (by first | assumption | simpa only [ContractState.writeSlot, ContractState.writeAddrSlot,
           ContractState.withStorageWords] using hthis)
         (by exact hm)
       have hthis := hcallThis.trans hthis
       clear hs)
    | (minter_head hs "_deployTranche"; obtain ⟨hcallThis, _, _⟩ := InitializationAddressFrame.address_observations
         (fieldIndex := 0) _ (InitializationWiring.profile_deployTranche 0 (by decide)
           cdo strategy token aa bb decimals _ _) hs
       have hthis := hcallThis.trans hthis
       clear hs)
    | (guard_hyp hs : _; rw [InitializationWiring.strategyToken_view] at hs
       simp only [ContractResult.success.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs)
    | (minter_head hs "externalCallContractWordsTo"; guard_hyp hm : _;
       obtain ⟨hcallThis, hm⟩ := external_success
         tranche cdo strategy token aa bb decimals htr haa hbb _ _ _ _ _ hs hthis hm
       have hthis := hcallThis.trans hthis
       clear hs)
    | (minter_head hs "externalCallContractWordsTo"; obtain ⟨hcallThis, _, _⟩ := InitializationAddressFrame.external_address_observations
         (fieldIndex := 0) cdo strategy token aa bb decimals _ _ _ _ _ (by decide) hs
       have hthis := hcallThis.trans hthis
       clear hs)
    | (guard_hyp hs : _; obtain ⟨_, _, rfl⟩ := staticCall_frame _ _ _ _ _ _ _ _ _ hs; clear hs)
    | (minter_head hs "hopCallView"; guard_hyp hm : _; obtain ⟨hcallThis, hm⟩ := root_success tranche cdo _
         (root_uniform tranche cdo htr _ (fun _ => InitializationAddressFrame.profile_view _ _)) hs
         (by first | assumption | simpa only [ContractState.writeSlot, ContractState.writeAddrSlot,
           ContractState.withStorageWords] using hthis)
         (by exact hm)
       have hthis := hcallThis.trans hthis
       clear hs)
    | (minter_head hs "hopCall"; guard_hyp hm : _; obtain ⟨hcallThis, hm⟩ := root_success tranche cdo _
         (root_uniform tranche cdo htr _ (fun _ => InitializationAddressFrame.profile_hop _ _
           (InitializationAddressFrame.profile_setAprs _ _ _ _))) hs
         (by first | assumption | simpa only [ContractState.writeSlot, ContractState.writeAddrSlot,
           ContractState.withStorageWords] using hthis)
         (by exact hm)
       have hthis := hcallThis.trans hthis
       clear hs)
    | (minter_head hs "hopCallView"; obtain ⟨hcallThis, _, _⟩ := InitializationAddressFrame.address_observations
         (fieldIndex := 0) _ (fun _ => InitializationAddressFrame.profile_view _ _) hs
       have hthis := hcallThis.trans hthis
       clear hs)
    | (guard_hyp hs : _; obtain ⟨rfl, rfl⟩ := pure_success.mp hs)
    | vprim! hs
    | (guard_hyp hs : _; have hroot := hthis; split at hs; first
         | (guard_hyp hs : _; obtain ⟨rfl, rfl⟩ := pure_success.mp hs) | vprim! hs)
    | (rw [bindM_success] at h; obtain ⟨_, _, hs, h⟩ := h)
    | (guard_hyp hs : _; split at hs; vprim hs)
    | (split at h)
    | (vprim! h)
  try vfinish
  all_goals exact hm
))

/-- The generated CDO initializer installs its own address as the AA minter. -/
theorem initialize_aa_minter (cdo strategy token aa bb : Address) (decimals : Uint256)
    (limit : Uint256) (fund owner : Address) (split : Uint256)
    (haa : aa ≠ cdo) (hbb : bb ≠ cdo)
    {s t : ContractState} {v : Unit} (hthis : s.thisAddress = cdo)
    (h : Cdo.IdleCDOEpochVariant.«initialize»
      (Links.initializationCtx cdo strategy token aa bb decimals)
      limit token fund owner zeroAddress strategy split s = .success v t) :
    Minter aa cdo t := by
  let tranche := aa
  have htr : tranche ≠ cdo := haa
  initialize_minter_observation 0

/-- The generated CDO initializer installs its own address as the BB minter. -/
theorem initialize_bb_minter (cdo strategy token aa bb : Address) (decimals : Uint256)
    (limit : Uint256) (fund owner : Address) (split : Uint256)
    (haa : aa ≠ cdo) (hbb : bb ≠ cdo)
    {s t : ContractState} {v : Unit} (hthis : s.thisAddress = cdo)
    (h : Cdo.IdleCDOEpochVariant.«initialize»
      (Links.initializationCtx cdo strategy token aa bb decimals)
      limit token fund owner zeroAddress strategy split s = .success v t) :
    Minter bb cdo t := by
  let tranche := bb
  have htr : tranche ≠ cdo := hbb
  initialize_minter_observation 1

end ParetoCreditVault.Audit.Verity.Source.InitializationMinterFrame
