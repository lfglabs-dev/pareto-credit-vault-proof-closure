import ParetoCreditVault.Audit.Verity.Source.Cdo.IdleCDOEpochVariant
import ParetoCreditVault.Audit.Verity.Source.StepsStrategy

/-!
CDO-level frame (`cdoFrm`) for the generated `IdleCDOEpochVariant` bodies:
which CDO scalar slots a stretch of code keeps, together with the deployment
wiring the hops need (strategy / underlying addresses, the strategy's token
fields, programmable-borrower flag).

`cdoFrm strat tok keep`:
* invariant `I`: the CDO's `strategy` (212) and `token` (207) address slots
  hold `strat` / `tok`; the CDO, the strategy and the underlying are three
  distinct addresses; the strategy's own `token` / `underlyingToken` fields
  are not the CDO (`StratWired`); `isProgrammableBorrower` (240) is `0`
  (programmable-borrower vaults are out of scope, client answer 4);
* preorder `R`: every CDO scalar slot in `keep` (and slot 240), every CDO
  address slot, the executing address and the strategy's two token fields are
  unchanged.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ParetoCreditVault.Audit.Verity.Source.StepsCdo

open _root_.Verity
open ParetoCreditVault.Audit.Common.Exec
open ParetoCreditVault.Audit.Verity.Source
open ParetoCreditVault.Audit.Verity.Source.StepsStrategy
open ParetoCreditVault.Audit.Verity.Source.Cdo
open ParetoCreditVault.Audit.Verity.Source.Strategy

abbrev pbSlot : Nat := IdleCDOEpochVariant.isProgrammableBorrower.slot
abbrev strategySlot : Nat := IdleCDOEpochVariant.strategy.slot
abbrev tokenSlot : Nat := IdleCDOEpochVariant.token.slot

/-- The strategy's two token address fields as parked in state `s`. -/
def stratTok (s : ContractState) (strat : Address) (n : Nat) : Address :=
  wordToAddress (s.storageWords (.scoped strat.toNat (.addr n)))

structure CdoInv (strat tok : Address) (s : ContractState) : Prop where
  strat_eq : s.readAddrSlot strategySlot = strat
  tok_eq : s.readAddrSlot tokenSlot = tok
  this_ne_strat : s.thisAddress ≠ strat
  this_ne_tok : s.thisAddress ≠ tok
  tok_ne_strat : tok ≠ strat
  wired : StratWired s strat
  pb0 : s.readSlot pbSlot = 0

structure CdoRel (strat : Address) (keep : Nat → Prop) (s t : ContractState) : Prop where
  keep_eq : ∀ n, keep n ∨ n = pbSlot → t.readSlot n = s.readSlot n
  addr_eq : ∀ n, t.readAddrSlot n = s.readAddrSlot n
  this_eq : t.thisAddress = s.thisAddress
  tok1 : stratTok t strat IdleCreditVault.token.slot = stratTok s strat IdleCreditVault.token.slot
  tok2 : stratTok t strat IdleCreditVault.underlyingToken.slot =
    stratTok s strat IdleCreditVault.underlyingToken.slot

def cdoFrm (strat tok : Address) (keep : Nat → Prop) : Frm where
  R := CdoRel strat keep
  I := CdoInv strat tok
  refl := fun _ => ⟨fun _ _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩
  trans := fun h1 h2 => ⟨fun n hn => (h2.keep_eq n hn).trans (h1.keep_eq n hn),
    fun n => (h2.addr_eq n).trans (h1.addr_eq n), h2.this_eq.trans h1.this_eq,
    h2.tok1.trans h1.tok1, h2.tok2.trans h1.tok2⟩

/-- `R` plus the old invariant give the new invariant. -/
theorem inv_of_rel {strat tok : Address} {keep : Nat → Prop} {s t : ContractState}
    (hI : CdoInv strat tok s) (hR : CdoRel strat keep s t) : CdoInv strat tok t where
  strat_eq := by rw [hR.addr_eq]; exact hI.strat_eq
  tok_eq := by rw [hR.addr_eq]; exact hI.tok_eq
  this_ne_strat := by rw [hR.this_eq]; exact hI.this_ne_strat
  this_ne_tok := by rw [hR.this_eq]; exact hI.this_ne_tok
  tok_ne_strat := hI.tok_ne_strat
  wired := by
    unfold StratWired
    have h1 := hR.tok1; have h2 := hR.tok2
    unfold stratTok at h1 h2
    rw [h1, h2, hR.this_eq]; exact hI.wired
  pb0 := by rw [hR.keep_eq _ (Or.inr rfl)]; exact hI.pb0

/-- Build a frame step from a relation. -/
theorem step_of_rel {strat tok : Address} {keep : Nat → Prop} {s t : ContractState}
    (hI : (cdoFrm strat tok keep).I s) (hR : CdoRel strat keep s t) :
    (cdoFrm strat tok keep).R s t ∧ (cdoFrm strat tok keep).I t :=
  ⟨hR, inv_of_rel hI hR⟩

theorem cdo_storage_eq {strat tok : Address} {keep : Nat → Prop} {s t : ContractState}
    (hI : (cdoFrm strat tok keep).I s) (hw : t.storageWords = s.storageWords)
    (ht : t.thisAddress = s.thisAddress) :
    (cdoFrm strat tok keep).R s t ∧ (cdoFrm strat tok keep).I t :=
  step_of_rel hI ⟨fun n _ => by show t.storageWords _ = _; rw [hw]; rfl,
    fun n => by show wordToAddress _ = wordToAddress _; rw [hw],
    ht, by unfold stratTok; rw [hw], by unfold stratTok; rw [hw]⟩

theorem cdo_writeSlot {strat tok : Address} {keep : Nat → Prop} (n : Nat) (v : Uint256)
    (hn : ¬ keep n) (hpb : n ≠ pbSlot) :
    ∀ s, (cdoFrm strat tok keep).I s → (cdoFrm strat tok keep).R s (s.writeSlot n v) ∧
      (cdoFrm strat tok keep).I (s.writeSlot n v) := by
  intro s hI
  refine step_of_rel hI ⟨fun m hm => ?_, fun m => readAddrSlot_writeSlot s n m v, rfl, ?_, ?_⟩
  · have : m ≠ n := by rintro rfl; rcases hm with hm | hm; exact hn hm; exact hpb hm
    exact ContractState.readSlot_writeSlot_other s this v
  · simp [stratTok, ContractState.writeSlot]
  · simp [stratTok, ContractState.writeSlot]

theorem cdo_withEvent {strat tok : Address} {keep : Nat → Prop} :
    ∀ s e, (cdoFrm strat tok keep).I s → (cdoFrm strat tok keep).R s (withEvent s e) ∧
      (cdoFrm strat tok keep).I (withEvent s e) :=
  fun s e hI => cdo_storage_eq hI rfl rfl

theorem cdo_withCallsRd {strat tok : Address} {keep : Nat → Prop} :
    ∀ s c r, (cdoFrm strat tok keep).I s → (cdoFrm strat tok keep).R s (withCallsRd s c r) ∧
      (cdoFrm strat tok keep).I (withCallsRd s c r) :=
  fun s c r hI => cdo_storage_eq hI rfl rfl

theorem cdo_viewRet {strat tok : Address} {keep : Nat → Prop} :
    ∀ s t, (cdoFrm strat tok keep).I s → (cdoFrm strat tok keep).R s (viewRet s t) ∧
      (cdoFrm strat tok keep).I (viewRet s t) :=
  fun s t hI => cdo_storage_eq hI rfl rfl

/-- Mutable hop from the CDO into the strategy. -/
theorem cdo_hop_strategy {strat tok : Address} {keep : Nat → Prop} {α : Type} {body : Contract α}
    (hb : ∀ x, Hoare (stratFrm x) body) :
    Hoare (cdoFrm strat tok keep) (Contract.hopCall strat body) := by
  intro s v r hI h
  have hne := hI.this_ne_strat
  obtain ⟨hp, hth, -⟩ := cdo_hop_restores (hb s.thisAddress) hne hI.wired h
  obtain ⟨t, ht, rfl⟩ := (hopCall_success hne).mp h
  have hI' : (stratFrm s.thisAddress).I (s.enterHop s.thisAddress strat) :=
    ⟨fun e => hne (Verity.Core.Address.toNat_injective _ _ e).symm, hI.wired.1, hI.wired.2⟩
  obtain ⟨⟨-, -, ht1, ht2⟩, -⟩ := hb s.thisAddress _ _ _ hI' ht
  refine step_of_rel hI ⟨fun n _ => hp (.slot n) trivial, fun n => ?_, hth, ?_, ?_⟩
  · show wordToAddress _ = wordToAddress _
    rw [hp (.addr n) rfl]
  · have e := ht1
    rw [enterHop_readAddrSlot] at e
    unfold stratTok
    rw [← e]
    simp [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot, ContractState.readAddrSlot, ContractState.storageAddr]
  · have e := ht2
    rw [enterHop_readAddrSlot] at e
    unfold stratTok
    rw [← e]
    simp [ContractState.exitHop, ContractState.switchSlotWorld, ContractState.withStorageWords,
      StorageKey.isPlainNonSlot, ContractState.readAddrSlot, ContractState.storageAddr]

/-- Mutable hop from the CDO into the underlying ERC-20 (any `mapFrm` body). -/
theorem cdo_hop_token {strat tok a : Address} {keep : Nat → Prop} {α : Type} {body : Contract α}
    (hb : Hoare mapFrm body) (ha : ∃ s, (cdoFrm strat tok keep).I s ∧ a = s.readAddrSlot tokenSlot) :
    Hoare (cdoFrm strat tok keep) (Contract.hopCall a body) := by
  obtain ⟨s0, hI0, rfl⟩ := ha
  rw [hI0.tok_eq]
  intro s v r hI h
  have hne := hI.this_ne_tok
  obtain ⟨t, ht, rfl⟩ := (hopCall_success hne).mp h
  obtain ⟨hm, -⟩ := hb _ _ _ trivial ht
  have hp := hopCall_plain (A := fun c => c ≠ s.thisAddress.toNat) (callee := tok)
    (fun h => h rfl) (mapOnly_keyAgree hm)
  have hk : KeyAgree (fun c => c ≠ strat.toNat) s (s.exitHop t s.thisAddress tok) :=
    hopCall_keyAgree hne (fun e => hI.this_ne_strat (Verity.Core.Address.toNat_injective _ _ e))
      (fun e => hI.tok_ne_strat (Verity.Core.Address.toNat_injective _ _ e)) ht (mapOnly_keyAgree hm) rfl
  refine step_of_rel hI ⟨fun n _ => hp (.slot n) trivial, fun n => ?_, rfl, ?_, ?_⟩
  · show wordToAddress _ = wordToAddress _
    rw [hp (.addr n) rfl]
  · unfold stratTok; rw [hk _ (by simp [Fixed])]
  · unfold stratTok; rw [hk _ (by simp [Fixed])]

/-- Reading `isProgrammableBorrower` under the scope invariant yields `0`. -/
theorem bind_pb0 {strat tok : Address} {keep : Nat → Prop} {β : Type} {k : Uint256 → Contract β}
    (hk : Hoare (cdoFrm strat tok keep) (k 0)) :
    Hoare (cdoFrm strat tok keep) (getStorage IdleCDOEpochVariant.isProgrammableBorrower >>= k) := by
  intro s v t hI h
  obtain ⟨a, s1, h1, h2⟩ := bindM_success.mp h
  obtain ⟨rfl, e⟩ := getStorage_inv h1
  subst s1
  have : s.readSlot IdleCDOEpochVariant.isProgrammableBorrower.slot = 0 := hI.pb0
  rw [this] at h2
  exact hk _ _ _ hI h2

theorem cdo_selfCall {strat tok : Address} {keep : Nat → Prop} {α : Type} {body : Contract α}
    (hb : Hoare (cdoFrm strat tok keep) body) :
    Hoare (cdoFrm strat tok keep) (Contract.selfCall body) := by
  refine Hoare.selfCall' hb ?_ ?_
  · intro s hI
    have hR : CdoRel strat keep s { s with sender := s.thisAddress, msgValue := 0, returndata := [] } :=
      ⟨fun _ _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩
    exact ⟨inv_of_rel hI hR, hR⟩
  · intro s t hI hR hIt
    have hR2 : CdoRel strat keep t
        { t with sender := s.sender, thisAddress := s.thisAddress, msgValue := s.msgValue } :=
      ⟨fun _ _ => rfl, fun _ => rfl, hR.this_eq.symm, rfl, rfl⟩
    exact ⟨(cdoFrm strat tok keep).trans hR hR2, inv_of_rel hIt hR2⟩

end ParetoCreditVault.Audit.Verity.Source.StepsCdo
