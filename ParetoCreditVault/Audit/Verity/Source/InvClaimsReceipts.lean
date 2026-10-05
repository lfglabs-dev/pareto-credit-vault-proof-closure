import ParetoCreditVault.Audit.Verity.Source.InvClaimsCheckedBasis

namespace ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsReceipts
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Strategy Steps APR0Closure NormalRequestClosure InstantRequestClosure
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Epoch clearing removes exactly the normal and matching open-principal
shares from the receipt budget; interest and settled principal are excluded. -/
theorem clearedWords_receipt_delta {s m : ContractState} {user : Address}
    {epoch burn : Uint256} {clear : Bool}
    (hm : ∀ k, m.storageWords k = clearedWords s user epoch clear k)
    (hb : epochClaimBasis s user epoch ≠ 0)
    (hn : (epochReq s user epoch).val ≤ (s.readMap 209 user).val)
    (hburn : burn.val = (epochReq s user epoch).val +
      (if apr0InEpoch s user epoch then (apr0Principal s user).val else 0)) :
    activeReceiptBasis m user + burn.val = activeReceiptBasis s user := by
  have hsub : (EVM.Uint256.sub (s.readMap 209 user) (epochReq s user epoch)).val =
      (s.readMap 209 user).val - (epochReq s user epoch).val := Core.Uint256.subNoWrap hn
  unfold activeReceiptBasis
  simp only [ContractState.readMap,ContractState.storageMap,
    ContractState.readMapChain,ContractState.storageMapChain,hm]
  by_cases hr : epochReq s user epoch = 0
  all_goals by_cases hp : apr0InEpoch s user epoch
  all_goals
    simp [clearedWords,hb,hr,hp] at ⊢
    try simp only [hr,hp,if_true,if_false,Core.Uint256.val_zero] at hburn
    simp only [apr0Principal,apr0Word,ContractState.readMap,ContractState.storageMap,
      ContractState.readMapChain,ContractState.storageMapChain] at hn hsub hburn ⊢
    try simp only [EVM.Uint256.sub] at ⊢
    try rw [hsub]
    try simp only [hr,Core.Uint256.val_zero] at hburn
    try split_ifs at hburn ⊢
    all_goals omega

/-- Receipt backing and the CDO's empty receipt budget in active coordinates. -/
def ReceiptInv (s : ContractState) (cdo : Address) : Prop :=
  (∀ u, activeReceiptBasis s u ≤ (s.readMap 101 u).val) ∧ activeReceiptBasis s cdo = 0

theorem receiptInv_of_plainFrame {s t : ContractState} {cdo : Address}
    (hi : ReceiptInv s cdo)
    (hm : ∀ k, k.isPlainNonSlot = true → t.storageWords k = s.storageWords k) :
    ReceiptInv t cdo := by
  have hb (u : Address) : activeReceiptBasis t u = activeReceiptBasis s u := by
    unfold activeReceiptBasis
    simp only [ContractState.readMap,ContractState.storageMap,
      ContractState.readMapChain,ContractState.storageMapChain]
    rw [hm (.map 209 u) rfl,hm (.map 210 u) rfl,hm (.map 227 u) rfl,
      hm (.mapChain 219 [u.toNat] 0) rfl,hm (.mapChain 219 [u.toNat] 2) rfl]
  have hbal (u : Address) : t.readMap 101 u = s.readMap 101 u := hm _ rfl
  exact ⟨fun u => by rw [hb,hbal]; exact hi.1 u,by rw [hb]; exact hi.2⟩

theorem fundedPayment_preserves_receipts {s t : ContractState} {user cdo : Address} {amount : Uint256}
    (hp : FundedPayment s t user amount) (hi : ReceiptInv s cdo) : ReceiptInv t cdo := by
  rcases hp.1 with ⟨_,rfl⟩ | ⟨_,_,_,ht⟩
  · exact hi
  · exact receiptInv_of_plainFrame hi ht.hplain

theorem recoveryPayment_preserves_receipts {s t : ContractState} {user cdo : Address} {amount : Uint256}
    (hp : RecoveryPayment s t user amount) (hi : ReceiptInv s cdo) : ReceiptInv t cdo := by
  rcases hp.1 with ⟨_,rfl⟩ | ⟨_,ht⟩
  · exact hi
  · apply receiptInv_of_plainFrame hi
    intro k hk
    rw [ht.hplain k hk]
    have hn : k ≠ .slot 222 := by intro he; subst k; simp [StorageKey.isPlainNonSlot] at hk
    simp [ContractState.writeSlot,ContractState.withStorageWords,hn]

theorem defaultedWords_receipt_delta {s m : ContractState} {user : Address}
    (hm : ∀ k, m.storageWords k = defaultedBurnWords s user k)
    (hb : defaultedBasis s user ≠ 0)
    (hn : (epochReq s user (s.readSlot 224)).val ≤ (s.readMap 209 user).val)
    (hburn : (defaultedBurn s user).val = (epochReq s user (s.readSlot 224)).val +
      (if apr0InEpoch s user (s.readSlot 224) then (apr0Principal s user).val else 0)) :
    activeReceiptBasis m user + (defaultedBurn s user).val = activeReceiptBasis s user := by
  let c := s.withStorageWords (clearedWords s user (s.readSlot 224) true)
  have hc : ∀ k, c.storageWords k = clearedWords s user (s.readSlot 224) true k := fun _ => rfl
  have hd := clearedWords_receipt_delta hc hb hn hburn
  have he : activeReceiptBasis m user = activeReceiptBasis c user := by
    unfold activeReceiptBasis
    simp [ContractState.readMap,ContractState.storageMap,
      ContractState.readMapChain,ContractState.storageMapChain,hm,hc,defaultedBurnWords,hb]
  rw [he]; exact hd

/-- Successful generated defaulted claims preserve both receipt obligations. -/
theorem generated_defaulted_preserves_receipts {ctx : Contracts.ExecutableCallContext}
    {s t : ContractState} {user cdo : Address} {amount : Uint256}
    (hSU : s.thisAddress.toNat ≠ (s.readAddrSlot 204).toNat)
    (hi : ReceiptInv s cdo)
    (h : IdleCreditVault._claimDefaultedWithdrawRequest ctx user s = .success amount t) :
    ReceiptInv t cdo := by
  have hf := _claimDefaultedWithdrawRequest_success hSU h
  obtain ⟨_,m,hm,ha,hs,hp⟩ := hf
  apply recoveryPayment_preserves_receipts hp
  by_cases hb : defaultedBasis s user = 0
  · apply receiptInv_of_plainFrame hi
    intro k hk
    rw [hm]
    have hz : epochClaimBasis s user (s.readSlot 224) = 0 := hb
    simp [defaultedBurnWords,hb,clearedWords,hz,defaultedBasis]
  · have bounds := InvClaimsAccounting.defaulted_receipt_bounds hb h
    have hd := defaultedWords_receipt_delta hm hb bounds.1 bounds.2.1
    have hbal : (m.readMap 101 user).val + (defaultedBurn s user).val = (s.readMap 101 user).val := by
      have hsub := Core.Uint256.subNoWrap bounds.2.2
      have he : m.readMap 101 user = EVM.Uint256.sub (s.readMap 101 user) (defaultedBurn s user) := by
        simp [ContractState.readMap,ContractState.storageMap,hm,defaultedBurnWords,hb]
      have hsub' : (EVM.Uint256.sub (s.readMap 101 user) (defaultedBurn s user)).val =
          (s.readMap 101 user).val - (defaultedBurn s user).val := hsub
      rw [he,hsub']
      omega
    have hforeign (u : Address) (hu : u ≠ user) :
        activeReceiptBasis m u = activeReceiptBasis s u ∧ m.readMap 101 u = s.readMap 101 u := by
      have hn := natne hu
      simp [activeReceiptBasis,ContractState.readMap,ContractState.storageMap,
        ContractState.readMapChain,ContractState.storageMapChain,hm,
        defaultedBurnWords,clearedWords,hb,hu,hn]
    constructor
    · intro u
      by_cases hu : u = user
      · subst u; have hiu := hi.1 user; omega
      · rw [(hforeign u hu).1,(hforeign u hu).2]; exact hi.1 u
    · by_cases hu : cdo = user
      · subst cdo; have hz := hi.2; omega
      · rw [(hforeign cdo hu).1]; exact hi.2

/-- Post-default claims remove exactly the burned post-default receipt. -/
theorem postDefault_preserves_receipts {s t : ContractState}
    {user cdo : Address} {amount : Uint256}
    (hf : PostDefaultClaimPost s t user amount) (hi : ReceiptInv s cdo) : ReceiptInv t cdo := by
  rcases hf.2 with ⟨_,rfl⟩ | ⟨_,m,hm,ha,hs,hp⟩
  · exact hi
  · apply recoveryPayment_preserves_receipts hp
    have hdelta : activeReceiptBasis m user + (s.readMap 227 user).val = activeReceiptBasis s user := by
      simp [activeReceiptBasis,ContractState.readMap,ContractState.storageMap,
        ContractState.readMapChain,ContractState.storageMapChain,hm,postDefaultBurnWords]
      omega
    have hbound : (s.readMap 227 user).val ≤ (s.readMap 101 user).val := by
      have hu := hi.1 user
      unfold activeReceiptBasis at hu
      omega
    have hbal : (m.readMap 101 user).val + (s.readMap 227 user).val = (s.readMap 101 user).val := by
      have he : m.readMap 101 user = EVM.Uint256.sub (s.readMap 101 user) (s.readMap 227 user) := by
        simp [ContractState.readMap,ContractState.storageMap,hm,postDefaultBurnWords]
      have hn : (EVM.Uint256.sub (s.readMap 101 user) (s.readMap 227 user)).val =
        (s.readMap 101 user).val - (s.readMap 227 user).val := Core.Uint256.subNoWrap hbound
      rw [he,hn]; omega
    have hforeign (u : Address) (hu : u ≠ user) :
        activeReceiptBasis m u = activeReceiptBasis s u ∧ m.readMap 101 u = s.readMap 101 u := by
      simp [activeReceiptBasis,ContractState.readMap,ContractState.storageMap,
        ContractState.readMapChain,ContractState.storageMapChain,hm,postDefaultBurnWords,hu]
    constructor
    · intro u
      by_cases hu : u = user
      · subst u; have hu := hi.1 user; omega
      · rw [(hforeign u hu).1,(hforeign u hu).2]; exact hi.1 u
    · by_cases hu : cdo = user
      · subst cdo; have hz := hi.2; omega
      · rw [(hforeign cdo hu).1]; exact hi.2

end ParetoCreditVault.Audit.Verity.Source.Invariant.InvClaimsReceipts
