import ParetoCreditVault.Audit.Verity.Source.InvInterface
import ParetoCreditVault.Audit.Verity.Source.Recovery1Full

/-! RECOVERY-1 track. Boundary projections are distinguished from generated
transition proofs. The frozen PendingLedger is guarded by nondefault and
does not assert the APR0-interest-inclusive ledger at a default boundary. -/
namespace ParetoCreditVault.Audit.Verity.Source.G3Recovery
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source
open Invariant InvInterface Strategy Steps
open scoped BigOperators

def strategyView (s : ContractState) : ContractState :=
  s.enterHop s.thisAddress (strategyOf s)

/-- Full address domain; each term is the generated epoch-claim calculator,
including any applicable APR0 principal and historical rate interest. -/
def normalClaimSum (s : ContractState) : Nat :=
  ∑ u : Fin (2 ^ 160),
    (epochClaimBasis (strategyView s) (Core.Address.ofNat u.val)
      ((strategyView s).readSlot 216)).val

/-- A-RECOVERY-DEFAULT-LEDGER: a default-boundary ledger, not derivable by
applying the nondefault guard of frozen InvFacts.pending_ledger. Establishment
through the complete default-catching stop is a separate remaining obligation. -/
def DefaultReceiptLedger (s : ContractState) : Prop :=
  (s.storageWords (.contractSlot (strategyOf s).toNat 211)).val = normalClaimSum s

/-- This is a boundary consequence, not a preservation theorem. -/
theorem open_nondefault_ledger {s : ContractState} (hi : InvFacts s)
    (hopen : s.readSlot Cdo.IdleCDOEpochVariant.epochEndDate.slot ≠ 0)
    (hdefault : s.readSlot Cdo.IdleCDOEpochVariant.defaulted.slot = 0) :
    (s.storageWords (.contractSlot (strategyOf s).toNat 211)).val =
      normalEpochBucket s (s.storageWords (.contractSlot (strategyOf s).toNat 216)) +
        openAPR0Sum s :=
  hi.pending_ledger hopen hdefault

/-- Instant receipt equality is valid in both phases on the frozen interface. -/
theorem instant_ledger {s : ContractState} (hi : InvFacts s) (e : Uint256) :
    (s.storageWords (.scoped (strategyOf s).toNat (.mapUint 229 e))).val =
      ∑ u : Fin (2 ^ 160), (instantReceipt s (Core.Address.ofNat u.val) e).val :=
  hi.instant_bucket e

end ParetoCreditVault.Audit.Verity.Source.G3Recovery
