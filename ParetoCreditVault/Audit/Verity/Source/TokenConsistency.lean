import ParetoCreditVault.Audit.Verity.Source.Steps.Claims
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ParetoCreditVault.Audit.Verity.Source
open _root_.Verity
open scoped BigOperators

/-- Shared A-TOK-1 over the complete address domain, in Nat arithmetic. -/
structure TokenConsistency (s : ContractState) (token : Address)
    (balancesSlot supplySlot : Nat) : Prop where
  balances_le_supply :
    (∑ u : Fin (2 ^ 160),
      (s.storageWords (.scoped token.toNat
        (.map balancesSlot (Core.Address.ofNat u.val)))).val) ≤
      (s.storageWords (.contractSlot token.toNat supplySlot)).val
  supply_lt_word : (s.storageWords (.contractSlot token.toNat supplySlot)).val < 2 ^ 256

end ParetoCreditVault.Audit.Verity.Source
