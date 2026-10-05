import ParetoCreditVault.Audit.Verity.Source.InvClaimsStampCE
import ParetoCreditVault.Audit.Verity.Source.InvariantClosureDeployment

namespace ParetoCreditVault.Audit.Verity.Source.Invariant
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source

/-- A live current-epoch APR0 principal has the matching withdrawal marker.
The equality is intentional: clearing an older claim resets its marker. -/
def StampCurrent (s : ContractState) : Prop := ∀ u : Address,
  s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 0)) ≠ 0 →
  s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 1)) =
    s.storageWords (.contractSlot (strategyOf s).toNat 216) →
  s.storageWords (.scoped (strategyOf s).toNat (.map 215 u)) =
    s.storageWords (.contractSlot (strategyOf s).toNat 216)

theorem stampCurrent_of_zero_principal {s : ContractState}
    (hz : ∀ u : Address,
      s.storageWords (.scoped (strategyOf s).toNat (.mapChain 219 [u.toNat] 0)) = 0) :
    StampCurrent s := by
  intro u hn _
  exact False.elim (hn (hz u))

/-- The old claim obstruction is excluded by the additional supporting clause.
This does not assert that every deployment trace satisfies the clause. -/
theorem InvClaimsStampCE.not_StampCurrent : ¬ StampCurrent InvClaimsStampCE.before := by
  intro hs
  have h := hs Steps.Witness.user (by decide +kernel) (by decide +kernel)
  have hn : InvClaimsStampCE.before.storageWords
      (.scoped (strategyOf InvClaimsStampCE.before).toNat (.map 215 Steps.Witness.user)) ≠
      InvClaimsStampCE.before.storageWords
        (.contractSlot (strategyOf InvClaimsStampCE.before).toNat 216) := by decide +kernel
  exact hn h

end ParetoCreditVault.Audit.Verity.Source.Invariant

namespace ParetoCreditVault.Audit.Verity.Source.Deployment
open _root_.Verity
open ParetoCreditVault.Audit.Verity.Source InitializationFrame

/-- Every successful generated fresh deployment establishes the stamp clause;
the complete address domain has zero APR0 principal. -/
theorem run_StampCurrent
    (cdo strategy token aa bb owner manager borrower fund : Address)
    (decimals apr limit split : Uint256) (name : String)
    {s t : ContractState} {v : Unit} (hfresh : Fresh s)
    (h : run (Links.initializationCtx cdo strategy token aa bb decimals)
      cdo strategy token owner manager borrower fund name apr limit split s = .success v t) :
    Invariant.StampCurrent (t.enterHop owner cdo) := by
  have hi : MapsZero s := ⟨fun k hk => hfresh _, fun c k hk => hfresh _⟩
  have hz := (run_maps cdo strategy token aa bb owner manager borrower fund
    decimals apr limit split name s v t hi h).2
  have ha := maps_enter t owner cdo hz
  exact Invariant.stampCurrent_of_zero_principal
    (fun u => ha.2 _ (.mapChain 219 [u.toNat] 0) rfl)

theorem Witness.after_StampCurrent : Invariant.StampCurrent Witness.after :=
  Invariant.stampCurrent_of_zero_principal
    (fun u => Witness.after_maps_zero.2 _ (.mapChain 219 [u.toNat] 0) rfl)

end ParetoCreditVault.Audit.Verity.Source.Deployment
