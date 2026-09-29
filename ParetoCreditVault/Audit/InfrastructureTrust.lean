import ParetoCreditVault.Audit.Common.Calls
import ParetoCreditVault.Audit.Common.Arithmetic

/-! Development inspection only. No production module imports this file.
These actual transitive reports cover infrastructure declarations only. They
are not the eventual fail-closed audit checker or independent acceptance. -/
#print axioms ParetoCreditVault.Audit.Common.Calls.enter_sender
#print axioms ParetoCreditVault.Audit.Common.Calls.enter_self_sender
#print axioms ParetoCreditVault.Audit.Common.Calls.enter_storage
#print axioms ParetoCreditVault.Audit.Common.Calls.commit_storage
#print axioms ParetoCreditVault.Audit.Common.Calls.commit_context
#print axioms ParetoCreditVault.Audit.Common.Calls.external_success
#print axioms ParetoCreditVault.Audit.Common.Calls.external_failure
#print axioms ParetoCreditVault.Audit.Common.Calls.transaction_failure
#print axioms ParetoCreditVault.Audit.Common.Calls.late_failure
#print axioms ParetoCreditVault.Audit.Common.Calls.caught_failure_starts_at_snapshot
#print axioms ParetoCreditVault.Audit.Common.Calls.success_body_failure_is_not_caught
#print axioms ParetoCreditVault.Audit.Common.Arithmetic.add_success
#print axioms ParetoCreditVault.Audit.Common.Arithmetic.add_overflow
#print axioms ParetoCreditVault.Audit.Common.Arithmetic.mul_success
#print axioms ParetoCreditVault.Audit.Common.Arithmetic.mul_overflow
#print axioms ParetoCreditVault.Audit.Common.Arithmetic.sub_underflow
#print axioms ParetoCreditVault.Audit.Common.Arithmetic.div_zero
