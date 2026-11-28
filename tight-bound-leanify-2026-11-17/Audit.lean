import TightBound

open Lean Elab Command in
/-- Fail the audit if any transitive assumption goes beyond Lean's standard axioms. -/
elab "audit_standard_axioms " n:ident : command => do
  let name ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo n
  let axioms ← Lean.collectAxioms name
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError m!"{n} depends on nonstandard axiom {ax}"
  logInfo m!"{name}: standard axioms only"

#check TightBound.full_formalization
#check TightBound.expected_average_distance_le_log
#check TightBound.expected_rms_distance_le_log
#check TightBound.Dynamics.parameterized_finite_transport_energy_estimate
#check TightBound.balanced_initial_inventory
#check TightBound.equal_counts_average_expected_squared_cost_le
#check TightBound.policy_count_marginal
#check TightBound.policy_step_exact
#check TightBound.policy_operations
#check TightBound.policy_memory
#check TightBound.RightBoundary.leaf_eq_iff_mem_cell
#check TightBound.Implementation.CountTree.select_value
#check TightBound.Implementation.arrival_value
#check TightBound.Implementation.CertifiedState.step_count
#check TightBound.Implementation.CertifiedState.noise_squaredCost_le_stateEnvelope
#check TightBound.Implementation.CertifiedState.refreshRun_eq_initialState
#check TightBound.Implementation.refreshMatchingCost_sum
#check TightBound.Implementation.refresh_prefix_resources
#check TightBound.Implementation.parameterized_storage
#print TightBound.FullFormalization

#print axioms TightBound.full_formalization
#print axioms TightBound.expected_average_distance_le_log
#print axioms TightBound.expected_rms_distance_le_log
#print axioms TightBound.Local.local_bellman_inequality
#print axioms TightBound.Local.local_rate_inequality
#print axioms TightBound.TreePolicy.deterministic_aggregate_estimate
#print axioms TightBound.Dynamics.master_energy_estimate
#print axioms TightBound.Dynamics.parameterized_finite_transport_energy_estimate
#print axioms TightBound.policy_count_marginal
#print axioms TightBound.policy_step_exact
#print axioms TightBound.policy_operations
#print axioms TightBound.policy_memory
#print axioms TightBound.Implementation.CertifiedState.refreshRun_eq_initialState
#print axioms TightBound.Implementation.refreshMatchingCost_sum
#print axioms TightBound.Implementation.refresh_prefix_resources
#print axioms TightBound.Implementation.CertifiedState.noise_squaredCost_le_stateEnvelope
#print axioms TightBound.balanced_initial_inventory
#print axioms TightBound.equal_counts_average_expected_squared_cost_le
#print axioms TightBound.RightBoundary.leaf_eq_iff_mem_cell

audit_standard_axioms TightBound.full_formalization
audit_standard_axioms TightBound.Local.local_bellman_inequality
audit_standard_axioms TightBound.Local.local_rate_inequality
audit_standard_axioms TightBound.Dynamics.parameterized_finite_transport_energy_estimate
audit_standard_axioms TightBound.Dynamics.stationary_energy_estimate
audit_standard_axioms TightBound.Transport.expected_haarL2_eq_transportEnergy
audit_standard_axioms TightBound.equal_counts_average_expected_squared_cost_le
audit_standard_axioms TightBound.policy_count_marginal
audit_standard_axioms TightBound.policy_step_exact
audit_standard_axioms TightBound.policy_operations
audit_standard_axioms TightBound.policy_memory
audit_standard_axioms TightBound.Implementation.CertifiedState.refreshRun_eq_initialState
audit_standard_axioms TightBound.Implementation.refreshMatchingCost_sum
audit_standard_axioms TightBound.Implementation.refresh_prefix_resources
audit_standard_axioms TightBound.RightBoundary.leaf_eq_iff_mem_cell
