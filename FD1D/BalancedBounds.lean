import FD1D.Balanced
import FD1D.MaximalPotentialBounds

namespace FD1D

noncomputable section

open scoped BigOperators

namespace Balanced

/-- The expected potential under the balanced point law is its point value. -/
theorem law_expect_statePotential_eq_inventory
    {L m : ℕ} (hdiv : 2 ^ L ∣ m) (a : ℝ) :
    (law hdiv).expect (HierarchicalDynamics.statePotential a) =
      HierarchicalDynamics.statePotential a (inventory hdiv) := by
  simp [law, FiniteLaw.expect, FiniteLaw.mass_dirac]

/--
The expected potential of the balanced point law globally majorizes the
potential of every fixed-total inventory state.
-/
theorem statePotential_le_law_expect
    {L m : ℕ} (hdiv : 2 ^ L ∣ m)
    {a : ℝ} (ha : 0 < a)
    (x : InventoryState (DyadicNode L) m) :
    HierarchicalDynamics.statePotential a x ≤
      (law hdiv).expect (HierarchicalDynamics.statePotential a) := by
  rw [law_expect_statePotential_eq_inventory hdiv a]
  exact statePotential_le_inventory hdiv ha x

/--
At every positive horizon, the hierarchical chain started from the balanced
law has the stationary-strength average terminal-hazard bound.
-/
theorem balanced_law_finite_horizon_hazard_bound
    {L m : ℕ} (hdiv : 2 ^ L ∣ m)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (haL : 200 * (L : ℝ) ≤ a)
    (T : ℕ) (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
        ((HierarchicalDynamics.kernel a ha hm).iterate t (law hdiv)).expect
          (fun x =>
            HierarchicalDynamics.stateHazardEnergy a x L)) / (T : ℝ) ≤
      206 / (3 * (m : ℝ) ^ 2) := by
  exact
    HierarchicalDynamics.finite_average_expected_hazard_bound_of_maximal_potential
      a ha hm haL (law hdiv)
      (statePotential_le_law_expect hdiv ha) T hT

/--
Manuscript parameter specialization of the balanced all-horizon hazard bound:
`L = treeDepth m` and `a = parameterA m`.
-/
theorem manuscript_balanced_finite_horizon_hazard_bound
    {m : ℕ} (hm : 1 ≤ m) (hdiv : leafCount m ∣ m)
    (T : ℕ) (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
        ((HierarchicalDynamics.kernel
            (L := treeDepth m)
            (parameterA m : ℝ)
            (parameterA_cast_pos hm)
            (by omega)).iterate t
          (law (leafCount_eq_pow m ▸ hdiv))).expect
          (fun x =>
            HierarchicalDynamics.stateHazardEnergy
              (parameterA m : ℝ) x (treeDepth m))) / (T : ℝ) ≤
      206 / (3 * (m : ℝ) ^ 2) := by
  exact
    balanced_law_finite_horizon_hazard_bound
      (leafCount_eq_pow m ▸ hdiv)
      (parameterA m : ℝ)
      (parameterA_cast_pos hm)
      (by omega)
      (parameterA_cast_ge_treeDepth hm)
      T hT

end Balanced

end

end FD1D
