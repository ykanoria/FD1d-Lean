import FD1D.BalancedBounds
import FD1D.InvariantCost

namespace FD1D

noncomputable section

open scoped BigOperators

namespace Balanced

/-!
# Cost bounds from the balanced count law

The balanced point law is invariant under every child-subtree swap and
maximizes the harmonic potential.  Combining those facts gives the
stationary-strength `6a/m` cost bound at every positive finite horizon.
-/

/-- Generic finite-horizon actual-cost bound from the balanced count law. -/
theorem timeAverage_actualCostEnvelope_le_six
    {L m : ℕ} (hdiv : 2 ^ L ∣ m)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (haL : 200 * (L : ℝ) ≤ a)
    (hcell : 1 / ((2 ^ L : ℕ) : ℝ) ≤ 2 * a / (m : ℝ))
    (T : ℕ) (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
        ((HierarchicalDynamics.kernel
            (L := L) (m := m) a ha hm).iterate t
          (law hdiv)).expect
            (HierarchicalDynamics.actualCostEnvelope a)) / (T : ℝ) ≤
      6 * a / (m : ℝ) := by
  exact
    HierarchicalDynamics.swapInvariant_timeAverage_actualCostEnvelope_le_six
      (L := L) (m := m) a ha hm T hT (law hdiv)
      (fun d v => lawInvariant_inventorySwap hdiv d.isLt v)
      hcell
      (balanced_law_finite_horizon_hazard_bound
        hdiv a ha hm haL T hT)

/-- Compatible occupied-point configurations inherit the generic balanced
finite-horizon actual-cost bound. -/
theorem timeAverage_configuredCost_le_six
    {L m : ℕ} (hdiv : 2 ^ L ∣ m)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (haL : 200 * (L : ℝ) ≤ a)
    (hcell : 1 / ((2 ^ L : ℕ) : ℝ) ≤ 2 * a / (m : ℝ))
    (T : ℕ) (hT : 0 < T)
    (C : ℕ →
      InventoryState (DyadicNode L) m → SupplyConfiguration L m)
    (hC : ∀ t x, (C t x).countState = x) :
    (∑ t ∈ Finset.range T,
        ((HierarchicalDynamics.kernel
            (L := L) (m := m) a ha hm).iterate t
          (law hdiv)).expect
            (HierarchicalDynamics.configuredCost a hm (C t))) / (T : ℝ) ≤
      6 * a / (m : ℝ) := by
  let μt : ℕ → FiniteLaw (InventoryState (DyadicNode L) m) :=
    fun t => (HierarchicalDynamics.kernel
      (L := L) (m := m) a ha hm).iterate t (law hdiv)
  have hpoint (t : ℕ) (x : InventoryState (DyadicNode L) m) :
      HierarchicalDynamics.configuredCost a hm (C t) x ≤
        HierarchicalDynamics.actualCostEnvelope a x := by
    simpa [HierarchicalDynamics.actualCostEnvelope] using
      (HierarchicalDynamics.configuredCost_pointwise
        a ha hm (C t) (hC t) x)
  have hsum :
      ∑ t ∈ Finset.range T,
          (μt t).expect
            (HierarchicalDynamics.configuredCost a hm (C t)) ≤
        ∑ t ∈ Finset.range T,
          (μt t).expect
            (HierarchicalDynamics.actualCostEnvelope a) := by
    apply Finset.sum_le_sum
    intro t ht
    exact (μt t).expect_mono (hpoint t)
  have hTreal : 0 < (T : ℝ) := by
    exact_mod_cast hT
  calc
    (∑ t ∈ Finset.range T,
        ((HierarchicalDynamics.kernel
            (L := L) (m := m) a ha hm).iterate t
          (law hdiv)).expect
            (HierarchicalDynamics.configuredCost a hm (C t))) / (T : ℝ) ≤
        (∑ t ∈ Finset.range T,
          ((HierarchicalDynamics.kernel
              (L := L) (m := m) a ha hm).iterate t
            (law hdiv)).expect
              (HierarchicalDynamics.actualCostEnvelope a)) / (T : ℝ) := by
      exact (div_le_div_iff_of_pos_right hTreal).2 (by simpa [μt] using hsum)
    _ ≤ 6 * a / (m : ℝ) :=
      timeAverage_actualCostEnvelope_le_six
        hdiv a ha hm haL hcell T hT

/-- Manuscript parameter specialization: at every positive horizon, the
balanced count law has averaged actual-cost envelope at most `6a/m`. -/
theorem manuscript_timeAverage_actualCostEnvelope_le_six
    {m T : ℕ} (hm : 1 ≤ m) (hdiv : leafCount m ∣ m)
    (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
        ((parameterizedKernel m hm).iterate t
          (law (leafCount_eq_pow m ▸ hdiv))).expect
            (HierarchicalDynamics.actualCostEnvelope
              (L := treeDepth m) (parameterA m : ℝ))) / (T : ℝ) ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  have ha := parameterA_cast_pos hm
  have hmpos : 0 < m := by omega
  have h :=
    timeAverage_actualCostEnvelope_le_six
      (leafCount_eq_pow m ▸ hdiv)
      (parameterA m : ℝ) ha hmpos
      (parameterA_cast_ge_treeDepth hm)
      (by
        simpa [leafCount] using
          (one_div_leafCount_le_two_mul_parameterA_div hm))
      T hT
  simpa [parameterizedKernel] using h

/-- Manuscript parameter specialization for any time-dependent compatible
choice of occupied points realizing the balanced count-chain states. -/
theorem manuscript_timeAverage_configuredCost_le_six
    {m T : ℕ} (hm : 1 ≤ m) (hdiv : leafCount m ∣ m)
    (hT : 0 < T)
    (C : ℕ →
      InventoryState (DyadicNode (treeDepth m)) m →
        SupplyConfiguration (treeDepth m) m)
    (hC : ∀ t x, (C t x).countState = x) :
    (∑ t ∈ Finset.range T,
        ((parameterizedKernel m hm).iterate t
          (law (leafCount_eq_pow m ▸ hdiv))).expect
            (HierarchicalDynamics.configuredCost
              (parameterA m : ℝ) (by omega) (C t))) / (T : ℝ) ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  have ha := parameterA_cast_pos hm
  have hmpos : 0 < m := by omega
  have h :=
    timeAverage_configuredCost_le_six
      (leafCount_eq_pow m ▸ hdiv)
      (parameterA m : ℝ) ha hmpos
      (parameterA_cast_ge_treeDepth hm)
      (by
        simpa [leafCount] using
          (one_div_leafCount_le_two_mul_parameterA_div hm))
      T hT C hC
  simpa [parameterizedKernel] using h

end Balanced

end

end FD1D
