import FD1D.FiniteConvergence
import FD1D.Main

/-!
# Long-run count-law bounds

This file specializes finite-state convergence to the parameterized count
kernel and the state-only actual-cost envelope used in the manuscript.
-/

namespace FD1D

noncomputable section

open Filter
open scoped BigOperators Topology

/-- The manuscript's state-only actual-cost observable at parameter `m`. -/
def parameterizedActualCostEnvelope (m : ℕ) :
    InventoryState (DyadicNode (treeDepth m)) m → ℝ :=
  HierarchicalDynamics.actualCostEnvelope
    (L := treeDepth m) (m := m) (parameterA m : ℝ)

/-- Expected actual-cost envelope in period `t`, from an arbitrary count law. -/
def parameterizedActualCostExpectation
    (m : ℕ) (hm : 1 ≤ m)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode (treeDepth m)) m))
    (t : ℕ) : ℝ :=
  ((parameterizedKernel m hm).iterate t μ₀).expect
    (parameterizedActualCostEnvelope m)

/-- Cesàro expected actual cost through period `T`, indexed by `T + 1`. -/
def parameterizedActualCostCesaro
    (m : ℕ) (hm : 1 ≤ m)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode (treeDepth m)) m))
    (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range (T + 1),
      parameterizedActualCostExpectation m hm μ₀ t) / (T + 1 : ℝ)

/-- The parameterized count kernel is irreducible. -/
theorem parameterizedKernel_irreducible
    {m : ℕ} (hm : 1 ≤ m) :
    (parameterizedKernel m hm).Irreducible := by
  simpa [parameterizedKernel] using
    (HierarchicalDynamics.kernel_irreducible
      (L := treeDepth m) (m := m)
      (parameterA m : ℝ) (parameterA_cast_pos hm) (by omega))

/-- Every state of the parameterized count kernel has a positive self-loop. -/
theorem parameterizedKernel_hasPositiveLoops
    {m : ℕ} (hm : 1 ≤ m) :
    (parameterizedKernel m hm).HasPositiveLoops := by
  simpa [parameterizedKernel, HierarchicalDynamics.kernel] using
    (HierarchicalDynamics.deletionRule
      (L := treeDepth m) (m := m)
      (parameterA m : ℝ) (parameterA_cast_pos hm)
      (by omega)).kernel_hasPositiveLoops

/-- From every initial count law, per-period expected cost converges to the
expectation under a stationary law, whose expectation is at most `6a/m`. -/
theorem exists_stationary_actualCostEnvelope_tendsto
    {m : ℕ} (hm : 1 ≤ m)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode (treeDepth m)) m)) :
    ∃ π : FiniteLaw (InventoryState (DyadicNode (treeDepth m)) m),
      (parameterizedKernel m hm).IsStationary π ∧
      Tendsto
        (parameterizedActualCostExpectation m hm μ₀)
        atTop (𝓝 (π.expect (parameterizedActualCostEnvelope m))) ∧
      π.expect (parameterizedActualCostEnvelope m) ≤
        6 * (parameterA m : ℝ) / (m : ℝ) := by
  obtain ⟨π, hπ⟩ := (parameterizedKernel m hm).exists_stationary
  refine ⟨π, hπ, ?_, ?_⟩
  · exact FiniteKernel.tendsto_expect_iterate
      (parameterizedKernel m hm)
      (parameterizedKernel_irreducible hm)
      (parameterizedKernel_hasPositiveLoops hm)
      π hπ μ₀ (parameterizedActualCostEnvelope m)
  · simpa [parameterizedActualCostEnvelope] using
      stationary_expected_actualCostEnvelope_le_six hm π hπ

/-- The limsup of the per-period expected actual-cost envelope is at most
`6a/m`, for every initial count law. -/
theorem limsup_parameterizedActualCostExpectation_le_six
    {m : ℕ} (hm : 1 ≤ m)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode (treeDepth m)) m)) :
    Filter.limsup
        (parameterizedActualCostExpectation m hm μ₀) atTop ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  obtain ⟨π, _hπ, hconv, hbound⟩ :=
    exists_stationary_actualCostEnvelope_tendsto hm μ₀
  rw [hconv.limsup_eq]
  exact hbound

/-- Cesàro expected costs through period `T` converge to the same stationary
expectation as the individual per-period expected costs. -/
theorem tendsto_parameterizedActualCostCesaro
    {m : ℕ} (hm : 1 ≤ m)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode (treeDepth m)) m))
    (π : FiniteLaw (InventoryState (DyadicNode (treeDepth m)) m))
    (hπ : (parameterizedKernel m hm).IsStationary π) :
    Tendsto
      (parameterizedActualCostCesaro m hm μ₀)
      atTop (𝓝 (π.expect (parameterizedActualCostEnvelope m))) := by
  have hperiod :
      Tendsto
        (parameterizedActualCostExpectation m hm μ₀)
        atTop (𝓝 (π.expect (parameterizedActualCostEnvelope m))) :=
    FiniteKernel.tendsto_expect_iterate
      (parameterizedKernel m hm)
      (parameterizedKernel_irreducible hm)
      (parameterizedKernel_hasPositiveLoops hm)
      π hπ μ₀ (parameterizedActualCostEnvelope m)
  have hcesaro := hperiod.cesaro
  have hshift := hcesaro.comp (tendsto_add_atTop_nat 1)
  convert hshift using 1
  funext T
  simp [parameterizedActualCostCesaro, Function.comp_apply,
    Nat.cast_add, div_eq_mul_inv, mul_comm]

/-- From every initial law, both per-period and Cesàro expected costs converge
to one stationary value bounded by `6a/m`. -/
theorem exists_stationary_actualCostEnvelope_longRun
    {m : ℕ} (hm : 1 ≤ m)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode (treeDepth m)) m)) :
    ∃ π : FiniteLaw (InventoryState (DyadicNode (treeDepth m)) m),
      (parameterizedKernel m hm).IsStationary π ∧
      Tendsto
        (parameterizedActualCostExpectation m hm μ₀)
        atTop (𝓝 (π.expect (parameterizedActualCostEnvelope m))) ∧
      Tendsto
        (parameterizedActualCostCesaro m hm μ₀)
        atTop (𝓝 (π.expect (parameterizedActualCostEnvelope m))) ∧
      π.expect (parameterizedActualCostEnvelope m) ≤
        6 * (parameterA m : ℝ) / (m : ℝ) := by
  obtain ⟨π, hπ, hperiod, hbound⟩ :=
    exists_stationary_actualCostEnvelope_tendsto hm μ₀
  exact ⟨π, hπ, hperiod,
    tendsto_parameterizedActualCostCesaro hm μ₀ π hπ, hbound⟩

/-- The long-run (`J∞`) limsup of the `T + 1` Cesàro expected costs is at most
`6a/m`, for every initial count law. -/
theorem limsup_parameterizedActualCostCesaro_le_six
    {m : ℕ} (hm : 1 ≤ m)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode (treeDepth m)) m)) :
    Filter.limsup
        (parameterizedActualCostCesaro m hm μ₀) atTop ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  obtain ⟨π, _hπ, _hperiod, hcesaro, hbound⟩ :=
    exists_stationary_actualCostEnvelope_longRun hm μ₀
  rw [hcesaro.limsup_eq]
  exact hbound

/-- Full long-run specialization from the point mass at an arbitrary initial
count state. -/
theorem dirac_actualCostEnvelope_longRun
    {m : ℕ} (hm : 1 ≤ m)
    (x₀ : InventoryState (DyadicNode (treeDepth m)) m) :
    ∃ π : FiniteLaw (InventoryState (DyadicNode (treeDepth m)) m),
      (parameterizedKernel m hm).IsStationary π ∧
      Tendsto
        (parameterizedActualCostExpectation m hm (FiniteLaw.dirac x₀))
        atTop (𝓝 (π.expect (parameterizedActualCostEnvelope m))) ∧
      Tendsto
        (parameterizedActualCostCesaro m hm (FiniteLaw.dirac x₀))
        atTop (𝓝 (π.expect (parameterizedActualCostEnvelope m))) ∧
      Filter.limsup
          (parameterizedActualCostExpectation m hm (FiniteLaw.dirac x₀))
          atTop ≤ 6 * (parameterA m : ℝ) / (m : ℝ) ∧
      Filter.limsup
          (parameterizedActualCostCesaro m hm (FiniteLaw.dirac x₀))
          atTop ≤ 6 * (parameterA m : ℝ) / (m : ℝ) := by
  obtain ⟨π, hπ, hperiod, hcesaro, hbound⟩ :=
    exists_stationary_actualCostEnvelope_longRun hm (FiniteLaw.dirac x₀)
  refine ⟨π, hπ, hperiod, hcesaro, ?_, ?_⟩
  · rw [hperiod.limsup_eq]
    exact hbound
  · rw [hcesaro.limsup_eq]
    exact hbound

end

end FD1D
