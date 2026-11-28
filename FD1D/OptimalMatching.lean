import FD1D.LiteralResults
import FD1D.RandomInitialization
import FD1D.Complexity

/-!
# The manuscript's sharp upper bound

This module packages the literal continuous-process results into one theorem
matching parts (i)--(iii) of `optimal_dynamic_matching.tex`.  In part (ii),
the first `m` iid uniform demands are independent of the replenishment and
main-policy trajectory.  Period `t = 0` in `literalExpectedCost` is the
paper's first matching period, and `literalJInfinity T` is the average over
the first `T + 1` periods.
-/

namespace FD1D

noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OptimalDynamicMatching

/--
The three probabilistic conclusions of the manuscript, the stronger
pointwise initialization bound, and the abstract real-arithmetic resource
accounting used for its complexity claim.
-/
structure SharpUpperBound (m : ℕ) (hm : 1 ≤ m) : Prop where
  countMarginal :
    ∀ (s₀ : SpatialState m) (t : ℕ),
      Measure.map
          (fun path : ℕ → ContinuousProcess.ProcessState m =>
            spatialCount (treeDepth m) (path t).1)
          (ContinuousProcess.trajectoryLawFromState
            (L := treeDepth m) s₀ (parameterA m : ℝ)
              (SupplyConfiguration.canonicalFallback (by omega))) =
        ((parameterizedKernel m hm).iterate t
          (FiniteLaw.dirac (spatialCount (treeDepth m) s₀))).toMeasure
  arbitraryInitialPeriod :
    ∀ s₀ : SpatialState m,
      Filter.limsup (literalExpectedCost hm s₀) atTop ≤
        6 * (parameterA m : ℝ) / (m : ℝ)
  arbitraryInitialLongRun :
    ∀ s₀ : SpatialState m,
      Filter.limsup (literalJInfinity hm s₀) atTop ≤
        6 * (parameterA m : ℝ) / (m : ℝ)
  initializedFiniteHorizon :
    ∀ (N : ℕ), 2 * m ^ 2 ≤ N →
      ∀ (initial : RefreshSupply (treeDepth m) m)
        (demand : Fin m → ℝ),
        (∀ j, demand j ∈ Set.Icc (0 : ℝ) 1) →
          (∫ path : ℕ → ContinuousProcess.ProcessState m,
              ContinuousProcess.joinedTrajectoryAverageCost
                initial demand (parameterA m : ℝ) (by omega) N path
              ∂ContinuousProcess.trajectoryLaw
                (L := treeDepth m) (m := m)
                (parameterA m : ℝ)
                (SupplyConfiguration.canonicalFallback (by omega))) ≤
            7 * (parameterA m : ℝ) / (m : ℝ)
  iidInitializedFiniteHorizon :
    ∀ (N : ℕ), 2 * m ^ 2 ≤ N →
      ∀ initial : RefreshSupply (treeDepth m) m,
        ContinuousProcess.randomInitializedExpectedAverageCost
            hm initial N ≤
          7 * (parameterA m : ℝ) / (m : ℝ)
  balancedEveryHorizon :
    ∀ (_hdiv : leafCount m ∣ m) (s₀ : SpatialState m),
      (∀ v : DyadicNode (treeDepth m),
        (spatialCount (treeDepth m) s₀).1 v = m / leafCount m) →
      ∀ T : ℕ, 0 < T →
        (∑ t ∈ Finset.range T, literalExpectedCost hm s₀ t) / (T : ℝ) ≤
          6 * (parameterA m : ℝ) / (m : ℝ)
  resources : HierarchicalResourceGuarantees

/--
Sharp upper bound for fully dynamic matching on the line.  Here
`a = parameterA m = 200 * ceil(log₂(m+1))` and
`n = leafCount m = 2^(treeDepth m)`.
-/
theorem sharp_upper_bound
    {m : ℕ} (hm : 2 ≤ m) :
    SharpUpperBound m (by omega) where
  countMarginal := by
    intro s₀ t
    exact literalTrajectory_count_marginal (by omega) s₀ t
  arbitraryInitialPeriod := by
    intro s₀
    exact limsup_literalExpectedCost_le_six (by omega) s₀
  arbitraryInitialLongRun := by
    intro s₀
    exact limsup_literalJInfinity_le_six (by omega) s₀
  initializedFiniteHorizon := by
    intro N hN initial demand hdemand
    exact
      (ContinuousProcess.finite_horizon_expected_joinedContinuousTrajectoryCost_le_seven
          (by omega) hN initial demand hdemand).2.2.2.2
  iidInitializedFiniteHorizon := by
    intro N hN initial
    exact
      ContinuousProcess.randomInitializedExpectedAverageCost_le_seven
        (by omega) hN initial
  balancedEveryHorizon := by
    intro hdiv s₀ hcounts T hT
    have hbalanced :
        spatialCount (treeDepth m) s₀ =
          Balanced.inventory (leafCount_eq_pow m ▸ hdiv) := by
      apply InventoryState.ext
      intro v
      rw [Balanced.inventory_count]
      simpa [leafCount] using hcounts v
    exact balanced_literal_timeAverage_le_six
      (by omega) hdiv s₀ hbalanced hT
  resources := hierarchicalPolicy_resourceGuarantees

end OptimalDynamicMatching

end

end FD1D
