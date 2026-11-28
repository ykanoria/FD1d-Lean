import FD1D.InitialProcess
import FD1D.CostLimsup
import FD1D.BalancedCost

namespace FD1D

noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

/-!
# Manuscript-facing results for the literal continuous process

The definitions below specialize the fixed-initial-state path construction to
the manuscript parameters.  The spatial state itself remains literal: its
coordinates are points of the unit interval, not just leaf labels.
-/

/-- Expected period-`t` cost of the literal process from the spatial state `s₀`. -/
def literalExpectedCost
    {m : ℕ} (hm : 1 ≤ m) (s₀ : SpatialState m) (t : ℕ) : ℝ :=
  ContinuousProcess.trajectoryExpectedCostFromState
    (L := treeDepth m) s₀ (parameterA m : ℝ) (by omega)
      (SupplyConfiguration.canonicalFallback (by omega)) t

/-- The positive-horizon Cesàro sequence representing the literal `J∞`. -/
def literalJInfinity
    {m : ℕ} (hm : 1 ≤ m) (s₀ : SpatialState m) (T : ℕ) : ℝ :=
  positiveCesaro (literalExpectedCost hm s₀) T

/-- Every one-period literal expected cost is nonnegative. -/
theorem literalExpectedCost_nonneg
    {m : ℕ} (hm : 1 ≤ m) (s₀ : SpatialState m) (t : ℕ) :
    0 ≤ literalExpectedCost hm s₀ t := by
  unfold literalExpectedCost
  unfold ContinuousProcess.trajectoryExpectedCostFromState
  unfold ContinuousProcess.trajectoryExpectedCostFrom
  apply integral_nonneg
  exact fun path =>
    ContinuousProcess.processCost_nonneg
      (treeDepth m) (parameterA m : ℝ)
        (SupplyConfiguration.canonicalFallback (by omega)) (path t)

/--
Each literal expected cost is bounded by the finite count-chain envelope
started from the Dirac law at the actual initial count state.
-/
theorem literalExpectedCost_le_parameterizedActualCostExpectation
    {m : ℕ} (hm : 1 ≤ m) (s₀ : SpatialState m) (t : ℕ) :
    literalExpectedCost hm s₀ t ≤
      parameterizedActualCostExpectation m hm
        (FiniteLaw.dirac (spatialCount (treeDepth m) s₀)) t := by
  have h :=
    ContinuousProcess.trajectoryExpectedCostFromState_le_envelope
      (L := treeDepth m) s₀
      (parameterA m : ℝ) (parameterA_cast_pos hm) (by omega)
      (SupplyConfiguration.canonicalFallback (by omega)) t
  simpa [literalExpectedCost, parameterizedActualCostExpectation,
    parameterizedActualCostEnvelope, parameterizedKernel] using h

/-- The literal per-period expected-cost limsup is at most `6a/m`. -/
theorem limsup_literalExpectedCost_le_six
    {m : ℕ} (hm : 1 ≤ m) (s₀ : SpatialState m) :
    Filter.limsup (literalExpectedCost hm s₀) atTop ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  exact limsup_cost_le_six_of_le_parameterizedActualCostExpectation
    hm (FiniteLaw.dirac (spatialCount (treeDepth m) s₀))
      (literalExpectedCost hm s₀)
      (literalExpectedCost_nonneg hm s₀)
      (literalExpectedCost_le_parameterizedActualCostExpectation hm s₀)

/-- The limsup of the literal positive-horizon `J∞` sequence is at most `6a/m`. -/
theorem limsup_literalJInfinity_le_six
    {m : ℕ} (hm : 1 ≤ m) (s₀ : SpatialState m) :
    Filter.limsup (literalJInfinity hm s₀) atTop ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  change
    Filter.limsup (positiveCesaro (literalExpectedCost hm s₀)) atTop ≤
      6 * (parameterA m : ℝ) / (m : ℝ)
  exact limsup_positiveCesaro_le_six_of_le_parameterizedActualCostExpectation
    hm (FiniteLaw.dirac (spatialCount (treeDepth m) s₀))
      (literalExpectedCost hm s₀)
      (literalExpectedCost_nonneg hm s₀)
      (literalExpectedCost_le_parameterizedActualCostExpectation hm s₀)

/--
At every time, the literal trajectory's count coordinate is exactly the
finite parameterized kernel started from the initial count point mass.
-/
theorem literalTrajectory_count_marginal
    {m : ℕ} (hm : 1 ≤ m) (s₀ : SpatialState m) (t : ℕ) :
    Measure.map
        (fun path : ℕ → ContinuousProcess.ProcessState m =>
          spatialCount (treeDepth m) (path t).1)
        (ContinuousProcess.trajectoryLawFromState
          (L := treeDepth m) s₀ (parameterA m : ℝ)
            (SupplyConfiguration.canonicalFallback (by omega))) =
      ((parameterizedKernel m hm).iterate t
        (FiniteLaw.dirac (spatialCount (treeDepth m) s₀))).toMeasure := by
  have h :=
    ContinuousProcess.trajectoryLawFromState_count_marginal
      (L := treeDepth m) s₀
      (parameterA m : ℝ) (parameterA_cast_pos hm) (by omega)
      (SupplyConfiguration.canonicalFallback (by omega)) t
  simpa [parameterizedKernel] using h

/--
If the initial spatial state has balanced leaf counts, its literal expected
cost average is at most `6a/m` at every positive horizon.  No restriction is
placed on the occupied coordinates inside their dyadic cells.
-/
theorem balanced_literal_timeAverage_le_six
    {m T : ℕ} (hm : 1 ≤ m) (hdiv : leafCount m ∣ m)
    (s₀ : SpatialState m)
    (hbalanced :
      spatialCount (treeDepth m) s₀ =
        Balanced.inventory (leafCount_eq_pow m ▸ hdiv))
    (hT : 0 < T) :
    (∑ t ∈ Finset.range T, literalExpectedCost hm s₀ t) / (T : ℝ) ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  let hpow : 2 ^ treeDepth m ∣ m := leafCount_eq_pow m ▸ hdiv
  have hpoint (t : ℕ) :
      literalExpectedCost hm s₀ t ≤
        ((parameterizedKernel m hm).iterate t
          (Balanced.law hpow)).expect
            (HierarchicalDynamics.actualCostEnvelope
              (L := treeDepth m) (parameterA m : ℝ)) := by
    have h :=
      literalExpectedCost_le_parameterizedActualCostExpectation hm s₀ t
    rw [hbalanced] at h
    simpa [parameterizedActualCostExpectation,
      parameterizedActualCostEnvelope, Balanced.law, hpow] using h
  have hsum :
      ∑ t ∈ Finset.range T, literalExpectedCost hm s₀ t ≤
        ∑ t ∈ Finset.range T,
          ((parameterizedKernel m hm).iterate t
            (Balanced.law hpow)).expect
              (HierarchicalDynamics.actualCostEnvelope
                (L := treeDepth m) (parameterA m : ℝ)) :=
    Finset.sum_le_sum fun t _ => hpoint t
  have hTreal : 0 < (T : ℝ) := by
    exact_mod_cast hT
  calc
    (∑ t ∈ Finset.range T, literalExpectedCost hm s₀ t) / (T : ℝ) ≤
        (∑ t ∈ Finset.range T,
          ((parameterizedKernel m hm).iterate t
            (Balanced.law hpow)).expect
              (HierarchicalDynamics.actualCostEnvelope
                (L := treeDepth m) (parameterA m : ℝ))) / (T : ℝ) :=
      (div_le_div_iff_of_pos_right hTreal).2 hsum
    _ ≤ 6 * (parameterA m : ℝ) / (m : ℝ) := by
      simpa [hpow] using
        (Balanced.manuscript_timeAverage_actualCostEnvelope_le_six
          hm hdiv hT)

end

end FD1D
