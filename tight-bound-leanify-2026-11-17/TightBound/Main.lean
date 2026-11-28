import TightBound.ImplementationPolicy

/-!
The November 20 manuscript's upper bounds for the actual cached-tree,
strict-descent, list-head policy. The cost process and the charged program
share the same state transition. The first `m` periods replace original
supplies in label order, inserting each replenishment immediately.
-/

open FD1D MeasureTheory
open scoped BigOperators

namespace TightBound

noncomputable section

open Implementation

abbrev PolicyState (m : ℕ) := CertifiedState (treeDepth m) m

/-- The paper's policy, with its actual list order retained in the state. -/
def policyModel (m : ℕ) (hm : 2 ≤ m) :
    ImplementationTrajectory.Model (PolicyState m) :=
  CertifiedState.model (parameterA m : ℝ) (parameterA_cast_pos hm)
    (by omega) (SupplyConfiguration.canonicalFallback (by omega))

abbrev FullPath (m : ℕ) := ImplementationTrajectory.Model.FullPath (PolicyState m) m

/-- Initial demands and the replenishment/main trajectory are independent.
This single law is used at every horizon. -/
def fullLaw (m : ℕ) (hm : 2 ≤ m) : Measure (FullPath m) :=
  (policyModel m hm).fullLaw (CertifiedState.initialLaw (treeDepth m) m) m

instance fullLaw_isProbabilityMeasure (m : ℕ) (hm : 2 ≤ m) :
    IsProbabilityMeasure (fullLaw m hm) := by
  unfold fullLaw
  infer_instance

def averageDistance (m : ℕ) (hm : 2 ≤ m) (s₀ : SpatialState m)
    (T : ℕ) (z : FullPath m) : ℝ :=
  (policyModel m hm).averageDistance s₀ T z

def averageSquaredDistance (m : ℕ) (hm : 2 ≤ m) (s₀ : SpatialState m)
    (T : ℕ) (z : FullPath m) : ℝ :=
  (policyModel m hm).averageSquaredDistance s₀ T z

def rmsDistance (m : ℕ) (hm : 2 ≤ m) (s₀ : SpatialState m)
    (T : ℕ) (z : FullPath m) : ℝ :=
  Real.sqrt (averageSquaredDistance m hm s₀ T z)

theorem averageDistance_measurable (m : ℕ) (hm : 2 ≤ m)
    (s₀ : SpatialState m) (T : ℕ) : Measurable (averageDistance m hm s₀ T) :=
  (policyModel m hm).averageDistance_measurable s₀ T

theorem averageSquaredDistance_measurable (m : ℕ) (hm : 2 ≤ m)
    (s₀ : SpatialState m) (T : ℕ) : Measurable (averageSquaredDistance m hm s₀ T) :=
  (policyModel m hm).averageSquaredDistance_measurable s₀ T

theorem averageDistance_nonneg (m : ℕ) (hm : 2 ≤ m)
    (s₀ : SpatialState m) (T : ℕ) (z : FullPath m) :
    0 ≤ averageDistance m hm s₀ T z :=
  (policyModel m hm).averageDistance_nonneg s₀ T z

theorem averageDistance_le_one (m : ℕ) (hm : 2 ≤ m)
    (s₀ : SpatialState m) (T : ℕ) (hT : m ≤ T) (z : FullPath m) :
    averageDistance m hm s₀ T z ≤ 1 :=
  (policyModel m hm).averageDistance_le_one s₀ hT (by omega) z

theorem averageSquaredDistance_nonneg (m : ℕ) (hm : 2 ≤ m)
    (s₀ : SpatialState m) (T : ℕ) (z : FullPath m) :
    0 ≤ averageSquaredDistance m hm s₀ T z :=
  (policyModel m hm).averageSquaredDistance_nonneg s₀ T z

theorem averageSquaredDistance_le_one (m : ℕ) (hm : 2 ≤ m)
    (s₀ : SpatialState m) (T : ℕ) (hT : m ≤ T) (z : FullPath m) :
    averageSquaredDistance m hm s₀ T z ≤ 1 :=
  (policyModel m hm).averageSquaredDistance_le_one s₀ hT (by omega) z

theorem averageDistance_integrable (m : ℕ) (hm : 2 ≤ m)
    (s₀ : SpatialState m) (T : ℕ) (hT : m ≤ T) :
    Integrable (averageDistance m hm s₀ T) (fullLaw m hm) :=
  (policyModel m hm).averageDistance_integrable _ s₀ hT (by omega)

theorem rmsDistance_integrable (m : ℕ) (hm : 2 ≤ m)
    (s₀ : SpatialState m) (T : ℕ) (hT : m ≤ T) :
    Integrable (rmsDistance m hm s₀ T) (fullLaw m hm) :=
  (policyModel m hm).rmsDistance_integrable _ s₀ hT (by omega)

/-- Arbitrary initial supplies; expectation includes every subsequent arrival. -/
theorem expected_average_distance_le_log
    {m T : ℕ} (hm : 2 ≤ m) (s₀ : SpatialState m) (hT : m ^ 2 ≤ T) :
    (∫ z, averageDistance m hm s₀ T z ∂fullLaw m hm) ≤
      universalConstant * Real.log (m : ℝ) / (m : ℝ) :=
  (policyModel m hm).expected_averageDistance_le_log
    (CertifiedState.initialLaw (treeDepth m) m)
    (fun _ hT => CertifiedState.refreshed_average_squared_le hm hT) hm s₀ hT

/-- Expected RMS for the same policy and constant, for `T ≥ m³`. -/
theorem expected_rms_distance_le_log
    {m T : ℕ} (hm : 2 ≤ m) (s₀ : SpatialState m) (hT : m ^ 3 ≤ T) :
    (∫ z, rmsDistance m hm s₀ T z ∂fullLaw m hm) ≤
      universalConstant * Real.log (m : ℝ) / (m : ℝ) :=
  (policyModel m hm).expected_rmsDistance_le_log
    (CertifiedState.initialLaw (treeDepth m) m)
    (fun _ hT => CertifiedState.refreshed_average_squared_le hm hT) hm s₀ hT

/-- One initial inventory law gives the balanced bound at every positive horizon,
with no replacement phase and with the same strict/list-head policy. -/
theorem balanced_initial_inventory {m : ℕ} (hm : 2 ≤ m) :
    ∃ μ₀ : ProbabilityMeasure (SpatialState m), ∀ T : ℕ, 0 < T →
      Real.sqrt ((∑ t ∈ Finset.range T,
        (policyModel m hm).expectedSquaredCost
          (CertifiedState.lawFrom (μ₀ : Measure (SpatialState m))) t) / (T : ℝ)) ≤
        1 / (m : ℝ) + Real.sqrt (5 / 3) * (parameterA m : ℝ) / (m : ℝ) := by
  refine ⟨⟨Balanced.initialLaw m, inferInstance⟩, ?_⟩
  intro T hT
  exact CertifiedState.balanced_average_squared_le hm hT

/-- Equal counts use exactly the paper's half-open supply cells. -/
theorem equal_counts_average_expected_squared_cost_le
    {L m : ℕ} (hdiv : 2 ^ L ∣ m) (s₀ : SpatialState m)
    (hcounts : ∀ i, RightBoundary.count L s₀ i = m / 2 ^ L)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (haL : a = 48 * (L : ℝ))
    (T : ℕ) (hT : 0 < T) :
    Real.sqrt ((∑ t ∈ Finset.range T,
      (CertifiedState.model a ha hm (SupplyConfiguration.canonicalFallback hm)).expectedSquaredCost
          (CertifiedState.lawFrom (L := L) (Measure.dirac s₀)) t) / (T : ℝ)) ≤
      dyadicCellWidth L + Real.sqrt (5 / 3) * a / (m : ℝ) :=
  CertifiedState.equal_counts_average_expected_squared_cost_le
    hdiv s₀ hcounts a ha hm haL T hT

theorem policy_count_marginal {m : ℕ} (hm : 2 ≤ m) (t : ℕ) :
    Measure.map (fun path : ℕ → ImplementationTrajectory.Model.ProcessState (PolicyState m) =>
      CertifiedState.count (path t).1)
      ((policyModel m hm).trajectoryLaw (CertifiedState.initialLaw (treeDepth m) m)) =
      ((parameterizedKernel m hm).iterate t (refreshedLaw (treeDepth m) m)).toMeasure := by
  apply ImplementationTrajectory.Model.trajectoryLaw_count_marginal
    _ CertifiedState.count CertifiedState.measurable_count (parameterizedKernel m hm)
  · exact CertifiedState.model_kernel_count _ _ _ _
  · exact CertifiedState.map_count_initialLaw _ _

/-- The stochastic transition is exactly the charged physical update. -/
theorem policy_step_exact {m : ℕ} (hm : 2 ≤ m)
    (p : PolicyState m × ContinuousProcess.Noise) :
    ((policyModel m hm).step p).raw =
      (Implementation.step (parameterA m : ℝ) p.1.raw
        (SupplyConfiguration.canonicalFallback (by omega)) p.2.1 p.2.2).value :=
  CertifiedState.step_raw (parameterA m : ℝ) (parameterA_cast_pos hm) (by omega) _ p

/-- Arithmetic, branching, list, and coordinate operations of the executed step. -/
theorem policy_operations {m : ℕ} (hm : 2 ≤ m) (s : PolicyState m) (u v : unitInterval) :
    ((Implementation.step (parameterA m : ℝ) s.raw
      (SupplyConfiguration.canonicalFallback (by omega)) u v).work : ℝ) ≤
      (180 / Real.log 2) * Real.log (m : ℝ) :=
  parameterized_step_work hm s.raw _ _ _

/-- Peak word storage, including intermediate states and traversal frames. -/
theorem policy_memory {m : ℕ} (hm : 2 ≤ m) (s : PolicyState m) (u v : unitInterval) :
    stepPeakWords (parameterA m : ℝ) s.raw
      (SupplyConfiguration.canonicalFallback (by omega)) u v ≤ 69 * m :=
  CertifiedState.parameterized_peak_memory hm s u v

/-- The upper-bound conclusions and resource guarantees for the same policy.
The external matching lower bound is not asserted here. -/
structure FullFormalization (m : ℕ) (hm : 2 ≤ m) : Prop where
  meanDistance :
    ∀ (s₀ : SpatialState m) (T : ℕ), m ^ 2 ≤ T →
      (∫ z, averageDistance m hm s₀ T z ∂fullLaw m hm) ≤
        universalConstant * Real.log (m : ℝ) / (m : ℝ)
  rmsDistance :
    ∀ (s₀ : SpatialState m) (T : ℕ), m ^ 3 ≤ T →
      (∫ z, TightBound.rmsDistance m hm s₀ T z ∂fullLaw m hm) ≤
        universalConstant * Real.log (m : ℝ) / (m : ℝ)
  countMarginal :
    ∀ t, Measure.map
      (fun path : ℕ → ImplementationTrajectory.Model.ProcessState (PolicyState m) =>
        CertifiedState.count (path t).1)
      ((policyModel m hm).trajectoryLaw (CertifiedState.initialLaw (treeDepth m) m)) =
      ((parameterizedKernel m hm).iterate t (refreshedLaw (treeDepth m) m)).toMeasure
  execution :
    ∀ p : PolicyState m × ContinuousProcess.Noise,
      ((policyModel m hm).step p).raw =
        (Implementation.step (parameterA m : ℝ) p.1.raw
          (SupplyConfiguration.canonicalFallback (by omega)) p.2.1 p.2.2).value
  operations :
    ∀ (s : PolicyState m) (u v : unitInterval),
      ((Implementation.step (parameterA m : ℝ) s.raw
        (SupplyConfiguration.canonicalFallback (by omega)) u v).work : ℝ) ≤
        (180 / Real.log 2) * Real.log (m : ℝ)
  memory :
    ∀ (s : PolicyState m) (u v : unitInterval),
      stepPeakWords (parameterA m : ℝ) s.raw
        (SupplyConfiguration.canonicalFallback (by omega)) u v ≤ 69 * m
  initialization :
    ∀ s₀ v : SpatialState m,
      refreshRun (refreshStart (treeDepth m) (fun j => (s₀ j : ℝ)))
        v (List.finRange m) = (CertifiedState.initialState (treeDepth m) v).raw
  refreshCost :
    ∀ (s₀ : Fin m → ℝ) (v : SpatialState m) (k : ℕ) (hk : k < m) (u : ℝ),
      refreshMatchingCost
        (refreshRun (refreshStart (treeDepth m) s₀) v ((List.finRange m).take k))
        ⟨k, hk⟩ u = |u - s₀ ⟨k, hk⟩|
  refreshResources :
    ∀ (s₀ : Fin m → ℝ) (v : SpatialState m) (k : ℕ) (hk : k < m),
      let s := refreshRun (refreshStart (treeDepth m) s₀) v ((List.finRange m).take k)
      let j : Fin m := ⟨k, hk⟩
      ((refreshInsert s j (v j)).work : ℝ) ≤
          (180 / Real.log 2) * Real.log (m : ℝ) ∧
        refreshPeakWords s j (v j) ≤ 54 * m
  balancedEveryHorizon :
    ∃ μ₀ : ProbabilityMeasure (SpatialState m), ∀ T : ℕ, 0 < T →
      Real.sqrt ((∑ t ∈ Finset.range T,
        (policyModel m hm).expectedSquaredCost
          (CertifiedState.lawFrom (μ₀ : Measure (SpatialState m))) t) / (T : ℝ)) ≤
        1 / (m : ℝ) + Real.sqrt (5 / 3) * (parameterA m : ℝ) / (m : ℝ)

theorem full_formalization {m : ℕ} (hm : 2 ≤ m) : FullFormalization m hm where
  meanDistance s₀ _T hT := expected_average_distance_le_log hm s₀ hT
  rmsDistance s₀ _T hT := expected_rms_distance_le_log hm s₀ hT
  countMarginal t := policy_count_marginal hm t
  execution := policy_step_exact hm
  operations := policy_operations hm
  memory := policy_memory hm
  initialization := CertifiedState.refreshRun_eq_initialState
  refreshCost := refresh_prefix_matching_cost
  refreshResources := refresh_prefix_resources hm
  balancedEveryHorizon := balanced_initial_inventory hm

end

end TightBound
