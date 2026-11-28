import TightBound.ImplementationKernel
import TightBound.ImplementationReward
import TightBound.ImplementationInitialization
import TightBound.ImplementationFull
import TightBound.ImplementationMemory

open FD1D MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace TightBound.Implementation.CertifiedState

noncomputable section

variable {L m : ℕ}

/-- The physical initialization law stores precisely the given supply vector,
with its supplies organized into the manuscript's half-open leaf lists. -/
def lawFrom (μ₀ : Measure (SpatialState m)) : Measure (CertifiedState L m) :=
  Measure.map (initialState L) μ₀

instance lawFrom_isProbabilityMeasure
    (μ₀ : Measure (SpatialState m)) [IsProbabilityMeasure μ₀] :
    IsProbabilityMeasure (lawFrom (L := L) μ₀) :=
  Measure.isProbabilityMeasure_map (measurable_initialState L).aemeasurable

theorem map_count_lawFrom (μ₀ : Measure (SpatialState m)) :
    Measure.map count (lawFrom (L := L) μ₀) =
      Measure.map (fun s => (RightBoundary.configuration L s).countState) μ₀ := by
  rw [lawFrom, Measure.map_map measurable_count (measurable_initialState L)]
  rfl

theorem expectedSquaredCost_le
    (μ₀ : Measure (SpatialState m)) [IsProbabilityMeasure μ₀]
    (ν₀ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hμ₀ : Measure.map (fun s => (RightBoundary.configuration L s).countState) μ₀ =
      ν₀.toMeasure)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m) (t : ℕ) :
    (model a ha hm fallback).expectedSquaredCost (lawFrom (L := L) μ₀) t ≤
      ((Dynamics.kernel a ha hm).iterate t ν₀).expect
        (Transport.stateSquaredCostEnvelope a) := by
  apply ImplementationTrajectory.Model.expectedSquaredCost_le_envelope
    _ count measurable_count (Dynamics.kernel a ha hm)
    (model_kernel_count a ha hm fallback) _ ν₀
  · exact (map_count_lawFrom μ₀).trans hμ₀
  · exact fun s => noise_squaredCost_le_stateEnvelope a ha hm fallback s

/-- The list-head implementation inherits the sharp refreshed count estimate. -/
theorem refreshed_average_squared_le {m T : ℕ} (hm : 2 ≤ m) (hT : 0 < T) :
    Real.sqrt ((∑ t ∈ Finset.range T,
      (model (L := treeDepth m) (parameterA m : ℝ) (parameterA_cast_pos hm)
        (by omega) (SupplyConfiguration.canonicalFallback (by omega))).expectedSquaredCost
        (initialLaw (treeDepth m) m) t) / (T:ℝ)) ≤ refreshedCostBound m T := by
  apply le_trans (Real.sqrt_le_sqrt ?_)
    (refreshed_average_rms_squaredCostEnvelope_le hm hT)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro t _
  simpa only [initialLaw, lawFrom, refreshedIterate, parameterizedKernel,
    parameterizedSquaredCostEnvelope] using
    expectedSquaredCost_le
      (ContinuousProcess.initialSpatialLaw m) (refreshedLaw (treeDepth m) m)
      (RightBoundary.map_countState_initialSpatialLaw _ _) (parameterA m : ℝ)
      (parameterA_cast_pos hm) (by omega) (SupplyConfiguration.canonicalFallback (by omega)) t

/-- One initial spatial law works at every horizon for the actual list-head policy. -/
theorem balanced_average_squared_le {m T : ℕ} (hm : 2 ≤ m) (hT : 0 < T) :
    Real.sqrt ((∑ t ∈ Finset.range T,
      (model (L := treeDepth m) (parameterA m : ℝ) (parameterA_cast_pos hm)
        (by omega) (SupplyConfiguration.canonicalFallback (by omega))).expectedSquaredCost
        (lawFrom (Balanced.initialLaw m)) t) / (T:ℝ)) ≤
      1/(m:ℝ) + Real.sqrt (5/3) * (parameterA m:ℝ)/m := by
  apply le_trans (Real.sqrt_le_sqrt ?_)
    (Balanced.parameterizedLaw_average_rms_squaredCostEnvelope_le hm hT)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro t _
  simpa only [parameterizedKernel, parameterizedSquaredCostEnvelope] using
    expectedSquaredCost_le
      (Balanced.initialLaw m) (Balanced.parameterizedLaw m)
      (RightBoundary.map_countState_balancedSpatialLaw (Balanced.parameterizedLaw m))
      (parameterA m : ℝ) (parameterA_cast_pos hm) (by omega)
      (SupplyConfiguration.canonicalFallback (by omega)) t

/-- Equal counts in the paper's cells suffice for every positive horizon,
including deterministic initial supplies on dyadic boundaries. -/
theorem equal_counts_average_expected_squared_cost_le
    (hdiv : 2^L ∣ m) (s₀ : SpatialState m)
    (hcounts : ∀ i, RightBoundary.count L s₀ i = m / 2^L)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (haL : a = 48*(L:ℝ))
    (T : ℕ) (hT : 0 < T) :
    Real.sqrt ((∑ t ∈ Finset.range T,
      (model a ha hm (SupplyConfiguration.canonicalFallback hm)).expectedSquaredCost
        (lawFrom (L := L) (Measure.dirac s₀)) t) / (T:ℝ)) ≤
      dyadicCellWidth L + Real.sqrt (5/3)*a/(m:ℝ) := by
  apply le_trans (Real.sqrt_le_sqrt ?_)
    (Balanced.equal_counts_average_rms_squaredCostEnvelope_le hdiv a ha hm haL T hT)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro t _
  apply expectedSquaredCost_le (Measure.dirac s₀) (FD1D.Balanced.law hdiv)
  rw [Measure.map_dirac' (RightBoundary.countState_measurable L),
    RightBoundary.countState_eq_equalInventory hdiv s₀ hcounts]
  exact (ContinuousProcess.toMeasure_dirac (FD1D.Balanced.inventory hdiv)).symm

/-- The charged sequence of first-period insertions produces the exact state
used to initialize the stochastic main phase; there is no final rebuild. -/
theorem refreshRun_eq_initialState (s₀ v : SpatialState m) :
    refreshRun
      ⟨CountTree.ofLists L (fun _ => []), fun j => (s₀ j:ℝ)⟩
      v (List.finRange m) = (initialState L v).raw := by
  exact congrArg₂ State.mk (refreshRun_all_tree _ _) (refreshRun_all_location _ _)

theorem parameterized_peak_memory {m : ℕ} (hm : 2 ≤ m)
    (s : CertifiedState (treeDepth m) m) (u v : unitInterval) :
    stepPeakWords (parameterA m) s.raw (SupplyConfiguration.canonicalFallback (by omega))
      (u:ℝ) (v:ℝ) ≤ 69*m := by
  apply parameterized_stepPeakWords hm s.raw _ (u:ℝ) (v:ℝ)
    s.property.cache_valid s.tree_size
  have h := s.departure_occupied (parameterA m:ℝ) (parameterA_cast_pos hm)
    (by omega) u
  obtain ⟨j,hj⟩ := h
  exact List.ne_nil_of_mem ((s.property.list_mem _ j).mpr hj)

end

end TightBound.Implementation.CertifiedState
