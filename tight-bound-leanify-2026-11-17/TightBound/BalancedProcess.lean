import TightBound.Balanced
import TightBound.InitialProcess

/-!
The balanced-inventory corollary for actual matching distances on the continuous
process. The initial spatial law is fixed once, independently of the horizon.
Every count state is realized by supplies at cell midpoints.
-/

open FD1D MeasureTheory Set
open scoped BigOperators

namespace TightBound.Balanced

noncomputable section

open ContinuousProcess

variable {L m : ℕ}

def cellMidpoint (i : DyadicNode L) : unitInterval :=
  ⟨dyadicCellLeft i + dyadicCellWidth L / 2,
    dyadicCell_subset_unit i
      ⟨by linarith [dyadicCellWidth_pos L], by linarith [dyadicCellWidth_pos L]⟩⟩

theorem cellMidpoint_leaf (i : DyadicNode L) :
    DyadicMass.uniformArrivalLeaf L (cellMidpoint i : ℝ) = i := by
  let j := DyadicMass.uniformArrivalLeaf L (cellMidpoint i : ℝ)
  have hcell := DyadicMass.uniformArrival_mem_dyadicCell L (cellMidpoint i).property
  change (cellMidpoint i : ℝ) ∈ dyadicCell j at hcell
  have hpow : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
  have hmid : (cellMidpoint i : ℝ) =
      ((i.val : ℝ) + 1 / 2) / ((2 ^ L : ℕ) : ℝ) := by
    simp only [cellMidpoint, dyadicCellLeft, dyadicCellWidth]
    ring
  have hlo := hcell.1
  have hhi := hcell.2
  rw [hmid] at hlo hhi
  dsimp [dyadicCellLeft, dyadicCellWidth] at hlo hhi
  rw [← add_div] at hhi
  have hlo' := (div_le_div_iff_of_pos_right hpow).mp hlo
  have hhi' := (div_le_div_iff_of_pos_right hpow).mp hhi
  have hji : j.val < i.val + 1 := by
    exact_mod_cast (show (j.val : ℝ) < (i.val : ℝ) + 1 by linarith)
  have hij : i.val < j.val + 1 := by
    exact_mod_cast (show (i.val : ℝ) < (j.val : ℝ) + 1 by linarith)
  apply Fin.ext
  change j.val = i.val
  omega

/-- A deterministic coordinate realization of a finite count state. -/
def countSpatialState (x : InventoryState (DyadicNode L) m) : SpatialState m :=
  fun j => cellMidpoint ((SupplyConfiguration.ofCountState x).leaf j)

@[simp]
theorem spatialCount_countSpatialState (x : InventoryState (DyadicNode L) m) :
    spatialCount L (countSpatialState x) = x := by
  have hleaf : spatialLeaves L (countSpatialState x) =
      (SupplyConfiguration.ofCountState x).leaf := by
    funext j
    exact cellMidpoint_leaf _
  calc
    spatialCount L (countSpatialState x) =
        (SupplyConfiguration.ofCountState x).countState := by
      apply InventoryState.ext
      intro i
      simp only [spatialCount, SupplyConfiguration.countState,
        SupplyConfiguration.leafCount, toConfiguration_leaf, hleaf]
    _ = x := SupplyConfiguration.ofCountState_countState x

/-- Lift any finite count law to actual supply coordinates. -/
def spatialLaw (ν : FiniteLaw (InventoryState (DyadicNode L) m)) :
    Measure (SpatialState m) :=
  Measure.map countSpatialState ν.toMeasure

instance spatialLaw_isProbabilityMeasure
    (ν : FiniteLaw (InventoryState (DyadicNode L) m)) :
    IsProbabilityMeasure (spatialLaw ν) :=
  Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable

theorem map_spatialCount_spatialLaw
    (ν : FiniteLaw (InventoryState (DyadicNode L) m)) :
    Measure.map (spatialCount L) (spatialLaw ν) = ν.toMeasure := by
  rw [spatialLaw, Measure.map_map (spatialCount_measurable L) (measurable_of_finite _)]
  simp only [Function.comp_def, spatialCount_countSpatialState, Measure.map_id']

/-- Any spatial realization of an invariant, maximal-potential count law suffices. -/
theorem average_expected_squared_cost_le_of_maximal_potential
    (μ₀ : Measure (SpatialState m)) [IsProbabilityMeasure μ₀]
    (ν₀ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hμ₀ : Measure.map (spatialCount L) μ₀ = ν₀.toMeasure)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (haL : a = 48 * (L : ℝ))
    (hmax : ∀ x : InventoryState (DyadicNode L) m,
      Dynamics.statePotential a x ≤ ν₀.expect (Dynamics.statePotential a))
    (hinv : ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant ν₀ (TreeSymmetry.inventorySwap d.isLt v))
    (T : ℕ) (hT : 0 < T) :
    Real.sqrt ((∑ t ∈ Finset.range T,
      trajectoryExpectedSquaredCostFrom (L := L) μ₀ a hm
        (SupplyConfiguration.canonicalFallback hm) t) / (T : ℝ)) ≤
      dyadicCellWidth L + Real.sqrt (5 / 3) * a / (m : ℝ) := by
  apply le_trans (Real.sqrt_le_sqrt ?_)
    (average_rms_squaredCostEnvelope_le_of_maximal_potential
      a ha hm haL ν₀ hmax hinv T hT)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun t _ =>
    trajectoryExpectedSquaredCostFrom_le_envelope μ₀ ν₀ hμ₀ a ha hm _ t

/-- A single initial spatial law for every horizon in the corollary. -/
def initialLaw (m : ℕ) : Measure (SpatialState m) :=
  spatialLaw (parameterizedLaw m)

instance initialLaw_isProbabilityMeasure (m : ℕ) :
    IsProbabilityMeasure (initialLaw m) := by
  unfold initialLaw
  infer_instance

/-- The balanced-inventory corollary, with the square root outside expectation. -/
theorem average_expected_squared_cost_le
    {m T : ℕ} (hm : 2 ≤ m) (hT : 0 < T) :
    Real.sqrt ((∑ t ∈ Finset.range T,
      trajectoryExpectedSquaredCostFrom (L := treeDepth m) (initialLaw m)
        (parameterA m : ℝ) (by omega) (SupplyConfiguration.canonicalFallback (by omega)) t)
      / (T : ℝ)) ≤
      1 / (m : ℝ) + Real.sqrt (5 / 3) * (parameterA m : ℝ) / (m : ℝ) := by
  apply le_trans (Real.sqrt_le_sqrt ?_)
    (parameterizedLaw_average_rms_squaredCostEnvelope_le hm hT)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun t _ =>
    trajectoryExpectedSquaredCostFrom_le_envelope
      (initialLaw m) (parameterizedLaw m)
      (map_spatialCount_spatialLaw (parameterizedLaw m))
      _ (parameterA_cast_pos hm) (by omega) _ t

/-- If all leaf counts are equal, any placement within their cells suffices. -/
theorem equal_counts_average_expected_squared_cost_le
    (hdiv : 2 ^ L ∣ m) (s₀ : SpatialState m)
    (hcounts : spatialCount L s₀ = FD1D.Balanced.inventory hdiv)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (haL : a = 48 * (L : ℝ))
    (T : ℕ) (hT : 0 < T) :
    Real.sqrt ((∑ t ∈ Finset.range T,
      trajectoryExpectedSquaredCostFrom (L := L) (Measure.dirac s₀) a hm
        (SupplyConfiguration.canonicalFallback hm) t) / (T : ℝ)) ≤
      dyadicCellWidth L + Real.sqrt (5 / 3) * a / (m : ℝ) := by
  apply average_expected_squared_cost_le_of_maximal_potential
    (Measure.dirac s₀) (FD1D.Balanced.law hdiv) _ a ha hm haL
    (equal_counts_maximal hdiv a ha)
    (fun d v => FD1D.Balanced.lawInvariant_inventorySwap hdiv d.isLt v) T hT
  simpa [hcounts, FD1D.Balanced.law] using map_spatialCount_dirac L s₀

end

end TightBound.Balanced
