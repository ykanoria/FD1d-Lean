import TightBound.JoinedSquared
import TightBound.Arithmetic

open FD1D
open MeasureTheory Set
open scoped BigOperators

namespace TightBound.ContinuousProcess

noncomputable section

private theorem sqrt_add_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have hp := mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sq_sqrt (add_nonneg hx hy),
    Real.sqrt_nonneg x, Real.sqrt_nonneg y, Real.sqrt_nonneg (x + y)]

theorem tail_expected_mean_contribution_le
    {m T : ℕ} (hm : 2 ≤ m) (hT : m < T) :
    (∑ t ∈ Finset.range (T - m),
      trajectoryExpectedCost (L := treeDepth m) (m := m) (parameterA m : ℝ) (by omega)
        (SupplyConfiguration.canonicalFallback (by omega)) t) / (T : ℝ) ≤
      refreshedCostBound m T := by
  let s := T - m
  let S : ℝ := ∑ t ∈ Finset.range s,
    trajectoryExpectedCost (L := treeDepth m) (m := m) (parameterA m : ℝ) (by omega)
      (SupplyConfiguration.canonicalFallback (by omega)) t
  have hsN : 0 < s := by dsimp [s]; omega
  have hs : 0 < (s : ℝ) := by exact_mod_cast hsN
  have hTR : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hsT : (s : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T m
  have hr0 : 0 ≤ (s : ℝ) / T := by positivity
  have hr1 : (s : ℝ) / T ≤ 1 := (div_le_one hTR).mpr hsT
  have hrs : (s : ℝ) / T ≤ Real.sqrt ((s : ℝ) / T) := by
    nlinarith [Real.sq_sqrt hr0, Real.sqrt_nonneg ((s : ℝ) / T)]
  have hb : S / (s : ℝ) ≤ refreshedCostBound m s :=
    refreshed_average_expected_cost_le hm hsN
  have hB0 : 0 ≤ refreshedCostBound m s := by
    unfold refreshedCostBound
    positivity
  have hscale := scaled_refreshedBound_le
    (m := (m : ℝ)) (n := (leafCount m : ℝ)) (a := (parameterA m : ℝ))
    (show (0 : ℝ) < leafCount m by unfold leafCount; positivity)
    (parameterA_cast_pos hm).le hs hsT
  change S / (T : ℝ) ≤ _
  calc
    S / (T : ℝ) = ((s : ℝ) / T) * (S / (s : ℝ)) := by
      field_simp [hs.ne', hTR.ne']
    _ ≤ ((s : ℝ) / T) * refreshedCostBound m s :=
      mul_le_mul_of_nonneg_left hb hr0
    _ ≤ Real.sqrt ((s : ℝ) / T) * refreshedCostBound m s :=
      mul_le_mul_of_nonneg_right hrs hB0
    _ ≤ refreshedCostBound m T := hscale

theorem tail_expected_squared_contribution_le
    {m T : ℕ} (hm : 2 ≤ m) (hT : m < T) :
    Real.sqrt ((∑ t ∈ Finset.range (T - m),
      trajectoryExpectedSquaredCost (L := treeDepth m) (m := m) (parameterA m : ℝ) (by omega)
        (SupplyConfiguration.canonicalFallback (by omega)) t) / (T : ℝ)) ≤
      refreshedCostBound m T := by
  let s := T - m
  let S : ℝ := ∑ t ∈ Finset.range s,
    trajectoryExpectedSquaredCost (L := treeDepth m) (m := m) (parameterA m : ℝ) (by omega)
      (SupplyConfiguration.canonicalFallback (by omega)) t
  have hsN : 0 < s := by dsimp [s]; omega
  have hs : 0 < (s : ℝ) := by exact_mod_cast hsN
  have hTR : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hsT : (s : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T m
  have hr0 : 0 ≤ (s : ℝ) / T := by positivity
  have hb : Real.sqrt (S / (s : ℝ)) ≤ refreshedCostBound m s :=
    refreshed_average_expected_squared_cost_rms_le hm hsN
  have hscale := scaled_refreshedBound_le
    (m := (m : ℝ)) (n := (leafCount m : ℝ)) (a := (parameterA m : ℝ))
    (show (0 : ℝ) < leafCount m by unfold leafCount; positivity)
    (parameterA_cast_pos hm).le hs hsT
  change Real.sqrt (S / (T : ℝ)) ≤ _
  calc
    Real.sqrt (S / (T : ℝ)) =
        Real.sqrt ((s : ℝ) / T) * Real.sqrt (S / (s : ℝ)) := by
      rw [← Real.sqrt_mul hr0]
      congr 1
      field_simp [hs.ne', hTR.ne']
    _ ≤ Real.sqrt ((s : ℝ) / T) * refreshedCostBound m s :=
      mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
    _ ≤ refreshedCostBound m T := hscale

/-- Equation (arbitrary-mean), with the exact joined continuous process. -/
theorem expected_joined_mean_le_explicit_bound
    {m T : ℕ} (hm : 2 ≤ m) (hT : m < T)
    (initial : RefreshSupply (treeDepth m) m) (demand : Fin m → ℝ)
    (hdemand : ∀ j, demand j ∈ Icc (0 : ℝ) 1) :
    (∫ path, joinedTrajectoryAverageCost initial demand (parameterA m : ℝ) (by omega) T path
      ∂trajectoryLaw (L := treeDepth m) (parameterA m : ℝ)
        (SupplyConfiguration.canonicalFallback (by omega))) ≤
      meanBound m (leafCount m) (parameterA m) T := by
  rw [integral_joinedTrajectoryAverageCost, add_div]
  have hinit := div_le_div_of_nonneg_right
    (initializationMatchingCost_le_card initial demand hdemand)
    (show (0 : ℝ) ≤ T by positivity)
  have htail := tail_expected_mean_contribution_le hm hT
  have hs := add_le_add hinit htail
  simpa only [meanBound, refreshedCostBound, add_assoc] using hs

/-- Equation (arbitrary-rms), a bound on the square root of the averaged second moment. -/
theorem sqrt_expected_joined_squared_le_explicit_bound
    {m T : ℕ} (hm : 2 ≤ m) (hT : m < T)
    (initial : RefreshSupply (treeDepth m) m) (demand : Fin m → ℝ)
    (hdemand : ∀ j, demand j ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (∫ path,
      joinedTrajectoryAverageSquaredCost initial demand (parameterA m : ℝ) (by omega) T path
      ∂trajectoryLaw (L := treeDepth m) (parameterA m : ℝ)
        (SupplyConfiguration.canonicalFallback (by omega))) ≤
      rmsBound m (leafCount m) (parameterA m) T := by
  rw [integral_joinedTrajectoryAverageSquaredCost, add_div]
  have hinit0 : 0 ≤ initializationSquaredCost initial demand / (T : ℝ) :=
    div_nonneg (initializationSquaredCost_nonneg initial demand) (by positivity)
  have htail0 : 0 ≤ (∑ t ∈ Finset.range (T - m),
      trajectoryExpectedSquaredCost (L := treeDepth m) (m := m) (parameterA m : ℝ) (by omega)
        (SupplyConfiguration.canonicalFallback (by omega)) t) / (T : ℝ) := by
    apply div_nonneg
    · exact Finset.sum_nonneg fun t _ => trajectoryExpectedSquaredCost_nonneg _ _ _ t
    · positivity
  have hsplit := sqrt_add_bound hinit0 htail0
  have hinit := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (initializationSquaredCost_le_card initial demand hdemand)
    (show (0 : ℝ) ≤ T by positivity))
  have htail := tail_expected_squared_contribution_le hm hT
  exact hsplit.trans (by
    simpa only [rmsBound, refreshedCostBound, add_assoc] using add_le_add hinit htail)

theorem expected_joined_rms_le_explicit_bound
    {m T : ℕ} (hm : 2 ≤ m) (hT : m < T)
    (initial : RefreshSupply (treeDepth m) m) (demand : Fin m → ℝ)
    (hdemand : ∀ j, demand j ∈ Icc (0 : ℝ) 1) :
    (∫ path, joinedTrajectoryRMSCost initial demand (parameterA m : ℝ) (by omega) T path
      ∂trajectoryLaw (L := treeDepth m) (parameterA m : ℝ)
        (SupplyConfiguration.canonicalFallback (by omega))) ≤
      rmsBound m (leafCount m) (parameterA m) T :=
  (expected_joinedTrajectoryRMSCost_le initial demand hdemand _ (by omega) T hT.le).trans
    (sqrt_expected_joined_squared_le_explicit_bound hm hT initial demand hdemand)

theorem expected_joined_mean_le_log
    {m T : ℕ} (hm : 2 ≤ m) (hT : m ^ 2 ≤ T)
    (initial : RefreshSupply (treeDepth m) m) (demand : Fin m → ℝ)
    (hdemand : ∀ j, demand j ∈ Icc (0 : ℝ) 1) :
    (∫ path, joinedTrajectoryAverageCost initial demand (parameterA m : ℝ) (by omega) T path
      ∂trajectoryLaw (L := treeDepth m) (parameterA m : ℝ)
        (SupplyConfiguration.canonicalFallback (by omega))) ≤
      universalConstant * Real.log (m : ℝ) / (m : ℝ) := by
  have hTm : m < T := by nlinarith
  exact (expected_joined_mean_le_explicit_bound hm hTm initial demand hdemand).trans
    (parameterized_meanBound_le_log hm hT)

theorem expected_joined_rms_le_log
    {m T : ℕ} (hm : 2 ≤ m) (hT : m ^ 3 ≤ T)
    (initial : RefreshSupply (treeDepth m) m) (demand : Fin m → ℝ)
    (hdemand : ∀ j, demand j ∈ Icc (0 : ℝ) 1) :
    (∫ path, joinedTrajectoryRMSCost initial demand (parameterA m : ℝ) (by omega) T path
      ∂trajectoryLaw (L := treeDepth m) (parameterA m : ℝ)
        (SupplyConfiguration.canonicalFallback (by omega))) ≤
      universalConstant * Real.log (m : ℝ) / (m : ℝ) := by
  have hTm : m < T := by nlinarith [sq_nonneg (m : ℤ)]
  exact (expected_joined_rms_le_explicit_bound hm hTm initial demand hdemand).trans
    (parameterized_rmsBound_le_log hm hT)

end

end TightBound.ContinuousProcess
