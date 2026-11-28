import TightBound.JoinedTrajectory
import TightBound.ProbabilityBounds

open FD1D
open MeasureTheory Set
open scoped BigOperators

namespace TightBound.ContinuousProcess

noncomputable section

variable {L m : ℕ}

def initializationSquaredCost (initial : RefreshSupply L m) (demand : Fin m → ℝ) : ℝ :=
  ∑ j, |demand j - initial.location j| ^ 2

theorem initializationSquaredCost_nonneg
    (initial : RefreshSupply L m) (demand : Fin m → ℝ) :
    0 ≤ initializationSquaredCost initial demand :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem initializationSquaredCost_le_card
    (initial : RefreshSupply L m) (demand : Fin m → ℝ)
    (hdemand : ∀ j, demand j ∈ Icc (0 : ℝ) 1) :
    initializationSquaredCost initial demand ≤ (m : ℝ) := by
  have hs : ∑ j : Fin m, |demand j - initial.location j| ^ 2 ≤ ∑ _j : Fin m, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    have h := abs_sub_le_one_of_mem_unit (hdemand j) (initial.location_mem_unit j)
    nlinarith [abs_nonneg (demand j - initial.location j)]
  simpa [initializationSquaredCost] using hs

theorem initializationSquaredCost_eq_joined
    (initial : RefreshSupply L m) (demand : Fin m → ℝ)
    (path : ℕ → ProcessState m) :
    initializationSquaredCost initial demand =
      ∑ j, joinedInitializationStepCost initial demand path j ^ 2 := by
  simp [initializationSquaredCost]

theorem pathProcessSquaredCost_integrable
    (a : ℝ) (fallback : Fin m) (t : ℕ) :
    Integrable (fun path : ℕ → ProcessState m => processSquaredCost L a fallback (path t))
      (trajectoryLaw (L := L) a fallback) := by
  apply Integrable.of_bound
    ((processSquaredCost_measurable L a fallback).comp
      (measurable_pi_apply t)).aestronglyMeasurable 1
  filter_upwards with path
  change |processSquaredCost L a fallback (path t)| ≤ 1
  rw [abs_of_nonneg (processSquaredCost_nonneg L a fallback (path t))]
  exact processSquaredCost_le_one L a fallback (path t)

/-- Average squared actual matching distances, including the first `m` replacements.
Its intended full-horizon use has `m ≤ T`. -/
def joinedTrajectoryAverageSquaredCost
    (initial : RefreshSupply L m) (demand : Fin m → ℝ)
    (a : ℝ) (hm : 0 < m) (T : ℕ) (path : ℕ → ProcessState m) : ℝ :=
  (initializationSquaredCost initial demand +
    ∑ t ∈ Finset.range (T - m),
      processSquaredCost L a (SupplyConfiguration.canonicalFallback hm) (path t)) / (T : ℝ)

def joinedTrajectoryRMSCost
    (initial : RefreshSupply L m) (demand : Fin m → ℝ)
    (a : ℝ) (hm : 0 < m) (T : ℕ) (path : ℕ → ProcessState m) : ℝ :=
  Real.sqrt (joinedTrajectoryAverageSquaredCost initial demand a hm T path)

theorem joinedTrajectoryAverageSquaredCost_measurable
    (initial : RefreshSupply L m) (demand : Fin m → ℝ)
    (a : ℝ) (hm : 0 < m) (T : ℕ) :
    Measurable (joinedTrajectoryAverageSquaredCost initial demand a hm T) := by
  unfold joinedTrajectoryAverageSquaredCost
  apply Measurable.div_const
  apply Measurable.add measurable_const
  apply Finset.measurable_sum
  intro t _
  exact (processSquaredCost_measurable L a _).comp (measurable_pi_apply t)

theorem joinedTrajectoryAverageSquaredCost_nonneg
    (initial : RefreshSupply L m) (demand : Fin m → ℝ)
    (a : ℝ) (hm : 0 < m) (T : ℕ) (path : ℕ → ProcessState m) :
    0 ≤ joinedTrajectoryAverageSquaredCost initial demand a hm T path := by
  apply div_nonneg
  · exact add_nonneg (initializationSquaredCost_nonneg initial demand)
      (Finset.sum_nonneg fun t _ => processSquaredCost_nonneg L a _ (path t))
  · positivity

theorem joinedTrajectoryAverageSquaredCost_le_one
    (initial : RefreshSupply L m) (demand : Fin m → ℝ)
    (hdemand : ∀ j, demand j ∈ Icc (0 : ℝ) 1)
    (a : ℝ) (hm : 0 < m) (T : ℕ) (hT : m ≤ T) (path : ℕ → ProcessState m) :
    joinedTrajectoryAverageSquaredCost initial demand a hm T path ≤ 1 := by
  have hTR : 0 < (T : ℝ) := by exact_mod_cast hm.trans_le hT
  apply (div_le_one hTR).mpr
  have hi := initializationSquaredCost_le_card initial demand hdemand
  have hs := Finset.sum_le_sum (s := Finset.range (T - m))
    (fun t _ => processSquaredCost_le_one L a (SupplyConfiguration.canonicalFallback hm) (path t))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
  have ht : (m : ℝ) + ((T - m : ℕ) : ℝ) = (T : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le hT
  linarith

theorem joinedTrajectoryAverageSquaredCost_integrable
    (initial : RefreshSupply L m) (demand : Fin m → ℝ)
    (a : ℝ) (hm : 0 < m) (T : ℕ) :
    Integrable (joinedTrajectoryAverageSquaredCost initial demand a hm T)
      (trajectoryLaw (L := L) a (SupplyConfiguration.canonicalFallback hm)) := by
  apply Integrable.div_const
  apply Integrable.add (integrable_const _)
  exact integrable_finsetSum _ (fun t _ => pathProcessSquaredCost_integrable a _ t)

theorem integral_joinedTrajectoryAverageSquaredCost
    (initial : RefreshSupply L m) (demand : Fin m → ℝ)
    (a : ℝ) (hm : 0 < m) (T : ℕ) :
    (∫ path, joinedTrajectoryAverageSquaredCost initial demand a hm T path
      ∂trajectoryLaw (L := L) a (SupplyConfiguration.canonicalFallback hm)) =
      (initializationSquaredCost initial demand +
        ∑ t ∈ Finset.range (T - m),
          trajectoryExpectedSquaredCost (L := L) a hm
            (SupplyConfiguration.canonicalFallback hm) t) / (T : ℝ) := by
  unfold joinedTrajectoryAverageSquaredCost
  rw [integral_div, integral_add (integrable_const _)
    (integrable_finsetSum _ (fun t _ => pathProcessSquaredCost_integrable a _ t)),
    integral_finsetSum _ (fun t _ => pathProcessSquaredCost_integrable a _ t)]
  simp [trajectoryExpectedSquaredCost]

theorem expected_joinedTrajectoryRMSCost_le
    (initial : RefreshSupply L m) (demand : Fin m → ℝ)
    (hdemand : ∀ j, demand j ∈ Icc (0 : ℝ) 1)
    (a : ℝ) (hm : 0 < m) (T : ℕ) (hT : m ≤ T) :
    (∫ path, joinedTrajectoryRMSCost initial demand a hm T path
      ∂trajectoryLaw (L := L) a (SupplyConfiguration.canonicalFallback hm)) ≤
      Real.sqrt (∫ path, joinedTrajectoryAverageSquaredCost initial demand a hm T path
        ∂trajectoryLaw (L := L) a (SupplyConfiguration.canonicalFallback hm)) :=
  TightBound.bounded_integral_sqrt_le_sqrt_integral _
    (joinedTrajectoryAverageSquaredCost initial demand a hm T)
    (joinedTrajectoryAverageSquaredCost_measurable initial demand a hm T)
    (joinedTrajectoryAverageSquaredCost_nonneg initial demand a hm T)
    (joinedTrajectoryAverageSquaredCost_le_one initial demand hdemand a hm T hT)

end

end TightBound.ContinuousProcess
