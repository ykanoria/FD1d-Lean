import FD1D.JoinedTrajectory

namespace FD1D

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace ContinuousProcess

/-!
# Fully random initialization demands

The first `m` demand coordinates have the iid uniform spatial law.  They are
sampled independently of the existing post-refresh continuous trajectory.
-/

/-- The iid initialization demands and post-refresh trajectory, independently coupled. -/
def randomInitializationProductLaw
    {m : ℕ} (hm : 1 ≤ m) :
    Measure
      (SpatialState m × (ℕ → ProcessState m)) :=
  (initialSpatialLaw m).prod
    (trajectoryLaw
      (L := treeDepth m) (m := m) (parameterA m : ℝ)
      (SupplyConfiguration.canonicalFallback (by omega)))

instance randomInitializationProductLaw.isProbabilityMeasure
    {m : ℕ} (hm : 1 ≤ m) :
    IsProbabilityMeasure (randomInitializationProductLaw hm) := by
  unfold randomInitializationProductLaw
  infer_instance

/-- Full initialized average cost as an observable of a demand vector and a trajectory. -/
def randomJoinedTrajectoryAverageCost
    {m : ℕ} (hm : 1 ≤ m)
    (initial : RefreshSupply (treeDepth m) m) (N : ℕ)
    (z : SpatialState m × (ℕ → ProcessState m)) : ℝ :=
  joinedTrajectoryAverageCost initial (fun j => (z.1 j : ℝ))
    (parameterA m : ℝ) (by omega) N z.2

/-- The initialization matching cost is measurable in its continuous demand vector. -/
theorem initializationDemandCost_measurable
    {L m : ℕ} (initial : RefreshSupply L m) :
    Measurable
      (fun d : SpatialState m =>
        initializationMatchingCost initial (fun j => (d j : ℝ))) := by
  unfold initializationMatchingCost
  apply Finset.measurable_sum
  intro j hj
  exact ((spatialCoordinate_measurable j).sub measurable_const).abs

/-- Joint measurability of the fully random initialized path cost. -/
theorem randomJoinedTrajectoryAverageCost_measurable
    {m : ℕ} (hm : 1 ≤ m)
    (initial : RefreshSupply (treeDepth m) m) (N : ℕ) :
    Measurable (randomJoinedTrajectoryAverageCost hm initial N) := by
  have hinit :
      Measurable
        (fun z : SpatialState m × (ℕ → ProcessState m) =>
          initializationMatchingCost initial (fun j => (z.1 j : ℝ))) :=
    (initializationDemandCost_measurable initial).comp measurable_fst
  have hmain :
      Measurable
        (fun z : SpatialState m × (ℕ → ProcessState m) =>
          ∑ t ∈ Finset.range (N - m),
            processCost (treeDepth m) (parameterA m : ℝ)
              (SupplyConfiguration.canonicalFallback (by omega)) (z.2 t)) := by
    apply Finset.measurable_sum
    intro t ht
    exact
      (processCost_measurable
        (treeDepth m) (parameterA m : ℝ)
        (SupplyConfiguration.canonicalFallback (by omega))).comp
          ((measurable_pi_apply t).comp measurable_snd)
  have hmeas := (hinit.add hmain).div_const (N : ℝ)
  have hfun :
      randomJoinedTrajectoryAverageCost hm initial N =
        fun z : SpatialState m × (ℕ → ProcessState m) =>
          (initializationMatchingCost initial (fun j => (z.1 j : ℝ)) +
            ∑ t ∈ Finset.range (N - m),
              processCost (treeDepth m) (parameterA m : ℝ)
                (SupplyConfiguration.canonicalFallback (by omega))
                (z.2 t)) / (N : ℝ) := by
    funext z
    simp [randomJoinedTrajectoryAverageCost, joinedTrajectoryAverageCost,
      initializationMatchingCost]
  rw [hfun]
  exact hmeas

private theorem initializationDemandCost_integrable
    {L m : ℕ} (initial : RefreshSupply L m) :
    Integrable
      (fun d : SpatialState m =>
        initializationMatchingCost initial (fun j => (d j : ℝ)))
      (initialSpatialLaw m) := by
  apply Integrable.of_bound
    (initializationDemandCost_measurable initial).aestronglyMeasurable (m : ℝ)
  filter_upwards with d
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · exact initializationMatchingCost_le_card initial
      (fun j => (d j : ℝ)) (fun j => (d j).property)
  · unfold initializationMatchingCost
    exact Finset.sum_nonneg fun j hj => abs_nonneg _

/-- The joint initialized cost is integrable on the independent product law. -/
theorem randomJoinedTrajectoryAverageCost_integrable
    {m : ℕ} (hm : 1 ≤ m)
    (initial : RefreshSupply (treeDepth m) m) (N : ℕ) :
    Integrable
      (randomJoinedTrajectoryAverageCost hm initial N)
      (randomInitializationProductLaw hm) := by
  let P : Measure (ℕ → ProcessState m) :=
    trajectoryLaw
      (L := treeDepth m) (m := m) (parameterA m : ℝ)
      (SupplyConfiguration.canonicalFallback (by omega))
  have hinit :
      Integrable
        (fun d : SpatialState m =>
          initializationMatchingCost initial (fun j => (d j : ℝ)))
        (initialSpatialLaw m) :=
    initializationDemandCost_integrable initial
  have hmain :
      Integrable
        (fun path : ℕ → ProcessState m =>
          ∑ t ∈ Finset.range (N - m),
            processCost (treeDepth m) (parameterA m : ℝ)
              (SupplyConfiguration.canonicalFallback (by omega)) (path t))
        P := by
    apply integrable_finsetSum
    intro t ht
    exact pathProcessCost_integrable
      (L := treeDepth m) (m := m) (parameterA m : ℝ)
      (SupplyConfiguration.canonicalFallback (by omega)) t
  have hprod :
      Integrable
        (fun z : SpatialState m × (ℕ → ProcessState m) =>
          (initializationMatchingCost initial (fun j => (z.1 j : ℝ)) +
            ∑ t ∈ Finset.range (N - m),
              processCost (treeDepth m) (parameterA m : ℝ)
                (SupplyConfiguration.canonicalFallback (by omega))
                (z.2 t)) / (N : ℝ))
        ((initialSpatialLaw m).prod P) :=
    ((hinit.comp_fst P).add
      (hmain.comp_snd (initialSpatialLaw m))).div_const (N : ℝ)
  refine hprod.congr ?_
  filter_upwards with z
  simp only [randomJoinedTrajectoryAverageCost,
    joinedTrajectoryAverageCost, sum_joinedInitializationStepCost]

/-- The fully random expected initialized average, written as a nested integral. -/
def randomInitializedExpectedAverageCost
    {m : ℕ} (hm : 1 ≤ m)
    (initial : RefreshSupply (treeDepth m) m) (N : ℕ) : ℝ :=
  ∫ d : SpatialState m,
    ∫ path : ℕ → ProcessState m,
      joinedTrajectoryAverageCost initial (fun j => (d j : ℝ))
        (parameterA m : ℝ) (by omega) N path
      ∂trajectoryLaw
        (L := treeDepth m) (m := m) (parameterA m : ℝ)
        (SupplyConfiguration.canonicalFallback (by omega))
    ∂initialSpatialLaw m

/-- Fubini identifies the nested expectation with expectation under the product law. -/
theorem randomInitializedExpectedAverageCost_eq_productIntegral
    {m : ℕ} (hm : 1 ≤ m)
    (initial : RefreshSupply (treeDepth m) m) (N : ℕ) :
    randomInitializedExpectedAverageCost hm initial N =
      ∫ z, randomJoinedTrajectoryAverageCost hm initial N z
        ∂randomInitializationProductLaw hm := by
  have hint :=
    randomJoinedTrajectoryAverageCost_integrable hm initial N
  exact (integral_prod _ hint).symm

/--
With iid uniform initialization demands independent of the post-refresh path,
the expected full-horizon average cost is at most `7a/m`.
-/
theorem randomInitializedExpectedAverageCost_le_seven
    {m N : ℕ} (hm : 1 ≤ m) (hN : 2 * m ^ 2 ≤ N)
    (initial : RefreshSupply (treeDepth m) m) :
    randomInitializedExpectedAverageCost hm initial N ≤
      7 * (parameterA m : ℝ) / (m : ℝ) := by
  let P : Measure (ℕ → ProcessState m) :=
    trajectoryLaw
      (L := treeDepth m) (m := m) (parameterA m : ℝ)
      (SupplyConfiguration.canonicalFallback (by omega))
  let f : SpatialState m × (ℕ → ProcessState m) → ℝ :=
    randomJoinedTrajectoryAverageCost hm initial N
  have hf :
      Integrable f ((initialSpatialLaw m).prod P) := by
    simpa [f, P, randomInitializationProductLaw] using
      (randomJoinedTrajectoryAverageCost_integrable hm initial N)
  have houter :
      Integrable
        (fun d : SpatialState m =>
          ∫ path : ℕ → ProcessState m, f (d, path) ∂P)
        (initialSpatialLaw m) :=
    hf.integral_prod_left
  have hpoint (d : SpatialState m) :
      (∫ path : ℕ → ProcessState m, f (d, path) ∂P) ≤
        7 * (parameterA m : ℝ) / (m : ℝ) := by
    have h :=
      finite_horizon_expected_joinedContinuousTrajectoryCost_le_seven
        hm hN initial (fun j => (d j : ℝ)) (fun j => (d j).property)
    simpa [f, P, randomJoinedTrajectoryAverageCost] using h.2.2.2.2
  change
    (∫ d : SpatialState m,
      ∫ path : ℕ → ProcessState m, f (d, path) ∂P
      ∂initialSpatialLaw m) ≤
        7 * (parameterA m : ℝ) / (m : ℝ)
  calc
    (∫ d : SpatialState m,
        ∫ path : ℕ → ProcessState m, f (d, path) ∂P
        ∂initialSpatialLaw m) ≤
        ∫ _d : SpatialState m,
          7 * (parameterA m : ℝ) / (m : ℝ)
          ∂initialSpatialLaw m :=
      integral_mono houter (integrable_const _) hpoint
    _ = 7 * (parameterA m : ℝ) / (m : ℝ) := by simp

end ContinuousProcess

end

end FD1D
