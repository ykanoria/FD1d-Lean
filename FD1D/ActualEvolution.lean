import FD1D.Evolution
import FD1D.Main
import FD1D.SpatialRefresh

namespace FD1D

noncomputable section

open scoped BigOperators
open MeasureTheory

/-!
# Actual finite-history inventory process

The finite history law records the random deleted and arrived leaves.  An
arrival strategy supplies an arbitrary point inside each arrived cell.
Recursively applying `actualLeafStep` then produces one genuine evolving
labeled inventory.  The result is robust to every such within-cell strategy,
including extra history carried by continuous replenishment coordinates.
-/

namespace HierarchicalDynamics

variable {L m : ℕ}

/-- A nonanticipating choice of the actual replenishment point after each
finite leaf history, certified to lie in the sampled arrival cell. -/
structure SpatialArrivalStrategy (L m : ℕ) where
  point :
    {t : ℕ} → FiniteHistory L m t →
      DyadicNode L → DyadicNode L → ℝ
  point_mem_cell :
    ∀ {t : ℕ} (h : FiniteHistory L m t) deleted arrived,
      point h deleted arrived ∈ dyadicCell arrived

namespace SpatialArrivalStrategy

/-- A canonical strategy placing each replenishment at the midpoint of its
sampled dyadic cell. -/
def midpoint (L m : ℕ) : SpatialArrivalStrategy L m where
  point _ _ arrived :=
    dyadicCellLeft arrived + dyadicCellWidth L / 2
  point_mem_cell _ _ arrived := by
    rw [dyadicCell]
    constructor
    · linarith [dyadicCellWidth_pos L]
    · linarith [dyadicCellWidth_pos L]

end SpatialArrivalStrategy

/-- The concrete labeled configuration obtained after a finite history. -/
def actualHistoryConfiguration
    (R : SpatialReplenishmentCoordinates L m)
    (A : SpatialArrivalStrategy L m) (hm : 0 < m) :
    {t : ℕ} → FiniteHistory L m t → SupplyConfiguration L m
  | 0, .initial assignment => R.configuration assignment
  | _ + 1, .extend h deleted arrived =>
      actualLeafStep (actualHistoryConfiguration R A hm h)
        (SupplyConfiguration.canonicalFallback hm)
        deleted arrived (A.point h deleted arrived)
        (A.point_mem_cell h deleted arrived)

@[simp]
theorem actualHistoryConfiguration_initial
    (R : SpatialReplenishmentCoordinates L m)
    (A : SpatialArrivalStrategy L m) (hm : 0 < m)
    (assignment : DyadicAssignment L m) :
    actualHistoryConfiguration R A hm (.initial assignment) =
      R.configuration assignment :=
  rfl

@[simp]
theorem actualHistoryConfiguration_extend
    (R : SpatialReplenishmentCoordinates L m)
    (A : SpatialArrivalStrategy L m) (hm : 0 < m)
    {t : ℕ} (h : FiniteHistory L m t)
    (deleted arrived : DyadicNode L) :
    actualHistoryConfiguration R A hm (.extend h deleted arrived) =
      actualLeafStep (actualHistoryConfiguration R A hm h)
        (SupplyConfiguration.canonicalFallback hm)
        deleted arrived (A.point h deleted arrived)
        (A.point_mem_cell h deleted arrived) :=
  rfl

/-- The pathwise actual updates form a certified spatial evolution. -/
def actualSpatialEvolution
    (R : SpatialReplenishmentCoordinates L m)
    (A : SpatialArrivalStrategy L m) (hm : 0 < m) :
    SpatialEvolution L m where
  configuration := actualHistoryConfiguration R A hm
  initial_countState assignment := by
    simp
  next_countState h deleted arrived := by
    simp

@[simp]
theorem actualSpatialEvolution_configuration
    (R : SpatialReplenishmentCoordinates L m)
    (A : SpatialArrivalStrategy L m) (hm : 0 < m)
    {t : ℕ} (h : FiniteHistory L m t) :
    (actualSpatialEvolution R A hm).configuration h =
      actualHistoryConfiguration R A hm h :=
  rfl

/-- The actual labeled process has exactly the refreshed finite count-chain
marginal at every deterministic time. -/
theorem actualHistoryConfiguration_countState_law
    (R : SpatialReplenishmentCoordinates L m)
    (A : SpatialArrivalStrategy L m)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (t : ℕ) :
    (finiteHistoryLaw a ha hm t).map
        (fun h => (actualHistoryConfiguration R A hm h).countState) =
      (kernel (L := L) (m := m) a ha hm).iterate t
        (refreshedLaw L m) :=
  (actualSpatialEvolution R A hm).configuration_countState_law
    a ha hm t

/-- The terminal configuration of the explicit initialization schedule is
exactly the time-zero configuration of the actual history process, label by
label. -/
theorem initialization_joins_actualHistory
    (initial : RefreshSupply L m)
    (R : SpatialReplenishmentCoordinates L m)
    (A : SpatialArrivalStrategy L m) (hm : 0 < m)
    (assignment : DyadicAssignment L m) :
    (∀ j,
        (initial.refresh
          (R.toReplenishmentCoordinates.supply assignment) m).location j =
            (actualHistoryConfiguration R A hm
              (.initial assignment)).location j) ∧
      (∀ j,
        (initial.refresh
          (R.toReplenishmentCoordinates.supply assignment) m).leaf j =
            (actualHistoryConfiguration R A hm
              (.initial assignment)).leaf j) := by
  constructor
  · intro j
    exact R.refresh_terminal_location initial assignment j
  · intro j
    exact R.refresh_terminal_leaf initial assignment j

/-- One-period expected cost of the explicit actual history process. -/
def actualHistoryExpectedCost
    (R : SpatialReplenishmentCoordinates L m)
    (A : SpatialArrivalStrategy L m)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (t : ℕ) : ℝ :=
  (finiteHistoryLaw a ha hm t).expect
    ((actualSpatialEvolution R A hm).configuredCost a hm)

/-- At each time, the explicit process cost is bounded by the corresponding
refreshed count-law transport envelope. -/
theorem actualHistoryExpectedCost_le_envelope
    (R : SpatialReplenishmentCoordinates L m)
    (A : SpatialArrivalStrategy L m)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (t : ℕ) :
    actualHistoryExpectedCost R A a ha hm t ≤
      ((kernel (L := L) (m := m) a ha hm).iterate t
        (refreshedLaw L m)).expect (stateTransportEnvelope a) :=
  (actualSpatialEvolution R A hm).expected_configuredCost_le_transportEnvelope
    a ha hm t

end HierarchicalDynamics

/-- For `T ≥ m²`, the explicit evolving labeled process has average expected
actual-point cost at most `6a/m`, uniformly over all compatible replenishment
coordinates and all nonanticipating within-cell arrival strategies. -/
theorem finite_average_expected_actualHistoryCost_le_six
    {m T : ℕ} (hm : 1 ≤ m) (hT : m ^ 2 ≤ T)
    (R : SpatialReplenishmentCoordinates (treeDepth m) m)
    (A : HierarchicalDynamics.SpatialArrivalStrategy
      (treeDepth m) m) :
    (∑ t ∈ Finset.range T,
        HierarchicalDynamics.actualHistoryExpectedCost
          R A (parameterA m : ℝ) (parameterA_cast_pos hm)
            (by omega) t) / (T : ℝ) ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  have ha := parameterA_cast_pos hm
  have hmpos : 0 < m := by omega
  have hone (t : ℕ) :
      HierarchicalDynamics.actualHistoryExpectedCost
          R A (parameterA m : ℝ) ha hmpos t ≤
        (refreshedIterate m hm t).expect
          (HierarchicalDynamics.actualCostEnvelope
            (L := treeDepth m) (m := m)
            (parameterA m : ℝ)) := by
    have h :=
      HierarchicalDynamics.actualHistoryExpectedCost_le_envelope
        R A (parameterA m : ℝ) ha hmpos t
    change
      HierarchicalDynamics.actualHistoryExpectedCost
          R A (parameterA m : ℝ) ha hmpos t ≤
        ((HierarchicalDynamics.kernel
          (L := treeDepth m) (m := m)
          (parameterA m : ℝ) ha hmpos).iterate t
            (refreshedLaw (treeDepth m) m)).expect
          (HierarchicalDynamics.actualCostEnvelope
            (L := treeDepth m) (m := m)
            (parameterA m : ℝ))
    have hEnvelope :
        HierarchicalDynamics.actualCostEnvelope
            (L := treeDepth m) (m := m) (parameterA m : ℝ) =
          HierarchicalDynamics.stateTransportEnvelope
            (L := treeDepth m) (m := m) (parameterA m : ℝ) :=
      rfl
    rw [hEnvelope]
    exact h
  have hsum :
      (∑ t ∈ Finset.range T,
          HierarchicalDynamics.actualHistoryExpectedCost
            R A (parameterA m : ℝ) ha hmpos t) ≤
        ∑ t ∈ Finset.range T,
          (refreshedIterate m hm t).expect
            (HierarchicalDynamics.actualCostEnvelope
              (L := treeDepth m) (m := m)
              (parameterA m : ℝ)) :=
    Finset.sum_le_sum fun t _ => hone t
  calc
    (∑ t ∈ Finset.range T,
        HierarchicalDynamics.actualHistoryExpectedCost
          R A (parameterA m : ℝ) ha hmpos t) / (T : ℝ) ≤
        (∑ t ∈ Finset.range T,
          (refreshedIterate m hm t).expect
            (HierarchicalDynamics.actualCostEnvelope
              (L := treeDepth m) (m := m)
              (parameterA m : ℝ))) / (T : ℝ) :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ ≤ 6 * (parameterA m : ℝ) / (m : ℝ) :=
      finite_average_expected_actualCostEnvelope_le_six hm hT

/--
The complete arbitrary-initialization result for one explicit evolving
spatial inventory.  The first `m` scheduled matches refresh every original
label; the remaining history process costs at most `7a/m` on average.
-/
theorem finite_horizon_expected_actualHistoryCost_le_seven
    {m N : ℕ} (hm : 1 ≤ m) (hN : 2 * m ^ 2 ≤ N)
    (initial : RefreshSupply (treeDepth m) m)
    (R : SpatialReplenishmentCoordinates (treeDepth m) m)
    (demand : Fin m → ℝ)
    (hdemand : ∀ j, demand j ∈ Set.Icc (0 : ℝ) 1)
    (A : HierarchicalDynamics.SpatialArrivalStrategy
      (treeDepth m) m) :
    refreshCountLaw initial R.toReplenishmentCoordinates m =
        refreshedLaw (treeDepth m) m ∧
      (initializationMatchingCost initial demand +
          ∑ t ∈ Finset.range (N - m),
            HierarchicalDynamics.actualHistoryExpectedCost
              R A (parameterA m : ℝ) (parameterA_cast_pos hm)
                (by omega) t) / (N : ℝ) ≤
        7 * (parameterA m : ℝ) / (m : ℝ) := by
  constructor
  · exact SpatialReplenishmentCoordinates.refreshCountLaw_at_card initial R
  · have hmpos : 0 < m := by omega
    have hmreal : 0 < (m : ℝ) := by exact_mod_cast hmpos
    have hMain : m ^ 2 ≤ N - m :=
      main_horizon_long_enough hm hN
    have hMainPos : 0 < N - m := by
      have : 0 < m ^ 2 := pow_pos hmpos 2
      omega
    have hMainRealPos : 0 < ((N - m : ℕ) : ℝ) := by
      exact_mod_cast hMainPos
    have hNpos : 0 < N := by omega
    have hNrealPos : 0 < (N : ℝ) := by exact_mod_cast hNpos
    let mainSum : ℝ :=
      ∑ t ∈ Finset.range (N - m),
        HierarchicalDynamics.actualHistoryExpectedCost
          R A (parameterA m : ℝ) (parameterA_cast_pos hm) hmpos t
    let rate : ℝ :=
      6 * (parameterA m : ℝ) / (m : ℝ)
    have haverage :
        mainSum / ((N - m : ℕ) : ℝ) ≤ rate :=
      finite_average_expected_actualHistoryCost_le_six hm hMain R A
    have hmainSum :
        mainSum ≤ rate * ((N - m : ℕ) : ℝ) :=
      (div_le_iff₀ hMainRealPos).mp haverage
    have hMainLeN : ((N - m : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.sub_le N m
    have hrate : 0 ≤ rate := by
      dsimp [rate]
      positivity
    have hmainScaled : mainSum / (N : ℝ) ≤ rate := by
      apply (div_le_iff₀ hNrealPos).2
      exact hmainSum.trans
        (mul_le_mul_of_nonneg_left hMainLeN hrate)
    have hinit :
        initializationMatchingCost initial demand ≤ (m : ℝ) :=
      initializationMatchingCost_le_card initial demand hdemand
    have hinitScaled :
        initializationMatchingCost initial demand / (N : ℝ) ≤
          (m : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right hinit hNrealPos.le
    have haOne : (1 : ℝ) ≤ (parameterA m : ℝ) := by
      exact_mod_cast parameterA_pos hm
    have hNsqReal : (m : ℝ) ^ 2 ≤ (N : ℝ) := by
      exact_mod_cast (show m ^ 2 ≤ N by omega)
    have hfinal :
        (m : ℝ) / (N : ℝ) + rate ≤
          7 * (parameterA m : ℝ) / (m : ℝ) :=
      initialization_average_bound
        haOne hmreal hNsqReal (le_refl rate)
    change
      (initializationMatchingCost initial demand + mainSum) / (N : ℝ) ≤
        7 * (parameterA m : ℝ) / (m : ℝ)
    calc
      (initializationMatchingCost initial demand + mainSum) / (N : ℝ) =
          initializationMatchingCost initial demand / (N : ℝ) +
            mainSum / (N : ℝ) := by ring
      _ ≤ (m : ℝ) / (N : ℝ) + rate :=
        add_le_add hinitScaled hmainScaled
      _ ≤ 7 * (parameterA m : ℝ) / (m : ℝ) := hfinal

/--
Randomizing all compatible within-cell coordinates cannot worsen the bound.
The seed may encode an arbitrary correlated table of initialization and
future arrival coordinates, so this covers continuous replenishment
locations after conditioning on their dyadic leaf history.
-/
theorem finite_horizon_expected_randomizedActualHistoryCost_le_seven
    {m N : ℕ} (hm : 1 ≤ m) (hN : 2 * m ^ 2 ≤ N)
    (initial : RefreshSupply (treeDepth m) m)
    (demand : Fin m → ℝ)
    (hdemand : ∀ j, demand j ∈ Set.Icc (0 : ℝ) 1)
    {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P]
    (R : S → SpatialReplenishmentCoordinates (treeDepth m) m)
    (A : S → HierarchicalDynamics.SpatialArrivalStrategy
      (treeDepth m) m)
    (hintegrable : Integrable (fun s =>
      (initializationMatchingCost initial demand +
          ∑ t ∈ Finset.range (N - m),
            HierarchicalDynamics.actualHistoryExpectedCost
              (R s) (A s) (parameterA m : ℝ)
                (parameterA_cast_pos hm) (by omega) t) / (N : ℝ)) P) :
    (∀ s,
        refreshCountLaw initial
            (R s).toReplenishmentCoordinates m =
          refreshedLaw (treeDepth m) m) ∧
      (∫ s,
        (initializationMatchingCost initial demand +
            ∑ t ∈ Finset.range (N - m),
              HierarchicalDynamics.actualHistoryExpectedCost
                (R s) (A s) (parameterA m : ℝ)
                  (parameterA_cast_pos hm) (by omega) t) / (N : ℝ) ∂P) ≤
        7 * (parameterA m : ℝ) / (m : ℝ) := by
  constructor
  · intro s
    exact (finite_horizon_expected_actualHistoryCost_le_seven
      hm hN initial (R s) demand hdemand (A s)).1
  · have hpoint (s : S) :
        (initializationMatchingCost initial demand +
            ∑ t ∈ Finset.range (N - m),
              HierarchicalDynamics.actualHistoryExpectedCost
                (R s) (A s) (parameterA m : ℝ)
                  (parameterA_cast_pos hm) (by omega) t) / (N : ℝ) ≤
          7 * (parameterA m : ℝ) / (m : ℝ) :=
      (finite_horizon_expected_actualHistoryCost_le_seven
        hm hN initial (R s) demand hdemand (A s)).2
    have hconst :
        Integrable
          (fun _ : S => 7 * (parameterA m : ℝ) / (m : ℝ)) P :=
      integrable_const _
    calc
      (∫ s,
        (initializationMatchingCost initial demand +
            ∑ t ∈ Finset.range (N - m),
              HierarchicalDynamics.actualHistoryExpectedCost
                (R s) (A s) (parameterA m : ℝ)
                  (parameterA_cast_pos hm) (by omega) t) / (N : ℝ) ∂P) ≤
          ∫ _ : S, 7 * (parameterA m : ℝ) / (m : ℝ) ∂P :=
        integral_mono hintegrable hconst hpoint
      _ = 7 * (parameterA m : ℝ) / (m : ℝ) := by simp

end

end FD1D
