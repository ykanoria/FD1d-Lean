import FD1D.FinalArithmetic
import FD1D.InvariantTransport
import FD1D.MeasureBridge
import FD1D.Process
import FD1D.Realization
import FD1D.Refresh
import FD1D.UniformArrival
import FD1D.Rates

namespace FD1D

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace HierarchicalDynamics

variable {L m : ℕ}

/--
Conditional matching cost for a concrete within-cell supply configuration
realizing the count state `x`.
-/
def configuredCost (a : ℝ) (hm : 0 < m)
    (C : InventoryState (DyadicNode L) m → SupplyConfiguration L m)
    (x : InventoryState (DyadicNode L) m) : ℝ :=
  (C x).expectedActualDistance (stateDyadicMass a x)
    (SupplyConfiguration.canonicalFallback hm)

/--
A state-only envelope for the actual matching cost.  It is uniform over all
within-cell locations realizing the count state, so it also applies when
those locations retain additional random history not visible in `x`.
-/
def actualCostEnvelope (a : ℝ)
    (x : InventoryState (DyadicNode L) m) : ℝ :=
  1 / ((2 ^ L : ℕ) : ℝ) +
    cdfTransportArea
      (haarCombination (haarNodeLeft (L := L))
        (haarNodeWidth (L := L)) (stateHaarCoefficient a x))

/-- The actual configured-point cost satisfies the canonical Haar pointwise
comparison whenever each configuration realizes its indexing count state. -/
theorem configuredCost_pointwise
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (C : InventoryState (DyadicNode L) m → SupplyConfiguration L m)
    (hC : ∀ x, (C x).countState = x)
    (x : InventoryState (DyadicNode L) m) :
    configuredCost a hm C x ≤
      1 / ((2 ^ L : ℕ) : ℝ) +
        cdfTransportArea
          (haarCombination (haarNodeLeft (L := L))
            (haarNodeWidth (L := L)) (stateHaarCoefficient a x)) := by
  simpa [configuredCost, hC x] using
    stateActualCost_pointwise a ha hm (C x)
      (SupplyConfiguration.canonicalFallback hm)

/-- Every concrete compatible configuration is bounded by the same
state-only actual-cost envelope. -/
theorem configuredCost_le_actualCostEnvelope
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (C : SupplyConfiguration L m)
    (x : InventoryState (DyadicNode L) m)
    (hC : C.countState = x) :
    C.expectedActualDistance (stateDyadicMass a x)
        (SupplyConfiguration.canonicalFallback hm) ≤
      actualCostEnvelope a x := by
  simpa [actualCostEnvelope, hC] using
    stateActualCost_pointwise a ha hm C
      (SupplyConfiguration.canonicalFallback hm)

/-- Selecting a leaf by the demand coordinate and then adding an independent
uniform leaf gives exactly the concrete count transition kernel. -/
theorem configured_transition_eq_kernel
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (C : SupplyConfiguration L m)
    (y : InventoryState (DyadicNode L) m) :
    (∑ deleted, ∑ arrived,
      if InventoryState.move C.countState deleted arrived = y then
        ((stateDyadicMass a C.countState).selectedIndexLaw
          (stateDyadicMass_isProbability a ha hm C.countState)).mass deleted *
          (1 / Fintype.card (DyadicNode L) : ℝ)
      else 0) =
      kernel a ha hm C.countState y := by
  exact C.selectedIndex_transition_eq_kernel
    (stateDyadicMass a C.countState)
    (stateDyadicMass_isProbability a ha hm C.countState)
    (deletionRule a ha hm)
    (stateDyadicMass_leafMass_eq_deletionRule a ha hm C.countState)
    y

/-- Equation (3) for the state-only envelope under any stationary count law. -/
theorem stationary_actualCostEnvelope_equation_three
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hμ : (kernel (L := L) (m := m) a ha hm).IsStationary μ) :
    μ.expect (actualCostEnvelope a) ≤
      1 / ((2 ^ L : ℕ) : ℝ) +
        a / Real.sqrt 6 *
          Real.sqrt
            (μ.expect (fun x => stateHazardEnergy a x L) -
              1 / (m : ℝ) ^ 2) := by
  apply concrete_transport_equation_three
    μ (fun x => x) (actualCostEnvelope a) a ha hm
  · intro x
    exact le_rfl
  · simpa using concrete_stationary_haar_crossTerm_symmetry
      a ha hm μ (kernel_irreducible a ha hm) hμ

/-- Equation (3) for actual occupied supply points under any stationary
concrete count law. -/
theorem stationary_configuredCost_equation_three
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (C : InventoryState (DyadicNode L) m → SupplyConfiguration L m)
    (hC : ∀ x, (C x).countState = x)
    (hμ : (kernel (L := L) (m := m) a ha hm).IsStationary μ) :
    μ.expect (configuredCost a hm C) ≤
      1 / ((2 ^ L : ℕ) : ℝ) +
        a / Real.sqrt 6 *
          Real.sqrt
            (μ.expect (fun x => stateHazardEnergy a x L) -
              1 / (m : ℝ) ^ 2) := by
  apply concrete_transport_equation_three
    μ (fun x => x) (configuredCost a hm C) a ha hm
  · exact configuredCost_pointwise a ha hm C hC
  · simpa using concrete_stationary_haar_crossTerm_symmetry
      a ha hm μ (kernel_irreducible a ha hm) hμ

/-- Equation (3) for the state-only envelope averaged over the first `T`
iterates from the refreshed count law. -/
theorem refreshed_timeAverage_actualCostEnvelope_equation_three
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (T : ℕ) (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
        ((kernel (L := L) (m := m) a ha hm).iterate t
          (refreshedLaw L m)).expect (actualCostEnvelope a)) /
          (T : ℝ) ≤
      1 / ((2 ^ L : ℕ) : ℝ) +
        a / Real.sqrt 6 *
          Real.sqrt
            ((∑ t ∈ Finset.range T,
                ((kernel (L := L) (m := m) a ha hm).iterate t
                  (refreshedLaw L m)).expect
                    (fun x => stateHazardEnergy a x L)) / (T : ℝ) -
              1 / (m : ℝ) ^ 2) := by
  let μt : ℕ → FiniteLaw (InventoryState (DyadicNode L) m) :=
    fun t => (kernel (L := L) (m := m) a ha hm).iterate t
      (refreshedLaw L m)
  let ν : FiniteLaw
      (Fin T × InventoryState (DyadicNode L) m) :=
    FiniteLaw.timeAverage hT (fun t : Fin T => μt t)
  have htransport :
      ν.expect (fun z => actualCostEnvelope a z.2) ≤
        1 / ((2 ^ L : ℕ) : ℝ) +
          a / Real.sqrt 6 *
            Real.sqrt
              (ν.expect (fun z => stateHazardEnergy a z.2 L) -
                1 / (m : ℝ) ^ 2) := by
    apply concrete_transport_equation_three
      ν (fun z => z.2) (fun z => actualCostEnvelope a z.2) a ha hm
    · intro z
      exact le_rfl
    · simpa [ν, μt] using
        concrete_refreshed_timeAverage_haar_crossTerm_symmetry
          a ha hm hT
  have hcost :
      ν.expect (fun z => actualCostEnvelope a z.2) =
        (∑ t ∈ Finset.range T, (μt t).expect
          (actualCostEnvelope a)) / (T : ℝ) := by
    simpa [ν] using
      (FiniteLaw.expect_timeAverage_state hT μt
        (actualCostEnvelope a))
  have hhazard :
      ν.expect (fun z => stateHazardEnergy a z.2 L) =
        (∑ t ∈ Finset.range T, (μt t).expect
          (fun x => stateHazardEnergy a x L)) / (T : ℝ) := by
    simpa [ν] using
      (FiniteLaw.expect_timeAverage_state hT μt
        (fun x => stateHazardEnergy a x L))
  rw [hcost, hhazard] at htransport
  simpa [μt] using htransport

/-- Equation (3) for the uniform mixture of the first `T` iterates from the
refreshed law, allowing a different compatible spatial configuration at each
time and count state. -/
theorem refreshed_timeAverage_configuredCost_equation_three
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (T : ℕ) (hT : 0 < T)
    (C : ℕ →
      InventoryState (DyadicNode L) m → SupplyConfiguration L m)
    (hC : ∀ t x, (C t x).countState = x) :
    (∑ t ∈ Finset.range T,
        ((kernel (L := L) (m := m) a ha hm).iterate t
          (refreshedLaw L m)).expect
            (configuredCost a hm (C t))) / (T : ℝ) ≤
      1 / ((2 ^ L : ℕ) : ℝ) +
        a / Real.sqrt 6 *
          Real.sqrt
            ((∑ t ∈ Finset.range T,
                ((kernel (L := L) (m := m) a ha hm).iterate t
                  (refreshedLaw L m)).expect
                    (fun x => stateHazardEnergy a x L)) / (T : ℝ) -
              1 / (m : ℝ) ^ 2) := by
  let μt : ℕ → FiniteLaw (InventoryState (DyadicNode L) m) :=
    fun t => (kernel (L := L) (m := m) a ha hm).iterate t
      (refreshedLaw L m)
  let ν : FiniteLaw
      (Fin T × InventoryState (DyadicNode L) m) :=
    FiniteLaw.timeAverage hT (fun t : Fin T => μt t)
  let cost :
      Fin T × InventoryState (DyadicNode L) m → ℝ :=
    fun z => configuredCost a hm (C z.1) z.2
  have htransport :
      ν.expect cost ≤
        1 / ((2 ^ L : ℕ) : ℝ) +
          a / Real.sqrt 6 *
            Real.sqrt
              (ν.expect (fun z => stateHazardEnergy a z.2 L) -
                1 / (m : ℝ) ^ 2) := by
    apply concrete_transport_equation_three
      ν (fun z => z.2) cost a ha hm
    · intro z
      exact configuredCost_pointwise a ha hm (C z.1)
        (hC z.1) z.2
    · simpa [ν, μt] using
        concrete_refreshed_timeAverage_haar_crossTerm_symmetry
          a ha hm hT
  have hcost :
      ν.expect cost =
        (∑ t ∈ Finset.range T, (μt t).expect
          (configuredCost a hm (C t))) / (T : ℝ) := by
    simpa [ν, cost] using
      (FiniteLaw.expect_timeAverage_eq_sum_range hT μt
        (fun t x => configuredCost a hm (C t) x))
  have hhazard :
      ν.expect (fun z => stateHazardEnergy a z.2 L) =
        (∑ t ∈ Finset.range T, (μt t).expect
          (fun x => stateHazardEnergy a x L)) / (T : ℝ) := by
    simpa [ν] using
      (FiniteLaw.expect_timeAverage_state hT μt
        (fun x => stateHazardEnergy a x L))
  rw [hcost, hhazard] at htransport
  simpa [μt] using htransport

end HierarchicalDynamics

/-- The state-only actual-cost envelope has stationary expectation at most
`6a/m`.  This statement is robust to arbitrary, history-dependent locations
inside the occupied cells. -/
theorem stationary_expected_actualCostEnvelope_le_six
    {m : ℕ} (hm : 1 ≤ m)
    (μ : FiniteLaw
      (InventoryState (DyadicNode (treeDepth m)) m))
    (hμ : (parameterizedKernel m hm).IsStationary μ) :
    μ.expect
        (HierarchicalDynamics.actualCostEnvelope
          (L := treeDepth m) (m := m) (parameterA m : ℝ)) ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  apply stationary_expected_cost_le_six hm μ
    (HierarchicalDynamics.actualCostEnvelope
      (L := treeDepth m) (m := m) (parameterA m : ℝ)) hμ
  have ha := parameterA_cast_pos hm
  have hmpos : 0 < m := by omega
  have hμ' :
      (HierarchicalDynamics.kernel
        (L := treeDepth m) (m := m)
        (parameterA m : ℝ) ha hmpos).IsStationary μ := by
    simpa [parameterizedKernel] using hμ
  have hHazard :
      parameterizedHazardEnergy m =
        fun x => HierarchicalDynamics.stateHazardEnergy
          (parameterA m : ℝ) x (treeDepth m) := rfl
  rw [hHazard]
  simpa [leafCount] using
    (HierarchicalDynamics.stationary_actualCostEnvelope_equation_three
      (L := treeDepth m) (m := m)
      (parameterA m : ℝ) ha hmpos μ hμ')

/-- A stationary count law exists and its robust actual-cost envelope is at
most `6a/m`. -/
theorem exists_stationary_expected_actualCostEnvelope_le_six
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ μ : FiniteLaw
        (InventoryState (DyadicNode (treeDepth m)) m),
      (parameterizedKernel m hm).IsStationary μ ∧
        μ.expect
          (HierarchicalDynamics.actualCostEnvelope
            (L := treeDepth m) (m := m) (parameterA m : ℝ)) ≤
          6 * (parameterA m : ℝ) / (m : ℝ) := by
  obtain ⟨μ, hμ⟩ := (parameterizedKernel m hm).exists_stationary
  exact ⟨μ, hμ,
    stationary_expected_actualCostEnvelope_le_six hm μ hμ⟩

/-- Averaged equation (3) for the robust envelope along the parameterized
refreshed iterates. -/
theorem refreshed_average_actualCostEnvelope_equation_three
    {m T : ℕ} (hm : 1 ≤ m) (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
        (refreshedIterate m hm t).expect
          (HierarchicalDynamics.actualCostEnvelope
            (L := treeDepth m) (m := m)
            (parameterA m : ℝ))) / (T : ℝ) ≤
      1 / (leafCount m : ℝ) +
        (parameterA m : ℝ) / Real.sqrt 6 *
          Real.sqrt
            ((∑ t ∈ Finset.range T,
                (refreshedIterate m hm t).expect
                  (parameterizedHazardEnergy m)) / (T : ℝ) -
              1 / (m : ℝ) ^ 2) := by
  have ha := parameterA_cast_pos hm
  have hmpos : 0 < m := by omega
  have hHazard :
      parameterizedHazardEnergy m =
        fun x => HierarchicalDynamics.stateHazardEnergy
          (parameterA m : ℝ) x (treeDepth m) := rfl
  rw [hHazard]
  simpa [refreshedIterate, parameterizedKernel, leafCount] using
    (HierarchicalDynamics.refreshed_timeAverage_actualCostEnvelope_equation_three
      (L := treeDepth m) (m := m)
      (parameterA m : ℝ) ha hmpos T hT)

/-- For `T ≥ m²`, the refreshed process's robust average actual-cost
envelope is at most `6a/m`. -/
theorem finite_average_expected_actualCostEnvelope_le_six
    {m T : ℕ} (hm : 1 ≤ m) (hT : m ^ 2 ≤ T) :
    (∑ t ∈ Finset.range T,
        (refreshedIterate m hm t).expect
          (HierarchicalDynamics.actualCostEnvelope
            (L := treeDepth m) (m := m)
            (parameterA m : ℝ))) / (T : ℝ) ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  apply finite_average_expected_cost_le_six hm hT
    (fun _ => HierarchicalDynamics.actualCostEnvelope
      (L := treeDepth m) (m := m) (parameterA m : ℝ))
  have hmpos : 0 < m := by omega
  have hTpos : 0 < T := by
    have : 0 < m ^ 2 := pow_pos hmpos 2
    omega
  exact refreshed_average_actualCostEnvelope_equation_three hm hTpos

/--
The finite-time `6a/m` result for arbitrary random laws of actual spatial
configurations.  No determinism or conditional law inside a count-state
fiber is assumed; only the proved refreshed count marginal is required.
-/
theorem finite_average_expected_spatialLawCost_le_six
    {m T : ℕ} (hm : 1 ≤ m) (hT : m ^ 2 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace
      (InventoryState (DyadicNode (treeDepth m)) m)]
    [MeasurableSingletonClass
      (InventoryState (DyadicNode (treeDepth m)) m)]
    (P : ℕ → Measure Ω)
    (C : ℕ → Ω → SupplyConfiguration (treeDepth m) m)
    (hstate : ∀ t,
      AEMeasurable (fun ω => (C t ω).countState) (P t))
    (hcost : ∀ t, Integrable (fun ω =>
      HierarchicalDynamics.actualConfigurationCost
        (parameterA m : ℝ) (by omega) (C t ω)) (P t))
    (hmap : ∀ t,
      Measure.map (fun ω => (C t ω).countState) (P t) =
        (refreshedIterate m hm t).toMeasure) :
    (∑ t ∈ Finset.range T,
        ∫ ω,
          HierarchicalDynamics.actualConfigurationCost
            (parameterA m : ℝ) (by omega) (C t ω) ∂P t) / (T : ℝ) ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  have ha := parameterA_cast_pos hm
  have hmpos : 0 < m := by omega
  have hone (t : ℕ) :
      (∫ ω,
          HierarchicalDynamics.actualConfigurationCost
            (parameterA m : ℝ) hmpos (C t ω) ∂P t) ≤
        (refreshedIterate m hm t).expect
          (HierarchicalDynamics.actualCostEnvelope
            (L := treeDepth m) (m := m)
            (parameterA m : ℝ)) := by
    change
      (∫ ω,
          HierarchicalDynamics.actualConfigurationCost
            (parameterA m : ℝ) hmpos (C t ω) ∂P t) ≤
        (refreshedIterate m hm t).expect (fun x =>
          1 / ((2 ^ treeDepth m : ℕ) : ℝ) +
            cdfTransportArea
              (haarCombination (haarNodeLeft (L := treeDepth m))
                (haarNodeWidth (L := treeDepth m))
                (HierarchicalDynamics.stateHaarCoefficient
                  (parameterA m : ℝ) x)))
    exact
      HierarchicalDynamics.integral_actualConfigurationCost_le_expect
        (L := treeDepth m) (m := m)
        (parameterA m : ℝ) ha hmpos (P t)
        (refreshedIterate m hm t) (C t)
        (hstate t) (hcost t) (hmap t)
  have hsum :
      (∑ t ∈ Finset.range T,
          ∫ ω,
            HierarchicalDynamics.actualConfigurationCost
              (parameterA m : ℝ) hmpos (C t ω) ∂P t) ≤
        ∑ t ∈ Finset.range T,
          (refreshedIterate m hm t).expect
            (HierarchicalDynamics.actualCostEnvelope
              (L := treeDepth m) (m := m)
              (parameterA m : ℝ)) := by
    exact Finset.sum_le_sum fun t _ => hone t
  calc
    (∑ t ∈ Finset.range T,
        ∫ ω,
          HierarchicalDynamics.actualConfigurationCost
            (parameterA m : ℝ) hmpos (C t ω) ∂P t) / (T : ℝ) ≤
        (∑ t ∈ Finset.range T,
          (refreshedIterate m hm t).expect
            (HierarchicalDynamics.actualCostEnvelope
              (L := treeDepth m) (m := m)
              (parameterA m : ℝ))) / (T : ℝ) :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ ≤ 6 * (parameterA m : ℝ) / (m : ℝ) :=
      finite_average_expected_actualCostEnvelope_le_six hm hT

/-- Initialization plus the robust main-policy envelope is at most `7a/m`
for every total horizon `N ≥ 2m²`. -/
theorem finite_horizon_expected_actualCostEnvelope_le_seven_after_refresh
    {m N : ℕ} (hm : 1 ≤ m) (hN : 2 * m ^ 2 ≤ N)
    (initial : RefreshSupply (treeDepth m) m)
    (R : ReplenishmentCoordinates (treeDepth m) m)
    (demand : Fin m → ℝ)
    (hdemand : ∀ j, demand j ∈ Set.Icc (0 : ℝ) 1) :
    refreshCountLaw initial R m = refreshedLaw (treeDepth m) m ∧
      (initializationMatchingCost initial demand +
          ∑ t ∈ Finset.range (N - m),
            (refreshedIterate m hm t).expect
              (HierarchicalDynamics.actualCostEnvelope
                (L := treeDepth m) (m := m)
                (parameterA m : ℝ))) / (N : ℝ) ≤
        7 * (parameterA m : ℝ) / (m : ℝ) := by
  apply finite_horizon_expected_cost_le_seven_after_refresh
    hm hN initial R demand hdemand
    (fun _ => HierarchicalDynamics.actualCostEnvelope
      (L := treeDepth m) (m := m) (parameterA m : ℝ))
  have hmpos : 0 < m := by omega
  have hMainPos : 0 < N - m := by
    have hMain : m ^ 2 ≤ N - m :=
      main_horizon_long_enough hm hN
    have : 0 < m ^ 2 := pow_pos hmpos 2
    omega
  exact refreshed_average_actualCostEnvelope_equation_three
    hm hMainPos

/--
The full finite-horizon theorem for a genuine random spatial process.  At
each main-policy time its configuration may retain arbitrary continuous
history; its only required marginal fact is that the count projection is the
proved refreshed kernel iterate.
-/
theorem finite_horizon_expected_spatialLawCost_le_seven_after_refresh
    {m N : ℕ} (hm : 1 ≤ m) (hN : 2 * m ^ 2 ≤ N)
    (initial : RefreshSupply (treeDepth m) m)
    (R : ReplenishmentCoordinates (treeDepth m) m)
    (demand : Fin m → ℝ)
    (hdemand : ∀ j, demand j ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace
      (InventoryState (DyadicNode (treeDepth m)) m)]
    [MeasurableSingletonClass
      (InventoryState (DyadicNode (treeDepth m)) m)]
    (P : ℕ → Measure Ω)
    (C : ℕ → Ω → SupplyConfiguration (treeDepth m) m)
    (hstate : ∀ t,
      AEMeasurable (fun ω => (C t ω).countState) (P t))
    (hcost : ∀ t, Integrable (fun ω =>
      HierarchicalDynamics.actualConfigurationCost
        (parameterA m : ℝ) (by omega) (C t ω)) (P t))
    (hmap : ∀ t,
      Measure.map (fun ω => (C t ω).countState) (P t) =
        (refreshedIterate m hm t).toMeasure) :
    refreshCountLaw initial R m = refreshedLaw (treeDepth m) m ∧
      (initializationMatchingCost initial demand +
          ∑ t ∈ Finset.range (N - m),
            ∫ ω,
              HierarchicalDynamics.actualConfigurationCost
                (parameterA m : ℝ) (by omega) (C t ω) ∂P t) /
          (N : ℝ) ≤
        7 * (parameterA m : ℝ) / (m : ℝ) := by
  constructor
  · exact refreshCountLaw_at_card initial R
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
        ∫ ω,
          HierarchicalDynamics.actualConfigurationCost
            (parameterA m : ℝ) hmpos (C t ω) ∂P t
    let rate : ℝ :=
      6 * (parameterA m : ℝ) / (m : ℝ)
    have haverage :
        mainSum / ((N - m : ℕ) : ℝ) ≤ rate := by
      exact finite_average_expected_spatialLawCost_le_six
        hm hMain P C hstate hcost hmap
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

/-- The paper's stationary equation-(3) estimate for actual occupied points,
with all symmetry, transport, and hazard hypotheses discharged. -/
theorem stationary_expected_configuredCost_le_six
    {m : ℕ} (hm : 1 ≤ m)
    (μ : FiniteLaw
      (InventoryState (DyadicNode (treeDepth m)) m))
    (C : InventoryState (DyadicNode (treeDepth m)) m →
      SupplyConfiguration (treeDepth m) m)
    (hC : ∀ x, (C x).countState = x)
    (hμ : (parameterizedKernel m hm).IsStationary μ) :
    μ.expect
        (HierarchicalDynamics.configuredCost
          (parameterA m : ℝ) (by omega) C) ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  apply stationary_expected_cost_le_six hm μ
    (HierarchicalDynamics.configuredCost
      (parameterA m : ℝ) (by omega) C) hμ
  have ha := parameterA_cast_pos hm
  have hmpos : 0 < m := by omega
  have hμ' :
      (HierarchicalDynamics.kernel
        (L := treeDepth m) (m := m)
        (parameterA m : ℝ) ha hmpos).IsStationary μ := by
    simpa [parameterizedKernel] using hμ
  have hHazard :
      parameterizedHazardEnergy m =
        fun x => HierarchicalDynamics.stateHazardEnergy
          (parameterA m : ℝ) x (treeDepth m) := rfl
  rw [hHazard]
  simpa [leafCount] using
    (HierarchicalDynamics.stationary_configuredCost_equation_three
      (L := treeDepth m) (m := m)
      (parameterA m : ℝ) ha hmpos μ C hC hμ')

/-- There is a stationary count law whose actual matching cost, using the
canonical concrete realization of every state, is at most `6a/m`. -/
theorem exists_stationary_expected_cost_le_six
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ μ : FiniteLaw
        (InventoryState (DyadicNode (treeDepth m)) m),
      (parameterizedKernel m hm).IsStationary μ ∧
        μ.expect
          (HierarchicalDynamics.configuredCost
            (parameterA m : ℝ) (by omega)
            (fun x => SupplyConfiguration.ofCountState x)) ≤
          6 * (parameterA m : ℝ) / (m : ℝ) := by
  obtain ⟨μ, hμ⟩ := (parameterizedKernel m hm).exists_stationary
  refine ⟨μ, hμ, ?_⟩
  exact stationary_expected_configuredCost_le_six hm μ
    (fun x => SupplyConfiguration.ofCountState x)
    (fun x => SupplyConfiguration.ofCountState_countState x) hμ

/-- Averaged equation (3) for the parameterized refreshed iterates and actual
occupied-point configurations. -/
theorem refreshed_average_configuredCost_equation_three
    {m T : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (C : ℕ →
      InventoryState (DyadicNode (treeDepth m)) m →
        SupplyConfiguration (treeDepth m) m)
    (hC : ∀ t x, (C t x).countState = x) :
    (∑ t ∈ Finset.range T,
        (refreshedIterate m hm t).expect
          (HierarchicalDynamics.configuredCost
            (parameterA m : ℝ) (by omega) (C t))) / (T : ℝ) ≤
      1 / (leafCount m : ℝ) +
        (parameterA m : ℝ) / Real.sqrt 6 *
          Real.sqrt
            ((∑ t ∈ Finset.range T,
                (refreshedIterate m hm t).expect
                  (parameterizedHazardEnergy m)) / (T : ℝ) -
              1 / (m : ℝ) ^ 2) := by
  have ha := parameterA_cast_pos hm
  have hmpos : 0 < m := by omega
  have hHazard :
      parameterizedHazardEnergy m =
        fun x => HierarchicalDynamics.stateHazardEnergy
          (parameterA m : ℝ) x (treeDepth m) := rfl
  rw [hHazard]
  simpa [refreshedIterate, parameterizedKernel, leafCount] using
    (HierarchicalDynamics.refreshed_timeAverage_configuredCost_equation_three
      (L := treeDepth m) (m := m)
      (parameterA m : ℝ) ha hmpos T hT C hC)

/-- For `T ≥ m²`, the main policy's average expected actual-point cost is at
most `6a/m`. -/
theorem finite_average_expected_configuredCost_le_six
    {m T : ℕ} (hm : 1 ≤ m) (hT : m ^ 2 ≤ T)
    (C : ℕ →
      InventoryState (DyadicNode (treeDepth m)) m →
        SupplyConfiguration (treeDepth m) m)
    (hC : ∀ t x, (C t x).countState = x) :
    (∑ t ∈ Finset.range T,
        (refreshedIterate m hm t).expect
          (HierarchicalDynamics.configuredCost
            (parameterA m : ℝ) (by omega) (C t))) / (T : ℝ) ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  apply finite_average_expected_cost_le_six hm hT
    (fun t => HierarchicalDynamics.configuredCost
      (parameterA m : ℝ) (by omega) (C t))
  have hTpos : 0 < T := by
    have hmpos : 0 < m := by omega
    have : 0 < m ^ 2 := pow_pos hmpos 2
    omega
  exact refreshed_average_configuredCost_equation_three
    hm hTpos C hC

/--
The full finite-horizon result from arbitrary initial locations.  The first
`m` scheduled matches produce the iid refreshed count law and cost at most
`m`; the remaining actual-point policy costs at most `7a/m` on average.
-/
theorem finite_horizon_expected_configuredCost_le_seven_after_refresh
    {m N : ℕ} (hm : 1 ≤ m) (hN : 2 * m ^ 2 ≤ N)
    (initial : RefreshSupply (treeDepth m) m)
    (R : ReplenishmentCoordinates (treeDepth m) m)
    (demand : Fin m → ℝ)
    (hdemand : ∀ j, demand j ∈ Set.Icc (0 : ℝ) 1)
    (C : ℕ →
      InventoryState (DyadicNode (treeDepth m)) m →
        SupplyConfiguration (treeDepth m) m)
    (hC : ∀ t x, (C t x).countState = x) :
    refreshCountLaw initial R m = refreshedLaw (treeDepth m) m ∧
      (initializationMatchingCost initial demand +
          ∑ t ∈ Finset.range (N - m),
            (refreshedIterate m hm t).expect
              (HierarchicalDynamics.configuredCost
                (parameterA m : ℝ) (by omega) (C t))) / (N : ℝ) ≤
        7 * (parameterA m : ℝ) / (m : ℝ) := by
  apply finite_horizon_expected_cost_le_seven_after_refresh
    hm hN initial R demand hdemand
    (fun t => HierarchicalDynamics.configuredCost
      (parameterA m : ℝ) (by omega) (C t))
  have hmpos : 0 < m := by omega
  have hMain : m ^ 2 ≤ N - m :=
    main_horizon_long_enough hm hN
  have hMainPos : 0 < N - m := by
    have : 0 < m ^ 2 := pow_pos hmpos 2
    omega
  exact refreshed_average_configuredCost_equation_three
    hm hMainPos C hC

end

end FD1D
