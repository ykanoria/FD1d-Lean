import FD1D.ContinuousProcess
import FD1D.Evolution
import FD1D.Rates
import FD1D.SpatialRefresh
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Kernel.Invariance

namespace FD1D

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval

namespace StationaryProcess

open ContinuousProcess

variable {L m : ℕ}

/-!
# Stationary continuous-coordinate matching process

The finite count chain does not itself provide a stationary law for the live
coordinates.  We first retain the supply labels and build a finite Markov
chain on leaf assignments.  Conditional on an assignment, every coordinate
is uniform in its assigned dyadic cell.  This conditional product law is
preserved by replacing the selected label with the actual uniform arrival.
-/

/-! ## Uniform laws conditional on dyadic leaves -/

/-- The measurable fiber of continuous coordinates carrying leaf `i`. -/
def leafFiber (L : ℕ) (i : DyadicNode L) : Set unitInterval :=
  ((DyadicMass.uniformArrivalMass L).selectedIndex ∘
    (fun u : unitInterval => (u : ℝ))) ⁻¹' {i}

theorem measurableSet_leafFiber (L : ℕ) (i : DyadicNode L) :
    MeasurableSet (leafFiber L i) := by
  exact ((DyadicMass.uniformArrivalMass L).selectedIndex_measurable.comp
    measurable_subtype_coe) (measurableSet_singleton i)

/-- Uniform volume conditioned to lie in one dyadic leaf. -/
def cellLaw (L : ℕ) (i : DyadicNode L) : Measure unitInterval :=
  (volume : Measure unitInterval)[|leafFiber L i]

theorem volume_leafFiber (L : ℕ) (i : DyadicNode L) :
    (volume : Measure unitInterval) (leafFiber L i) =
      ENNReal.ofReal (1 / Fintype.card (DyadicNode L) : ℝ) := by
  have hmap := map_uniformArrivalLeaf_volume L
  have hmeas := measurableSet_singleton i
  have hleft :
      Measure.map
          (fun u : unitInterval =>
            DyadicMass.uniformArrivalLeaf L (u : ℝ)) volume {i} =
        (volume : Measure unitInterval) (leafFiber L i) := by
    change
      Measure.map
          ((DyadicMass.uniformArrivalMass L).selectedIndex ∘
            (fun u : unitInterval => (u : ℝ))) volume {i} =
        (volume : Measure unitInterval)
          (((DyadicMass.uniformArrivalMass L).selectedIndex ∘
            (fun u : unitInterval => (u : ℝ))) ⁻¹' {i})
    rw [Measure.map_apply
      ((DyadicMass.uniformArrivalMass L).selectedIndex_measurable.comp
        measurable_subtype_coe) hmeas]
  rw [← hleft, hmap, FiniteLaw.toMeasure_apply_singleton,
    FiniteLaw.mass_uniform]

theorem volume_leafFiber_ne_zero (L : ℕ) (i : DyadicNode L) :
    (volume : Measure unitInterval) (leafFiber L i) ≠ 0 := by
  rw [volume_leafFiber]
  apply ENNReal.ofReal_ne_zero_iff.mpr
  positivity

instance cellLaw.isProbabilityMeasure (L : ℕ) (i : DyadicNode L) :
    IsProbabilityMeasure (cellLaw L i) := by
  exact cond_isProbabilityMeasure (volume_leafFiber_ne_zero L i)

/-- A coordinate sampled from `cellLaw i` carries leaf `i` almost surely. -/
theorem cellLaw_mem_leafFiber_ae (L : ℕ) (i : DyadicNode L) :
    ∀ᵐ u ∂cellLaw L i, u ∈ leafFiber L i := by
  exact ae_cond_mem (measurableSet_leafFiber L i)

/-- Lebesgue volume is the uniform finite mixture of its conditional leaf laws. -/
theorem volume_eq_sum_cellLaw (L : ℕ) :
    (volume : Measure unitInterval) =
      ∑ i : DyadicNode L,
        (volume : Measure unitInterval) (leafFiber L i) • cellLaw L i := by
  have h :=
    sum_meas_smul_cond_fiber
      ((DyadicMass.uniformArrivalMass L).selectedIndex_measurable.comp
        measurable_subtype_coe)
      (volume : Measure unitInterval)
  symm
  simpa only [leafFiber, cellLaw] using h

/-- Independent conditional coordinates for a fixed labeled leaf assignment. -/
def assignmentSpatialLaw (L : ℕ) (ω : DyadicAssignment L m) :
    Measure (SpatialState m) :=
  Measure.pi fun j => cellLaw L (ω j)

instance assignmentSpatialLaw.isProbabilityMeasure
    (L : ℕ) (ω : DyadicAssignment L m) :
    IsProbabilityMeasure (assignmentSpatialLaw L ω) := by
  unfold assignmentSpatialLaw
  infer_instance

/-- The conditional product law realizes its assignment almost surely. -/
theorem spatialLeaves_eq_ae_assignmentSpatialLaw
    (L : ℕ) (ω : DyadicAssignment L m) :
    ∀ᵐ s ∂assignmentSpatialLaw L ω, spatialLeaves L s = ω := by
  have hcoordinate (j : Fin m) :
      (fun u : unitInterval =>
          DyadicMass.uniformArrivalLeaf L (u : ℝ)) =ᵐ[cellLaw L (ω j)]
        fun _ => ω j := by
    filter_upwards [cellLaw_mem_leafFiber_ae L (ω j)] with u hu
    exact hu
  have h :=
    Measure.ae_eq_pi (μ := fun j : Fin m => cellLaw L (ω j))
      hcoordinate
  filter_upwards [h] with s hs
  exact hs

/-!
Replacing one coordinate of a product vector by an independent sample replaces
exactly the corresponding factor measure.
-/
theorem map_update_pi_prod
    (μ : Fin m → Measure unitInterval)
    [∀ j, IsProbabilityMeasure (μ j)]
    (j : Fin m) (ν : Measure unitInterval) [IsProbabilityMeasure ν] :
    Measure.map
        (fun p : SpatialState m × unitInterval =>
          Function.update p.1 j p.2)
        ((Measure.pi μ).prod ν) =
      Measure.pi (Function.update μ j ν) := by
  classical
  let μ' : Fin m → Measure unitInterval := Function.update μ j ν
  letI (i : Fin m) : SigmaFinite (μ' i) := by
    by_cases hij : i = j
    · subst i
      simp only [μ', Function.update_self]
      infer_instance
    · have heq : μ' i = μ i := by
        simp [μ', hij]
      rw [heq]
      infer_instance
  change
    Measure.map
        (fun p : SpatialState m × unitInterval =>
          Function.update p.1 j p.2)
        ((Measure.pi μ).prod ν) =
      Measure.pi μ'
  symm
  apply Measure.pi_eq (μ := μ')
  intro sets hsets
  rw [Measure.map_apply
    (by
      rw [measurable_pi_iff]
      intro k
      by_cases hkj : k = j
      · subst k
        simpa using measurable_snd
      · have hk :
            Measurable (fun p : SpatialState m × unitInterval => p.1 k) :=
          (measurable_pi_apply k).comp measurable_fst
        simpa [Function.update_of_ne hkj] using hk)
    (MeasurableSet.univ_pi hsets)]
  have hpre :
      (fun p : SpatialState m × unitInterval =>
        Function.update p.1 j p.2) ⁻¹' (Set.univ.pi sets) =
        (Set.univ.pi (Function.update sets j Set.univ)) ×ˢ sets j := by
    ext p
    simp only [mem_preimage, mem_pi, mem_univ, forall_const, mem_prod]
    constructor
    · intro hp
      constructor
      · intro k
        by_cases hkj : k = j
        · subst k
          simp
        · simpa [Function.update_of_ne hkj] using hp k
      · simpa using hp j
    · rintro ⟨hs, hv⟩ k
      by_cases hkj : k = j
      · subst k
        simpa using hv
      · simpa [Function.update_of_ne hkj] using hs k
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  change
    (∏ k, μ k (Function.update sets j Set.univ k)) * ν (sets j) =
      ∏ k, μ' k (sets k)
  have hleft :
      (∏ k, μ k (Function.update sets j Set.univ k)) =
        ∏ k ∈ Finset.univ.erase j, μ k (sets k) := by
    calc
      (∏ k, μ k (Function.update sets j Set.univ k)) =
          (∏ k ∈ Finset.univ.erase j,
              μ k (Function.update sets j Set.univ k)) *
            μ j (Function.update sets j Set.univ j) :=
        (Finset.prod_erase_mul Finset.univ
          (fun k => μ k (Function.update sets j Set.univ k))
          (Finset.mem_univ j)).symm
      _ = ∏ k ∈ Finset.univ.erase j, μ k (sets k) := by
        rw [Function.update_self, measure_univ, mul_one]
        apply Finset.prod_congr rfl
        intro k hk
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        rw [Function.update_of_ne hkj]
  have hright :
      (∏ k, μ' k (sets k)) =
        (∏ k ∈ Finset.univ.erase j, μ k (sets k)) * ν (sets j) := by
    calc
      (∏ k, μ' k (sets k)) =
          (∏ k ∈ Finset.univ.erase j, μ' k (sets k)) *
            μ' j (sets j) :=
        (Finset.prod_erase_mul Finset.univ
          (fun k => μ' k (sets k)) (Finset.mem_univ j)).symm
      _ = (∏ k ∈ Finset.univ.erase j, μ k (sets k)) *
            ν (sets j) := by
        congr 1
        · apply Finset.prod_congr rfl
          intro k hk
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          simp [μ', hkj]
        · simp [μ']
  rw [hleft, hright]

/-! ## A finite stationary chain on labeled leaf assignments -/

/-- Canonical geometric realization of a labeled leaf assignment. -/
def assignmentConfiguration (L : ℕ) (ω : DyadicAssignment L m) :
    SupplyConfiguration L m :=
  (SpatialReplenishmentCoordinates.canonical L m).configuration ω

@[simp]
theorem assignmentConfiguration_leaf
    (L : ℕ) (ω : DyadicAssignment L m) :
    (assignmentConfiguration L ω).leaf = ω := by
  funext j
  rfl

@[simp]
theorem assignmentConfiguration_countState
    (L : ℕ) (ω : DyadicAssignment L m) :
    (assignmentConfiguration L ω).countState = assignmentState ω := by
  exact SpatialReplenishmentCoordinates.configuration_countState
    (SpatialReplenishmentCoordinates.canonical L m) ω

/-- Replace a representative of `deleted` by a label in `arrived`.
Empty deletion labels give a no-op, exactly as in the count chain. -/
def assignmentMove (L : ℕ) (fallback : Fin m)
    (ω : DyadicAssignment L m)
    (deleted arrived : DyadicNode L) : DyadicAssignment L m :=
    (HierarchicalDynamics.actualLeafStep
    (assignmentConfiguration L ω) fallback deleted arrived
    (dyadicCellLeft arrived)
    (by
      rw [dyadicCell]
      exact
        ⟨le_rfl, le_add_of_nonneg_right (dyadicCellWidth_pos L).le⟩)).leaf

theorem assignmentState_assignmentMove
    (L : ℕ) (fallback : Fin m) (ω : DyadicAssignment L m)
    (deleted arrived : DyadicNode L) :
    assignmentState (assignmentMove L fallback ω deleted arrived) =
      InventoryState.move (assignmentState ω) deleted arrived := by
  change
    (HierarchicalDynamics.actualLeafStep
      (assignmentConfiguration L ω) fallback deleted arrived
      (dyadicCellLeft arrived)
      (by
        rw [dyadicCell]
        exact
          ⟨le_rfl,
            le_add_of_nonneg_right (dyadicCellWidth_pos L).le⟩)).countState =
        InventoryState.move (assignmentState ω) deleted arrived
  rw [HierarchicalDynamics.actualLeafStep_countState,
    assignmentConfiguration_countState]

/-- Deleted/arrived leaf law at a labeled assignment. -/
def assignmentPairLaw (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (ω : DyadicAssignment L m) :
    FiniteLaw (DyadicNode L × DyadicNode L) :=
  ((HierarchicalDynamics.stateDyadicMass a (assignmentState ω)).selectedIndexLaw
      (HierarchicalDynamics.stateDyadicMass_isProbability
        a ha hm (assignmentState ω))).product
    (FiniteLaw.uniform : FiniteLaw (DyadicNode L))

/-- One row of the finite labeled-assignment chain. -/
def assignmentRowLaw (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (ω : DyadicAssignment L m) :
    FiniteLaw (DyadicAssignment L m) :=
  (assignmentPairLaw (L := L) a ha hm ω).map
    (fun p => assignmentMove L fallback ω p.1 p.2)

/-- The finite Markov kernel retaining all supply labels. -/
def assignmentKernel (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) : FiniteKernel (DyadicAssignment L m) where
  trans ω ω' := (assignmentRowLaw (L := L) a ha hm fallback ω).mass ω'
  trans_nonneg ω ω' :=
    (assignmentRowLaw (L := L) a ha hm fallback ω).mass_nonneg ω'
  sum_trans ω :=
    (assignmentRowLaw (L := L) a ha hm fallback ω).sum_mass

@[simp]
theorem assignmentKernel_rowLaw
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (ω : DyadicAssignment L m) :
    (assignmentKernel (L := L) a ha hm fallback).rowLaw ω =
      assignmentRowLaw a ha hm fallback ω := by
  apply FiniteLaw.ext
  intro ω'
  rfl

/-- The labeled row projects exactly to the established finite count row. -/
theorem assignmentRowLaw_map_assignmentState
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (ω : DyadicAssignment L m) :
    (assignmentRowLaw (L := L) a ha hm fallback ω).map assignmentState =
      (HierarchicalDynamics.kernel
        (L := L) (m := m) a ha hm).rowLaw (assignmentState ω) := by
  classical
  rw [assignmentRowLaw, HierarchicalDynamics.finiteLaw_map_map]
  have hfun :
      (fun p : DyadicNode L × DyadicNode L =>
        assignmentState (assignmentMove L fallback ω p.1 p.2)) =
        fun p => InventoryState.move (assignmentState ω) p.1 p.2 := by
    funext p
    exact assignmentState_assignmentMove L fallback ω p.1 p.2
  rw [hfun]
  apply FiniteLaw.ext
  intro y
  rw [FiniteLaw.mass_map, FiniteKernel.rowLaw_mass]
  change
    (∑ p with
      InventoryState.move
        (assignmentConfiguration L ω).countState p.1 p.2 = y,
      (assignmentPairLaw (L := L) a ha hm ω).mass p) =
        HierarchicalDynamics.kernel a ha hm
          (assignmentConfiguration L ω).countState y
  rw [← HierarchicalDynamics.configured_transition_eq_kernel
    a ha hm (assignmentConfiguration L ω) y]
  rw [Finset.sum_filter]
  conv_lhs => rw [Fintype.sum_prod_type]
  simp only [assignmentPairLaw, FiniteLaw.mass_product,
    FiniteLaw.mass_uniform, assignmentConfiguration_countState]

/-- A stationary labeled-assignment law exists by finiteness. -/
theorem exists_assignmentStationary
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m) :
    ∃ π : FiniteLaw (DyadicAssignment L m),
      (assignmentKernel (L := L) a ha hm fallback).IsStationary π :=
  (assignmentKernel (L := L) a ha hm fallback).exists_stationary

/-- The count pushforward of a stationary labeled law is stationary for the
established finite inventory kernel. -/
theorem assignmentStationary_countStationary
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m)
    (π : FiniteLaw (DyadicAssignment L m))
    (hπ : (assignmentKernel (L := L) a ha hm fallback).IsStationary π) :
    (HierarchicalDynamics.kernel
      (L := L) (m := m) a ha hm).IsStationary
        (π.map assignmentState) := by
  classical
  let A := assignmentKernel (L := L) a ha hm fallback
  let K := HierarchicalDynamics.kernel
    (L := L) (m := m) a ha hm
  have hlump (ω : DyadicAssignment L m)
      (y : InventoryState (DyadicNode L) m) :
      K (assignmentState ω) y =
        ∑ ω' with assignmentState ω' = y, A ω ω' := by
    have hrow :=
      congrArg (fun μ : FiniteLaw
          (InventoryState (DyadicNode L) m) => μ.mass y)
        (assignmentRowLaw_map_assignmentState
          (L := L) a ha hm fallback ω)
    simpa [A, K, assignmentKernel,
      FiniteLaw.mass_map, FiniteKernel.rowLaw_mass] using hrow.symm
  apply FiniteLaw.ext
  intro y
  rw [FiniteKernel.mass_step, FiniteLaw.mass_map]
  change
    (∑ x,
      (∑ ω with assignmentState ω = x, π.mass ω) * K x y) =
      ∑ ω with assignmentState ω = y, π.mass ω
  calc
    (∑ x,
      (∑ ω with assignmentState ω = x, π.mass ω) * K x y) =
        ∑ x, ∑ ω with assignmentState ω = x,
          π.mass ω * K (assignmentState ω) y := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ω hω
      rw [(Finset.mem_filter.mp hω).2]
    _ = ∑ ω, π.mass ω * K (assignmentState ω) y := by
      rw [Finset.sum_fiberwise_of_maps_to
        (t := Finset.univ) (s := Finset.univ)
        (g := assignmentState)
        (f := fun ω => π.mass ω * K (assignmentState ω) y)
        (by simp)]
    _ = ∑ ω, π.mass ω *
        (∑ ω' with assignmentState ω' = y, A ω ω') := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [hlump]
    _ = ∑ ω' with assignmentState ω' = y,
        ∑ ω, π.mass ω * A ω ω' := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ ω' with assignmentState ω' = y,
        (A.step π).mass ω' := by
      rfl
    _ = ∑ ω' with assignmentState ω' = y, π.mass ω' := by
      have hπ' : A.step π = π := by
        simpa only [A, FiniteKernel.IsStationary] using hπ
      rw [hπ']

/-! ## Conditional-coordinate lift and its finite projection -/

/-- Kernel assigning independent conditional coordinates to a leaf assignment. -/
def assignmentLiftKernel :
    Kernel (DyadicAssignment L m) (SpatialState m) :=
  Kernel.ofFunOfCountable (assignmentSpatialLaw L)

instance assignmentLiftKernel.isMarkovKernel :
    IsMarkovKernel (assignmentLiftKernel (L := L) (m := m)) where
  isProbabilityMeasure ω := assignmentSpatialLaw.isProbabilityMeasure L ω

@[simp]
theorem assignmentLiftKernel_apply (ω : DyadicAssignment L m) :
    assignmentLiftKernel (L := L) (m := m) ω =
      assignmentSpatialLaw L ω :=
  rfl

theorem map_spatialLeaves_assignmentSpatialLaw
    (L : ℕ) (ω : DyadicAssignment L m) :
    Measure.map (spatialLeaves L) (assignmentSpatialLaw L ω) =
      Measure.dirac ω := by
  rw [Measure.map_congr
    (spatialLeaves_eq_ae_assignmentSpatialLaw L ω)]
  rw [Measure.map_const, measure_univ, one_smul]

/-- Mapping the lift kernel back to assignments is the identity kernel. -/
theorem assignmentLiftKernel_map_spatialLeaves :
    (assignmentLiftKernel (L := L) (m := m)).map (spatialLeaves L) =
      Kernel.id := by
  apply Kernel.ext
  intro ω
  rw [Kernel.map_apply _ (spatialLeaves_measurable L),
    assignmentLiftKernel_apply,
    map_spatialLeaves_assignmentSpatialLaw,
    Kernel.id_apply]

/-- Lift a finite assignment law to actual continuous coordinates. -/
def liftAssignmentLaw (π : FiniteLaw (DyadicAssignment L m)) :
    Measure (SpatialState m) :=
  assignmentLiftKernel (L := L) (m := m) ∘ₘ π.toMeasure

instance liftAssignmentLaw.isProbabilityMeasure
    (π : FiniteLaw (DyadicAssignment L m)) :
    IsProbabilityMeasure (liftAssignmentLaw (L := L) π) := by
  unfold liftAssignmentLaw
  infer_instance

/-- The lifted coordinate law has exactly the original assignment marginal. -/
theorem map_spatialLeaves_liftAssignmentLaw
    (π : FiniteLaw (DyadicAssignment L m)) :
    Measure.map (spatialLeaves L) (liftAssignmentLaw (L := L) π) =
      π.toMeasure := by
  rw [liftAssignmentLaw,
    Measure.map_comp _ _ (spatialLeaves_measurable L),
    assignmentLiftKernel_map_spatialLeaves,
    Measure.id_comp]

/-- Consequently its count pushforward is the finite assignment-count law. -/
theorem map_spatialCount_liftAssignmentLaw
    (π : FiniteLaw (DyadicAssignment L m)) :
    Measure.map (spatialCount L) (liftAssignmentLaw (L := L) π) =
      (π.map assignmentState).toMeasure := by
  have hfun :
      (spatialCount (m := m) L :
          SpatialState m → InventoryState (DyadicNode L) m) =
        assignmentState ∘ spatialLeaves L := by
    funext s
    apply InventoryState.ext
    intro i
    rfl
  rw [hfun, ← Measure.map_map
    (measurable_of_finite assignmentState)
    (spatialLeaves_measurable L)]
  rw [map_spatialLeaves_liftAssignmentLaw]
  exact FiniteLaw.toMeasure_map π assignmentState
    (measurable_of_finite assignmentState)

/-! ## The labeled transition driven by the same continuous noise -/

/-- Assignment update obtained from the selected leaf and actual arrival leaf. -/
def assignmentNoiseStep
    (a : ℝ) (fallback : Fin m) (ω : DyadicAssignment L m)
    (z : Noise) : DyadicAssignment L m :=
  assignmentMove L fallback ω
    ((HierarchicalDynamics.stateDyadicMass a (assignmentState ω)).selectedIndex
      (z.1 : ℝ))
    (DyadicMass.uniformArrivalLeaf L (z.2 : ℝ))

theorem assignmentNoiseStep_measurable
    (a : ℝ) (fallback : Fin m) (ω : DyadicAssignment L m) :
    Measurable (assignmentNoiseStep (L := L) a fallback ω) := by
  have hpair :
      Measurable (fun z : Noise =>
        ((HierarchicalDynamics.stateDyadicMass
            a (assignmentState ω)).selectedIndex (z.1 : ℝ),
          DyadicMass.uniformArrivalLeaf L (z.2 : ℝ))) :=
    (((HierarchicalDynamics.stateDyadicMass
      a (assignmentState ω)).selectedIndex_measurable.comp
        (measurable_subtype_coe.comp measurable_fst)).prodMk
      ((DyadicMass.uniformArrivalMass L).selectedIndex_measurable.comp
        (measurable_subtype_coe.comp measurable_snd)))
  exact (measurable_of_finite
    (fun p : DyadicNode L × DyadicNode L =>
      assignmentMove L fallback ω p.1 p.2)).comp hpair

/-- The continuous noise pushforward is exactly one labeled finite-kernel row. -/
theorem map_assignmentNoiseStep_noiseLaw
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (ω : DyadicAssignment L m) :
    Measure.map (assignmentNoiseStep (L := L) a fallback ω) noiseLaw =
      (assignmentKernel (L := L) a ha hm fallback).toKernel ω := by
  let pairMap : Noise → DyadicNode L × DyadicNode L := fun z =>
    ((HierarchicalDynamics.stateDyadicMass a (assignmentState ω)).selectedIndex
        (z.1 : ℝ),
      DyadicMass.uniformArrivalLeaf L (z.2 : ℝ))
  let moveMap : DyadicNode L × DyadicNode L → DyadicAssignment L m :=
    fun p => assignmentMove L fallback ω p.1 p.2
  have hpair : Measurable pairMap := by
    exact
      (((HierarchicalDynamics.stateDyadicMass
        a (assignmentState ω)).selectedIndex_measurable.comp
          (measurable_subtype_coe.comp measurable_fst)).prodMk
        ((DyadicMass.uniformArrivalMass L).selectedIndex_measurable.comp
          (measurable_subtype_coe.comp measurable_snd)))
  have hmove : Measurable moveMap := measurable_of_finite _
  change Measure.map (moveMap ∘ pairMap) noiseLaw =
    (assignmentKernel (L := L) a ha hm fallback).toKernel ω
  rw [← Measure.map_map hmove hpair]
  rw [show Measure.map pairMap noiseLaw =
      (assignmentPairLaw (L := L) a ha hm ω).toMeasure by
    exact map_noiseLeaves
      (HierarchicalDynamics.stateDyadicMass a (assignmentState ω))
      (HierarchicalDynamics.stateDyadicMass_isProbability
        a ha hm (assignmentState ω))]
  rw [FiniteLaw.toMeasure_map
    (assignmentPairLaw (L := L) a ha hm ω) moveMap hmove]
  rfl

/-! ## Preservation of conditional coordinates in one replacement -/

/-- The coordinate-factor family associated with an assignment. -/
def assignmentFactors (L : ℕ) (ω : DyadicAssignment L m) :
    Fin m → Measure unitInterval :=
  fun j => cellLaw L (ω j)

@[simp]
theorem assignmentSpatialLaw_eq_pi_factors
    (L : ℕ) (ω : DyadicAssignment L m) :
    assignmentSpatialLaw L ω = Measure.pi (assignmentFactors L ω) :=
  rfl

theorem assignmentFactors_update
    (L : ℕ) (ω : DyadicAssignment L m)
    (j : Fin m) (i : DyadicNode L) :
    assignmentFactors L (Function.update ω j i) =
      Function.update (assignmentFactors L ω) j (cellLaw L i) := by
  funext k
  by_cases hkj : k = j
  · subst k
    simp [assignmentFactors]
  · simp [assignmentFactors, Function.update_of_ne hkj]

/-- Replacing coordinate `j` by fresh uniform volume is the finite mixture
over its new leaf of the corresponding conditional product laws. -/
theorem replacementLaw_eq_assignmentMixture
    (L : ℕ) (ω : DyadicAssignment L m) (j : Fin m) :
    Measure.map
        (fun p : SpatialState m × unitInterval =>
          Function.update p.1 j p.2)
        ((assignmentSpatialLaw L ω).prod volume) =
      ∑ i : DyadicNode L,
        (volume : Measure unitInterval) (leafFiber L i) •
          assignmentSpatialLaw L (Function.update ω j i) := by
  classical
  letI (k : Fin m) :
      IsProbabilityMeasure (assignmentFactors L ω k) := by
    unfold assignmentFactors
    infer_instance
  rw [assignmentSpatialLaw_eq_pi_factors,
    map_update_pi_prod (assignmentFactors L ω) j volume]
  let μ' : Fin m → Measure unitInterval :=
    Function.update (assignmentFactors L ω) j volume
  letI (k : Fin m) : SigmaFinite (μ' k) := by
    by_cases hkj : k = j
    · subst k
      simp only [μ', Function.update_self]
      infer_instance
    · have heq : μ' k = assignmentFactors L ω k := by
        simp [μ', hkj]
      rw [heq]
      infer_instance
  change Measure.pi μ' =
    ∑ i : DyadicNode L,
      (volume : Measure unitInterval) (leafFiber L i) •
        assignmentSpatialLaw L (Function.update ω j i)
  apply Measure.pi_eq (μ := μ')
  intro sets hsets
  simp only [Measure.coe_finsetSum, Finset.sum_apply,
    Measure.coe_smul, Pi.smul_apply]
  simp only [smul_eq_mul]
  have hassign (i : DyadicNode L) :
      assignmentSpatialLaw L (Function.update ω j i)
          (Set.univ.pi sets) =
        ∏ k, Function.update (assignmentFactors L ω) j
          (cellLaw L i) k (sets k) := by
    rw [assignmentSpatialLaw, Measure.pi_pi]
    apply Finset.prod_congr rfl
    intro k _
    by_cases hkj : k = j
    · subst k
      simp [assignmentFactors]
    · simp [assignmentFactors, Function.update_of_ne hkj]
  simp_rw [hassign]
  let common : ℝ≥0∞ :=
    ∏ k ∈ Finset.univ.erase j,
      assignmentFactors L ω k (sets k)
  have hprod (ν : Measure unitInterval) :
      (∏ k, Function.update (assignmentFactors L ω) j ν k (sets k)) =
        common * ν (sets j) := by
    calc
      (∏ k, Function.update (assignmentFactors L ω) j ν k (sets k)) =
          (∏ k ∈ Finset.univ.erase j,
              Function.update (assignmentFactors L ω) j ν k (sets k)) *
            Function.update (assignmentFactors L ω) j ν j (sets j) :=
        (Finset.prod_erase_mul Finset.univ
          (fun k =>
            Function.update (assignmentFactors L ω) j ν k (sets k))
          (Finset.mem_univ j)).symm
      _ = common * ν (sets j) := by
        rw [Function.update_self]
        congr 1
        apply Finset.prod_congr rfl
        intro k hk
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        rw [Function.update_of_ne hkj]
  have hvolume :=
    congrArg (fun μ : Measure unitInterval => μ (sets j))
      (volume_eq_sum_cellLaw L)
  simp only [Measure.coe_finsetSum, Finset.sum_apply,
    Measure.coe_smul, Pi.smul_apply, smul_eq_mul] at hvolume
  rw [show (∏ k, μ' k (sets k)) = common *
      (volume : Measure unitInterval) (sets j) by
    simpa only [μ'] using hprod (volume : Measure unitInterval)]
  simp_rw [hprod]
  rw [hvolume, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

/-! ## One-step preservation of the conditional-coordinate lift -/

/-- A finite law is the sum of its weighted point masses. -/
theorem finiteLaw_toMeasure_eq_sum_dirac
    {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : FiniteLaw α) :
    μ.toMeasure =
      Measure.sum fun x : α => μ.toMeasure ({x} : Set α) • Measure.dirac x := by
  have h :=
    Measure.comp_eq_sum_of_countable
      (κ := Kernel.id) (μ := μ.toMeasure)
  simpa only [Measure.id_comp, Kernel.id_apply] using h

/--
After a finite middle label is sampled, a coordinate update is the weighted
sum of the fixed-label replacement laws.
-/
theorem map_update_finite_middle
    {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    (μ : Measure (SpatialState m)) [SFinite μ]
    (ρ : FiniteLaw α) (label : α → Fin m) :
    Measure.map
        (fun p : SpatialState m × (α × unitInterval) =>
          Function.update p.1 (label p.2.1) p.2.2)
        (μ.prod (ρ.toMeasure.prod volume)) =
      Measure.sum fun x : α =>
        ρ.toMeasure ({x} : Set α) •
          Measure.map
            (fun p : SpatialState m × unitInterval =>
              Function.update p.1 (label x) p.2)
            (μ.prod volume) := by
  classical
  have hupdate :
      Measurable
        (fun p : SpatialState m × (α × unitInterval) =>
          Function.update p.1 (label p.2.1) p.2.2) := by
    rw [measurable_pi_iff]
    intro k
    have hselected :
        MeasurableSet
          {p : SpatialState m × (α × unitInterval) |
            k = label p.2.1} :=
      measurableSet_eq_fun measurable_const
        ((measurable_of_finite label).comp
          (measurable_fst.comp measurable_snd))
    have hite :
        Measurable (fun p : SpatialState m × (α × unitInterval) =>
          if k = label p.2.1 then p.2.2 else p.1 k) :=
      Measurable.ite hselected
        (measurable_snd.comp measurable_snd)
        ((measurable_pi_apply k).comp measurable_fst)
    convert hite using 1
    funext p
    by_cases h : k = label p.2.1
    · subst k
      simp
    · have h' : label p.2.1 ≠ k := Ne.symm h
      simp [Function.update_of_ne h', h]
  have hρ := finiteLaw_toMeasure_eq_sum_dirac ρ
  conv_lhs => rw [hρ]
  rw [Measure.prod_sum_left, Measure.prod_sum_right]
  rw [Measure.map_sum hupdate.aemeasurable]
  apply congrArg Measure.sum
  funext x
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.map_smul]
  rw [Measure.dirac_prod]
  apply congrArg (fun ν : Measure (SpatialState m) =>
    ρ.toMeasure ({x} : Set α) • ν)
  calc
    Measure.map
        (fun p : SpatialState m × (α × unitInterval) =>
          Function.update p.1 (label p.2.1) p.2.2)
        (μ.prod (Measure.map (Prod.mk x) volume)) =
      Measure.map
        (fun p : SpatialState m × (α × unitInterval) =>
          Function.update p.1 (label p.2.1) p.2.2)
        (Measure.map (Prod.map id (Prod.mk x)) (μ.prod volume)) := by
          rw [← Measure.map_prod_map μ volume measurable_id measurable_prodMk_left,
            Measure.map_id]
    _ = Measure.map
        (fun p : SpatialState m × unitInterval =>
          Function.update p.1 (label x) p.2)
        (μ.prod volume) := by
          rw [Measure.map_map hupdate
            (measurable_id.prodMap measurable_prodMk_left)]
          rfl

/-- The selected representative depends only on the labeled assignment. -/
def assignmentSelectedLabel
    (a : ℝ) (fallback : Fin m) (ω : DyadicAssignment L m)
    (u : unitInterval) : Fin m :=
  (assignmentConfiguration L ω).representative fallback
    ((HierarchicalDynamics.stateDyadicMass a (assignmentState ω)).selectedIndex
      (u : ℝ))

theorem spatialSelectedLabel_eq_assignmentSelectedLabel
    (a : ℝ) (fallback : Fin m) (ω : DyadicAssignment L m)
    (s : SpatialState m) (hω : spatialLeaves L s = ω)
    (u : unitInterval) :
    spatialSelectedLabel L a fallback s u =
      assignmentSelectedLabel a fallback ω u := by
  unfold spatialSelectedLabel HierarchicalDynamics.selectedSupplyLabel
    SupplyConfiguration.selectedSupplyIndex assignmentSelectedLabel
  have hcount : spatialCount L s = assignmentState ω := by
    apply InventoryState.ext
    intro i
    change
      (Finset.univ.filter fun j : Fin m => spatialLeaves L s j = i).card =
      (Finset.univ.filter fun j : Fin m => ω j = i).card
    rw [hω]
  have hleaf :
      (toConfiguration L s).leaf =
        (assignmentConfiguration L ω).leaf := by
    funext j
    change spatialLeaves L s j = ω j
    exact congrFun hω j
  rw [toConfiguration_countState, hcount]
  unfold SupplyConfiguration.representative
  rw [hleaf]

/--
Away from the null demand endpoint, the labeled assignment transition is
exactly the leaf assignment obtained by updating the selected live coordinate.
-/
theorem assignmentMove_selectedIndex
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (ω : DyadicAssignment L m)
    (u v : unitInterval) (hu : (u : ℝ) ≠ 0) :
    assignmentMove L fallback ω
        ((HierarchicalDynamics.stateDyadicMass a (assignmentState ω)).selectedIndex
          (u : ℝ))
        (DyadicMass.uniformArrivalLeaf L (v : ℝ)) =
      Function.update ω (assignmentSelectedLabel a fallback ω u)
        (DyadicMass.uniformArrivalLeaf L (v : ℝ)) := by
  let d :=
    (HierarchicalDynamics.stateDyadicMass a
      (assignmentState ω)).selectedIndex (u : ℝ)
  have hrep :
      (assignmentConfiguration L ω).leaf
          ((assignmentConfiguration L ω).representative fallback d) = d := by
    simpa only [d, HierarchicalDynamics.selectedDeletedLeaf,
      HierarchicalDynamics.selectedSupplyLabel,
      SupplyConfiguration.selectedSupplyIndex,
      assignmentConfiguration_countState] using
      (HierarchicalDynamics.selectedDeletedLeaf_eq_selectedIndex
        a ha hm (assignmentConfiguration L ω) fallback u.property hu)
  have hoccupied :
      ∃ j, (assignmentConfiguration L ω).leaf j = d :=
    ⟨(assignmentConfiguration L ω).representative fallback d, hrep⟩
  unfold assignmentMove
  rw [HierarchicalDynamics.actualLeafStep, dif_pos hoccupied]
  change
    Function.update ω
        ((assignmentConfiguration L ω).representative fallback d)
        (DyadicMass.uniformArrivalLeaf L (v : ℝ)) =
      Function.update ω
        ((assignmentConfiguration L ω).representative fallback d)
        (DyadicMass.uniformArrivalLeaf L (v : ℝ))
  rfl

/-- On an occupied deletion leaf, `assignmentMove` is the labeled update. -/
theorem assignmentMove_of_occupied
    (fallback : Fin m) (ω : DyadicAssignment L m)
    (deleted arrived : DyadicNode L)
    (hoccupied : ∃ j, ω j = deleted) :
    assignmentMove L fallback ω deleted arrived =
      Function.update ω
        ((assignmentConfiguration L ω).representative fallback deleted)
        arrived := by
  have hoccupied' :
      ∃ j, (assignmentConfiguration L ω).leaf j = deleted := by
    simpa only [assignmentConfiguration_leaf] using hoccupied
  unfold assignmentMove
  rw [HierarchicalDynamics.actualLeafStep, dif_pos hoccupied']
  rfl

/-- Pushing a finite law through a map before mixing measures only reindexes
the same finite atomic mixture. -/
theorem measure_sum_map_finiteLaw
    {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ]
    (ρ : FiniteLaw α) (f : α → β) (ν : β → Measure γ) :
    Measure.sum (fun y : β =>
      (ρ.map f).toMeasure ({y} : Set β) • ν y) =
    Measure.sum (fun x : α =>
      ρ.toMeasure ({x} : Set α) • ν (f x)) := by
  classical
  apply Measure.ext
  intro A hA
  simp only [Measure.sum_apply _ hA, Measure.smul_apply, smul_eq_mul,
    tsum_fintype, FiniteLaw.toMeasure_apply_singleton,
    FiniteLaw.mass_map]
  calc
    (∑ y : β,
        ENNReal.ofReal
            (∑ x with f x = y, ρ.mass x) *
          ν y A) =
      ∑ y : β,
        (∑ x with f x = y, ENNReal.ofReal (ρ.mass x)) *
          ν y A := by
        apply Finset.sum_congr rfl
        intro y _
        congr 1
        rw [← ENNReal.ofReal_sum_of_nonneg]
        intro x hx
        exact ρ.mass_nonneg x
    _ = ∑ y : β, ∑ x with f x = y,
        ENNReal.ofReal (ρ.mass x) * ν (f x) A := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = ∑ x : α, ENNReal.ofReal (ρ.mass x) * ν (f x) A := by
      rw [Finset.sum_fiberwise_of_maps_to
        (t := Finset.univ) (s := Finset.univ) (g := f)
        (f := fun x => ENNReal.ofReal (ρ.mass x) * ν (f x) A)
        (by simp)]

/-- A lifted mapped finite law is the corresponding atomic mixture of lifted
states before the finite map. -/
theorem assignmentLift_comp_map
    {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    (ρ : FiniteLaw α) (f : α → DyadicAssignment L m) :
    assignmentLiftKernel (L := L) (m := m) ∘ₘ (ρ.map f).toMeasure =
      Measure.sum fun x : α =>
        ρ.toMeasure ({x} : Set α) • assignmentSpatialLaw L (f x) := by
  rw [Measure.comp_eq_sum_of_countable]
  simpa only [assignmentLiftKernel_apply] using
    measure_sum_map_finiteLaw ρ f
      (fun ω : DyadicAssignment L m => assignmentSpatialLaw L ω)

/-- The finite atomic mixture produced by coordinate replacement is exactly
the lift of the labeled assignment row. -/
theorem replacement_sum_eq_assignmentPair_sum
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (ω : DyadicAssignment L m) :
    Measure.sum (fun deleted : DyadicNode L =>
      ((HierarchicalDynamics.stateDyadicMass
          a (assignmentState ω)).selectedIndexLaw
        (HierarchicalDynamics.stateDyadicMass_isProbability
          a ha hm (assignmentState ω))).toMeasure
          ({deleted} : Set (DyadicNode L)) •
        Measure.map
          (fun p : SpatialState m × unitInterval =>
            Function.update p.1
              ((assignmentConfiguration L ω).representative fallback deleted)
              p.2)
          ((assignmentSpatialLaw L ω).prod volume)) =
      Measure.sum (fun p : DyadicNode L × DyadicNode L =>
        (assignmentPairLaw (L := L) a ha hm ω).toMeasure
            ({p} : Set (DyadicNode L × DyadicNode L)) •
          assignmentSpatialLaw L
            (assignmentMove L fallback ω p.1 p.2)) := by
  classical
  let q :=
    HierarchicalDynamics.stateDyadicMass a (assignmentState ω)
  let hq := HierarchicalDynamics.stateDyadicMass_isProbability
    a ha hm (assignmentState ω)
  let ρ := q.selectedIndexLaw hq
  have hcell (i : DyadicNode L) :
      (volume : Measure unitInterval) (leafFiber L i) =
        (FiniteLaw.uniform : FiniteLaw (DyadicNode L)).toMeasure
          ({i} : Set (DyadicNode L)) := by
    rw [volume_leafFiber, FiniteLaw.toMeasure_apply_singleton,
      FiniteLaw.mass_uniform]
  have hpair (d i : DyadicNode L) :
      (assignmentPairLaw (L := L) a ha hm ω).toMeasure
          ({(d, i)} : Set (DyadicNode L × DyadicNode L)) =
        ρ.toMeasure ({d} : Set (DyadicNode L)) *
          (FiniteLaw.uniform : FiniteLaw (DyadicNode L)).toMeasure
            ({i} : Set (DyadicNode L)) := by
    rw [FiniteLaw.toMeasure_apply_singleton,
      FiniteLaw.toMeasure_apply_singleton,
      FiniteLaw.toMeasure_apply_singleton]
    change
      ENNReal.ofReal
          (ρ.mass d *
            (FiniteLaw.uniform : FiniteLaw (DyadicNode L)).mass i) =
        ENNReal.ofReal (ρ.mass d) *
          ENNReal.ofReal
            ((FiniteLaw.uniform : FiniteLaw (DyadicNode L)).mass i)
    exact ENNReal.ofReal_mul (ρ.mass_nonneg d)
  have hmove (d i : DyadicNode L)
      (hd : ρ.toMeasure ({d} : Set (DyadicNode L)) ≠ 0) :
      Function.update ω
          ((assignmentConfiguration L ω).representative fallback d) i =
        assignmentMove L fallback ω d i := by
    have hmass : 0 < q.leafMass d := by
      have hρpos : 0 < ρ.mass d := by
        have hnonneg := ρ.mass_nonneg d
        by_contra hnot
        have hzero : ρ.mass d = 0 := le_antisymm (not_lt.mp hnot) hnonneg
        apply hd
        rw [FiniteLaw.toMeasure_apply_singleton, hzero]
        simp
      simpa only [ρ, DyadicMass.selectedIndexLaw_mass] using hρpos
    have hsupport :
        (assignmentConfiguration L ω).Supports q :=
      (assignmentConfiguration L ω).supports_of_deletionRule
        q (HierarchicalDynamics.deletionRule a ha hm)
        (by
          intro i
          exact HierarchicalDynamics.stateDyadicMass_leafMass_eq_deletionRule
            a ha hm (assignmentState ω) i)
    have hoccupied' := hsupport d hmass
    have hoccupied : ∃ j, ω j = d := by
      simpa only [assignmentConfiguration_leaf] using hoccupied'
    exact
      (assignmentMove_of_occupied
        (L := L) fallback ω d i hoccupied).symm
  apply Measure.ext
  intro A hA
  simp only [Measure.sum_apply _ hA, Measure.smul_apply, smul_eq_mul,
    tsum_fintype]
  have hrepl (d : DyadicNode L) :=
    congrArg (fun μ : Measure (SpatialState m) => μ A)
      (replacementLaw_eq_assignmentMixture L ω
        ((assignmentConfiguration L ω).representative fallback d))
  simp only [Measure.coe_finsetSum, Finset.sum_apply,
    Measure.coe_smul, Pi.smul_apply, smul_eq_mul] at hrepl
  simp_rw [hrepl]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : ρ.toMeasure ({d} : Set (DyadicNode L)) = 0
  · simp [ρ, q, hq, hd, hpair]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcell, hpair]
    rw [hmove d i hd]
    ac_rfl

/--
One actual continuous-coordinate kernel row preserves the conditional product
law and advances its labeled assignment by exactly `assignmentKernel`.
-/
theorem spatialKernel_comp_assignmentSpatialLaw
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (ω : DyadicAssignment L m) :
    spatialKernel (L := L) a fallback ∘ₘ assignmentSpatialLaw L ω =
      assignmentLiftKernel (L := L) (m := m) ∘ₘ
        (assignmentKernel (L := L) a ha hm fallback).toKernel ω := by
  classical
  let q :=
    HierarchicalDynamics.stateDyadicMass a (assignmentState ω)
  let hq := HierarchicalDynamics.stateDyadicMass_isProbability
    a ha hm (assignmentState ω)
  let ρ := q.selectedIndexLaw hq
  let selectNoise : Noise → DyadicNode L × unitInterval := fun z =>
    (q.selectedIndex (z.1 : ℝ), z.2)
  let expose :
      SpatialState m × Noise →
        SpatialState m × (DyadicNode L × unitInterval) :=
    Prod.map id selectNoise
  let replace :
      SpatialState m × (DyadicNode L × unitInterval) → SpatialState m :=
    fun p =>
      Function.update p.1
        ((assignmentConfiguration L ω).representative fallback p.2.1)
        p.2.2
  have hselect : Measurable selectNoise :=
    ((q.selectedIndex_measurable.comp
      (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd)
  have hexpose : Measurable expose :=
    measurable_id.prodMap hselect
  have hreplace : Measurable replace := by
    rw [measurable_pi_iff]
    intro k
    have hlabel :
        Measurable (fun p : SpatialState m ×
            (DyadicNode L × unitInterval) =>
          (assignmentConfiguration L ω).representative fallback p.2.1) :=
      (measurable_of_finite
        ((assignmentConfiguration L ω).representative fallback)).comp
          (measurable_fst.comp measurable_snd)
    have hselected :
        MeasurableSet
          {p : SpatialState m × (DyadicNode L × unitInterval) |
            k =
              (assignmentConfiguration L ω).representative fallback p.2.1} :=
      measurableSet_eq_fun measurable_const hlabel
    have hite :
        Measurable
          (fun p : SpatialState m × (DyadicNode L × unitInterval) =>
            if k =
                (assignmentConfiguration L ω).representative fallback p.2.1
            then p.2.2 else p.1 k) :=
      Measurable.ite hselected
        (measurable_snd.comp measurable_snd)
        ((measurable_pi_apply k).comp measurable_fst)
    convert hite using 1
    funext p
    by_cases hk :
        k = (assignmentConfiguration L ω).representative fallback p.2.1
    · subst k
      simp [replace]
    · simp [replace, hk]
  have hleafProd :
      ∀ᵐ p ∂(assignmentSpatialLaw L ω).prod noiseLaw,
        spatialLeaves L p.1 = ω := by
    have hset :
        MeasurableSet
          {p : SpatialState m × Noise | spatialLeaves L p.1 = ω} :=
      measurableSet_eq_fun
        ((spatialLeaves_measurable L).comp measurable_fst)
        measurable_const
    rw [Measure.ae_prod_iff_ae_ae hset]
    filter_upwards [spatialLeaves_eq_ae_assignmentSpatialLaw L ω] with s hs
    filter_upwards with z
    exact hs
  have hpath :
      (fun p : SpatialState m × Noise =>
        spatialStep L a fallback p.1 p.2) =ᵐ[
          (assignmentSpatialLaw L ω).prod noiseLaw]
        replace ∘ expose := by
    filter_upwards [hleafProd] with p hp
    unfold Function.comp expose replace spatialStep selectNoise
    rw [spatialSelectedLabel_eq_assignmentSelectedLabel
      a fallback ω p.1 hp p.2.1]
    rfl
  have hExposeMap :
      Measure.map expose ((assignmentSpatialLaw L ω).prod noiseLaw) =
        (assignmentSpatialLaw L ω).prod (ρ.toMeasure.prod volume) := by
    unfold expose noiseLaw
    rw [← Measure.map_prod_map
      (assignmentSpatialLaw L ω) (volume.prod volume)
      measurable_id hselect]
    rw [Measure.map_id]
    congr 1
    unfold selectNoise
    change
      Measure.map
          (Prod.map
            (fun u : unitInterval => q.selectedIndex (u : ℝ)) id)
          (volume.prod volume) =
        ρ.toMeasure.prod volume
    calc
      Measure.map
          (Prod.map
            (fun u : unitInterval => q.selectedIndex (u : ℝ)) id)
          (volume.prod volume) =
        (Measure.map
            (fun u : unitInterval => q.selectedIndex (u : ℝ)) volume).prod
          (Measure.map id volume) :=
        (Measure.map_prod_map
          (f := fun u : unitInterval => q.selectedIndex (u : ℝ))
          (g := id) volume volume
          (q.selectedIndex_measurable.comp measurable_subtype_coe)
          measurable_id).symm
      _ = ρ.toMeasure.prod volume := by
        rw [Measure.map_id]
        simpa only [ρ] using congrArg (fun μ : Measure (DyadicNode L) =>
          μ.prod (volume : Measure unitInterval))
          (map_selectedIndex_volume q hq)
  rw [spatialKernel_comp]
  rw [Measure.map_congr hpath]
  change
    Measure.map (replace ∘ expose)
        ((assignmentSpatialLaw L ω).prod noiseLaw) =
      assignmentLiftKernel (L := L) (m := m) ∘ₘ
        (assignmentKernel (L := L) a ha hm fallback).toKernel ω
  rw [← Measure.map_map hreplace hexpose, hExposeMap]
  change
    Measure.map
        (fun p : SpatialState m × (DyadicNode L × unitInterval) =>
          Function.update p.1
            ((assignmentConfiguration L ω).representative fallback p.2.1)
            p.2.2)
        ((assignmentSpatialLaw L ω).prod (ρ.toMeasure.prod volume)) =
      assignmentLiftKernel (L := L) (m := m) ∘ₘ
        (assignmentKernel (L := L) a ha hm fallback).toKernel ω
  rw [map_update_finite_middle
    (assignmentSpatialLaw L ω) ρ
    ((assignmentConfiguration L ω).representative fallback)]
  rw [replacement_sum_eq_assignmentPair_sum a ha hm fallback ω]
  rw [FiniteKernel.toKernel_apply]
  change
    Measure.sum (fun p : DyadicNode L × DyadicNode L =>
      (assignmentPairLaw (L := L) a ha hm ω).toMeasure
          ({p} : Set (DyadicNode L × DyadicNode L)) •
        assignmentSpatialLaw L
          (assignmentMove L fallback ω p.1 p.2)) =
      assignmentLiftKernel (L := L) (m := m) ∘ₘ
        (assignmentRowLaw (L := L) a ha hm fallback ω).toMeasure
  rw [assignmentRowLaw]
  symm
  exact assignmentLift_comp_map
    (assignmentPairLaw (L := L) a ha hm ω)
    (fun p => assignmentMove L fallback ω p.1 p.2)

/-! ## Stationary spatial, process, and trajectory laws -/

/-- The conditional-coordinate lift intertwines the labeled finite kernel and
the actual continuous spatial kernel. -/
theorem spatialKernel_comp_assignmentLiftKernel
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m) :
    spatialKernel (L := L) a fallback ∘ₖ
        assignmentLiftKernel (L := L) (m := m) =
      assignmentLiftKernel (L := L) (m := m) ∘ₖ
        (assignmentKernel (L := L) a ha hm fallback).toKernel := by
  apply Kernel.ext
  intro ω
  rw [Kernel.comp_apply, Kernel.comp_apply]
  exact spatialKernel_comp_assignmentSpatialLaw a ha hm fallback ω

/-- A fixed stationary law of the finite labeled-assignment chain. -/
def stationaryAssignmentLaw
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m) :
    FiniteLaw (DyadicAssignment L m) :=
  Classical.choose
    (exists_assignmentStationary (L := L) a ha hm fallback)

theorem stationaryAssignmentLaw_isStationary
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m) :
    (assignmentKernel (L := L) a ha hm fallback).IsStationary
      (stationaryAssignmentLaw (L := L) a ha hm fallback) :=
  Classical.choose_spec
    (exists_assignmentStationary (L := L) a ha hm fallback)

/-- The stationary law of the actual live continuous coordinates. -/
def stationarySpatialLaw
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m) :
    Measure (SpatialState m) :=
  liftAssignmentLaw (L := L)
    (stationaryAssignmentLaw (L := L) a ha hm fallback)

instance stationarySpatialLaw.isProbabilityMeasure
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m) :
    IsProbabilityMeasure
      (stationarySpatialLaw (L := L) a ha hm fallback) := by
  unfold stationarySpatialLaw
  infer_instance

/-- The constructed spatial measure is invariant for the actual spatial
kernel, including its concrete representative and fallback rule. -/
theorem stationarySpatialLaw_invariant
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m) :
    Kernel.Invariant (spatialKernel (L := L) a fallback)
      (stationarySpatialLaw (L := L) a ha hm fallback) := by
  let π := stationaryAssignmentLaw (L := L) a ha hm fallback
  let A := assignmentKernel (L := L) a ha hm fallback
  have hπ : A.step π = π := by
    simpa only [A, π, FiniteKernel.IsStationary] using
      stationaryAssignmentLaw_isStationary
        (L := L) a ha hm fallback
  change
    spatialKernel (L := L) a fallback ∘ₘ
        (assignmentLiftKernel (L := L) (m := m) ∘ₘ π.toMeasure) =
      assignmentLiftKernel (L := L) (m := m) ∘ₘ π.toMeasure
  rw [Measure.comp_assoc]
  rw [spatialKernel_comp_assignmentLiftKernel a ha hm fallback]
  rw [← Measure.comp_assoc]
  rw [FiniteKernel.toMeasure_step]
  rw [hπ]

/-- The count pushforward of the stationary spatial law is the stationary
finite count law induced from labeled assignments. -/
theorem map_spatialCount_stationarySpatialLaw
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m) :
    Measure.map (spatialCount L)
        (stationarySpatialLaw (L := L) a ha hm fallback) =
      ((stationaryAssignmentLaw (L := L) a ha hm fallback).map
        assignmentState).toMeasure := by
  exact map_spatialCount_liftAssignmentLaw
    (stationaryAssignmentLaw (L := L) a ha hm fallback)

/-- The exact count pushforward is stationary for the established finite
inventory kernel. -/
theorem stationarySpatialCountLaw_isStationary
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m) :
    (HierarchicalDynamics.kernel
      (L := L) (m := m) a ha hm).IsStationary
        ((stationaryAssignmentLaw (L := L) a ha hm fallback).map
          assignmentState) :=
  assignmentStationary_countStationary a ha hm fallback
    (stationaryAssignmentLaw (L := L) a ha hm fallback)
    (stationaryAssignmentLaw_isStationary
      (L := L) a ha hm fallback)

/-- The stationary joint state consists of stationary live coordinates and
fresh independent demand/arrival noise. -/
def stationaryProcessLaw
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m) :
    Measure (ProcessState m) :=
  (stationarySpatialLaw (L := L) a ha hm fallback).prod noiseLaw

instance stationaryProcessLaw.isProbabilityMeasure
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m) :
    IsProbabilityMeasure
      (stationaryProcessLaw (L := L) a ha hm fallback) := by
  unfold stationaryProcessLaw
  infer_instance

/-- The joint process law is invariant; each period uses its current noise for
both reward and deletion and inserts that same period's arrival. -/
theorem stationaryProcessLaw_invariant
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m) :
    Kernel.Invariant (processKernel (L := L) a fallback)
      (stationaryProcessLaw (L := L) a ha hm fallback) := by
  change
    processKernel (L := L) a fallback ∘ₘ
        ((stationarySpatialLaw (L := L) a ha hm fallback).prod noiseLaw) =
      (stationarySpatialLaw (L := L) a ha hm fallback).prod noiseLaw
  rw [processKernel_comp_product]
  rw [stationarySpatialLaw_invariant a ha hm fallback]

/-- The stationary path-space law of the actual joint process. -/
def stationaryTrajectoryLaw
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m) :
    Measure (ℕ → ProcessState m) :=
  TrajectoryBridge.trajectoryLaw
    (stationaryProcessLaw (L := L) a ha hm fallback)
    (processKernel (L := L) a fallback)

instance stationaryTrajectoryLaw.isProbabilityMeasure
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m) :
    IsProbabilityMeasure
      (stationaryTrajectoryLaw (L := L) a ha hm fallback) := by
  unfold stationaryTrajectoryLaw TrajectoryBridge.trajectoryLaw
  infer_instance

/-- Every time marginal of the stationary trajectory is the same invariant
joint process law. -/
theorem stationaryTrajectoryLaw_marginal
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (t : ℕ) :
    Measure.map (fun path : ℕ → ProcessState m => path t)
        (stationaryTrajectoryLaw (L := L) a ha hm fallback) =
      stationaryProcessLaw (L := L) a ha hm fallback := by
  rw [stationaryTrajectoryLaw,
    TrajectoryBridge.trajectoryLaw_marginal]
  induction t with
  | zero =>
      rw [TrajectoryBridge.iterateLaw_zero]
  | succ t ih =>
      rw [TrajectoryBridge.iterateLaw_succ, ih]
      exact stationaryProcessLaw_invariant a ha hm fallback

/-! ## Stationary expected actual cost -/

theorem stationaryActualConfigurationCost_integrable
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m) :
    Integrable
      (fun s : SpatialState m =>
        HierarchicalDynamics.actualConfigurationCost
          a hm (toConfiguration L s))
      (stationarySpatialLaw (L := L) a ha hm fallback) := by
  have hprod :
      Integrable
        (processCost L a (SupplyConfiguration.canonicalFallback hm))
        (stationaryProcessLaw (L := L) a ha hm fallback) :=
    processCost_integrable L a
      (SupplyConfiguration.canonicalFallback hm) _
  have hinter := hprod.integral_prod_left
  simpa only [stationaryProcessLaw,
    integral_processCost_noise_eq_actualConfigurationCost] using hinter

/-- The actual stationary continuous-coordinate configuration has expected
cost at most `6 a / m` for the problem's parameter `a = parameterA m`. -/
theorem stationary_expected_actualConfigurationCost_le_six
    {m : ℕ} (hm : 1 ≤ m) :
    (∫ s : SpatialState m,
        HierarchicalDynamics.actualConfigurationCost
          (parameterA m : ℝ) (by omega)
          (toConfiguration (treeDepth m) s)
      ∂stationarySpatialLaw
        (L := treeDepth m) (parameterA m : ℝ)
        (parameterA_cast_pos hm) (by omega)
        (SupplyConfiguration.canonicalFallback (by omega))) ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  let ha : 0 < (parameterA m : ℝ) := parameterA_cast_pos hm
  let hmpos : 0 < m := by omega
  let fallback : Fin m := SupplyConfiguration.canonicalFallback hmpos
  let π := stationaryAssignmentLaw
    (L := treeDepth m) (parameterA m : ℝ) ha hmpos fallback
  apply FD1D.stationary_expected_actualConfigurationCost_le_six
    hm
    (stationarySpatialLaw
      (L := treeDepth m) (parameterA m : ℝ) ha hmpos fallback)
    (π.map assignmentState)
    (toConfiguration (treeDepth m))
  · exact (spatialCount_measurable (m := m) (treeDepth m)).aemeasurable
  · exact stationaryActualConfigurationCost_integrable
      (L := treeDepth m) (parameterA m : ℝ) ha hmpos fallback
  · simpa only [π, fallback, ha, hmpos, toConfiguration_countState] using
      map_spatialCount_stationarySpatialLaw
        (L := treeDepth m) (parameterA m : ℝ) ha hmpos fallback
  · simpa only [parameterizedKernel, π] using
      stationarySpatialCountLaw_isStationary
        (L := treeDepth m) (parameterA m : ℝ) ha hmpos fallback

/-- The same `6a/m` bound for the actual reward on the invariant joint law. -/
theorem stationary_expected_processCost_le_six
    {m : ℕ} (hm : 1 ≤ m) :
    (∫ z : ProcessState m,
        processCost (treeDepth m) (parameterA m : ℝ)
          (SupplyConfiguration.canonicalFallback (by omega)) z
      ∂stationaryProcessLaw
        (L := treeDepth m) (parameterA m : ℝ)
        (parameterA_cast_pos hm) (by omega)
        (SupplyConfiguration.canonicalFallback (by omega))) ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  let ha : 0 < (parameterA m : ℝ) := parameterA_cast_pos hm
  let hmpos : 0 < m := by omega
  let fallback : Fin m := SupplyConfiguration.canonicalFallback hmpos
  let μ :=
    stationarySpatialLaw
      (L := treeDepth m) (parameterA m : ℝ) ha hmpos fallback
  have hprod :
      Integrable
        (processCost (treeDepth m) (parameterA m : ℝ) fallback)
        (μ.prod noiseLaw) :=
    processCost_integrable (treeDepth m) (parameterA m : ℝ) fallback _
  have heq :
      (∫ z : ProcessState m,
          processCost (treeDepth m) (parameterA m : ℝ) fallback z
          ∂μ.prod noiseLaw) =
        ∫ s : SpatialState m,
          HierarchicalDynamics.actualConfigurationCost
            (parameterA m : ℝ) hmpos
            (toConfiguration (treeDepth m) s) ∂μ := by
    rw [integral_prod _ hprod]
    apply integral_congr_ae
    filter_upwards with s
    exact integral_processCost_noise_eq_actualConfigurationCost
      (treeDepth m) (parameterA m : ℝ) hmpos s
  change
    (∫ z : ProcessState m,
        processCost (treeDepth m) (parameterA m : ℝ) fallback z
        ∂μ.prod noiseLaw) ≤
      6 * (parameterA m : ℝ) / (m : ℝ)
  rw [heq]
  exact stationary_expected_actualConfigurationCost_le_six hm

/-- Every period of the single stationary trajectory obeys the same reward
bound. -/
theorem stationaryTrajectory_expected_processCost_le_six
    {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    (∫ path : ℕ → ProcessState m,
        processCost (treeDepth m) (parameterA m : ℝ)
          (SupplyConfiguration.canonicalFallback (by omega)) (path t)
      ∂stationaryTrajectoryLaw
        (L := treeDepth m) (parameterA m : ℝ)
        (parameterA_cast_pos hm) (by omega)
        (SupplyConfiguration.canonicalFallback (by omega))) ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  let ha : 0 < (parameterA m : ℝ) := parameterA_cast_pos hm
  let hmpos : 0 < m := by omega
  let fallback : Fin m := SupplyConfiguration.canonicalFallback hmpos
  let P :=
    stationaryTrajectoryLaw
      (L := treeDepth m) (parameterA m : ℝ) ha hmpos fallback
  have hmap :=
    stationaryTrajectoryLaw_marginal
      (L := treeDepth m) (parameterA m : ℝ) ha hmpos fallback t
  have hmeas :
      Measurable
        (processCost (treeDepth m) (parameterA m : ℝ) fallback) :=
    processCost_measurable _ _ _
  change
    (∫ path : ℕ → ProcessState m,
        processCost (treeDepth m) (parameterA m : ℝ) fallback (path t)
        ∂P) ≤ 6 * (parameterA m : ℝ) / (m : ℝ)
  rw [← integral_map (measurable_pi_apply t).aemeasurable
    hmeas.aestronglyMeasurable]
  rw [hmap]
  exact stationary_expected_processCost_le_six hm

/-- Explicit logarithmic stationary rate. -/
theorem stationary_expected_processCost_le_log
    {m : ℕ} (hm : 2 ≤ m) :
    (∫ z : ProcessState m,
        processCost (treeDepth m) (parameterA m : ℝ)
          (SupplyConfiguration.canonicalFallback (by omega)) z
      ∂stationaryProcessLaw
        (L := treeDepth m) (parameterA m : ℝ)
        (parameterA_cast_pos (by omega)) (by omega)
        (SupplyConfiguration.canonicalFallback (by omega))) ≤
      (4800 / Real.log 2) * Real.log (m : ℝ) / (m : ℝ) :=
  (stationary_expected_processCost_le_six (show 1 ≤ m by omega)).trans
    (stationaryRate_le_log hm)

end StationaryProcess

end

end FD1D
