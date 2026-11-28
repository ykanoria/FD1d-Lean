import TightBound.ContinuousProcess
import TightBound.Implementation

open FD1D

noncomputable section

open Set MeasureTheory

namespace TightBound.Implementation

variable {L m : ℕ}

/-- The endpoint totalization changes only the null demand endpoint. -/
theorem effectiveDemand_ae_uniform :
    effectiveDemand =ᵐ[DyadicMass.uniformDemand] id := by
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by
    rw [ae_iff]
    simp
  change ∀ᵐ u ∂DyadicMass.uniformDemand, effectiveDemand u = u
  rw [DyadicMass.uniformDemand, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hne] with u hu hunit
  exact if_pos (lt_of_le_of_ne hunit.2 hu)

theorem effectiveDemand_ae_volume :
    (fun u : unitInterval => effectiveDemand (u : ℝ)) =ᵐ[volume]
      (fun u : unitInterval => (u : ℝ)) := by
  have h := effectiveDemand_ae_uniform
  rw [← ContinuousProcess.map_coe_volume] at h
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable h

/-- A per-cell choice may be implemented by the head of that cell's supply list. -/
def ValidRepresentatives (C : SupplyConfiguration L m)
    (head : DyadicNode L → Fin m) : Prop :=
  ∀ i, (∃ j, C.leaf j = i) → C.leaf (head i) = i

/-- Collapse every supply in a cell to its chosen representative's coordinate.
This auxiliary configuration has exactly the original count state. -/
def representativeConfiguration (C : SupplyConfiguration L m)
    (head : DyadicNode L → Fin m) (hh : ValidRepresentatives C head) :
    SupplyConfiguration L m where
  location j := C.location (head (C.leaf j))
  leaf := C.leaf
  location_mem_unit j := C.location_mem_unit _
  location_mem_cell j := by
    have h := C.location_mem_cell (head (C.leaf j))
    rw [hh _ ⟨j, rfl⟩] at h
    exact h

@[simp]
theorem representativeConfiguration_countState
    (C : SupplyConfiguration L m) (head : DyadicNode L → Fin m)
    (hh : ValidRepresentatives C head) :
    (representativeConfiguration C head hh).countState = C.countState := rfl

/-- The collapsed configuration's canonical selection realizes any valid
per-cell representative, except on the null exceptional demand set. -/
theorem representativeConfiguration_selectedPoint_ae
    (C : SupplyConfiguration L m) (head : DyadicNode L → Fin m)
    (hh : ValidRepresentatives C head)
    (q : DyadicMass L) (hq : q.IsProbability) (hs : C.Supports q)
    (fallback : Fin m) :
    (fun u => (representativeConfiguration C head hh).selectedSupplyPoint q fallback u)
      =ᵐ[DyadicMass.uniformDemand]
        (fun u => C.location (head (q.selectedIndex u))) := by
  let D := representativeConfiguration C head hh
  have hsD : D.Supports q := hs
  have hleaf := D.selectedSupplyIndex_leaf_ae q hq hsD fallback
  filter_upwards [hleaf] with u hu
  change C.location (head (C.leaf (D.selectedSupplyIndex q fallback u))) = _
  change C.leaf (D.selectedSupplyIndex q fallback u) = q.selectedIndex u at hu
  rw [hu]

/-- The actual squared distance for every valid fixed per-cell representative
has the same count-state envelope. In particular this applies to list heads. -/
theorem representative_squaredCost_le_stateEnvelope
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (C : SupplyConfiguration L m) (head : DyadicNode L → Fin m)
    (hh : ValidRepresentatives C head) (fallback : Fin m) :
    (∫ u in Icc (0 : ℝ) 1,
      (C.location (head ((Transport.stateDyadicMass a C.countState).selectedIndex u)) - u)^2) ≤
      Transport.stateSquaredCostEnvelope a C.countState := by
  let D := representativeConfiguration C head hh
  have hs : C.Supports (Transport.stateDyadicMass a C.countState) :=
    C.supports_of_deletionRule _ (Dynamics.deletionRule a ha hm)
      (Transport.stateDyadicMass_leafMass_eq_deletionRule a ha hm C.countState)
  have heq := representativeConfiguration_selectedPoint_ae C head hh
    (Transport.stateDyadicMass a C.countState)
    (Transport.stateDyadicMass_isProbability a ha hm C.countState) hs fallback
  have hcost := Transport.expectedActualSquaredDistance_le_stateEnvelope a ha hm D fallback
  rw [representativeConfiguration_countState] at hcost
  calc
    _ = Transport.expectedActualSquaredDistance D
          (Transport.stateDyadicMass a C.countState) fallback := by
      apply integral_congr_ae
      filter_upwards [heq] with u hu
      rw [hu]
    _ ≤ _ := hcost

/-- Replacing the selector by an almost everywhere equal strict selector does
not change its conditional expected cost. -/
theorem representative_strict_squaredCost_le_stateEnvelope
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (C : SupplyConfiguration L m) (head : DyadicNode L → Fin m)
    (hh : ValidRepresentatives C head) (fallback : Fin m)
    (select : ℝ → DyadicNode L)
    (heq : select =ᵐ[DyadicMass.uniformDemand]
      (Transport.stateDyadicMass a C.countState).selectedIndex) :
    (∫ u in Icc (0 : ℝ) 1,
      (C.location (head (select u)) - u)^2) ≤
      Transport.stateSquaredCostEnvelope a C.countState := by
  calc
    _ = ∫ u in Icc (0 : ℝ) 1,
        (C.location (head ((Transport.stateDyadicMass a C.countState).selectedIndex u)) - u)^2 := by
      apply integral_congr_ae
      filter_upwards [heq] with u hu
      rw [hu]
    _ ≤ _ := representative_squaredCost_le_stateEnvelope a ha hm C head hh fallback

open ContinuousProcess ProbabilityTheory

/-- The deleted/arrived leaf pair for an arbitrary certified configuration. -/
def configuredLeafPairLaw (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (C : SupplyConfiguration L m) : FiniteLaw (DyadicNode L × DyadicNode L) :=
  ((Dynamics.stateDyadicMass a C.countState).selectedIndexLaw
    (Dynamics.stateDyadicMass_isProbability a ha hm C.countState)).product
      (FiniteLaw.uniform : FiniteLaw (DyadicNode L))

theorem configuredLeafPairLaw_map_move
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (C : SupplyConfiguration L m) :
    (configuredLeafPairLaw a ha hm C).map
      (fun p => InventoryState.move C.countState p.1 p.2) =
        (Dynamics.kernel a ha hm).rowLaw C.countState := by
  classical
  apply FiniteLaw.ext
  intro y
  rw [FiniteLaw.mass_map, FiniteKernel.rowLaw_mass]
  change (∑ p with InventoryState.move C.countState p.1 p.2 = y,
    (configuredLeafPairLaw a ha hm C).mass p) = Dynamics.kernel a ha hm C.countState y
  rw [← Dynamics.configured_transition_eq_kernel a ha hm C y]
  rw [Finset.sum_filter]
  conv_lhs => rw [Fintype.sum_prod_type]
  simp only [configuredLeafPairLaw, FiniteLaw.mass_product, FiniteLaw.mass_uniform]

/-- Any actual coordinate/list update whose count projection is the selected
leaf move has exactly the existing finite count-kernel row. -/
theorem map_count_step_noise
    {α : Type*} [MeasurableSpace α]
    (count : α → InventoryState (DyadicNode L) m) (hc : Measurable count)
    (step : Noise → α) (hs : Measurable step)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (C : SupplyConfiguration L m)
    (hmove : (count ∘ step) =ᵐ[noiseLaw]
      (fun z : Noise => InventoryState.move C.countState
        ((Dynamics.stateDyadicMass a C.countState).selectedIndex (z.1 : ℝ))
        (DyadicMass.uniformArrivalLeaf L (z.2 : ℝ)))) :
    Measure.map count (Measure.map step noiseLaw) =
      (Dynamics.kernel a ha hm).toKernel C.countState := by
  rw [Measure.map_map hc hs, Measure.map_congr hmove]
  let pairMap : Noise → DyadicNode L × DyadicNode L := fun z =>
    ((Dynamics.stateDyadicMass a C.countState).selectedIndex (z.1 : ℝ),
      DyadicMass.uniformArrivalLeaf L (z.2 : ℝ))
  let moveMap : DyadicNode L × DyadicNode L → InventoryState (DyadicNode L) m :=
    fun p => InventoryState.move C.countState p.1 p.2
  have hp : Measurable pairMap :=
    (((Dynamics.stateDyadicMass a C.countState).selectedIndex_measurable.comp
      (measurable_subtype_coe.comp measurable_fst)).prodMk
      ((DyadicMass.uniformArrivalMass L).selectedIndex_measurable.comp
        (measurable_subtype_coe.comp measurable_snd)))
  have hm' : Measurable moveMap := measurable_of_finite _
  change Measure.map (moveMap ∘ pairMap) noiseLaw = _
  rw [← Measure.map_map hm' hp]
  rw [show Measure.map pairMap noiseLaw = (configuredLeafPairLaw a ha hm C).toMeasure from
    map_noiseLeaves _ (Dynamics.stateDyadicMass_isProbability a ha hm C.countState)]
  rw [FiniteLaw.toMeasure_map (configuredLeafPairLaw a ha hm C) moveMap hm']
  rw [show (configuredLeafPairLaw a ha hm C).map moveMap =
      (Dynamics.kernel a ha hm).rowLaw C.countState from
    configuredLeafPairLaw_map_move a ha hm C]
  rfl

end TightBound.Implementation
