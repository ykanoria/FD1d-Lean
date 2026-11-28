import TightBound.BoundaryConvention

open FD1D MeasureTheory

namespace TightBound.RightBoundary

noncomputable section

variable {L m : ℕ}

theorem leaf_cellMidpoint (i : DyadicNode L) :
    leaf L (Balanced.cellMidpoint i) = i := by
  apply (leaf_eq_iff_mem_cell L _ i).mpr
  change dyadicCellLeft i ≤ dyadicCellLeft i + dyadicCellWidth L / 2 ∧
    (dyadicCellLeft i + dyadicCellWidth L / 2 <
        dyadicCellLeft i + dyadicCellWidth L ∨ _)
  exact ⟨by linarith [dyadicCellWidth_pos L],
    Or.inl (by linarith [dyadicCellWidth_pos L])⟩

/-- The same midpoint realization has exactly the requested counts under the
paper's half-open convention, including at arbitrary dyadic depth. -/
theorem countState_countSpatialState (x : InventoryState (DyadicNode L) m) :
    (configuration L (Balanced.countSpatialState x)).countState = x := by
  have hleaf : (configuration L (Balanced.countSpatialState x)).leaf =
      (SupplyConfiguration.ofCountState x).leaf := by
    funext j
    exact leaf_cellMidpoint _
  calc
    _ = (SupplyConfiguration.ofCountState x).countState := by
      apply InventoryState.ext
      intro i
      simp only [SupplyConfiguration.countState, SupplyConfiguration.leafCount, hleaf]
    _ = x := SupplyConfiguration.ofCountState_countState x

theorem map_countState_balancedSpatialLaw
    (ν : FiniteLaw (InventoryState (DyadicNode L) m)) :
    Measure.map (fun s => (configuration L s).countState)
      (Balanced.spatialLaw ν) = ν.toMeasure := by
  rw [Balanced.spatialLaw, Measure.map_map (countState_measurable L)
    (measurable_of_finite _)]
  simp only [Function.comp_def, countState_countSpatialState, Measure.map_id']

/-- Equal counts stated directly in terms of the manuscript's half-open cells. -/
theorem countState_eq_equalInventory
    (hdiv : 2 ^ L ∣ m) (s : SpatialState m)
    (hcounts : ∀ i, count L s i = m / 2 ^ L) :
    (configuration L s).countState = FD1D.Balanced.inventory hdiv := by
  apply InventoryState.ext
  intro i
  rw [FD1D.Balanced.inventory_count]
  exact hcounts i

end

end TightBound.RightBoundary
