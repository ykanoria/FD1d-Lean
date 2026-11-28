import TightBound.BalancedProcess

/-!
# Changing the dyadic boundary convention by reflection

Reflection identifies the manuscript's left-closed, right-open cells (the final
cell includes `1`) with the reversed old cells.  The strict selector below
implements the manuscript convention directly; reflection is used to prove
its exact leaf assignment and uniform replenishment law.
-/

open FD1D MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace TightBound.RightBoundary

noncomputable section

open ContinuousProcess

variable {L m : ℕ}

private theorem lowerMass_constantLeafMass
    (L : ℕ) (c : ℝ) (i : DyadicNode L) :
    (DyadicMass.constantLeafMass L c).lowerMass i = (i.val : ℝ) * c := by
  induction L with
  | zero =>
      simp [DyadicMass.constantLeafMass, DyadicMass.lowerMass]
  | succ L ih =>
      obtain ⟨i | i, rfl⟩ := (dyadicLeafSumEquiv L).surjective i
      · simp [DyadicMass.constantLeafMass, ih, dyadicLeafSumEquiv_inl_val]
      · simp [DyadicMass.constantLeafMass, ih, dyadicLeafSumEquiv_inr_val,
          add_mul]

private theorem uniform_lowerMass (L : ℕ) (i : DyadicNode L) :
    (DyadicMass.uniformArrivalMass L).lowerMass i = dyadicCellLeft i := by
  simp [DyadicMass.uniformArrivalMass, lowerMass_constantLeafMass,
    dyadicCellLeft, div_eq_mul_inv]

private theorem selectedIndex_zero_constantLeafMass
    (L : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (DyadicMass.constantLeafMass L c).selectedIndex 0 = 0 := by
  induction L with
  | zero => rfl
  | succ L ih =>
      have htotal : 0 ≤ (DyadicMass.constantLeafMass L c).total := by
        rw [DyadicMass.total_constantLeafMass]
        positivity
      simp only [DyadicMass.constantLeafMass, DyadicMass.selectedIndex, if_pos htotal, ih]
      apply Fin.ext
      simp [dyadicLeafSumEquiv_inl_val]

private theorem uniformArrivalLeaf_zero (L : ℕ) :
    DyadicMass.uniformArrivalLeaf L 0 = 0 := by
  exact selectedIndex_zero_constantLeafMass L _ (by positivity)

/-- Reflection of all physical supply coordinates; label identities are retained. -/
def reflectState (s : SpatialState m) : SpatialState m :=
  fun j => unitInterval.symm (s j)

@[simp] theorem reflectState_reflectState (s : SpatialState m) :
    reflectState (reflectState s) = s := by
  funext j
  exact unitInterval.symm_symm (s j)

theorem reflectState_measurable :
    Measurable (reflectState : SpatialState m → SpatialState m) := by
  exact measurable_pi_lambda _ fun j =>
    unitInterval.measurable_symm.comp (measurable_pi_apply j)

/-- Right-boundary tie breaking, obtained by reversing the reflected leaf index. -/
def leaf (L : ℕ) (u : unitInterval) : DyadicNode L :=
  (DyadicMass.uniformArrivalLeaf L (unitInterval.symm u : ℝ)).rev

/-- The manuscript cell: `[i/n,(i+1)/n)`, with `1` included in the last cell. -/
def cell {L : ℕ} (i : DyadicNode L) : Set ℝ :=
  {u | dyadicCellLeft i ≤ u ∧
    (u < dyadicCellLeft i + dyadicCellWidth L ∨
      (i.val + 1 = 2 ^ L ∧ u = 1))}

private theorem reflected_cell_endpoints (i : DyadicNode L) :
    dyadicCellLeft i.rev = 1 - (dyadicCellLeft i + dyadicCellWidth L) ∧
      dyadicCellLeft i.rev + dyadicCellWidth L = 1 - dyadicCellLeft i := by
  have hi : i.rev.val + i.val + 1 = 2 ^ L := by
    simp only [Fin.val_rev]
    omega
  have hi' : (i.rev.val : ℝ) + (i.val : ℝ) + 1 = ((2 ^ L : ℕ) : ℝ) := by
    exact_mod_cast hi
  have hn : (((2 ^ L : ℕ) : ℝ)) ≠ 0 := by positivity
  simp only [dyadicCellLeft, dyadicCellWidth]
  constructor <;> field_simp <;> linarith

/-- The reflected selector realizes the exact half-open partition, including boundaries. -/
theorem leaf_eq_iff_mem_cell (L : ℕ) (u : unitInterval) (i : DyadicNode L) :
    leaf L u = i ↔ (u : ℝ) ∈ cell i := by
  have hu0 := u.property.1
  have hu1 := u.property.2
  have he := reflected_cell_endpoints i
  by_cases hu : (u : ℝ) = 1
  · have hs : (unitInterval.symm u : ℝ) = 0 := by
      change 1 - (u : ℝ) = 0
      linarith
    simp only [leaf, hs, uniformArrivalLeaf_zero]
    have hi0 : (0 : DyadicNode L).rev = i ↔ i.val + 1 = 2 ^ L := by
      constructor
      · intro h
        subst i
        simp only [Fin.val_rev, Fin.val_zero]
        have : 0 < 2 ^ L := Nat.two_pow_pos L
        omega
      · intro h
        apply Fin.ext
        simp only [Fin.val_rev, Fin.val_zero]
        omega
    rw [hi0]
    change i.val + 1 = 2 ^ L ↔
      dyadicCellLeft i ≤ (u : ℝ) ∧
        ((u : ℝ) < dyadicCellLeft i + dyadicCellWidth L ∨
          (i.val + 1 = 2 ^ L ∧ (u : ℝ) = 1))
    have hcell := dyadicCell_subset_unit i
      (show dyadicCellLeft i + dyadicCellWidth L ∈ dyadicCell i from
        ⟨by linarith [dyadicCellWidth_pos L], le_rfl⟩)
    have hleft : dyadicCellLeft i ≤ 1 := by
      linarith [dyadicCellWidth_pos L, hcell.2]
    rw [hu]
    constructor
    · intro hi
      exact ⟨hleft, Or.inr ⟨hi, rfl⟩⟩
    · rintro ⟨_, hlt | ⟨hi, _⟩⟩
      · linarith [hcell.2]
      · exact hi
  · have hspos : 0 < (unitInterval.symm u : ℝ) := by
      change 0 < 1 - (u : ℝ)
      have : (u : ℝ) < 1 := lt_of_le_of_ne hu1 hu
      linarith
    have hsle : (unitInterval.symm u : ℝ) ≤ (DyadicMass.uniformArrivalMass L).total := by
      rw [(DyadicMass.uniformArrivalMass_isProbability L).total_eq_one]
      exact (unitInterval.symm u).property.2
    have hsel := (DyadicMass.uniformArrivalMass L).selectedIndex_eq_iff_mem_massInterval
      (DyadicMass.uniformArrivalMass_isProbability L).nonneg hspos hsle i.rev
    have hrev : leaf L u = i ↔
        DyadicMass.uniformArrivalLeaf L (unitInterval.symm u : ℝ) = i.rev := by
      unfold leaf
      constructor
      · intro h
        simpa using congrArg Fin.rev h
      · intro h
        rw [h, Fin.rev_rev]
    rw [hrev]
    change (DyadicMass.uniformArrivalMass L).selectedIndex _ = i.rev ↔ _
    rw [hsel, uniform_lowerMass, DyadicMass.uniformArrivalMass_leafMass]
    change (dyadicCellLeft i.rev < 1 - (u : ℝ) ∧
      1 - (u : ℝ) ≤ dyadicCellLeft i.rev + dyadicCellWidth L) ↔ _
    rw [he.2, he.1]
    change _ ↔ dyadicCellLeft i ≤ (u : ℝ) ∧
      ((u : ℝ) < dyadicCellLeft i + dyadicCellWidth L ∨
        (i.val + 1 = 2 ^ L ∧ (u : ℝ) = 1))
    constructor
    · rintro ⟨hlo, hhi⟩
      exact ⟨by linarith, Or.inl (by linarith)⟩
    · rintro ⟨hlo, hhi | ⟨_, hfalse⟩⟩
      · constructor <;> linarith
      · exact (hu hfalse).elim

/-- Canonical inventory counts using the manuscript cells. -/
def count (L : ℕ) (s : SpatialState m) : DyadicNode L → ℕ :=
  fun i => (Finset.univ.filter fun j : Fin m => leaf L (s j) = i).card

/-- Equal counts in the manuscript partition become equal canonical counts after reflection. -/
theorem equal_counts_reflect
    (hdiv : 2 ^ L ∣ m) (s : SpatialState m)
    (hcounts : ∀ i, count L s i = m / 2 ^ L) :
    spatialCount L (reflectState s) = FD1D.Balanced.inventory hdiv := by
  apply InventoryState.ext
  intro i
  have h := hcounts i.rev
  change (Finset.univ.filter fun j : Fin m =>
      DyadicMass.uniformArrivalLeaf L (unitInterval.symm (s j) : ℝ) = i).card =
      (FD1D.Balanced.inventory hdiv).val i
  rw [FD1D.Balanced.inventory_count]
  simpa only [count, leaf, Fin.rev_inj] using h

theorem leaf_measurable (L : ℕ) : Measurable (leaf L) :=
  (measurable_of_finite Fin.rev).comp
    ((DyadicMass.uniformArrivalMass L).selectedIndex_measurable.comp
      (measurable_subtype_coe.comp unitInterval.measurable_symm))

theorem cell_subset_dyadicCell (i : DyadicNode L) : cell i ⊆ dyadicCell i := by
  rintro u ⟨hlo, hhi | ⟨hi, rfl⟩⟩
  · exact ⟨hlo, hhi.le⟩
  · have hi' : (i.val : ℝ) + 1 = ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hi
    have hn : (((2 ^ L : ℕ) : ℝ)) ≠ 0 := by positivity
    refine ⟨hlo, ?_⟩
    have he : dyadicCellLeft i + dyadicCellWidth L = 1 := by
      simp only [dyadicCellLeft, dyadicCellWidth]
      rw [← add_div, hi', div_self hn]
    exact he.ge

theorem leaf_mem_dyadicCell (L : ℕ) (u : unitInterval) :
    (u : ℝ) ∈ dyadicCell (leaf L u) :=
  cell_subset_dyadicCell _ ((leaf_eq_iff_mem_cell L u _).mp rfl)

/-- The strict comparison used by the manuscript's cumulative-mass traversal. -/
def selectedIndex : {L : ℕ} → DyadicMass L → ℝ → DyadicNode L
  | 0, .leaf _, _ => 0
  | L + 1, .branch left right, u =>
      if u < left.total then
        dyadicLeafSumEquiv L (Sum.inl (selectedIndex left u))
      else
        dyadicLeafSumEquiv L (Sum.inr (selectedIndex right (u - left.total)))

theorem selectedIndex_measurable (q : DyadicMass L) :
    Measurable (selectedIndex q) := by
  induction q with
  | leaf mass => exact measurable_const
  | @branch L left right ihLeft ihRight =>
      change Measurable (fun u : ℝ => if u < left.total then
        dyadicLeafSumEquiv L (Sum.inl (selectedIndex left u)) else
        dyadicLeafSumEquiv L (Sum.inr (selectedIndex right (u - left.total))))
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
        ((measurable_of_finite (fun i : DyadicNode L =>
          dyadicLeafSumEquiv L (Sum.inl i))).comp ihLeft)
        ((measurable_of_finite (fun i : DyadicNode L =>
          dyadicLeafSumEquiv L (Sum.inr i))).comp
          (ihRight.comp (measurable_id.sub measurable_const)))

private theorem rev_inl (i : DyadicNode L) :
    (dyadicLeafSumEquiv L (Sum.inl i)).rev =
      dyadicLeafSumEquiv L (Sum.inr i.rev) := by
  apply Fin.ext
  simp only [Fin.val_rev, dyadicLeafSumEquiv_inl_val, dyadicLeafSumEquiv_inr_val,
    pow_succ]
  omega

private theorem rev_inr (i : DyadicNode L) :
    (dyadicLeafSumEquiv L (Sum.inr i)).rev =
      dyadicLeafSumEquiv L (Sum.inl i.rev) := by
  apply Fin.ext
  simp only [Fin.val_rev, dyadicLeafSumEquiv_inl_val, dyadicLeafSumEquiv_inr_val,
    pow_succ]
  omega

private theorem selectedIndex_constant_reflect (L : ℕ) (c u : ℝ) :
    selectedIndex (DyadicMass.constantLeafMass L c) u =
      ((DyadicMass.constantLeafMass L c).selectedIndex
        ((DyadicMass.constantLeafMass L c).total - u)).rev := by
  induction L generalizing u with
  | zero =>
      rfl
  | succ L ih =>
      let q := DyadicMass.constantLeafMass L c
      change (if u < q.total then dyadicLeafSumEquiv L (Sum.inl (selectedIndex q u))
          else dyadicLeafSumEquiv L (Sum.inr (selectedIndex q (u - q.total)))) =
        (if q.total + q.total - u ≤ q.total then
          dyadicLeafSumEquiv L (Sum.inl (q.selectedIndex (q.total + q.total - u)))
        else dyadicLeafSumEquiv L
          (Sum.inr (q.selectedIndex (q.total + q.total - u - q.total)))).rev
      by_cases hu : u < q.total
      · have hnot : ¬q.total + q.total - u ≤ q.total := by linarith
        rw [if_pos hu, if_neg hnot, rev_inr, ih u]
        exact congrArg
          (fun v : ℝ => dyadicLeafSumEquiv L (Sum.inl (q.selectedIndex v).rev))
          (by ring)
      · have hle : q.total + q.total - u ≤ q.total := by linarith
        rw [if_neg hu, if_pos hle, rev_inl, ih (u - q.total)]
        exact congrArg
          (fun v : ℝ => dyadicLeafSumEquiv L (Sum.inr (q.selectedIndex v).rev))
          (by ring)

/-- The strict uniform-mass descent is the exact manuscript leaf locator. -/
theorem selectedIndex_uniform_eq_leaf (L : ℕ) (u : unitInterval) :
    selectedIndex (DyadicMass.uniformArrivalMass L) (u : ℝ) = leaf L u := by
  have h := selectedIndex_constant_reflect L (1 / ((2 ^ L : ℕ) : ℝ)) (u : ℝ)
  change selectedIndex (DyadicMass.uniformArrivalMass L) (u : ℝ) =
    ((DyadicMass.uniformArrivalMass L).selectedIndex
      ((DyadicMass.uniformArrivalMass L).total - (u : ℝ))).rev at h
  rw [(DyadicMass.uniformArrivalMass_isProbability L).total_eq_one] at h
  exact h

/-- Strict descent at a demand below total mass always reaches a positive-mass leaf. -/
theorem selectedIndex_leafMass_pos (q : DyadicMass L) (u : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u < q.total) :
    0 < q.leafMass (selectedIndex q u) := by
  induction q generalizing u with
  | leaf mass =>
      change u < mass at hu1
      change 0 < mass
      linarith
  | @branch L left right ihLeft ihRight =>
      change u < left.total + right.total at hu1
      simp only [selectedIndex]
      by_cases hleft : u < left.total
      · rw [if_pos hleft, DyadicMass.leafMass_left]
        exact ihLeft u hu0 hleft
      · rw [if_neg hleft, DyadicMass.leafMass_right]
        exact ihRight (u - left.total) (by linarith) (by linarith)

/-- The finite set where strict and nonstrict cumulative comparisons can differ. -/
def selectorCuts : {L : ℕ} → DyadicMass L → Finset ℝ
  | 0, .leaf _ => ∅
  | _ + 1, .branch left right =>
      insert left.total (selectorCuts left ∪
        (selectorCuts right).image (fun u => u + left.total))

theorem selectedIndex_eq_of_notMem_cuts
    (q : DyadicMass L) (u : ℝ) (hu : u ∉ selectorCuts q) :
    selectedIndex q u = q.selectedIndex u := by
  induction q generalizing u with
  | leaf mass => rfl
  | @branch L left right ihLeft ihRight =>
      simp only [selectorCuts, Finset.mem_insert, Finset.mem_union,
        not_or] at hu
      simp only [selectedIndex, DyadicMass.selectedIndex]
      by_cases hlt : u < left.total
      · rw [if_pos hlt, if_pos hlt.le, ihLeft u hu.2.1]
      · have hle : ¬u ≤ left.total := by
          intro h
          exact hu.1 (le_antisymm h (le_of_not_gt hlt))
        have hr : u - left.total ∉ selectorCuts right := by
          intro hmem
          apply hu.2.2
          exact Finset.mem_image.mpr ⟨u - left.total, hmem, by ring⟩
        rw [if_neg hlt, if_neg hle, ihRight _ hr]

/-- Tie choices differ on a finite, uniform-null set, for every fixed mass tree. -/
theorem selectedIndex_ae_eq (q : DyadicMass L) :
    selectedIndex q =ᵐ[DyadicMass.uniformDemand] q.selectedIndex := by
  let : NullSingletonClass DyadicMass.uniformDemand := by
    unfold DyadicMass.uniformDemand
    infer_instance
  have hcuts := (selectorCuts q).finite_toSet.countable.ae_notMem
    DyadicMass.uniformDemand
  filter_upwards [hcuts] with u hu
  exact selectedIndex_eq_of_notMem_cuts q u hu

theorem selectedIndex_ae_eq_volume (q : DyadicMass L) :
    (fun u : unitInterval => selectedIndex q (u : ℝ)) =ᵐ[volume]
      (fun u : unitInterval => q.selectedIndex (u : ℝ)) := by
  have h := selectedIndex_ae_eq q
  rw [← map_coe_volume] at h
  exact (ae_map_iff measurable_subtype_coe.aemeasurable
    (measurableSet_eq_fun (selectedIndex_measurable q) q.selectedIndex_measurable)).mp h

/-- The two cell assignments coincide almost surely for continuous coordinates. -/
theorem leaf_ae_eq_uniformArrivalLeaf (L : ℕ) :
    leaf L =ᵐ[volume]
      (fun u : unitInterval => DyadicMass.uniformArrivalLeaf L (u : ℝ)) := by
  filter_upwards [selectedIndex_ae_eq_volume (DyadicMass.uniformArrivalMass L)] with u hu
  rw [← selectedIndex_uniform_eq_leaf]
  exact hu

theorem map_selectedIndex_volume (q : DyadicMass L) (hq : q.IsProbability) :
    Measure.map (fun u : unitInterval => selectedIndex q (u : ℝ)) volume =
      (q.selectedIndexLaw hq).toMeasure := by
  rw [Measure.map_congr (selectedIndex_ae_eq_volume q)]
  exact ContinuousProcess.map_selectedIndex_volume q hq

private theorem map_rev_uniform (L : ℕ) :
    Measure.map (Fin.rev : DyadicNode L → DyadicNode L)
      (FiniteLaw.uniform : FiniteLaw (DyadicNode L)).toMeasure =
      (FiniteLaw.uniform : FiniteLaw (DyadicNode L)).toMeasure := by
  apply FiniteLaw.measure_ext_of_singletons
  intro i
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have hpre : (Fin.rev : DyadicNode L → DyadicNode L) ⁻¹' {i} = {i.rev} := by
    ext j
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro h
      simpa only [Fin.rev_rev] using congrArg Fin.rev h
    · intro h
      rw [h, Fin.rev_rev]
  rw [hpre, FiniteLaw.toMeasure_apply_singleton, FiniteLaw.toMeasure_apply_singleton]
  simp only [FiniteLaw.mass_uniform]

/-- Uniform continuous replenishments induce the uniform law on the half-open leaves. -/
theorem map_leaf_volume (L : ℕ) :
    Measure.map (leaf L) volume =
      (FiniteLaw.uniform : FiniteLaw (DyadicNode L)).toMeasure := by
  let f := fun u : unitInterval => DyadicMass.uniformArrivalLeaf L (u : ℝ)
  have hf : Measurable f :=
    (DyadicMass.uniformArrivalMass L).selectedIndex_measurable.comp measurable_subtype_coe
  calc
    Measure.map (leaf L) volume =
        Measure.map (Fin.rev : DyadicNode L → DyadicNode L)
          (Measure.map f (Measure.map unitInterval.symm volume)) := by
      rw [Measure.map_map hf unitInterval.measurable_symm,
        Measure.map_map (measurable_of_finite _) (hf.comp unitInterval.measurable_symm)]
      rfl
    _ = (FiniteLaw.uniform : FiniteLaw (DyadicNode L)).toMeasure := by
      rw [unitInterval.measurePreserving_symm.map_eq]
      change Measure.map Fin.rev
        (Measure.map (fun u : unitInterval => DyadicMass.uniformArrivalLeaf L (u : ℝ)) volume) = _
      rw [ContinuousProcess.map_uniformArrivalLeaf_volume, map_rev_uniform]

/-- The actual coordinates certified with the manuscript's leaf assignment. -/
def configuration (L : ℕ) (s : SpatialState m) : SupplyConfiguration L m where
  location j := s j
  leaf j := leaf L (s j)
  location_mem_unit j := (s j).property
  location_mem_cell j := leaf_mem_dyadicCell L (s j)

@[simp] theorem configuration_location (L : ℕ) (s : SpatialState m) (j : Fin m) :
    (configuration L s).location j = s j := rfl

@[simp] theorem configuration_leaf (L : ℕ) (s : SpatialState m) (j : Fin m) :
    (configuration L s).leaf j = leaf L (s j) := rfl

@[simp] theorem configuration_countState (L : ℕ) (s : SpatialState m) (i : DyadicNode L) :
    (configuration L s).countState.val i = count L s i := rfl

def leaves (L : ℕ) (s : SpatialState m) : DyadicAssignment L m :=
  fun j => leaf L (s j)

theorem leaves_measurable (L : ℕ) :
    Measurable (leaves L : SpatialState m → DyadicAssignment L m) := by
  exact measurable_pi_lambda _ fun j =>
    (leaf_measurable L).comp (measurable_pi_apply j)

theorem configuration_countState_eq_assignmentState (L : ℕ) (s : SpatialState m) :
    (configuration L s).countState = assignmentState (leaves L s) := by
  apply InventoryState.ext
  intro i
  rfl

theorem countState_measurable (L : ℕ) :
    Measurable (fun s : SpatialState m => (configuration L s).countState) := by
  simp only [configuration_countState_eq_assignmentState]
  exact (measurable_of_finite assignmentState).comp (leaves_measurable L)

/-- Iid spatial supplies have a uniform vector of half-open leaf labels. -/
theorem map_leaves_initialSpatialLaw (L m : ℕ) :
    Measure.map (leaves L) (initialSpatialLaw m) =
      (FiniteLaw.uniform : FiniteLaw (DyadicAssignment L m)).toMeasure := by
  change Measure.map
      (fun s : SpatialState m => fun j => leaf L (s j))
      (Measure.pi fun _ : Fin m => (volume : Measure unitInterval)) = _
  rw [Measure.pi_map_pi fun _ => (leaf_measurable L).aemeasurable]
  simp_rw [map_leaf_volume]
  apply FiniteLaw.measure_ext_of_singletons
  intro assignment
  rw [Measure.pi_singleton, FiniteLaw.toMeasure_apply_singleton]
  simp only [FiniteLaw.mass_uniform]
  rw [Fintype.card_fun]
  simp only [FiniteLaw.toMeasure_apply_singleton, FiniteLaw.mass_uniform,
    Finset.prod_const, Finset.card_univ]
  rw [← ENNReal.ofReal_pow (by positivity :
    0 ≤ (1 / Fintype.card (DyadicNode L) : ℝ))]
  congr 1
  simp only [Fintype.card_fin]
  push_cast
  exact one_div_pow _ _

/-- Iid spatial supplies have exactly the existing refreshed finite count law. -/
theorem map_countState_initialSpatialLaw (L m : ℕ) :
    Measure.map (fun s : SpatialState m => (configuration L s).countState)
      (initialSpatialLaw m) = (refreshedLaw L m).toMeasure := by
  have hcount : (fun s : SpatialState m => (configuration L s).countState) =
      assignmentState ∘ leaves L := by
    funext s
    exact configuration_countState_eq_assignmentState L s
  rw [hcount, ← Measure.map_map (measurable_of_finite assignmentState)
    (leaves_measurable L), map_leaves_initialSpatialLaw]
  simpa [refreshedLaw] using
    (FiniteLaw.toMeasure_map
      (FiniteLaw.uniform : FiniteLaw (DyadicAssignment L m))
      assignmentState (measurable_of_finite assignmentState))

end

end TightBound.RightBoundary
