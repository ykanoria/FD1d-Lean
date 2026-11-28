import TightBound.ImplementationState
import TightBound.BoundaryImplementation

open FD1D MeasureTheory ProbabilityTheory Set

namespace TightBound.Implementation

noncomputable section

open ContinuousProcess

variable {L m : ℕ}

theorem effectiveDemand_measurable : Measurable effectiveDemand := by
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_id measurable_const

theorem effectiveDemand_ae_eq_volume :
    (fun u : unitInterval => effectiveDemand (u : ℝ)) =ᵐ[volume]
      (fun u : unitInterval => (u : ℝ)) := by
  filter_upwards [(volume : Measure unitInterval).ae_ne 1] with u hu
  have hne : (u : ℝ) ≠ 1 := fun h => hu (Subtype.ext h)
  have hlt : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 hne
  exact if_pos hlt

namespace CertifiedState

theorem measurable_initialState (L : ℕ) :
    Measurable (initialState L : SpatialState m → CertifiedState L m) := by
  apply Measurable.subtype_mk
  have htree :
      Measurable (fun labels : Fin m → DyadicNode L =>
        CountTree.ofLists L
          (fun i => (List.finRange m).reverse.filter (fun j => labels j = i))) :=
    measurable_of_finite _
  exact (htree.comp (RightBoundary.leaves_measurable L)).prodMk
    (measurable_id.prodMk (RightBoundary.leaves_measurable L))

private theorem measurable_treeSelected (a : ℝ) :
    Measurable (fun p : CountTree (Fin m) L × unitInterval =>
      (p.1.select a 1 1 (effectiveDemand (p.2 : ℝ))).value) := by
  apply measurable_from_prod_countable_right
  intro t
  simp only [CountTree.select_value]
  exact (RightBoundary.selectedIndex_measurable (t.massTree a 1 1)).comp
    (effectiveDemand_measurable.comp measurable_subtype_coe)

theorem measurable_departure (a : ℝ) :
    Measurable (fun p : CertifiedState L m × unitInterval =>
      (p.1.val.1.select a 1 1 (effectiveDemand (p.2 : ℝ))).value) :=
  (measurable_treeSelected a).comp
    ((measurable_tree.comp measurable_fst).prodMk measurable_snd)

theorem measurable_selected (a : ℝ) (fallback : Fin m) :
    Measurable (fun p : CertifiedState L m × unitInterval =>
      (Implementation.selected a p.1.raw fallback (p.2 : ℝ)).value) := by
  have hhead : Measurable
      (fun p : CountTree (Fin m) L × DyadicNode L =>
        (p.1.itemsAt p.2).head?.getD fallback) :=
    measurable_of_countable _
  convert hhead.comp
    ((measurable_tree.comp measurable_fst).prodMk (measurable_departure a)) using 1
  funext p
  simp [Implementation.selected, raw, CountTree.peek_value]

/-- Variable-coordinate updates are measurable, including their selected index. -/
private theorem measurable_update_variable
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (f : β → Fin m → γ) (j : β → Fin m) (v : β → γ)
    (hf : Measurable f) (hj : Measurable j) (hv : Measurable v) :
    Measurable (fun x => Function.update (f x) (j x) (v x)) := by
  apply measurable_pi_lambda
  intro k
  have hset : MeasurableSet {x | k = j x} :=
    measurableSet_eq_fun measurable_const hj
  simp_rw [Function.update_apply]
  apply Measurable.ite hset hv
  exact (measurable_pi_apply k).comp hf

/-- Moving a valid list head is measurable in state, both leaf indices, and replenishment. -/
theorem measurable_replaceHead
    {β : Type*} [MeasurableSpace β]
    (s : β → CertifiedState L m) (d b : β → DyadicNode L)
    (v : β → unitInterval) (fallback : Fin m)
    (hs : Measurable s) (hd : Measurable d) (hb : Measurable b) (hv : Measurable v)
    (hoccupied : ∀ x, ∃ j, (s x).configuration.leaf j = d x)
    (hcell : ∀ x, (v x : ℝ) ∈ RightBoundary.cell (b x)) :
    Measurable (fun x => (s x).replaceHead fallback (d x) (b x) (v x)
      (hoccupied x) (hcell x)) := by
  have ht : Measurable (fun x => (s x).val.1) := measurable_tree.comp hs
  have hh : Measurable (fun x => (s x).head fallback (d x)) :=
    (measurable_of_countable
      (fun p : CountTree (Fin m) L × DyadicNode L =>
        (p.1.itemsAt p.2).head?.getD fallback)).comp (ht.prodMk hd)
  have htree : Measurable (fun x =>
      (((s x).val.1.popAt (d x)).value.pushAt ((s x).head fallback (d x)) (b x)).value) :=
    (measurable_of_countable
      (fun p : CountTree (Fin m) L × DyadicNode L × Fin m × DyadicNode L =>
        ((p.1.popAt p.2.1).value.pushAt p.2.2.1 p.2.2.2).value)).comp
      (ht.prodMk (hd.prodMk (hh.prodMk hb)))
  have hlocations := measurable_update_variable
    (fun x => (s x).val.2.1) (fun x => (s x).head fallback (d x)) v
    (measurable_locations.comp hs) hh hv
  have hleaves := measurable_update_variable
    (fun x => (s x).val.2.2) (fun x => (s x).head fallback (d x)) b
    (measurable_leaves.comp hs) hh hb
  apply Measurable.subtype_mk
  exact htree.prodMk (hlocations.prodMk hleaves)

theorem measurable_step (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m) :
    Measurable (step (L := L) a ha hm fallback) := by
  unfold step
  apply measurable_replaceHead
  · exact measurable_fst
  · exact (measurable_departure a).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  · simpa only [arrival_value, Function.comp_def] using
      (RightBoundary.leaf_measurable L).comp (measurable_snd.comp measurable_snd)
  · exact measurable_snd.comp measurable_snd

/-- The implementation's actual distance to the selected list head. -/
def actualCost (a : ℝ) (fallback : Fin m)
    (p : CertifiedState L m × Noise) : ℝ :=
  Implementation.cost a p.1.raw fallback (p.2.1 : ℝ)

theorem measurable_actualCost (a : ℝ) (fallback : Fin m) :
    Measurable (actualCost (L := L) a fallback) := by
  have hlabel : Measurable (fun p : CertifiedState L m × Noise =>
      (Implementation.selected a p.1.raw fallback (p.2.1 : ℝ)).value) :=
    (measurable_selected a fallback).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have heval : Measurable
      (fun p : (Fin m) × SpatialState m => (p.2 p.1 : ℝ)) := by
    apply measurable_from_prod_countable_right
    intro j
    exact measurable_subtype_coe.comp (measurable_pi_apply j)
  exact ((heval.comp (hlabel.prodMk
    (measurable_locations.comp measurable_fst))).sub
      (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))).abs

theorem actualCost_nonneg (a : ℝ) (fallback : Fin m)
    (p : CertifiedState L m × Noise) : 0 ≤ actualCost a fallback p :=
  abs_nonneg _

theorem actualCost_le_one (a : ℝ) (fallback : Fin m)
    (p : CertifiedState L m × Noise) : actualCost a fallback p ≤ 1 := by
  let j := (Implementation.selected a p.1.raw fallback (p.2.1 : ℝ)).value
  change |(p.1.val.2.1 j : ℝ) - (p.2.1 : ℝ)| ≤ 1
  have hx := (p.1.val.2.1 j).property
  have hu := p.2.1.property
  apply abs_le.mpr
  constructor <;> linarith [hx.1, hx.2, hu.1, hu.2]

/-- The exact charged tree/list implementation as a measurable physical matching model. -/
def model (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m) :
    ImplementationTrajectory.Model (CertifiedState L m) where
  step := step a ha hm fallback
  measurable_step := measurable_step a ha hm fallback
  cost := actualCost a fallback
  measurable_cost := measurable_actualCost a fallback
  cost_nonneg := actualCost_nonneg a fallback
  cost_le_one := actualCost_le_one a fallback

/-- The refreshed implementation starts with the actual iid supply array. -/
def initialLaw (L m : ℕ) : Measure (CertifiedState L m) :=
  Measure.map (initialState L) (initialSpatialLaw m)

instance initialLaw_isProbabilityMeasure (L m : ℕ) :
    IsProbabilityMeasure (initialLaw L m) :=
  Measure.isProbabilityMeasure_map (measurable_initialState L).aemeasurable

theorem map_count_initialLaw (L m : ℕ) :
    Measure.map count (initialLaw L m) = (refreshedLaw L m).toMeasure := by
  rw [initialLaw, Measure.map_map measurable_count (measurable_initialState L)]
  change Measure.map (fun s : SpatialState m => (RightBoundary.configuration L s).countState)
    (initialSpatialLaw m) = _
  exact RightBoundary.map_countState_initialSpatialLaw L m

end CertifiedState

end

end TightBound.Implementation
