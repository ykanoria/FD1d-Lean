import TightBound.ImplementationMeasurable

open FD1D MeasureTheory ProbabilityTheory Set

namespace TightBound.Implementation.CertifiedState

noncomputable section

open TightBound.ContinuousProcess

variable {L m : ℕ}

theorem departure_ae_eq (s : CertifiedState L m) (a : ℝ) (hm : 0 < m) :
    (fun u : unitInterval => s.departure a u) =ᵐ[volume]
      (fun u : unitInterval => (Dynamics.stateDyadicMass a s.count).selectedIndex (u:ℝ)) := by
  have hn := (Set.countable_singleton (1 : unitInterval)).ae_notMem
    (volume : Measure unitInterval)
  have he := RightBoundary.selectedIndex_ae_eq_volume
    (Dynamics.stateDyadicMass a s.count)
  filter_upwards [hn, he] with u hu he
  have hne : (u:ℝ) ≠ 1 := by
    intro h
    apply hu
    exact Set.mem_singleton_iff.mpr (Subtype.ext h)
  have hlt : (u:ℝ) < 1 := lt_of_le_of_ne u.property.2 hne
  simpa only [departure, CountTree.select_value, s.massTree_eq a hm,
    effectiveDemand, if_pos hlt] using he

theorem map_departure_volume (s : CertifiedState L m)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    Measure.map (s.departure a) volume =
      ((Dynamics.stateDyadicMass a s.count).selectedIndexLaw
        (Dynamics.stateDyadicMass_isProbability a ha hm s.count)).toMeasure := by
  rw [Measure.map_congr (s.departure_ae_eq a hm)]
  exact ContinuousProcess.map_selectedIndex_volume _ _

theorem map_count_step (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (s : CertifiedState L m) :
    Measure.map count
      (Measure.map (fun z => step a ha hm fallback (s,z)) noiseLaw) =
        (Dynamics.kernel a ha hm).toKernel s.count := by
  have hs : Measurable (fun z => step a ha hm fallback (s,z)) :=
    (measurable_step a ha hm fallback).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_map measurable_count hs]
  let pairMap : Noise → DyadicNode L × DyadicNode L :=
    fun z => (s.departure a z.1, RightBoundary.leaf L z.2)
  let moveMap : DyadicNode L × DyadicNode L → InventoryState (DyadicNode L) m :=
    fun p => InventoryState.move s.count p.1 p.2
  have hd : Measurable (s.departure a) :=
    (measurable_departure a).comp (measurable_const.prodMk measurable_id)
  have hp : Measurable pairMap :=
    (hd.comp measurable_fst).prodMk ((RightBoundary.leaf_measurable L).comp measurable_snd)
  have hmove : Measurable moveMap := measurable_of_finite _
  have heq : count ∘ (fun z => step a ha hm fallback (s,z)) = moveMap ∘ pairMap := by
    funext z
    exact step_count a ha hm fallback (s,z)
  rw [heq, ← Measure.map_map hmove hp]
  have hpair : Measure.map pairMap noiseLaw =
      (configuredLeafPairLaw a ha hm s.configuration).toMeasure := by
    rw [configuredLeafPairLaw, FiniteLaw.toMeasure_product, noiseLaw]
    change Measure.map pairMap (volume.prod volume) =
      ((Dynamics.stateDyadicMass a s.count).selectedIndexLaw
        (Dynamics.stateDyadicMass_isProbability a ha hm s.count)).toMeasure.prod
          FiniteLaw.uniform.toMeasure
    rw [← s.map_departure_volume a ha hm, ← RightBoundary.map_leaf_volume L]
    exact (Measure.map_prod_map volume volume hd (RightBoundary.leaf_measurable L)).symm
  rw [hpair, FiniteLaw.toMeasure_map _ moveMap hmove]
  rw [show (configuredLeafPairLaw a ha hm s.configuration).map moveMap =
      (Dynamics.kernel a ha hm).rowLaw s.count from
    configuredLeafPairLaw_map_move a ha hm s.configuration]
  rfl

theorem model_kernel_count (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) :
    (model (L := L) a ha hm fallback).spatialKernel.map count =
      (Dynamics.kernel a ha hm).toKernel.comap count measurable_count := by
  apply ImplementationTrajectory.Model.spatialKernel_map_of_rows
  intro s
  exact map_count_step a ha hm fallback s

end

end TightBound.Implementation.CertifiedState
