import TightBound.ImplementationMeasurable

open FD1D MeasureTheory ProbabilityTheory Set

noncomputable section

namespace TightBound.Implementation.CertifiedState

open ContinuousProcess

variable {L m : ℕ}

/-- The actual stored list head is the representative of the deletion leaf.
The strict and non-strict mass selectors differ only on null demand cuts. -/
theorem selected_label_ae (a : ℝ) (hm : 0 < m) (fallback : Fin m)
    (s : CertifiedState L m) :
    (fun u : unitInterval => (Implementation.selected a s.raw fallback (u : ℝ)).value)
      =ᵐ[volume] (fun u : unitInterval =>
        s.head fallback ((Dynamics.stateDyadicMass a s.count).selectedIndex (u : ℝ))) := by
  filter_upwards [effectiveDemand_ae_volume,
    RightBoundary.selectedIndex_ae_eq_volume (Dynamics.stateDyadicMass a s.count)]
      with u hu hsel
  simp only [Implementation.selected, CountTree.peek_value, raw]
  rw [CountTree.select_value, s.massTree_eq a hm, hu, hsel]
  rfl

/-- Conditional squared cost of the same charged, strict-descent/list-head
implementation has the finite-state envelope used in the energy analysis. -/
theorem noise_squaredCost_le_stateEnvelope
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m)
    (s : CertifiedState L m) :
    (∫ z : Noise, (model a ha hm fallback).cost (s, z) ^ 2 ∂noiseLaw) ≤
      Transport.stateSquaredCostEnvelope a s.count := by
  let q := Dynamics.stateDyadicMass a s.count
  let f : ℝ → ℝ := fun u =>
    (s.configuration.location (s.head fallback (q.selectedIndex u)) - u)^2
  have hf : Measurable f :=
    (((measurable_of_finite (fun i : DyadicNode L =>
      s.configuration.location (s.head fallback i))).comp
        q.selectedIndex_measurable).sub measurable_id).pow_const 2
  have hreal : (∫ u : ℝ, f u ∂DyadicMass.uniformDemand) =
      ∫ u : unitInterval, f (u : ℝ) ∂volume := by
    rw [← map_coe_volume]
    exact integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable
  have hlabel := selected_label_ae a hm fallback s
  have hlabelNoise : ∀ᵐ z : Noise ∂noiseLaw,
      (Implementation.selected a s.raw fallback (z.1 : ℝ)).value =
        s.head fallback (q.selectedIndex (z.1 : ℝ)) :=
    Measure.quasiMeasurePreserving_fst.ae hlabel
  have hcost : (fun z : Noise => (model a ha hm fallback).cost (s, z)^2)
      =ᵐ[noiseLaw] (fun z : Noise => f (z.1 : ℝ)) := by
    filter_upwards [hlabelNoise] with z hz
    simp only [model, actualCost, Implementation.cost, sq_abs]
    rw [hz]
    rfl
  calc
    _ = ∫ z : Noise, f (z.1 : ℝ) ∂noiseLaw := integral_congr_ae hcost
    _ = ∫ u : unitInterval, f (u : ℝ) ∂volume := by
      simpa [noiseLaw, Measure.real] using
        (integral_fun_fst (μ := (volume : Measure unitInterval))
          (ν := (volume : Measure unitInterval)) (fun u : unitInterval => f (u : ℝ)))
    _ = ∫ u : ℝ, f u ∂DyadicMass.uniformDemand := hreal.symm
    _ ≤ _ := representative_squaredCost_le_stateEnvelope a ha hm
      s.configuration (s.head fallback) (s.head_valid fallback) fallback

end TightBound.Implementation.CertifiedState
