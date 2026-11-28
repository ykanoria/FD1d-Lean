import TightBound.InitialProcess
import TightBound.CostBounds
import TightBound.ProbabilityBounds
import TightBound.Arithmetic

open FD1D MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace TightBound.ImplementationTrajectory

noncomputable section

open TightBound.ContinuousProcess

variable {α : Type*} [MeasurableSpace α]

/-- A physical inventory transition driven by the current independent demand
and replenishment. The cost is an actual bounded matching-distance observable. -/
structure Model (α : Type*) [MeasurableSpace α] where
  step : α × Noise → α
  measurable_step : Measurable step
  cost : α × Noise → ℝ
  measurable_cost : Measurable cost
  cost_nonneg : ∀ p, 0 ≤ cost p
  cost_le_one : ∀ p, cost p ≤ 1

namespace Model

variable (D : Model α)

def spatialKernel : Kernel α α :=
  (Kernel.id ×ₖ Kernel.const α noiseLaw).map D.step

instance spatialKernel_isMarkovKernel : IsMarkovKernel D.spatialKernel := by
  exact Kernel.IsMarkovKernel.map _ D.measurable_step

theorem spatialKernel_apply (s : α) :
    D.spatialKernel s = Measure.map (fun z => D.step (s,z)) noiseLaw := by
  rw [spatialKernel, Kernel.map_apply _ D.measurable_step,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map D.measurable_step measurable_prodMk_left]
  rfl

def spatialLaw (μ₀ : Measure α) (t : ℕ) : Measure α :=
  TrajectoryBridge.iterateLaw D.spatialKernel μ₀ t

instance spatialLaw_isProbabilityMeasure
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (t : ℕ) :
    IsProbabilityMeasure (D.spatialLaw μ₀ t) := by
  induction t with
  | zero => exact inferInstanceAs (IsProbabilityMeasure μ₀)
  | succ t ih =>
    change IsProbabilityMeasure (D.spatialKernel ∘ₘ D.spatialLaw μ₀ t)
    infer_instance

abbrev ProcessState (α : Type*) := α × Noise

def advance (p : ProcessState α × Noise) : ProcessState α :=
  (D.step p.1, p.2)

theorem measurable_advance : Measurable D.advance :=
  (D.measurable_step.comp measurable_fst).prodMk measurable_snd

def processKernel : Kernel (ProcessState α) (ProcessState α) :=
  (Kernel.id ×ₖ Kernel.const (ProcessState α) noiseLaw).map D.advance

instance processKernel_isMarkovKernel : IsMarkovKernel D.processKernel :=
  Kernel.IsMarkovKernel.map _ D.measurable_advance

theorem spatialKernel_comp (μ : Measure α) [SFinite μ] :
    D.spatialKernel ∘ₘ μ = Measure.map D.step (μ.prod noiseLaw) := by
  rw [spatialKernel, ← Measure.map_comp μ
    (Kernel.id ×ₖ Kernel.const α noiseLaw) D.measurable_step,
    ← Measure.compProd_eq_comp_prod, Measure.compProd_const]

theorem processKernel_comp_product (μ : Measure α) [SFinite μ] :
    D.processKernel ∘ₘ (μ.prod noiseLaw) =
      (D.spatialKernel ∘ₘ μ).prod noiseLaw := by
  rw [processKernel, ← Measure.map_comp (μ.prod noiseLaw)
    (Kernel.id ×ₖ Kernel.const (ProcessState α) noiseLaw) D.measurable_advance,
    ← Measure.compProd_eq_comp_prod, Measure.compProd_const]
  change Measure.map (Prod.map D.step id) ((μ.prod noiseLaw).prod noiseLaw) = _
  rw [← Measure.map_prod_map (μ.prod noiseLaw) noiseLaw D.measurable_step
    measurable_id, Measure.map_id, ← D.spatialKernel_comp]

def processLaw (μ₀ : Measure α) (t : ℕ) : Measure (ProcessState α) :=
  TrajectoryBridge.iterateLaw D.processKernel (μ₀.prod noiseLaw) t

theorem processLaw_eq_product (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (t : ℕ) :
    D.processLaw μ₀ t = (D.spatialLaw μ₀ t).prod noiseLaw := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change D.processKernel ∘ₘ D.processLaw μ₀ t =
      (D.spatialKernel ∘ₘ D.spatialLaw μ₀ t).prod noiseLaw
    rw [ih, D.processKernel_comp_product]

def trajectoryLaw (μ₀ : Measure α) [IsProbabilityMeasure μ₀] :
    Measure (ℕ → ProcessState α) :=
  TrajectoryBridge.trajectoryLaw (μ₀.prod noiseLaw) D.processKernel

instance trajectoryLaw_isProbabilityMeasure
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] :
    IsProbabilityMeasure (D.trajectoryLaw μ₀) := by
  unfold trajectoryLaw TrajectoryBridge.trajectoryLaw
  infer_instance

theorem trajectoryLaw_marginal
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (t : ℕ) :
    Measure.map (fun path : ℕ → ProcessState α => path t)
      (D.trajectoryLaw μ₀) = (D.spatialLaw μ₀ t).prod noiseLaw := by
  rw [← D.processLaw_eq_product]
  exact TrajectoryBridge.trajectoryLaw_marginal
    (μ₀.prod noiseLaw) D.processKernel t

theorem cost_integrable (μ : Measure (ProcessState α)) [IsFiniteMeasure μ] :
    Integrable D.cost μ := by
  apply Integrable.of_bound D.measurable_cost.aestronglyMeasurable 1
  filter_upwards with p
  simpa [Real.norm_eq_abs, abs_of_nonneg (D.cost_nonneg p)] using D.cost_le_one p

theorem squaredCost_integrable (μ : Measure (ProcessState α)) [IsFiniteMeasure μ] :
    Integrable (fun p => D.cost p ^ 2) μ := by
  apply Integrable.of_bound (D.measurable_cost.pow_const 2).aestronglyMeasurable 1
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [D.cost_nonneg p, D.cost_le_one p]

def expectedSquaredCost (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (t : ℕ) : ℝ :=
  ∫ path, D.cost (path t) ^ 2 ∂D.trajectoryLaw μ₀

theorem expectedSquaredCost_nonneg
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (t : ℕ) :
    0 ≤ D.expectedSquaredCost μ₀ t :=
  integral_nonneg fun _ => sq_nonneg _

theorem expectedSquaredCost_eq_spatial
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (t : ℕ) :
    D.expectedSquaredCost μ₀ t =
      ∫ s, (∫ z, D.cost (s, z) ^ 2 ∂noiseLaw) ∂D.spatialLaw μ₀ t := by
  unfold expectedSquaredCost
  rw [← integral_map (μ := D.trajectoryLaw μ₀)
    (φ := fun path : ℕ → ProcessState α => path t)
    (f := fun p : ProcessState α => D.cost p ^ 2)
    (measurable_pi_apply t).aemeasurable
    (D.measurable_cost.pow_const 2).aestronglyMeasurable,
    D.trajectoryLaw_marginal]
  exact integral_prod _ (D.squaredCost_integrable _)

variable {β : Type*} [Fintype β] [MeasurableSpace β]
  [MeasurableSingletonClass β] [DecidableEq β]

theorem spatialKernel_map_of_rows
    (count : α → β) (hcount : Measurable count) (K : FiniteKernel β)
    (hrow : ∀ s, Measure.map count
      (Measure.map (fun z => D.step (s,z)) noiseLaw) = K.toKernel (count s)) :
    D.spatialKernel.map count = K.toKernel.comap count hcount := by
  apply Kernel.ext
  intro s
  rw [Kernel.map_apply _ hcount, D.spatialKernel_apply]
  exact hrow s

theorem map_spatialLaw
    (count : α → β) (hcount : Measurable count)
    (K : FiniteKernel β)
    (hK : D.spatialKernel.map count = K.toKernel.comap count hcount)
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (ν₀ : FiniteLaw β) (hμ₀ : Measure.map count μ₀ = ν₀.toMeasure) (t : ℕ) :
    Measure.map count (D.spatialLaw μ₀ t) = (K.iterate t ν₀).toMeasure := by
  induction t with
  | zero => exact hμ₀
  | succ t ih =>
    change Measure.map count (D.spatialKernel ∘ₘ D.spatialLaw μ₀ t) = _
    rw [Measure.map_comp _ _ hcount, hK,
      ← Kernel.comp_deterministic_eq_comap _ hcount, ← Measure.comp_assoc,
      Measure.deterministic_comp_eq_map hcount, ih, FiniteKernel.toMeasure_step]
    rfl

theorem trajectoryLaw_count_marginal
    (count : α → β) (hcount : Measurable count)
    (K : FiniteKernel β)
    (hK : D.spatialKernel.map count = K.toKernel.comap count hcount)
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (ν₀ : FiniteLaw β) (hμ₀ : Measure.map count μ₀ = ν₀.toMeasure) (t : ℕ) :
    Measure.map (fun path : ℕ → ProcessState α => count (path t).1)
      (D.trajectoryLaw μ₀) = (K.iterate t ν₀).toMeasure := by
  have heq :
      Measure.map (fun path : ℕ → ProcessState α => count (path t).1)
        (D.trajectoryLaw μ₀) =
      Measure.map count (Measure.map Prod.fst
        (Measure.map (fun path : ℕ → ProcessState α => path t)
          (D.trajectoryLaw μ₀))) := by
    rw [Measure.map_map hcount measurable_fst,
      Measure.map_map (hcount.comp measurable_fst) (measurable_pi_apply t)]
    rfl
  rw [heq, D.trajectoryLaw_marginal, Measure.map_fst_prod, measure_univ, one_smul]
  exact D.map_spatialLaw count hcount K hK μ₀ ν₀ hμ₀ t

theorem expectedSquaredCost_le_envelope
    (count : α → β) (hcount : Measurable count)
    (K : FiniteKernel β)
    (hK : D.spatialKernel.map count = K.toKernel.comap count hcount)
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (ν₀ : FiniteLaw β) (hμ₀ : Measure.map count μ₀ = ν₀.toMeasure)
    (F : β → ℝ)
    (hF : ∀ s, (∫ z, D.cost (s, z) ^ 2 ∂noiseLaw) ≤ F (count s)) (t : ℕ) :
    D.expectedSquaredCost μ₀ t ≤ (K.iterate t ν₀).expect F := by
  rw [D.expectedSquaredCost_eq_spatial]
  apply FiniteLaw.integral_le_expect_of_map_eq (D.spatialLaw μ₀ t)
    (K.iterate t ν₀) count _ F hcount.aemeasurable
    (D.squaredCost_integrable ((D.spatialLaw μ₀ t).prod noiseLaw)).integral_prod_left
  · filter_upwards with s
    exact hF s
  · exact D.map_spatialLaw count hcount K hK μ₀ ν₀ hμ₀ t

end Model

end

end TightBound.ImplementationTrajectory
