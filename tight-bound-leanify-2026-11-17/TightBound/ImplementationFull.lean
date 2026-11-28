import TightBound.ImplementationBounds

open FD1D MeasureTheory
open scoped BigOperators

namespace TightBound.ImplementationTrajectory.Model

noncomputable section

open TightBound.ContinuousProcess

variable {α : Type*} [MeasurableSpace α] (D : Model α)
  (μ₀ : Measure α) [IsProbabilityMeasure μ₀]

abbrev FullPath (α : Type*) (m : ℕ) :=
  SpatialState m × (ℕ → ProcessState α)

def fullLaw (m : ℕ) : Measure (FullPath α m) :=
  (initialSpatialLaw m).prod (D.trajectoryLaw μ₀)

instance fullLaw_isProbabilityMeasure (m : ℕ) :
    IsProbabilityMeasure (D.fullLaw μ₀ m) := by
  unfold fullLaw
  infer_instance

def initialCost {m : ℕ} (s₀ d : SpatialState m) : ℝ :=
  ∑ j, |(d j:ℝ) - (s₀ j:ℝ)|

def initialSquaredCost {m : ℕ} (s₀ d : SpatialState m) : ℝ :=
  ∑ j, |(d j:ℝ) - (s₀ j:ℝ)|^2

theorem initialCost_nonneg {m : ℕ} (s₀ d : SpatialState m) :
    0 ≤ initialCost s₀ d := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem initialSquaredCost_nonneg {m : ℕ} (s₀ d : SpatialState m) :
    0 ≤ initialSquaredCost s₀ d := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem initialDistance_le_one {m : ℕ} (s₀ d : SpatialState m) (j : Fin m) :
    |(d j:ℝ) - (s₀ j:ℝ)| ≤ 1 :=
  abs_le.mpr ⟨by linarith [(d j).property.1, (s₀ j).property.2],
    by linarith [(d j).property.2, (s₀ j).property.1]⟩

theorem initialCost_le_card {m : ℕ} (s₀ d : SpatialState m) :
    initialCost s₀ d ≤ m := by
  simpa [initialCost] using
    (Finset.sum_le_sum (s := Finset.univ) fun j _ => initialDistance_le_one s₀ d j)

theorem initialSquaredCost_le_card {m : ℕ} (s₀ d : SpatialState m) :
    initialSquaredCost s₀ d ≤ m := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => show |(d j:ℝ) - (s₀ j:ℝ)|^2 ≤ 1 by
      nlinarith [initialDistance_le_one s₀ d j, abs_nonneg ((d j:ℝ)-(s₀ j:ℝ))])
  simpa [initialSquaredCost] using hs

def averageDistance {m : ℕ} (s₀ : SpatialState m) (T : ℕ) (z : FullPath α m) : ℝ :=
  D.joinedAverage m T (initialCost s₀ z.1) z.2

def averageSquaredDistance {m : ℕ} (s₀ : SpatialState m)
    (T : ℕ) (z : FullPath α m) : ℝ :=
  D.joinedSquared m T (initialSquaredCost s₀ z.1) z.2

def rmsDistance {m : ℕ} (s₀ : SpatialState m) (T : ℕ) (z : FullPath α m) : ℝ :=
  Real.sqrt (D.averageSquaredDistance s₀ T z)

theorem averageDistance_measurable {m : ℕ} (s₀ : SpatialState m) (T : ℕ) :
    Measurable (D.averageDistance s₀ T) := by
  unfold averageDistance joinedAverage initialCost
  apply Measurable.div_const
  apply Measurable.add
  · exact Finset.measurable_sum _ fun j _ =>
      ((((measurable_pi_apply j).comp measurable_fst).subtype_val).sub measurable_const).abs
  · exact Finset.measurable_sum _ fun t _ =>
      D.measurable_cost.comp ((measurable_pi_apply t).comp measurable_snd)

theorem averageSquaredDistance_measurable {m : ℕ} (s₀ : SpatialState m) (T : ℕ) :
    Measurable (D.averageSquaredDistance s₀ T) := by
  unfold averageSquaredDistance joinedSquared initialSquaredCost
  apply Measurable.div_const
  apply Measurable.add
  · exact Finset.measurable_sum _ fun j _ =>
      (((((measurable_pi_apply j).comp measurable_fst).subtype_val).sub measurable_const).abs).pow_const 2
  · exact Finset.measurable_sum _ fun t _ =>
      (D.measurable_cost.comp ((measurable_pi_apply t).comp measurable_snd)).pow_const 2

theorem averageDistance_nonneg {m : ℕ} (s₀ : SpatialState m) (T : ℕ)
    (z : FullPath α m) : 0 ≤ D.averageDistance s₀ T z :=
  div_nonneg (add_nonneg (initialCost_nonneg s₀ z.1)
    (Finset.sum_nonneg fun t _ => D.cost_nonneg (z.2 t))) (by positivity)

theorem averageDistance_le_one {m T : ℕ} (s₀ : SpatialState m)
    (hT : m ≤ T) (hTp : 0 < T) (z : FullPath α m) :
    D.averageDistance s₀ T z ≤ 1 := by
  apply (div_le_one (show (0:ℝ) < T by exact_mod_cast hTp)).mpr
  have hi := initialCost_le_card s₀ z.1
  have hs := Finset.sum_le_sum (s := Finset.range (T-m))
    (fun t _ => D.cost_le_one (z.2 t))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
  have he : (m:ℝ) + ((T-m:ℕ):ℝ) = T := by exact_mod_cast Nat.add_sub_of_le hT
  linarith

theorem averageSquaredDistance_nonneg {m : ℕ} (s₀ : SpatialState m) (T : ℕ)
    (z : FullPath α m) : 0 ≤ D.averageSquaredDistance s₀ T z :=
  D.joinedSquared_nonneg m T (initialSquaredCost_nonneg s₀ z.1) z.2

theorem averageSquaredDistance_le_one {m T : ℕ} (s₀ : SpatialState m)
    (hT : m ≤ T) (hTp : 0 < T) (z : FullPath α m) :
    D.averageSquaredDistance s₀ T z ≤ 1 :=
  D.joinedSquared_le_one hT hTp (initialSquaredCost_le_card s₀ z.1) z.2

theorem averageDistance_integrable {m T : ℕ} (s₀ : SpatialState m)
    (hT : m ≤ T) (hTp : 0 < T) :
    Integrable (D.averageDistance s₀ T) (D.fullLaw μ₀ m) := by
  apply Integrable.of_bound (D.averageDistance_measurable s₀ T).aestronglyMeasurable 1
  filter_upwards with z
  simpa only [Real.norm_eq_abs, abs_of_nonneg (D.averageDistance_nonneg s₀ T z)]
    using D.averageDistance_le_one s₀ hT hTp z

theorem rmsDistance_integrable {m T : ℕ} (s₀ : SpatialState m)
    (hT : m ≤ T) (hTp : 0 < T) :
    Integrable (D.rmsDistance s₀ T) (D.fullLaw μ₀ m) := by
  apply Integrable.of_bound (D.averageSquaredDistance_measurable s₀ T).sqrt.aestronglyMeasurable 1
  filter_upwards with z
  change |Real.sqrt (D.averageSquaredDistance s₀ T z)| ≤ 1
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr (D.averageSquaredDistance_le_one s₀ hT hTp z)

variable {m : ℕ}
  (hbound : ∀ T : ℕ, 0 < T →
    Real.sqrt ((∑ t ∈ Finset.range T, D.expectedSquaredCost μ₀ t) / (T:ℝ)) ≤
      refreshedCostBound m T)

include hbound

theorem expected_averageDistance_le_log {T : ℕ}
    (hm : 2 ≤ m) (s₀ : SpatialState m) (hT : m^2 ≤ T) :
    (∫ z, D.averageDistance s₀ T z ∂D.fullLaw μ₀ m) ≤
      universalConstant * Real.log (m:ℝ) / m := by
  have hi := D.averageDistance_integrable μ₀ s₀
    (show m ≤ T by nlinarith) (show 0 < T by nlinarith)
  change (∫ z, D.averageDistance s₀ T z ∂(initialSpatialLaw m).prod _) ≤ _
  rw [integral_prod _ hi]
  have hcond (d : SpatialState m) :
      (∫ path, D.averageDistance s₀ T (d,path) ∂D.trajectoryLaw μ₀) ≤
        universalConstant * Real.log (m:ℝ) / m :=
    D.expected_joinedAverage_le_log μ₀ hbound hm hT (initialCost_le_card s₀ d)
  have hs := integral_mono hi.integral_prod_left (integrable_const _) hcond
  simpa using hs

theorem expected_rmsDistance_le_log {T : ℕ}
    (hm : 2 ≤ m) (s₀ : SpatialState m) (hT : m^3 ≤ T) :
    (∫ z, D.rmsDistance s₀ T z ∂D.fullLaw μ₀ m) ≤
      universalConstant * Real.log (m:ℝ) / m := by
  have hi := D.rmsDistance_integrable μ₀ s₀
    (show m ≤ T by nlinarith [sq_nonneg (m:ℤ)])
    (show 0 < T by nlinarith [sq_nonneg (m:ℤ)])
  change (∫ z, D.rmsDistance s₀ T z ∂(initialSpatialLaw m).prod _) ≤ _
  rw [integral_prod _ hi]
  have hcond (d : SpatialState m) :
      (∫ path, D.rmsDistance s₀ T (d,path) ∂D.trajectoryLaw μ₀) ≤
        universalConstant * Real.log (m:ℝ) / m :=
    D.expected_joinedRMS_le_log μ₀ hbound hm hT
      (initialSquaredCost_nonneg s₀ d) (initialSquaredCost_le_card s₀ d)
  have hs := integral_mono hi.integral_prod_left (integrable_const _) hcond
  simpa using hs

end

end TightBound.ImplementationTrajectory.Model
