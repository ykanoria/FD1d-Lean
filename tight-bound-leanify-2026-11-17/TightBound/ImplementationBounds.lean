import TightBound.ImplementationTrajectory
import FD1D.Averaging

open FD1D MeasureTheory
open scoped BigOperators

namespace TightBound.ImplementationTrajectory.Model

noncomputable section

variable {α : Type*} [MeasurableSpace α] (D : Model α)
  (μ₀ : Measure α) [IsProbabilityMeasure μ₀]

def expectedCost (t : ℕ) : ℝ :=
  ∫ path, D.cost (path t) ∂D.trajectoryLaw μ₀

theorem expectedCost_le_sqrt (t : ℕ) :
    D.expectedCost μ₀ t ≤ Real.sqrt (D.expectedSquaredCost μ₀ t) :=
  bounded_integral_le_sqrt_integral_sq _ _
    (D.measurable_cost.comp (measurable_pi_apply t))
    (fun path => D.cost_nonneg (path t)) (fun path => D.cost_le_one (path t))

theorem average_expectedCost_le_sqrt (T : ℕ) (hT : 0 < T) :
    (∑ t ∈ Finset.range T, D.expectedCost μ₀ t) / (T : ℝ) ≤
      Real.sqrt ((∑ t ∈ Finset.range T, D.expectedSquaredCost μ₀ t) / (T : ℝ)) := by
  calc
    _ ≤ (∑ t ∈ Finset.range T,
        Real.sqrt (D.expectedSquaredCost μ₀ t)) / (T : ℝ) :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun t _ => D.expectedCost_le_sqrt μ₀ t) (by positivity)
    _ ≤ _ := finite_average_sqrt_le_sqrt_average hT (D.expectedSquaredCost μ₀)
      (fun t _ => D.expectedSquaredCost_nonneg μ₀ t)

theorem pathCost_integrable (t : ℕ) :
    Integrable (fun path => D.cost (path t)) (D.trajectoryLaw μ₀) := by
  apply Integrable.of_bound
    (D.measurable_cost.comp (measurable_pi_apply t)).aestronglyMeasurable 1
  filter_upwards with path
  simpa [Real.norm_eq_abs, abs_of_nonneg (D.cost_nonneg (path t))]
    using D.cost_le_one (path t)

theorem pathSquaredCost_integrable (t : ℕ) :
    Integrable (fun path => D.cost (path t)^2) (D.trajectoryLaw μ₀) := by
  apply Integrable.of_bound
    ((D.measurable_cost.comp (measurable_pi_apply t)).pow_const 2).aestronglyMeasurable 1
  filter_upwards with path
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change D.cost (path t)^2 ≤ 1
  nlinarith [D.cost_nonneg (path t), D.cost_le_one (path t)]

/-- Initial replacement costs plus the subsequent actual policy costs. -/
def joinedAverage (m T : ℕ) (initialCost : ℝ) (path : ℕ → ProcessState α) : ℝ :=
  (initialCost + ∑ t ∈ Finset.range (T-m), D.cost (path t)) / (T : ℝ)

def joinedSquared (m T : ℕ) (initialSquaredCost : ℝ)
    (path : ℕ → ProcessState α) : ℝ :=
  (initialSquaredCost + ∑ t ∈ Finset.range (T-m), D.cost (path t)^2) / (T : ℝ)

def joinedRMS (m T : ℕ) (initialSquaredCost : ℝ)
    (path : ℕ → ProcessState α) : ℝ :=
  Real.sqrt (D.joinedSquared m T initialSquaredCost path)

theorem joinedAverage_measurable (m T : ℕ) (initialCost : ℝ) :
    Measurable (D.joinedAverage m T initialCost) := by
  apply Measurable.div_const
  apply Measurable.add measurable_const
  exact Finset.measurable_sum _ fun t _ =>
    D.measurable_cost.comp (measurable_pi_apply t)

theorem joinedSquared_measurable (m T : ℕ) (initialSquaredCost : ℝ) :
    Measurable (D.joinedSquared m T initialSquaredCost) := by
  apply Measurable.div_const
  apply Measurable.add measurable_const
  exact Finset.measurable_sum _ fun t _ =>
    (D.measurable_cost.comp (measurable_pi_apply t)).pow_const 2

theorem joinedAverage_integrable (m T : ℕ) (initialCost : ℝ) :
    Integrable (D.joinedAverage m T initialCost) (D.trajectoryLaw μ₀) :=
  ((integrable_const _).add
    (integrable_finsetSum _ fun t _ => D.pathCost_integrable μ₀ t)).div_const _

theorem joinedSquared_integrable (m T : ℕ) (initialSquaredCost : ℝ) :
    Integrable (D.joinedSquared m T initialSquaredCost) (D.trajectoryLaw μ₀) :=
  ((integrable_const _).add
    (integrable_finsetSum _ fun t _ => D.pathSquaredCost_integrable μ₀ t)).div_const _

theorem integral_joinedAverage (m T : ℕ) (initialCost : ℝ) :
    (∫ path, D.joinedAverage m T initialCost path ∂D.trajectoryLaw μ₀) =
      (initialCost + ∑ t ∈ Finset.range (T-m), D.expectedCost μ₀ t) / (T : ℝ) := by
  unfold joinedAverage
  rw [integral_div, integral_add (integrable_const _)
    (integrable_finsetSum _ fun t _ => D.pathCost_integrable μ₀ t),
    integral_finsetSum _ fun t _ => D.pathCost_integrable μ₀ t]
  simp [expectedCost]

theorem integral_joinedSquared (m T : ℕ) (initialSquaredCost : ℝ) :
    (∫ path, D.joinedSquared m T initialSquaredCost path ∂D.trajectoryLaw μ₀) =
      (initialSquaredCost + ∑ t ∈ Finset.range (T-m),
        D.expectedSquaredCost μ₀ t) / (T : ℝ) := by
  unfold joinedSquared
  rw [integral_div, integral_add (integrable_const _)
    (integrable_finsetSum _ fun t _ => D.pathSquaredCost_integrable μ₀ t),
    integral_finsetSum _ fun t _ => D.pathSquaredCost_integrable μ₀ t]
  simp [expectedSquaredCost]

theorem joinedSquared_nonneg (m T : ℕ) {initialSquaredCost : ℝ}
    (hi : 0 ≤ initialSquaredCost) (path : ℕ → ProcessState α) :
    0 ≤ D.joinedSquared m T initialSquaredCost path :=
  div_nonneg (add_nonneg hi (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)

theorem joinedSquared_le_one {m T : ℕ} (hT : m ≤ T) (hTp : 0 < T)
    {initialSquaredCost : ℝ} (hi : initialSquaredCost ≤ m)
    (path : ℕ → ProcessState α) :
    D.joinedSquared m T initialSquaredCost path ≤ 1 := by
  apply (div_le_one (show (0:ℝ) < T by exact_mod_cast hTp)).mpr
  have hs := Finset.sum_le_sum (s := Finset.range (T-m))
    (fun t _ => show D.cost (path t)^2 ≤ 1 by
      nlinarith [D.cost_nonneg (path t), D.cost_le_one (path t)])
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
  have he : (m:ℝ) + ((T-m:ℕ):ℝ) = T := by exact_mod_cast Nat.add_sub_of_le hT
  linarith

theorem expected_joinedRMS_le {m T : ℕ} (hT : m ≤ T) (hTp : 0 < T)
    {initialSquaredCost : ℝ} (hi0 : 0 ≤ initialSquaredCost)
    (hi : initialSquaredCost ≤ m) :
    (∫ path, D.joinedRMS m T initialSquaredCost path ∂D.trajectoryLaw μ₀) ≤
      Real.sqrt (∫ path, D.joinedSquared m T initialSquaredCost path
        ∂D.trajectoryLaw μ₀) :=
  bounded_integral_sqrt_le_sqrt_integral _ _
    (D.joinedSquared_measurable m T initialSquaredCost)
    (D.joinedSquared_nonneg m T hi0)
    (D.joinedSquared_le_one hT hTp hi)

variable {m : ℕ}
  (hbound : ∀ T : ℕ, 0 < T →
    Real.sqrt ((∑ t ∈ Finset.range T, D.expectedSquaredCost μ₀ t) / (T : ℝ)) ≤
      refreshedCostBound m T)

include hbound

theorem tail_expected_mean_le {T : ℕ} (hm : 2 ≤ m) (hT : m < T) :
    (∑ t ∈ Finset.range (T-m), D.expectedCost μ₀ t) / (T:ℝ) ≤
      refreshedCostBound m T := by
  let s := T-m
  let S : ℝ := ∑ t ∈ Finset.range s, D.expectedCost μ₀ t
  have hsN : 0 < s := by dsimp [s]; omega
  have hs : (0:ℝ) < s := by exact_mod_cast hsN
  have hTR : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hsT : (s:ℝ) ≤ T := by exact_mod_cast Nat.sub_le T m
  have hr0 : 0 ≤ (s:ℝ)/T := by positivity
  have hr1 : (s:ℝ)/T ≤ 1 := (div_le_one hTR).mpr hsT
  have hrs : (s:ℝ)/T ≤ Real.sqrt ((s:ℝ)/T) := by
    nlinarith [Real.sq_sqrt hr0, Real.sqrt_nonneg ((s:ℝ)/T)]
  have hb : S / (s:ℝ) ≤ refreshedCostBound m s :=
    (D.average_expectedCost_le_sqrt μ₀ s hsN).trans (hbound s hsN)
  have hB0 : 0 ≤ refreshedCostBound m s := by unfold refreshedCostBound; positivity
  have hscale := scaled_refreshedBound_le
    (m := (m:ℝ)) (n := (leafCount m:ℝ)) (a := (parameterA m:ℝ))
    (show (0:ℝ) < leafCount m by unfold leafCount; positivity)
    (parameterA_cast_pos hm).le hs hsT
  change S / (T:ℝ) ≤ _
  calc
    _ = ((s:ℝ)/T) * (S/(s:ℝ)) := by field_simp [hs.ne', hTR.ne']
    _ ≤ ((s:ℝ)/T) * refreshedCostBound m s := mul_le_mul_of_nonneg_left hb hr0
    _ ≤ Real.sqrt ((s:ℝ)/T) * refreshedCostBound m s :=
      mul_le_mul_of_nonneg_right hrs hB0
    _ ≤ _ := hscale

theorem tail_expected_squared_le {T : ℕ} (hm : 2 ≤ m) (hT : m < T) :
    Real.sqrt ((∑ t ∈ Finset.range (T-m),
      D.expectedSquaredCost μ₀ t) / (T:ℝ)) ≤ refreshedCostBound m T := by
  let s := T-m
  let S : ℝ := ∑ t ∈ Finset.range s, D.expectedSquaredCost μ₀ t
  have hsN : 0 < s := by dsimp [s]; omega
  have hs : (0:ℝ) < s := by exact_mod_cast hsN
  have hTR : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hsT : (s:ℝ) ≤ T := by exact_mod_cast Nat.sub_le T m
  have hr0 : 0 ≤ (s:ℝ)/T := by positivity
  have hb : Real.sqrt (S/(s:ℝ)) ≤ refreshedCostBound m s := hbound s hsN
  have hscale := scaled_refreshedBound_le
    (m := (m:ℝ)) (n := (leafCount m:ℝ)) (a := (parameterA m:ℝ))
    (show (0:ℝ) < leafCount m by unfold leafCount; positivity)
    (parameterA_cast_pos hm).le hs hsT
  change Real.sqrt (S/(T:ℝ)) ≤ _
  calc
    _ = Real.sqrt ((s:ℝ)/T) * Real.sqrt (S/(s:ℝ)) := by
      rw [← Real.sqrt_mul hr0]
      congr 1
      field_simp [hs.ne', hTR.ne']
    _ ≤ Real.sqrt ((s:ℝ)/T) * refreshedCostBound m s :=
      mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
    _ ≤ _ := hscale

theorem expected_joinedAverage_le_log {T : ℕ} (hm : 2 ≤ m) (hT : m^2 ≤ T)
    {initialCost : ℝ} (hi : initialCost ≤ m) :
    (∫ path, D.joinedAverage m T initialCost path ∂D.trajectoryLaw μ₀) ≤
      universalConstant * Real.log (m:ℝ) / m := by
  apply le_trans ?_ (parameterized_meanBound_le_log hm hT)
  rw [D.integral_joinedAverage, add_div]
  have hinit := div_le_div_of_nonneg_right hi (show (0:ℝ) ≤ T by positivity)
  have htail := D.tail_expected_mean_le μ₀ hbound hm (show m < T by nlinarith)
  simpa only [meanBound, refreshedCostBound, add_assoc] using add_le_add hinit htail

theorem sqrt_expected_joinedSquared_le_log {T : ℕ} (hm : 2 ≤ m) (hT : m^3 ≤ T)
    {initialSquaredCost : ℝ} (hi0 : 0 ≤ initialSquaredCost)
    (hi : initialSquaredCost ≤ m) :
    Real.sqrt (∫ path, D.joinedSquared m T initialSquaredCost path
      ∂D.trajectoryLaw μ₀) ≤ universalConstant * Real.log (m:ℝ) / m := by
  apply le_trans ?_ (parameterized_rmsBound_le_log hm hT)
  rw [D.integral_joinedSquared, add_div]
  have hx : 0 ≤ initialSquaredCost / (T:ℝ) := by positivity
  have hy : 0 ≤ (∑ t ∈ Finset.range (T-m),
      D.expectedSquaredCost μ₀ t) / (T:ℝ) :=
    div_nonneg (Finset.sum_nonneg fun t _ => D.expectedSquaredCost_nonneg μ₀ t)
      (by positivity)
  have hsplit : Real.sqrt (initialSquaredCost / (T:ℝ) +
      (∑ t ∈ Finset.range (T-m), D.expectedSquaredCost μ₀ t) / (T:ℝ)) ≤
      Real.sqrt (initialSquaredCost / (T:ℝ)) +
        Real.sqrt ((∑ t ∈ Finset.range (T-m), D.expectedSquaredCost μ₀ t) / (T:ℝ)) := by
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
      Real.sq_sqrt (add_nonneg hx hy), Real.sqrt_nonneg (initialSquaredCost / (T:ℝ)),
      Real.sqrt_nonneg ((∑ t ∈ Finset.range (T-m), D.expectedSquaredCost μ₀ t) / (T:ℝ)),
      mul_nonneg (Real.sqrt_nonneg (initialSquaredCost / (T:ℝ)))
        (Real.sqrt_nonneg ((∑ t ∈ Finset.range (T-m), D.expectedSquaredCost μ₀ t) / (T:ℝ)))]
  have hinit := Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right hi (show (0:ℝ) ≤ T by positivity))
  have htail := D.tail_expected_squared_le μ₀ hbound hm
    (show m < T by nlinarith [sq_nonneg (m:ℤ)])
  exact hsplit.trans (by
    simpa only [rmsBound, refreshedCostBound, add_assoc] using add_le_add hinit htail)

theorem expected_joinedRMS_le_log {T : ℕ} (hm : 2 ≤ m) (hT : m^3 ≤ T)
    {initialSquaredCost : ℝ} (hi0 : 0 ≤ initialSquaredCost)
    (hi : initialSquaredCost ≤ m) :
    (∫ path, D.joinedRMS m T initialSquaredCost path ∂D.trajectoryLaw μ₀) ≤
      universalConstant * Real.log (m:ℝ) / m :=
  (D.expected_joinedRMS_le μ₀ (show m ≤ T by nlinarith [sq_nonneg (m:ℤ)])
    (show 0 < T by nlinarith [sq_nonneg (m:ℤ)]) hi0 hi).trans
      (D.sqrt_expected_joinedSquared_le_log μ₀ hbound hm hT hi0 hi)

end

end TightBound.ImplementationTrajectory.Model
