import FD1D.Basic

open MeasureTheory
open scoped ENNReal

namespace TightBound

noncomputable section

theorem bounded_integral_le_sqrt_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    (∫ x, f x ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  have hfn : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall hf0
  have h1n : 0 ≤ᵐ[μ] (fun _ : Ω => (1 : ℝ)) :=
    Filter.Eventually.of_forall (fun _ => by norm_num)
  have hfm : MemLp f (ENNReal.ofReal 2) μ := by
    apply MemLp.of_bound hf.aestronglyMeasurable 1
    filter_upwards with x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf0 x)] using hf1 x
  have h1m : MemLp (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal 2) μ := by
    apply MemLp.of_bound measurable_const.aestronglyMeasurable 1
    simp
  have hpq : Real.HolderConjugate (2 : ℝ) (2 : ℝ) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hs := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hfn h1n hfm h1m
  simpa only [mul_one, one_pow, integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul, one_div,
    OfNat.ofNat_eq_ofNat, invOf_eq_inv, Real.sqrt_eq_rpow,
    Real.one_rpow, Real.rpow_natCast, Real.rpow_two] using hs

/-- Jensen's inequality for the exact expected RMS quantity in Theorem 1.1. -/
theorem bounded_integral_sqrt_le_sqrt_integral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    (∫ x, Real.sqrt (f x) ∂μ) ≤ Real.sqrt (∫ x, f x ∂μ) := by
  have hs := bounded_integral_le_sqrt_integral_sq μ (fun x => Real.sqrt (f x))
    hf.sqrt (fun _ => Real.sqrt_nonneg _) (fun x => Real.sqrt_le_one.mpr (hf1 x))
  simpa only [Real.sq_sqrt (hf0 _)] using hs

end

end TightBound
