import FD1D.Parameters

namespace FD1D

noncomputable section

open Filter Asymptotics

/-- The explicit stationary upper-bound rate. -/
def stationaryRate (m : ℕ) : ℝ :=
  6 * (parameterA m : ℝ) / (m : ℝ)

/-- The explicit finite-horizon upper-bound rate, including initialization. -/
def finiteHorizonRate (m : ℕ) : ℝ :=
  7 * (parameterA m : ℝ) / (m : ℝ)

theorem stationaryRate_le_log {m : ℕ} (hm : 2 ≤ m) :
    stationaryRate m ≤
      (4800 / Real.log 2) * Real.log (m : ℝ) / (m : ℝ) := by
  have hm0 : 0 ≤ (m : ℝ) := by positivity
  calc
    stationaryRate m =
        6 * (parameterA m : ℝ) / (m : ℝ) := rfl
    _ ≤ 6 * ((800 / Real.log 2) * Real.log (m : ℝ)) / (m : ℝ) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (parameterA_cast_le_log hm) (by norm_num))
        hm0
    _ = (4800 / Real.log 2) * Real.log (m : ℝ) / (m : ℝ) := by
      ring

theorem finiteHorizonRate_le_log {m : ℕ} (hm : 2 ≤ m) :
    finiteHorizonRate m ≤
      (5600 / Real.log 2) * Real.log (m : ℝ) / (m : ℝ) := by
  have hm0 : 0 ≤ (m : ℝ) := by positivity
  calc
    finiteHorizonRate m =
        7 * (parameterA m : ℝ) / (m : ℝ) := rfl
    _ ≤ 7 * ((800 / Real.log 2) * Real.log (m : ℝ)) / (m : ℝ) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (parameterA_cast_le_log hm) (by norm_num))
        hm0
    _ = (5600 / Real.log 2) * Real.log (m : ℝ) / (m : ℝ) := by
      ring

theorem stationaryRate_isBigO_log_div :
    (fun m : ℕ => stationaryRate m) =O[atTop]
      (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ)) := by
  refine IsBigO.of_bound (4800 / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hrate : 0 ≤ stationaryRate m := by
    unfold stationaryRate
    positivity
  have hlog : 0 ≤ Real.log (m : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have htarget : 0 ≤ Real.log (m : ℝ) / (m : ℝ) :=
    div_nonneg hlog hmpos.le
  rw [abs_of_nonneg hrate, abs_of_nonneg htarget]
  simpa only [mul_div_assoc] using stationaryRate_le_log hm

theorem finiteHorizonRate_isBigO_log_div :
    (fun m : ℕ => finiteHorizonRate m) =O[atTop]
      (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ)) := by
  refine IsBigO.of_bound (5600 / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hrate : 0 ≤ finiteHorizonRate m := by
    unfold finiteHorizonRate
    positivity
  have hlog : 0 ≤ Real.log (m : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have htarget : 0 ≤ Real.log (m : ℝ) / (m : ℝ) :=
    div_nonneg hlog hmpos.le
  rw [abs_of_nonneg hrate, abs_of_nonneg htarget]
  simpa only [mul_div_assoc] using finiteHorizonRate_le_log hm

end

end FD1D
