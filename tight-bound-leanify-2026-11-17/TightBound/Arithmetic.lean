import TightBound.Parameters

/-!
Scalar arithmetic for the arbitrary-inventory estimates in
`mor-skeleton/main.tex`, equations (arbitrary-mean) and (arbitrary-rms).
These are inequalities between the explicit displayed expressions; the
probabilistic cost estimates are established separately.
-/

namespace TightBound

noncomputable section

def meanBound (m n a T : ℝ) : ℝ :=
  m / T + 1 / n + a * Real.sqrt (5 / (3 * m ^ 2) + 5 / (51 * T))

def rmsBound (m n a T : ℝ) : ℝ :=
  Real.sqrt (m / T) + 1 / n +
    a * Real.sqrt (5 / (3 * m ^ 2) + 5 / (51 * T))

/-- The post-replacement RMS bound can be averaged over the full horizon. -/
theorem scaled_refreshedBound_le {m n a s T : ℝ}
    (hn : 0 < n) (ha : 0 ≤ a) (hs : 0 < s) (hsT : s ≤ T) :
    Real.sqrt (s / T) *
        (1 / n + a * Real.sqrt (5 / (3 * m ^ 2) + 5 / (51 * s))) ≤
      1 / n + a * Real.sqrt (5 / (3 * m ^ 2) + 5 / (51 * T)) := by
  have hT : 0 < T := hs.trans_le hsT
  have hratio : 0 ≤ s / T := by positivity
  have hratio1 : s / T ≤ 1 := (div_le_one hT).2 hsT
  have hroot1 : Real.sqrt (s / T) ≤ 1 := Real.sqrt_le_one.2 hratio1
  have hcell : Real.sqrt (s / T) * (1 / n) ≤ 1 / n := by
    simpa using mul_le_mul_of_nonneg_right hroot1 (show 0 ≤ 1 / n by positivity)
  have htail :
      Real.sqrt (s / T) *
          Real.sqrt (5 / (3 * m ^ 2) + 5 / (51 * s)) ≤
        Real.sqrt (5 / (3 * m ^ 2) + 5 / (51 * T)) := by
    rw [← Real.sqrt_mul hratio]
    apply Real.sqrt_le_sqrt
    have hcancel : s / T * (5 / (51 * s)) = 5 / (51 * T) := by
      field_simp [hs.ne', hT.ne']
    rw [mul_add, hcancel]
    have hmain := mul_le_mul_of_nonneg_right hratio1
      (show 0 ≤ 5 / (3 * m ^ 2) by positivity)
    linarith
  have htail' := mul_le_mul_of_nonneg_left htail ha
  nlinarith

theorem tail_sqrt_le {m T : ℝ} (hm : 0 < m) (hT : m ^ 2 ≤ T) :
    Real.sqrt (5 / (3 * m ^ 2) + 5 / (51 * T)) ≤ 4 / (3 * m) := by
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  have hTpos : 0 < T := lt_of_lt_of_le hm2 hT
  have hfrac :
      5 / (51 * T) ≤ 5 / (51 * m ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hT (by norm_num))
  have hsq :
      5 / (3 * m ^ 2) + 5 / (51 * T) ≤ (4 / (3 * m)) ^ 2 := by
    calc
      5 / (3 * m ^ 2) + 5 / (51 * T) ≤
          5 / (3 * m ^ 2) + 5 / (51 * m ^ 2) := by linarith
      _ ≤ (4 / (3 * m)) ^ 2 := by
        field_simp
        nlinarith
  have hnonneg : 0 ≤ 5 / (3 * m ^ 2) + 5 / (51 * T) := by positivity
  have hroot := Real.sq_sqrt hnonneg
  have hr := Real.sqrt_nonneg (5 / (3 * m ^ 2) + 5 / (51 * T))
  have hb : 0 ≤ 4 / (3 * m) := by positivity
  nlinarith

theorem meanBound_le_three_halves {m n a T : ℝ}
    (hm : 0 < m) (hn : m ≤ n) (ha : 48 ≤ a) (hT : m ^ 2 ≤ T) :
    meanBound m n a T ≤ 3 * a / (2 * m) := by
  have hTpos : 0 < T := lt_of_lt_of_le (sq_pos_of_pos hm) hT
  have hnpos : 0 < n := hm.trans_le hn
  have ha0 : 0 ≤ a := by linarith
  have hmT : m / T ≤ 1 / m := by
    apply (div_le_div_iff₀ hTpos hm).2
    nlinarith
  have hninv : 1 / n ≤ 1 / m :=
    one_div_le_one_div_of_le hm hn
  have htail := mul_le_mul_of_nonneg_left (tail_sqrt_le hm hT) ha0
  have hlast : 2 / m + a * (4 / (3 * m)) ≤ 3 * a / (2 * m) := by
    apply (mul_le_mul_iff_left₀ hm).1
    field_simp
    nlinarith
  rw [show 2 / m = 1 / m + 1 / m by ring] at hlast
  unfold meanBound
  linarith

theorem rmsBound_le_three_halves {m n a T : ℝ}
    (hm : 1 ≤ m) (hn : m ≤ n) (ha : 48 ≤ a) (hT : m ^ 3 ≤ T) :
    rmsBound m n a T ≤ 3 * a / (2 * m) := by
  have hmpos : 0 < m := by linarith
  have hm2 : m ^ 2 ≤ m ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hm)]
  have hTsq : m ^ 2 ≤ T := hm2.trans hT
  have hTpos : 0 < T := lt_of_lt_of_le (sq_pos_of_pos hmpos) hTsq
  have hfrac : m / T ≤ (1 / m) ^ 2 := by
    apply (div_le_iff₀ hTpos).2
    have hmSq : 0 < m ^ 2 := sq_pos_of_pos hmpos
    apply (mul_le_mul_iff_right₀ hmSq).1
    field_simp
    nlinarith
  have hroot : Real.sqrt (m / T) ≤ 1 / m := by
    have hsq := Real.sq_sqrt (show 0 ≤ m / T by positivity)
    have hr := Real.sqrt_nonneg (m / T)
    have hi : 0 ≤ 1 / m := by positivity
    nlinarith
  have hninv : 1 / n ≤ 1 / m :=
    one_div_le_one_div_of_le hmpos hn
  have htail := mul_le_mul_of_nonneg_left (tail_sqrt_le hmpos hTsq)
    (show 0 ≤ a by linarith)
  have hlast : 2 / m + a * (4 / (3 * m)) ≤ 3 * a / (2 * m) := by
    apply (mul_le_mul_iff_left₀ hmpos).1
    field_simp
    nlinarith
  rw [show 2 / m = 1 / m + 1 / m by ring] at hlast
  unfold rmsBound
  linarith

theorem parameterized_meanBound_le_log {m T : ℕ}
    (hm : 2 ≤ m) (hT : m ^ 2 ≤ T) :
    meanBound m (leafCount m) (parameterA m) T ≤
      universalConstant * Real.log (m : ℝ) / (m : ℝ) := by
  apply le_trans (meanBound_le_three_halves
    (m := (m : ℝ)) (n := (leafCount m : ℝ)) (a := (parameterA m : ℝ))
    (by exact_mod_cast (show 0 < m by omega))
    (by exact_mod_cast le_leafCount m)
    (parameterA_cast_ge_forty_eight hm)
    (by exact_mod_cast hT))
  exact three_halves_parameter_le_log hm

theorem parameterized_rmsBound_le_log {m T : ℕ}
    (hm : 2 ≤ m) (hT : m ^ 3 ≤ T) :
    rmsBound m (leafCount m) (parameterA m) T ≤
      universalConstant * Real.log (m : ℝ) / (m : ℝ) := by
  apply le_trans (rmsBound_le_three_halves
    (m := (m : ℝ)) (n := (leafCount m : ℝ)) (a := (parameterA m : ℝ))
    (by exact_mod_cast (show 1 ≤ m by omega))
    (by exact_mod_cast le_leafCount m)
    (parameterA_cast_ge_forty_eight hm)
    (by exact_mod_cast hT))
  exact three_halves_parameter_le_log hm

end

end TightBound
