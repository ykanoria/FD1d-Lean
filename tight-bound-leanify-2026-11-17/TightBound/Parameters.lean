import FD1D.Basic

/-!
The exact parameters of `mor-skeleton/main.tex`, equation (parameters):
`L = ⌈log₂ m⌉`, `n = 2^L`, and `a = 48L`.
-/

namespace TightBound

noncomputable section

def treeDepth (m : ℕ) : ℕ := Nat.clog 2 m

def leafCount (m : ℕ) : ℕ := 2 ^ treeDepth m

def parameterA (m : ℕ) : ℕ := 48 * treeDepth m

theorem treeDepth_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < treeDepth m :=
  Nat.clog_pos (by norm_num) (by omega)

theorem le_leafCount (m : ℕ) : m ≤ leafCount m :=
  Nat.le_pow_clog (by norm_num) m

theorem leafCount_lt_two_mul {m : ℕ} (hm : 2 ≤ m) :
    leafCount m < 2 * m := by
  have hL := treeDepth_pos hm
  have h := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2)
    (by omega : 1 < m)
  have heq : treeDepth m - 1 + 1 = treeDepth m := by omega
  calc
    leafCount m = 2 ^ (treeDepth m - 1) * 2 := by
      rw [← pow_succ, heq]
      rfl
    _ < m * 2 := Nat.mul_lt_mul_of_pos_right h (by norm_num)
    _ = 2 * m := Nat.mul_comm _ _

theorem parameterA_ge_forty_eight {m : ℕ} (hm : 2 ≤ m) :
    48 ≤ parameterA m := by
  have hL := treeDepth_pos hm
  unfold parameterA
  omega

theorem parameterA_cast_ge_forty_eight {m : ℕ} (hm : 2 ≤ m) :
    (48 : ℝ) ≤ parameterA m := by
  exact_mod_cast parameterA_ge_forty_eight hm

theorem parameterA_cast_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < (parameterA m : ℝ) :=
  lt_of_lt_of_le (by norm_num) (parameterA_cast_ge_forty_eight hm)

theorem parameterA_eq_depth (m : ℕ) :
    (parameterA m : ℝ) = 48 * (treeDepth m : ℝ) := by
  simp [parameterA]

/-- The harmonic-potential budget used in the finite-horizon energy proof. -/
theorem log_potential_budget {m : ℕ} (hm : 2 ≤ m) :
    Real.log (1 + 2 * (m : ℝ) / (parameterA m : ℝ)) ≤
      (parameterA m : ℝ) / 48 := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have ha := parameterA_cast_ge_forty_eight hm
  have ha0 := parameterA_cast_pos hm
  have hratio : 1 + 2 * (m : ℝ) / (parameterA m : ℝ) ≤ m := by
    have h : 2 * (m : ℝ) / (parameterA m : ℝ) ≤ (m : ℝ) / 2 := by
      apply (div_le_iff₀ ha0).2
      nlinarith
    linarith
  have hlog : Real.log (1 + 2 * (m : ℝ) / (parameterA m : ℝ)) ≤
      Real.log (m : ℝ) :=
    Real.log_le_log (by positivity) hratio
  have hlogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogTwo : Real.log 2 ≤ 1 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) using 1
    norm_num
  have hlog0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
  have hlogb : Real.log (m : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    rw [← Real.log_div_log]
    apply (le_div_iff₀ hlogTwoPos).2
    nlinarith
  have hceil : Real.logb 2 (m : ℝ) ≤ (treeDepth m : ℝ) := by
    unfold treeDepth
    rw [← Real.natCeil_logb_natCast]
    exact Nat.le_ceil _
  calc
    Real.log (1 + 2 * (m : ℝ) / (parameterA m : ℝ)) ≤ (treeDepth m : ℝ) :=
      hlog.trans (hlogb.trans hceil)
    _ = (parameterA m : ℝ) / 48 := by simp [parameterA]

theorem parameterA_cast_le_log {m : ℕ} (hm : 2 ≤ m) :
    (parameterA m : ℝ) ≤
      (96 / Real.log 2) * Real.log (m : ℝ) := by
  have hlog : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    calc
      (1 : ℝ) = Real.logb 2 2 :=
        (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (m : ℝ) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by norm_num)
        exact_mod_cast hm
  have hceil : (treeDepth m : ℝ) ≤ 2 * Real.logb 2 (m : ℝ) := by
    unfold treeDepth
    rw [← Real.natCeil_logb_natCast]
    exact Nat.ceil_le_two_mul (by linarith)
  calc
    (parameterA m : ℝ) = 48 * (treeDepth m : ℝ) := parameterA_eq_depth m
    _ ≤ 96 * Real.logb 2 (m : ℝ) := by linarith
    _ = (96 / Real.log 2) * Real.log (m : ℝ) := by
      rw [← Real.log_div_log]
      ring

def universalConstant : ℝ := 144 / Real.log 2

theorem universalConstant_pos : 0 < universalConstant := by
  exact div_pos (by norm_num) (Real.log_pos (by norm_num))

theorem three_halves_parameter_le_log {m : ℕ} (hm : 2 ≤ m) :
    3 * (parameterA m : ℝ) / (2 * (m : ℝ)) ≤
      universalConstant * Real.log (m : ℝ) / (m : ℝ) := by
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h := parameterA_cast_le_log hm
  calc
    3 * (parameterA m : ℝ) / (2 * (m : ℝ)) =
        ((3 / 2 : ℝ) * (parameterA m : ℝ)) / (m : ℝ) := by ring
    _ ≤ ((3 / 2 : ℝ) * ((96 / Real.log 2) * Real.log (m : ℝ))) /
        (m : ℝ) := by
      apply div_le_div_of_nonneg_right _ hmpos.le
      linarith
    _ = universalConstant * Real.log (m : ℝ) / (m : ℝ) := by
      unfold universalConstant
      ring

end

end TightBound
