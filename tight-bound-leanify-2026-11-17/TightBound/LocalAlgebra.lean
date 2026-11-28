import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The two algebraic inequalities for harmonic feedback

These are the square-completion arguments in Lemma 3.2 of the November 17
manuscript.  The policy-specific hypotheses are supplied separately.
-/

namespace TightBound.LocalAlgebra

noncomputable section

/-- The manuscript's quadratic correction. -/
def B (h t : ℝ) : ℝ :=
  t * h - (2 / 3) * t ^ 2 - (1 / 3) * h ^ 2

/-- The equally weighted child residual, in fixed spatial order. -/
def residual (h t hL tL hR tR : ℝ) : ℝ :=
  ((tL * hL + B hL tL) + (tR * hR + B hR tR)) / 2 - B h t

theorem B_factorization (h t : ℝ) :
    B h t = -(1 / 3) * (h - t) * (h - 2 * t) := by
  unfold B
  ring

theorem B_nonpos {h t : ℝ} (hh : 0 ≤ h) (ht : t ≤ h / 2) :
    B h t ≤ 0 := by
  rw [B_factorization]
  have h₁ : 0 ≤ h - t := by linarith
  have h₂ : 0 ≤ h - 2 * t := by linarith
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) h₁) h₂

theorem B_root (h : ℝ) : B h 0 = -h ^ 2 / 3 := by
  unfold B
  ring

theorem residual_swap (h t hL tL hR tR : ℝ) :
    residual h t hL tL hR tR = residual h t hR tR hL tL := by
  unfold residual
  ring

theorem occupied_residual_expansion (h H w t : ℝ) :
    residual h t (H - w) (t / 2 - w) (H + w) (t / 2 + w) =
      t ^ 2 / 2 + t * (H - h) + (h ^ 2 - H ^ 2) / 3 + w ^ 2 := by
  unfold residual B
  ring

theorem occupied_square_completion {h K H w t : ℝ}
    (hw : w ^ 2 = H * (H - K)) :
    residual h t (H - w) (t / 2 - w) (H + w) (t / 2 + w) -
        w ^ 2 / 6 =
      (t + H - h) ^ 2 / 2 + ((6 * h - 5 * K) * H - h ^ 2) / 6 := by
  rw [occupied_residual_expansion]
  nlinarith [hw]

/-- The occupied-child case actually has the stronger constant `1/24`. -/
theorem occupied_bellman_strong {h K H w t : ℝ}
    (hK : 0 ≤ K) (hKh : K ≤ h) (hhK : h ≤ 2 * K)
    (hKH : K ≤ H) (hw : w ^ 2 = H * (H - K)) :
    w ^ 2 / 6 ≤
      residual h t (H - w) (t / 2 - w) (H + w) (t / 2 + w) := by
  have hc : 0 ≤ 6 * h - 5 * K := by linarith
  have hprod : 0 ≤ (6 * h - 5 * K) * (H - K) :=
    mul_nonneg hc (sub_nonneg.mpr hKH)
  have hprod' : 0 ≤ (h - K) * (5 * K - h) :=
    mul_nonneg (sub_nonneg.mpr hKh) (by linarith)
  have hs := occupied_square_completion (h := h) (t := t) hw
  nlinarith [sq_nonneg (t + H - h)]

theorem occupied_bellman {h K H w t : ℝ}
    (hK : 0 ≤ K) (hKh : K ≤ h) (hhK : h ≤ 2 * K)
    (hKH : K ≤ H) (hw : w ^ 2 = H * (H - K)) :
    (2 * w) ^ 2 / 30 ≤
      residual h t (H - w) (t / 2 - w) (H + w) (t / 2 + w) := by
  have hs := occupied_bellman_strong (t := t) hK hKh hhK hKH hw
  nlinarith [sq_nonneg w]

theorem occupied_rate {h K H w : ℝ}
    (hK : 0 ≤ K) (hKh : K ≤ h) (_hKH : K ≤ H)
    (hw : w ^ 2 = H * (H - K)) :
    ((H - w) ^ 2 + (H + w) ^ 2) / 2 - h ^ 2 ≤
      3 * (2 * w) ^ 2 / 4 := by
  have hprod : 0 ≤ (h - K) * (h + K) :=
    mul_nonneg (sub_nonneg.mpr hKh) (by linarith)
  nlinarith [sq_nonneg (H - K)]

theorem empty_square_completion (h P t : ℝ) :
    residual h t (h / 2) (t - P / 2) P (P / 2) =
      ((P - t) ^ 2 + (3 * (h / 2 - t) - 2 * (P - h / 2)) ^ 2) / 30 +
        h ^ 2 / 8 + h * (P - h / 2) / 12 := by
  unfold residual B
  ring

theorem empty_bellman {h P t : ℝ}
    (hh : 0 ≤ h) (hP : h / 2 ≤ P) (_ht : t ≤ h / 2) :
    (P - t) ^ 2 / 30 ≤
      residual h t (h / 2) (t - P / 2) P (P / 2) := by
  rw [empty_square_completion]
  have hprod : 0 ≤ h * (P - h / 2) :=
    mul_nonneg hh (sub_nonneg.mpr hP)
  nlinarith [sq_nonneg h, sq_nonneg (3 * (h / 2 - t) - 2 * (P - h / 2))]

theorem empty_rate {h P t : ℝ}
    (_hh : 0 ≤ h) (hP : h / 2 ≤ P) (ht : t ≤ h / 2) :
    ((h / 2) ^ 2 + P ^ 2) / 2 - h ^ 2 ≤
      3 * (P - t) ^ 2 / 4 := by
  have hprod : 0 ≤ (h / 2 - t) * (2 * P - t - h / 2) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg (P - 3 * h / 2), sq_nonneg h]

end

end TightBound.LocalAlgebra
