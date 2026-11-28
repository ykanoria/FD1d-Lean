import FD1D.Tree

/-!
The weighted tree telescopes in Section 3.3.  These lemmas expose their
local hypotheses; `TreePolicy` proves those hypotheses for harmonic feedback.
-/

open FD1D
open scoped BigOperators

namespace TightBound

noncomputable section

theorem transport_energy_nonneg (b : ∀ d, DyadicNode d → ℝ) (L : ℕ) :
    0 ≤ internalWeightedSum (fun d v => b d v ^ 2) L := by
  unfold internalWeightedSum weightedLevel
  exact Finset.sum_nonneg fun d _ =>
    Finset.sum_nonneg fun v _ => mul_nonneg (nodeMass_nonneg d v) (sq_nonneg _)

theorem aggregate_local_bellman
    (L : ℕ) {a : ℝ} (_ha : 0 < a)
    (h t b B : ∀ d, DyadicNode d → ℝ)
    (hlocal : ∀ d, d < L → ∀ v,
      b d v ^ 2 / (30 * a ^ 2) ≤
        childAverage (fun d v => t d v * h d v) d v +
          childAverage B d v - B d v)
    (hleaf : ∀ v, B L v ≤ 0)
    (hroot : B 0 dyadicRoot = -(h 0 dyadicRoot ^ 2) / 3) :
    internalWeightedSum (fun d v => b d v ^ 2) L / (30 * a ^ 2) -
        h 0 dyadicRoot ^ 2 / 3 ≤
      nonrootWeightedSum (fun d v => t d v * h d v) L := by
  have hs :
      (∑ d ∈ Finset.range L, ∑ v, nodeMass d v *
        (b d v ^ 2 / (30 * a ^ 2))) ≤
      ∑ d ∈ Finset.range L, ∑ v, nodeMass d v *
        (childAverage (fun d v => t d v * h d v) d v +
          childAverage B d v - B d v) := by
    apply Finset.sum_le_sum
    intro d hd
    exact Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (hlocal d (Finset.mem_range.mp hd) v)
        (nodeMass_nonneg d v)
  rw [bellman_tree_telescope, hroot] at hs
  have hterminal : weightedLevel B L ≤ 0 := by
    exact Finset.sum_nonpos fun v _ =>
      mul_nonpos_of_nonneg_of_nonpos (nodeMass_nonneg L v) (hleaf v)
  have heq :
      (∑ d ∈ Finset.range L, ∑ v, nodeMass d v *
        (b d v ^ 2 / (30 * a ^ 2))) =
      internalWeightedSum (fun d v => b d v ^ 2) L / (30 * a ^ 2) := by
    simp only [internalWeightedSum, weightedLevel, Finset.sum_div, mul_div_assoc]
  rw [heq] at hs
  linarith

theorem level_energy_bound
    (L : ℕ) {a : ℝ} (ha : 0 < a)
    (h b : ∀ d, DyadicNode d → ℝ)
    (hlocal : ∀ d, d < L → ∀ v,
      childAverage (fun d v => h d v ^ 2) d v - h d v ^ 2 ≤
        3 * b d v ^ 2 / (4 * a ^ 2))
    {k : ℕ} (hk : k ≤ L) :
    hazardEnergy h k ≤ h 0 dyadicRoot ^ 2 +
      3 * internalWeightedSum (fun d v => b d v ^ 2) L / (4 * a ^ 2) := by
  have hs :
      (∑ d ∈ Finset.range k, ∑ v, nodeMass d v *
        (childAverage (fun d v => h d v ^ 2) d v - h d v ^ 2)) ≤
      ∑ d ∈ Finset.range k, ∑ v, nodeMass d v *
        (3 * b d v ^ 2 / (4 * a ^ 2)) := by
    apply Finset.sum_le_sum
    intro d hd
    exact Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left
        (hlocal d (by have := Finset.mem_range.mp hd; omega) v)
        (nodeMass_nonneg d v)
  rw [hazard_energy_telescope, hazardEnergy_root] at hs
  have heq :
      (∑ d ∈ Finset.range k, ∑ v, nodeMass d v *
        (3 * b d v ^ 2 / (4 * a ^ 2))) =
      3 * internalWeightedSum (fun d v => b d v ^ 2) k / (4 * a ^ 2) := by
    simp only [internalWeightedSum, weightedLevel, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [heq] at hs
  have hmono :
      internalWeightedSum (fun d v => b d v ^ 2) k ≤
        internalWeightedSum (fun d v => b d v ^ 2) L := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    intro d _ _
    exact Finset.sum_nonneg fun v _ =>
      mul_nonneg (nodeMass_nonneg d v) (sq_nonneg _)
  have hscale := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 3))
    (show 0 ≤ 4 * a ^ 2 by positivity)
  linarith

end

end TightBound
