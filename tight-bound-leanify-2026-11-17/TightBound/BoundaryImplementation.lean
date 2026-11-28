import TightBound.BoundaryConvention
import TightBound.Implementation

/-!
The implementation's recursive comparisons select precisely the strict
cumulative-mass leaf and the manuscript's half-open arrival leaf.
-/

open FD1D

namespace TightBound.Implementation

noncomputable section

variable {L m : ℕ}

namespace CountTree

/-- The executed descent is the strict cumulative-mass selector. -/
theorem select_value {α : Type*} (a : ℝ) (t : CountTree α L) (p q u : ℝ) :
    (t.select a p q u).value =
      RightBoundary.selectedIndex (t.massTree a p q) u := by
  induction t generalizing p q u with
  | leaf n xs => rfl
  | @branch L n l r il ir =>
      simp only [select, massTree, RightBoundary.selectedIndex, massTree_total, split_value]
      split_ifs <;> simp_all

end CountTree

private theorem arrival_constant (L : ℕ) (c u : ℝ) :
    (arrival L (((2 ^ L : ℕ) : ℝ) * c) u).value =
      RightBoundary.selectedIndex (DyadicMass.constantLeafMass L c) u := by
  induction L generalizing u with
  | zero => rfl
  | succ L ih =>
      have hhalf :
          (((2 ^ (L + 1) : ℕ) : ℝ) * c) / 2 = ((2 ^ L : ℕ) : ℝ) * c := by
        rw [pow_succ]
        push_cast
        ring
      simp only [arrival, DyadicMass.constantLeafMass, RightBoundary.selectedIndex,
        DyadicMass.total_constantLeafMass, hhalf]
      split_ifs <;> simp only [ih]

/-- The executed arrival descent realizes the half-open convention, including endpoints. -/
theorem arrival_value (L : ℕ) (u : unitInterval) :
    (arrival L 1 (u : ℝ)).value = RightBoundary.leaf L u := by
  have h := arrival_constant L (1 / ((2 ^ L : ℕ) : ℝ)) (u : ℝ)
  have hn : (((2 ^ L : ℕ) : ℝ)) ≠ 0 := by positivity
  have hroot : ((2 ^ L : ℕ) : ℝ) * (1 / ((2 ^ L : ℕ) : ℝ)) = 1 := by
    field_simp
  rw [hroot] at h
  exact h.trans (RightBoundary.selectedIndex_uniform_eq_leaf L u)

end

end TightBound.Implementation
