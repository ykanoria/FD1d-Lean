import TightBound.Parameters

/-!
Resource bounds in the manuscript's real-arithmetic accounting model.
The operation budget charges a fixed amount per level for the search and
the two count-update paths. The memory budget charges supply records and
complete-tree records. These arithmetic helper budgets are not themselves
runtime claims. `Implementation.lean` and `ImplementationMemory.lean` prove
operation and peak-storage bounds for the concrete cached-tree/list program
in the manuscript's real-RAM model.
-/

namespace TightBound

noncomputable section

open Filter Asymptotics

def hierarchicalOperationCount (m : ℕ) : ℕ := 20 * (treeDepth m + 1)

def hierarchicalMemoryCount (m : ℕ) : ℕ := m + 4 * leafCount m

theorem hierarchicalMemoryCount_le_nine_mul {m : ℕ} (hm : 2 ≤ m) :
    hierarchicalMemoryCount m ≤ 9 * m := by
  have h := leafCount_lt_two_mul hm
  unfold hierarchicalMemoryCount
  omega

theorem hierarchicalOperationCount_cast_le_log {m : ℕ} (hm : 2 ≤ m) :
    (hierarchicalOperationCount m : ℝ) ≤
      (60 / Real.log 2) * Real.log (m : ℝ) := by
  have hp := parameterA_cast_le_log hm
  rw [parameterA_eq_depth] at hp
  have hdepth : (treeDepth m : ℝ) ≤ (2 / Real.log 2) * Real.log (m : ℝ) := by
    have he : (96 / Real.log 2) * Real.log (m : ℝ) =
        48 * ((2 / Real.log 2) * Real.log (m : ℝ)) := by ring
    rw [he] at hp
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  have hone : (1 : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr (by simpa using hlog)
  unfold hierarchicalOperationCount
  push_cast
  have he : (60 / Real.log 2) * Real.log (m : ℝ) =
      20 * ((2 / Real.log 2) * Real.log (m : ℝ) +
        Real.log (m : ℝ) / Real.log 2) := by ring
  rw [he]
  linarith

theorem hierarchicalOperationCount_isBigO_log :
    (fun m : ℕ => (hierarchicalOperationCount m : ℝ)) =O[atTop]
      (fun m : ℕ => Real.log (m : ℝ)) := by
  refine IsBigO.of_bound (60 / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega)))]
  exact hierarchicalOperationCount_cast_le_log hm

theorem hierarchicalMemoryCount_isBigO_linear :
    (fun m : ℕ => (hierarchicalMemoryCount m : ℝ)) =O[atTop]
      (fun m : ℕ => (m : ℝ)) := by
  refine IsBigO.of_bound 9 ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hierarchicalMemoryCount_le_nine_mul hm

end

end TightBound
