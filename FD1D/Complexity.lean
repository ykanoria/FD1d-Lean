import FD1D.Parameters

/-!
# Abstract resource accounting for the hierarchical policy

This module formalizes the paper's abstract real-arithmetic accounting model.
One primitive arithmetic operation, comparison, or constant-time tree access
costs one unit.  A period visits one root-to-leaf path, and the definition
below budgets a fixed twenty units at each visited level.  Memory consists of
one word for each of the `m` labeled supplies and four words per leaf, enough
in this abstraction to account for constant-size data on a complete binary
tree.

These counts are transparent mathematical cost functions.  They are not
runtime measurements, executable-code extraction results, or complexity
claims about evaluating this development's noncomputable Lean definitions.
-/

namespace FD1D

noncomputable section

open Filter Asymptotics

/-- Abstract primitive-operation count for one period of the policy.
The root is included, hence the `treeDepth m + 1` visited levels. -/
def hierarchicalOperationCount (m : ℕ) : ℕ :=
  20 * (treeDepth m + 1)

/-- Abstract memory count: one word per labeled supply and four words per
leaf for constant-size complete-tree data. -/
def hierarchicalMemoryCount (m : ℕ) : ℕ :=
  m + 4 * leafCount m

/-- The per-period operation budget is a constant times the base-two ceiling
logarithm, including the root-level additive constant. -/
theorem hierarchicalOperationCount_le_clog
    {m : ℕ} (hm : 1 ≤ m) :
    hierarchicalOperationCount m ≤
      20 * (Nat.clog 2 (m + 1) + 1) := by
  unfold hierarchicalOperationCount
  exact Nat.mul_le_mul_left 20 (Nat.add_le_add_right (treeDepth_le_clog hm) 1)

/-- The complete-tree data and the labeled supplies use at most `5m` abstract
memory words. -/
theorem hierarchicalMemoryCount_le_five_mul
    {m : ℕ} (hm : 1 ≤ m) :
    hierarchicalMemoryCount m ≤ 5 * m := by
  have hleaf : leafCount m ≤ m :=
    (leafCount_le_depthTarget m).trans (depthTarget_le hm)
  unfold hierarchicalMemoryCount
  omega

/-- Explicit natural-log bound for the real-valued operation count. -/
theorem hierarchicalOperationCount_cast_le_log
    {m : ℕ} (hm : 2 ≤ m) :
    (hierarchicalOperationCount m : ℝ) ≤
      (100 / Real.log 2) * Real.log (m : ℝ) := by
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogMono : Real.log 2 ≤ Real.log (m : ℝ) := by
    apply Real.log_le_log
    · norm_num
    · exact_mod_cast hm
  have hdepth :
      (20 : ℝ) * treeDepth m ≤
        (80 / Real.log 2) * Real.log (m : ℝ) := by
    have hscaled :
        (20 : ℝ) * treeDepth m ≤ (parameterA m : ℝ) / 10 := by
      have hparameter := parameterA_cast_ge_treeDepth (show 1 ≤ m by omega)
      nlinarith
    have hparameterLog := parameterA_cast_le_log hm
    calc
      (20 : ℝ) * treeDepth m ≤ (parameterA m : ℝ) / 10 := hscaled
      _ ≤ ((800 / Real.log 2) * Real.log (m : ℝ)) / 10 :=
        div_le_div_of_nonneg_right hparameterLog (by norm_num)
      _ = (80 / Real.log 2) * Real.log (m : ℝ) := by ring
  have hroot :
      (20 : ℝ) ≤ (20 / Real.log 2) * Real.log (m : ℝ) := by
    calc
      (20 : ℝ) = (20 / Real.log 2) * Real.log 2 := by
        field_simp
      _ ≤ (20 / Real.log 2) * Real.log (m : ℝ) := by
        exact mul_le_mul_of_nonneg_left hlogMono
          (div_nonneg (by norm_num) hlogTwo.le)
  rw [hierarchicalOperationCount, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_add, Nat.cast_one]
  calc
    (20 : ℝ) * ((treeDepth m : ℝ) + 1) =
        (20 : ℝ) * treeDepth m + 20 := by ring
    _ ≤ (80 / Real.log 2) * Real.log (m : ℝ) +
        (20 / Real.log 2) * Real.log (m : ℝ) :=
      add_le_add hdepth hroot
    _ = (100 / Real.log 2) * Real.log (m : ℝ) := by ring

/-- In the abstract accounting model, per-period operations are `O(log m)`. -/
theorem hierarchicalOperationCount_isBigO_log :
    (fun m : ℕ => (hierarchicalOperationCount m : ℝ)) =O[atTop]
      (fun m : ℕ => Real.log (m : ℝ)) := by
  refine IsBigO.of_bound (100 / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega)))]
  exact hierarchicalOperationCount_cast_le_log hm

/-- In the abstract accounting model, memory is `O(m)`. -/
theorem hierarchicalMemoryCount_isBigO_linear :
    (fun m : ℕ => (hierarchicalMemoryCount m : ℝ)) =O[atTop]
      (fun m : ℕ => (m : ℝ)) := by
  refine IsBigO.of_bound 5 ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hierarchicalMemoryCount_le_five_mul hm

/-- Public bundle of the paper-level operation and memory guarantees. -/
structure HierarchicalResourceGuarantees : Prop where
  operationsExplicit :
    ∀ {m : ℕ}, 2 ≤ m →
      (hierarchicalOperationCount m : ℝ) ≤
        (100 / Real.log 2) * Real.log (m : ℝ)
  memoryExplicit :
    ∀ {m : ℕ}, 1 ≤ m → hierarchicalMemoryCount m ≤ 5 * m
  operationsAsymptotic :
    (fun m : ℕ => (hierarchicalOperationCount m : ℝ)) =O[atTop]
      (fun m : ℕ => Real.log (m : ℝ))
  memoryAsymptotic :
    (fun m : ℕ => (hierarchicalMemoryCount m : ℝ)) =O[atTop]
      (fun m : ℕ => (m : ℝ))

/-- The hierarchical policy satisfies the packaged abstract resource bounds. -/
theorem hierarchicalPolicy_resourceGuarantees :
    HierarchicalResourceGuarantees where
  operationsExplicit := hierarchicalOperationCount_cast_le_log
  memoryExplicit := hierarchicalMemoryCount_le_five_mul
  operationsAsymptotic := hierarchicalOperationCount_isBigO_log
  memoryAsymptotic := hierarchicalMemoryCount_isBigO_linear

end

end FD1D
