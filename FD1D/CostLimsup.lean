import FD1D.LongRun

/-!
# Limsup transfer from the count-law cost envelope

This module transfers the long-run count-law bounds to any nonnegative real
cost sequence lying pointwise below the parameterized actual-cost envelope.
Its statements are sequence-level and require no process construction.
-/

namespace FD1D

noncomputable section

open Filter
open scoped BigOperators Topology

/-- The average of periods `0, ..., T`; the positive horizon `T + 1` avoids
division by zero. -/
def positiveCesaro (c : ℕ → ℝ) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range (T + 1), c t) / (T + 1 : ℝ)

/-- A nonnegative sequence has nonnegative positive-horizon Cesàro averages. -/
theorem positiveCesaro_nonneg
    {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) (T : ℕ) :
    0 ≤ positiveCesaro c T := by
  unfold positiveCesaro
  exact div_nonneg
    (Finset.sum_nonneg fun t _ => hc t)
    (by positivity)

/-- Any nonnegative per-period cost below the count-law envelope inherits the
stationary `6a/m` limsup bound. -/
theorem limsup_cost_le_six_of_le_parameterizedActualCostExpectation
    {m : ℕ} (hm : 1 ≤ m)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode (treeDepth m)) m))
    (c : ℕ → ℝ)
    (hc_nonneg : ∀ t, 0 ≤ c t)
    (hc_le : ∀ t,
      c t ≤ parameterizedActualCostExpectation m hm μ₀ t) :
    Filter.limsup c atTop ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  obtain ⟨π, _hπ, hperiod, hbound⟩ :=
    exists_stationary_actualCostEnvelope_tendsto hm μ₀
  have hc_cobounded :
      atTop.IsCoboundedUnder (· ≤ ·) c :=
    isCoboundedUnder_le_of_le atTop hc_nonneg
  have henvelope_bounded :
      atTop.IsBoundedUnder (· ≤ ·)
        (parameterizedActualCostExpectation m hm μ₀) :=
    hperiod.isBoundedUnder_le
  calc
    Filter.limsup c atTop ≤
        Filter.limsup
          (parameterizedActualCostExpectation m hm μ₀) atTop :=
      limsup_le_limsup (Eventually.of_forall hc_le)
        hc_cobounded henvelope_bounded
    _ = π.expect (parameterizedActualCostEnvelope m) :=
      hperiod.limsup_eq
    _ ≤ 6 * (parameterA m : ℝ) / (m : ℝ) := hbound

/-- Pointwise domination passes to every positive-horizon Cesàro average. -/
theorem positiveCesaro_le_parameterizedActualCostCesaro
    {m : ℕ} (hm : 1 ≤ m)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode (treeDepth m)) m))
    (c : ℕ → ℝ)
    (hc_le : ∀ t,
      c t ≤ parameterizedActualCostExpectation m hm μ₀ t)
    (T : ℕ) :
    positiveCesaro c T ≤
      parameterizedActualCostCesaro m hm μ₀ T := by
  unfold positiveCesaro parameterizedActualCostCesaro
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun t _ => hc_le t)
    (by positivity)

/-- Any nonnegative per-period cost below the count-law envelope has
positive-horizon Cesàro limsup at most `6a/m`. -/
theorem limsup_positiveCesaro_le_six_of_le_parameterizedActualCostExpectation
    {m : ℕ} (hm : 1 ≤ m)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode (treeDepth m)) m))
    (c : ℕ → ℝ)
    (hc_nonneg : ∀ t, 0 ≤ c t)
    (hc_le : ∀ t,
      c t ≤ parameterizedActualCostExpectation m hm μ₀ t) :
    Filter.limsup (positiveCesaro c) atTop ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  obtain ⟨π, _hπ, _hperiod, hcesaro, hbound⟩ :=
    exists_stationary_actualCostEnvelope_longRun hm μ₀
  have hcost_cobounded :
      atTop.IsCoboundedUnder (· ≤ ·) (positiveCesaro c) :=
    isCoboundedUnder_le_of_le atTop (positiveCesaro_nonneg hc_nonneg)
  have henvelope_cesaro_bounded :
      atTop.IsBoundedUnder (· ≤ ·)
        (parameterizedActualCostCesaro m hm μ₀) :=
    hcesaro.isBoundedUnder_le
  calc
    Filter.limsup (positiveCesaro c) atTop ≤
        Filter.limsup
          (parameterizedActualCostCesaro m hm μ₀) atTop :=
      limsup_le_limsup
        (Eventually.of_forall
          (positiveCesaro_le_parameterizedActualCostCesaro hm μ₀ c hc_le))
        hcost_cobounded henvelope_cesaro_bounded
    _ = π.expect (parameterizedActualCostEnvelope m) :=
      hcesaro.limsup_eq
    _ ≤ 6 * (parameterA m : ℝ) / (m : ℝ) := hbound

end

end FD1D
