import FD1D.InvariantInitial
import FD1D.Main

namespace FD1D

noncomputable section

open scoped BigOperators

namespace HierarchicalDynamics

variable {L m : ℕ}

/-!
# Cost bounds from an invariant initial law

The equation-(3) transport estimates only require child-subtree swap
invariance, rather than the specific refreshed initial law.  This module
records that generalization and its direct `6a/m` arithmetic consequence.
-/

/-- Equation (3) for the state-only envelope averaged over the first `T`
iterates from any child-subtree-swap-invariant initial count law. -/
theorem swapInvariant_timeAverage_actualCostEnvelope_equation_three
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (T : ℕ) (hT : 0 < T)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hinv : ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant μ₀
        (TreeSymmetry.inventorySwap d.isLt v)) :
    (∑ t ∈ Finset.range T,
        ((kernel (L := L) (m := m) a ha hm).iterate t μ₀).expect
          (actualCostEnvelope a)) / (T : ℝ) ≤
      1 / ((2 ^ L : ℕ) : ℝ) +
        a / Real.sqrt 6 *
          Real.sqrt
            ((∑ t ∈ Finset.range T,
                ((kernel (L := L) (m := m) a ha hm).iterate t μ₀).expect
                  (fun x => stateHazardEnergy a x L)) / (T : ℝ) -
              1 / (m : ℝ) ^ 2) := by
  let μt : ℕ → FiniteLaw (InventoryState (DyadicNode L) m) :=
    fun t => (kernel (L := L) (m := m) a ha hm).iterate t μ₀
  let ν : FiniteLaw
      (Fin T × InventoryState (DyadicNode L) m) :=
    FiniteLaw.timeAverage hT (fun t : Fin T => μt t)
  have htransport :
      ν.expect (fun z => actualCostEnvelope a z.2) ≤
        1 / ((2 ^ L : ℕ) : ℝ) +
          a / Real.sqrt 6 *
            Real.sqrt
              (ν.expect (fun z => stateHazardEnergy a z.2 L) -
                1 / (m : ℝ) ^ 2) := by
    apply concrete_transport_equation_three
      ν (fun z => z.2) (fun z => actualCostEnvelope a z.2) a ha hm
    · intro z
      exact le_rfl
    · simpa [ν, μt] using
        concrete_timeAverage_haar_crossTerm_symmetry_of_swapInvariant
          a ha hm hT μ₀ hinv
  have hcost :
      ν.expect (fun z => actualCostEnvelope a z.2) =
        (∑ t ∈ Finset.range T, (μt t).expect
          (actualCostEnvelope a)) / (T : ℝ) := by
    simpa [ν] using
      (FiniteLaw.expect_timeAverage_state hT μt
        (actualCostEnvelope a))
  have hhazard :
      ν.expect (fun z => stateHazardEnergy a z.2 L) =
        (∑ t ∈ Finset.range T, (μt t).expect
          (fun x => stateHazardEnergy a x L)) / (T : ℝ) := by
    simpa [ν] using
      (FiniteLaw.expect_timeAverage_state hT μt
        (fun x => stateHazardEnergy a x L))
  rw [hcost, hhazard] at htransport
  simpa [μt] using htransport

/-- Equation (3) for compatible occupied-point configurations averaged over
the first `T` iterates from any child-subtree-swap-invariant initial law. -/
theorem swapInvariant_timeAverage_configuredCost_equation_three
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (T : ℕ) (hT : 0 < T)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hinv : ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant μ₀
        (TreeSymmetry.inventorySwap d.isLt v))
    (C : ℕ →
      InventoryState (DyadicNode L) m → SupplyConfiguration L m)
    (hC : ∀ t x, (C t x).countState = x) :
    (∑ t ∈ Finset.range T,
        ((kernel (L := L) (m := m) a ha hm).iterate t μ₀).expect
          (configuredCost a hm (C t))) / (T : ℝ) ≤
      1 / ((2 ^ L : ℕ) : ℝ) +
        a / Real.sqrt 6 *
          Real.sqrt
            ((∑ t ∈ Finset.range T,
                ((kernel (L := L) (m := m) a ha hm).iterate t μ₀).expect
                  (fun x => stateHazardEnergy a x L)) / (T : ℝ) -
              1 / (m : ℝ) ^ 2) := by
  let μt : ℕ → FiniteLaw (InventoryState (DyadicNode L) m) :=
    fun t => (kernel (L := L) (m := m) a ha hm).iterate t μ₀
  let ν : FiniteLaw
      (Fin T × InventoryState (DyadicNode L) m) :=
    FiniteLaw.timeAverage hT (fun t : Fin T => μt t)
  let cost :
      Fin T × InventoryState (DyadicNode L) m → ℝ :=
    fun z => configuredCost a hm (C z.1) z.2
  have htransport :
      ν.expect cost ≤
        1 / ((2 ^ L : ℕ) : ℝ) +
          a / Real.sqrt 6 *
            Real.sqrt
              (ν.expect (fun z => stateHazardEnergy a z.2 L) -
                1 / (m : ℝ) ^ 2) := by
    apply concrete_transport_equation_three
      ν (fun z => z.2) cost a ha hm
    · intro z
      exact configuredCost_pointwise a ha hm (C z.1)
        (hC z.1) z.2
    · simpa [ν, μt] using
        concrete_timeAverage_haar_crossTerm_symmetry_of_swapInvariant
          a ha hm hT μ₀ hinv
  have hcost :
      ν.expect cost =
        (∑ t ∈ Finset.range T, (μt t).expect
          (configuredCost a hm (C t))) / (T : ℝ) := by
    simpa [ν, cost] using
      (FiniteLaw.expect_timeAverage_eq_sum_range hT μt
        (fun t x => configuredCost a hm (C t) x))
  have hhazard :
      ν.expect (fun z => stateHazardEnergy a z.2 L) =
        (∑ t ∈ Finset.range T, (μt t).expect
          (fun x => stateHazardEnergy a x L)) / (T : ℝ) := by
    simpa [ν] using
      (FiniteLaw.expect_timeAverage_state hT μt
        (fun x => stateHazardEnergy a x L))
  rw [hcost, hhazard] at htransport
  simpa [μt] using htransport

/-- A swap-invariant initial law, the averaged terminal-hazard bound, and
the cell-width estimate imply the averaged `6a/m` actual-cost bound.  The
root hazard lower bound is discharged pointwise. -/
theorem swapInvariant_timeAverage_actualCostEnvelope_le_six
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (T : ℕ) (hT : 0 < T)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hinv : ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant μ₀
        (TreeSymmetry.inventorySwap d.isLt v))
    (hcell :
      1 / ((2 ^ L : ℕ) : ℝ) ≤ 2 * a / (m : ℝ))
    (hHazard :
      (∑ t ∈ Finset.range T,
          ((kernel (L := L) (m := m) a ha hm).iterate t μ₀).expect
            (fun x => stateHazardEnergy a x L)) / (T : ℝ) ≤
        206 / (3 * (m : ℝ) ^ 2)) :
    (∑ t ∈ Finset.range T,
        ((kernel (L := L) (m := m) a ha hm).iterate t μ₀).expect
          (actualCostEnvelope a)) / (T : ℝ) ≤
      6 * a / (m : ℝ) := by
  let μt : ℕ → FiniteLaw (InventoryState (DyadicNode L) m) :=
    fun t => (kernel (L := L) (m := m) a ha hm).iterate t μ₀
  let H : ℝ :=
    (∑ t ∈ Finset.range T, (μt t).expect
      (fun x => stateHazardEnergy a x L)) / (T : ℝ)
  have hmreal : 0 < (m : ℝ) := by
    exact_mod_cast hm
  have hTreal : 0 < (T : ℝ) := by
    exact_mod_cast hT
  have hRootPoint :
      ∀ x : InventoryState (DyadicNode L) m,
        1 / (m : ℝ) ^ 2 ≤ stateHazardEnergy a x L := by
    intro x
    exact stateHazardEnergy_root_le a ha x
  have hRootAt (t : ℕ) :
      1 / (m : ℝ) ^ 2 ≤
        (μt t).expect (fun x => stateHazardEnergy a x L) := by
    calc
      1 / (m : ℝ) ^ 2 =
          (μt t).expect (fun _ => 1 / (m : ℝ) ^ 2) :=
        ((μt t).expect_const _).symm
      _ ≤ (μt t).expect (fun x => stateHazardEnergy a x L) :=
        (μt t).expect_mono hRootPoint
  have hRootSum :
      ∑ t ∈ Finset.range T, (1 / (m : ℝ) ^ 2) ≤
        ∑ t ∈ Finset.range T,
          (μt t).expect (fun x => stateHazardEnergy a x L) := by
    apply Finset.sum_le_sum
    intro t ht
    exact hRootAt t
  have hRoot : 1 / (m : ℝ) ^ 2 ≤ H := by
    apply (le_div_iff₀ hTreal).2
    simpa [H, mul_comm] using hRootSum
  have htransport :=
    swapInvariant_timeAverage_actualCostEnvelope_equation_three
      (L := L) (m := m) a ha hm T hT μ₀ hinv
  exact stationary_cost_le_six
    ha.le hmreal hcell hRoot
    (by simpa [H, μt] using hHazard)
    (by simpa [H, μt] using htransport)

/-- Parameterized form of the invariant-initial-law endpoint.  Its remaining
hazard and swap-invariance hypotheses can be supplied directly for a
balanced initial count law. -/
theorem swapInvariant_parameterized_timeAverage_actualCostEnvelope_le_six
    {m T : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (μ₀ : FiniteLaw
      (InventoryState (DyadicNode (treeDepth m)) m))
    (hinv : ∀ (d : Fin (treeDepth m)) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant μ₀
        (TreeSymmetry.inventorySwap d.isLt v))
    (hHazard :
      (∑ t ∈ Finset.range T,
          ((parameterizedKernel m hm).iterate t μ₀).expect
            (parameterizedHazardEnergy m)) / (T : ℝ) ≤
        206 / (3 * (m : ℝ) ^ 2)) :
    (∑ t ∈ Finset.range T,
        ((parameterizedKernel m hm).iterate t μ₀).expect
          (actualCostEnvelope
            (L := treeDepth m) (parameterA m : ℝ))) / (T : ℝ) ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  have ha := parameterA_cast_pos hm
  have hmpos : 0 < m := by omega
  change
    (∑ t ∈ Finset.range T,
        ((kernel (L := treeDepth m) (m := m)
          (parameterA m : ℝ) ha hmpos).iterate t μ₀).expect
            (fun x => stateHazardEnergy
              (parameterA m : ℝ) x (treeDepth m))) / (T : ℝ) ≤
      206 / (3 * (m : ℝ) ^ 2) at hHazard
  have h :=
    swapInvariant_timeAverage_actualCostEnvelope_le_six
      (L := treeDepth m) (m := m)
      (parameterA m : ℝ) ha hmpos T hT μ₀ hinv
      (by
        simpa [leafCount] using
          (one_div_leafCount_le_two_mul_parameterA_div hm))
      hHazard
  simpa [parameterizedKernel] using h

end HierarchicalDynamics

end

end FD1D
