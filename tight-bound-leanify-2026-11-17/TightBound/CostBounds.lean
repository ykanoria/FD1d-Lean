import TightBound.SquaredCost
import TightBound.Parameters
import FD1D.FiniteConvergence

/-!
# RMS matching-cost bounds for the harmonic-feedback count chain

This module combines the sharp energy estimate with squared quantile transport,
discharges the parameter arithmetic, and records stationary, transient, and
ordinary-convergence bounds for the count-state cost envelope.
-/

open FD1D

namespace TightBound

noncomputable section

open Filter
open MeasureTheory
open scoped BigOperators Topology

variable {L m : ℕ}

namespace Transport

/--
RMS transport for a uniform mixture of finite count laws.  Each law may be
different, but each must retain the child-subtree swap symmetries.
-/
theorem sqrt_average_stateSquaredCostEnvelope_le
    (a : ℝ) (mu : ℕ → FiniteLaw (InventoryState (DyadicNode L) m))
    (T : ℕ) (hT : 0 < T)
    (hinv : ∀ t (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant (mu t)
        (FD1D.TreeSymmetry.inventorySwap d.isLt v)) :
    Real.sqrt
        ((∑ t ∈ Finset.range T,
            (mu t).expect (stateSquaredCostEnvelope a)) / (T : ℝ)) ≤
      dyadicCellWidth L +
        Real.sqrt
          ((1 / 12) *
            ((∑ t ∈ Finset.range T,
              (mu t).expect (Dynamics.stateTransportEnergy a)) /
                (T : ℝ))) := by
  let nu : FiniteLaw
      (Fin T × InventoryState (DyadicNode L) m) :=
    FiniteLaw.timeAverage hT (fun t : Fin T => mu t)
  let H : InventoryState (DyadicNode L) m → ℝ := fun x =>
    haarL2 (haarNodeLeft (L := L)) (haarNodeWidth (L := L))
      (stateHaarCoefficient a x)
  let w : ℝ := dyadicCellWidth L
  have hw : 0 ≤ w := (dyadicCellWidth_pos L).le
  have hH (z : Fin T × InventoryState (DyadicNode L) m) :
      0 ≤ H z.2 := by
    unfold H haarL2
    exact integral_nonneg fun _ => sq_nonneg _
  have halgebra :
      Real.sqrt
          (nu.expect (fun z => stateSquaredCostEnvelope a z.2)) ≤
        w + Real.sqrt (nu.expect (fun z => H z.2)) := by
    change Real.sqrt
        (nu.expect (fun z => (w + Real.sqrt (H z.2)) ^ 2)) ≤
      w + Real.sqrt (nu.expect (fun z => H z.2))
    exact sqrt_expect_add_sqrt_sq_le nu w hw (fun z => H z.2) hH
  have henvelope :
      nu.expect (fun z => stateSquaredCostEnvelope a z.2) =
        (∑ t ∈ Finset.range T,
          (mu t).expect (stateSquaredCostEnvelope a)) / (T : ℝ) := by
    simpa [nu] using
      FiniteLaw.expect_timeAverage_state hT mu
        (stateSquaredCostEnvelope a)
  have hhaarAverage :
      nu.expect (fun z => H z.2) =
        (∑ t ∈ Finset.range T, (mu t).expect H) / (T : ℝ) := by
    simpa [nu] using FiniteLaw.expect_timeAverage_state hT mu H
  have hsum :
      (∑ t ∈ Finset.range T, (mu t).expect H) =
        (1 / 12) *
          ∑ t ∈ Finset.range T,
            (mu t).expect (Dynamics.stateTransportEnergy a) := by
    calc
      (∑ t ∈ Finset.range T, (mu t).expect H) =
          ∑ t ∈ Finset.range T,
            (1 / 12) *
              (mu t).expect (Dynamics.stateTransportEnergy a) := by
        apply Finset.sum_congr rfl
        intro t ht
        have h :=
          expected_haarL2_eq_transportEnergy a (mu t) (hinv t)
        change (mu t).expect H =
          (1 / 12) * (mu t).expect
            (Dynamics.stateTransportEnergy a) at h
        exact h
      _ = _ := by rw [Finset.mul_sum]
  rw [henvelope, hhaarAverage, hsum] at halgebra
  dsimp only [w] at halgebra
  convert halgebra using 1 <;> ring

end Transport


def parameterizedKernel (m : ℕ) (hm : 2 ≤ m) :
    FiniteKernel (InventoryState (DyadicNode (treeDepth m)) m) :=
  Dynamics.kernel (parameterA m : ℝ) (parameterA_cast_pos hm) (by omega)

def parameterizedSquaredCostEnvelope (m : ℕ) :
    InventoryState (DyadicNode (treeDepth m)) m → ℝ :=
  Transport.stateSquaredCostEnvelope (parameterA m : ℝ)

def refreshedIterate (m : ℕ) (hm : 2 ≤ m) (t : ℕ) :
    FiniteLaw (InventoryState (DyadicNode (treeDepth m)) m) :=
  (parameterizedKernel m hm).iterate t (refreshedLaw (treeDepth m) m)

/-- The finite-horizon bound after a tree-invariant initialization. -/
def refreshedCostBound (m T : ℕ) : ℝ :=
  1 / (leafCount m : ℝ) + (parameterA m : ℝ) *
    Real.sqrt (5 / (3 * (m : ℝ) ^ 2) + 5 / (51 * (T : ℝ)))

theorem invariant_average_rms_squaredCostEnvelope_le
    {m T : ℕ} (hm : 2 ≤ m) (hT : 0 < T)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode (treeDepth m)) m))
    (hinv : ∀ (d : Fin (treeDepth m)) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant μ₀ (FD1D.TreeSymmetry.inventorySwap d.isLt v)) :
    Real.sqrt ((∑ t ∈ Finset.range T,
      ((parameterizedKernel m hm).iterate t μ₀).expect
        (parameterizedSquaredCostEnvelope m)) / (T : ℝ)) ≤ refreshedCostBound m T := by
  let a : ℝ := parameterA m
  have ha : 0 < a := parameterA_cast_pos hm
  have hs := Transport.sqrt_average_stateSquaredCostEnvelope_le a
    (fun t => (parameterizedKernel m hm).iterate t μ₀) T hT
    (fun t => Transport.iterate_lawInvariant_of_swapInvariant a ha (by omega) μ₀ hinv t)
  have he := Dynamics.parameterized_finite_transport_energy_estimate hm μ₀ T hT
  have hc := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 1 / 12)
  have hroot := Real.sqrt_le_sqrt hc
  have hid : (1 / 12 : ℝ) *
      (20 * a ^ 2 / (m : ℝ) ^ 2 + 20 * a ^ 2 / (17 * (T : ℝ))) =
      a ^ 2 * (5 / (3 * (m : ℝ) ^ 2) + 5 / (51 * (T : ℝ))) := by ring
  change Real.sqrt ((1 / 12) * _) ≤ Real.sqrt ((1 / 12) *
      (20 * a ^ 2 / (m : ℝ) ^ 2 + 20 * a ^ 2 / (17 * (T : ℝ)))) at hroot
  rw [hid, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le] at hroot
  calc
    Real.sqrt ((∑ t ∈ Finset.range T,
        ((parameterizedKernel m hm).iterate t μ₀).expect
          (parameterizedSquaredCostEnvelope m)) / (T : ℝ)) ≤
        dyadicCellWidth (treeDepth m) + Real.sqrt ((1 / 12) *
          ((∑ t ∈ Finset.range T,
            ((parameterizedKernel m hm).iterate t μ₀).expect
              (Dynamics.stateTransportEnergy a)) / (T : ℝ))) := hs
    _ ≤ dyadicCellWidth (treeDepth m) + a *
        Real.sqrt (5 / (3 * (m : ℝ) ^ 2) + 5 / (51 * (T : ℝ))) := by
      exact add_le_add le_rfl hroot
    _ = refreshedCostBound m T := by simp [refreshedCostBound, dyadicCellWidth, leafCount, a]

theorem refreshed_average_rms_squaredCostEnvelope_le
    {m T : ℕ} (hm : 2 ≤ m) (hT : 0 < T) :
    Real.sqrt ((∑ t ∈ Finset.range T,
      (refreshedIterate m hm t).expect (parameterizedSquaredCostEnvelope m)) / (T : ℝ)) ≤
      refreshedCostBound m T := by
  apply invariant_average_rms_squaredCostEnvelope_le hm hT
  intro d v
  simpa [FiniteKernel.iterate] using
    Transport.iterate_refreshedLaw_lawInvariant (parameterA m : ℝ)
      (parameterA_cast_pos hm) (by omega) 0 d v

end

end TightBound
