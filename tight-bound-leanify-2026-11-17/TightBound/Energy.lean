import TightBound.Dynamics
import TightBound.Parameters
import FD1D.Expectations

/-! The exact and finite-horizon energy estimates of Proposition 3.3. -/

open FD1D
open scoped BigOperators

namespace TightBound.Dynamics

noncomputable section

variable {L m : ℕ}

def rootEnergy (a : ℝ) (m : ℕ) : ℝ :=
  (1 / ((m : ℝ) + a / 2)) ^ 2

theorem rootEnergy_nonneg (a : ℝ) (m : ℕ) : 0 ≤ rootEnergy a m :=
  sq_nonneg _

theorem rootEnergy_le (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    rootEnergy a m ≤ 1 / (m : ℝ) ^ 2 := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hh : 1 / ((m : ℝ) + a / 2) ≤ 1 / (m : ℝ) :=
    one_div_le_one_div_of_le hmR (by linarith)
  have hs := sq_le_sq₀ (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + a / 2))
    (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  simpa [rootEnergy, div_pow] using hs.mpr hh

theorem stateTransportEnergy_nonneg (a : ℝ)
    (x : InventoryState (DyadicNode L) m) : 0 ≤ stateTransportEnergy a x :=
  TightBound.transport_energy_nonneg
    (TreePolicy.imbalance (aggregatedInventory x) a) L

theorem stateDrift_lower_bound (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    stateTransportEnergy a x / (30 * a) - a * rootEnergy a m / 3 ≤
      stateDrift a x := by
  have h := TreePolicy.deterministic_aggregate_estimate (aggregatedInventory x) ha hm
  rw [TreePolicy.rate_root] at h
  exact h

theorem stateRateEnergy_bound (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) {k : ℕ} (hk : k ≤ L) :
    stateRateEnergy a x k ≤
      rootEnergy a m + 3 * stateTransportEnergy a x / (4 * a ^ 2) := by
  have h := TreePolicy.rateEnergy_bound (aggregatedInventory x) ha hm hk
  rw [TreePolicy.rate_root] at h
  exact h

theorem stateRemainder_bound (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    stateRemainder a x ≤ (L : ℝ) * rootEnergy a m +
      3 * (L : ℝ) * stateTransportEnergy a x / (4 * a ^ 2) := by
  calc
    stateRemainder a x ≤
        ∑ d ∈ Finset.range L, stateRateEnergy a x (d + 1) :=
      stateRemainder_le_sum_rateEnergy a ha hm x
    _ ≤ ∑ _d ∈ Finset.range L,
        (rootEnergy a m + 3 * stateTransportEnergy a x / (4 * a ^ 2)) := by
      apply Finset.sum_le_sum
      intro d hd
      exact stateRateEnergy_bound a ha hm x (by have := Finset.mem_range.mp hd; omega)
    _ = _ := by simp; ring

/-- The energy bound in a single state, before taking expectations. -/
theorem state_energy_le_drift (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (haL : a = 48 * (L : ℝ)) (x : InventoryState (DyadicNode L) m) :
    stateTransportEnergy a x - 20 * a ^ 2 * rootEnergy a m ≤
      (960 * a / 17) * (stateDrift a x - stateRemainder a x) := by
  have hd := stateDrift_lower_bound a ha hm x
  have hr := stateRemainder_bound a ha hm x
  have hl : (L : ℝ) = a / 48 := by linarith
  have hb :
      stateTransportEnergy a x / (30 * a) - a * rootEnergy a m / 3 -
        ((L : ℝ) * rootEnergy a m +
          3 * (L : ℝ) * stateTransportEnergy a x / (4 * a ^ 2)) ≤
      stateDrift a x - stateRemainder a x := by linarith
  calc
    stateTransportEnergy a x - 20 * a ^ 2 * rootEnergy a m =
        (960 * a / 17) *
          (stateTransportEnergy a x / (30 * a) - a * rootEnergy a m / 3 -
            ((L : ℝ) * rootEnergy a m +
              3 * (L : ℝ) * stateTransportEnergy a x / (4 * a ^ 2))) := by
      rw [hl]
      field_simp [ha.ne']
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

theorem expect_energy_le (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (haL : a = 48 * (L : ℝ))
    (μ : FiniteLaw (InventoryState (DyadicNode L) m)) :
    μ.expect (stateTransportEnergy a) ≤
      20 * a ^ 2 * rootEnergy a m +
        (960 * a / 17) * (μ.expect (stateDrift a) - μ.expect (stateRemainder a)) := by
  have hs := μ.expect_mono (state_energy_le_drift a ha hm haL)
  rw [μ.expect_sub, μ.expect_const, μ.expect_const_mul, μ.expect_sub] at hs
  linarith

theorem existsUnique_stationaryLaw (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    ∃! μ : FiniteLaw (InventoryState (DyadicNode L) m),
      (kernel a ha hm).IsStationary μ := by
  letI : Nonempty (InventoryState (DyadicNode L) m) :=
    ⟨⟨fun i => if i = 0 then m else 0, by simp⟩⟩
  obtain ⟨μ, hμ⟩ := (kernel (L := L) a ha hm).exists_stationary
  refine ⟨μ, hμ, ?_⟩
  intro ν hν
  exact FiniteKernel.stationary_unique (kernel_irreducible a ha hm) hν hμ

theorem stationary_expected_drift_eq_remainder
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hμ : (kernel a ha hm).IsStationary μ) :
    μ.expect (stateDrift a) = μ.expect (stateRemainder a) := by
  have hstationary : ∀ y, ∑ x, μ.mass x * kernel a ha hm x y = μ.mass y := by
    intro y
    have hy := congrArg (fun ν : FiniteLaw (InventoryState (DyadicNode L) m) => ν.mass y) hμ
    simpa only [FiniteKernel.mass_step] using hy
  exact stationary_expect_drift_eq_remainder μ (kernel a ha hm)
    (statePotential a) (stateDrift a) (stateRemainder a)
    (kernel a ha hm).sum_trans hstationary
    (kernel_drift_eq_stateDrift_sub_stateRemainder a ha hm)

theorem stationary_energy_estimate (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (haL : a = 48 * (L : ℝ))
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hμ : (kernel a ha hm).IsStationary μ) :
    μ.expect (stateTransportEnergy a) ≤ 20 * a ^ 2 / (m : ℝ) ^ 2 := by
  have hs := expect_energy_le a ha hm haL μ
  rw [stationary_expected_drift_eq_remainder a ha hm μ hμ, sub_self, mul_zero,
    add_zero] at hs
  calc
    μ.expect (stateTransportEnergy a) ≤ 20 * a ^ 2 * rootEnergy a m := hs
    _ ≤ 20 * a ^ 2 * (1 / (m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (rootEnergy_le a ha hm) (by positivity)
    _ = _ := by ring

/-- The endpoint-potential form of equation (master-energy). -/
theorem master_energy_estimate
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (haL : a = 48 * (L : ℝ))
    (μ₀ : FiniteLaw (InventoryState (DyadicNode L) m)) (T : ℕ) (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
        ((kernel a ha hm).iterate t μ₀).expect (stateTransportEnergy a)) / (T : ℝ) ≤
      20 * a ^ 2 * rootEnergy a m +
        (960 * a / (17 * (T : ℝ))) *
          (((kernel a ha hm).iterate T μ₀).expect (statePotential a) -
            μ₀.expect (statePotential a)) := by
  let K := kernel (L := L) a ha hm
  let μt := fun t => K.iterate t μ₀
  let Phi := fun t => (μt t).expect (statePotential a)
  have hdrift (t : ℕ) :
      Phi (t + 1) - Phi t =
        (μt t).expect (stateDrift a) - (μt t).expect (stateRemainder a) := by
    calc
      Phi (t + 1) - Phi t =
          (μt t).expect (fun x =>
            ∑ y, K x y * (statePotential a y - statePotential a x)) := by
        simpa [Phi, μt] using K.expect_iterate_succ μ₀ t (statePotential a)
      _ = (μt t).expect (fun x => stateDrift a x - stateRemainder a x) := by
        apply congrArg (μt t).expect
        funext x
        exact kernel_drift_eq_stateDrift_sub_stateRemainder a ha hm x
      _ = _ := (μt t).expect_sub _ _
  have hstep (t : ℕ) :
      (μt t).expect (stateTransportEnergy a) ≤
        20 * a ^ 2 * rootEnergy a m + (960 * a / 17) * (Phi (t + 1) - Phi t) := by
    rw [hdrift]
    exact expect_energy_le a ha hm haL (μt t)
  have hsum := Finset.sum_le_sum (s := Finset.range T) (fun t _ => hstep t)
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [← Finset.mul_sum, Finset.sum_range_sub] at hsum
  have hTR : 0 < (T : ℝ) := by exact_mod_cast hT
  apply (div_le_iff₀ hTR).mpr
  calc
    (∑ t ∈ Finset.range T,
        ((kernel a ha hm).iterate t μ₀).expect (stateTransportEnergy a)) ≤
        (T : ℝ) * (20 * a ^ 2 * rootEnergy a m) +
          (960 * a / 17) * (Phi T - Phi 0) := hsum
    _ = _ := by
      dsimp [Phi, μt, K]
      field_simp [hTR.ne']
      <;> ring

/-- Proposition 3.3, for any initial count law. -/
theorem finite_transport_energy_estimate
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (haL : a = 48 * (L : ℝ))
    (hbudget : Real.log (1 + 2 * (m : ℝ) / a) ≤ a / 48)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode L) m)) (T : ℕ) (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
        ((kernel a ha hm).iterate t μ₀).expect (stateTransportEnergy a)) / (T : ℝ) ≤
      20 * a ^ 2 / (m : ℝ) ^ 2 + 20 * a ^ 2 / (17 * (T : ℝ)) := by
  have hTR : 0 < (T : ℝ) := by exact_mod_cast hT
  have hstart : 0 ≤ μ₀.expect (statePotential a) :=
    μ₀.expect_nonneg (statePotential_nonneg a ha)
  have hend :
      ((kernel a ha hm).iterate T μ₀).expect (statePotential a) ≤ a / 48 := by
    have hs := ((kernel a ha hm).iterate T μ₀).expect_mono
      (fun x => (statePotential_le_log_one_add_two_mul_div a ha x).trans hbudget)
    simpa only [FiniteLaw.expect_const] using hs
  have hdiff :
      ((kernel a ha hm).iterate T μ₀).expect (statePotential a) -
          μ₀.expect (statePotential a) ≤ a / 48 := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hdiff
    (show (0 : ℝ) ≤ 960 * a / (17 * (T : ℝ)) by positivity)
  have hroot := mul_le_mul_of_nonneg_left (rootEnergy_le a ha hm)
    (show (0 : ℝ) ≤ 20 * a ^ 2 by positivity)
  have hs := master_energy_estimate a ha hm haL μ₀ T hT
  have hid : 960 * a / (17 * (T : ℝ)) * (a / 48) =
      20 * a ^ 2 / (17 * (T : ℝ)) := by ring
  rw [hid] at hscaled
  simp only [mul_one_div] at hroot
  linarith

theorem parameterized_finite_transport_energy_estimate
    {m : ℕ} (hm : 2 ≤ m)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode (treeDepth m)) m))
    (T : ℕ) (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
        ((kernel (parameterA m : ℝ) (parameterA_cast_pos hm) (by omega)).iterate t μ₀).expect
          (stateTransportEnergy (parameterA m : ℝ))) / (T : ℝ) ≤
      20 * (parameterA m : ℝ) ^ 2 / (m : ℝ) ^ 2 +
        20 * (parameterA m : ℝ) ^ 2 / (17 * (T : ℝ)) :=
  finite_transport_energy_estimate _ (parameterA_cast_pos hm) (by omega)
    (parameterA_eq_depth m) (log_potential_budget hm) μ₀ T hT

end

end TightBound.Dynamics
