import FD1D.Bounds

namespace FD1D

noncomputable section

open scoped BigOperators

/--
The finite-time hazard telescope has no endpoint penalty when the expected
potential at the terminal time is at most its initial value.
-/
theorem finite_time_hazard_drift_inequality_of_terminal_le_initial
    {T : ℕ} {a L c : ℝ} (Phi D R H : ℕ → ℝ)
    (hT : 0 < T)
    (hdrift : ∀ t < T, Phi (t + 1) - Phi t = D t - R t)
    (hD : ∀ t < T, a * (H t / 100 - c) ≤ D t)
    (hR : ∀ t < T, R t ≤ L * H t)
    (hPhi : Phi T ≤ Phi 0) :
    (a / 100 - L) *
        ((∑ t ∈ Finset.range T, H t) / (T : ℝ)) ≤
      a * c := by
  let Psi : ℕ → ℝ := fun t => Phi t - Phi 0
  have hPsiDrift :
      ∀ t < T, Psi (t + 1) - Psi t = D t - R t := by
    intro t ht
    dsimp [Psi]
    linarith [hdrift t ht]
  have hPsi0 : 0 ≤ Psi 0 := by
    simp [Psi]
  have hPsiT : Psi T ≤ 0 := by
    dsimp [Psi]
    linarith
  have hbound :=
    finite_time_hazard_drift_inequality
      (B := 0) Psi D R H hT hPsiDrift hD hR hPsi0 hPsiT
  simpa using hbound

namespace HierarchicalDynamics

variable {L m : ℕ}

/--
Finite-horizon expected hazard bound for an initial law whose expected state
potential globally majorizes the state potential. The maximality assumption
makes the terminal endpoint in the drift telescope nonpositive.
-/
theorem finite_average_expected_hazard_bound_of_maximal_potential
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (haL : 200 * (L : ℝ) ≤ a)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hmax :
      ∀ x : InventoryState (DyadicNode L) m,
        statePotential a x ≤ μ₀.expect (statePotential a))
    (T : ℕ) (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
        ((kernel a ha hm).iterate t μ₀).expect
          (fun x => stateHazardEnergy a x L)) / (T : ℝ) ≤
      206 / (3 * (m : ℝ) ^ 2) := by
  let K : FiniteKernel (InventoryState (DyadicNode L) m) :=
    kernel (L := L) a ha hm
  let μt : ℕ → FiniteLaw (InventoryState (DyadicNode L) m) :=
    fun t => K.iterate t μ₀
  let Phi : ℕ → ℝ := fun t => (μt t).expect (statePotential a)
  let D : ℕ → ℝ := fun t => (μt t).expect (stateDrift a)
  let R : ℕ → ℝ := fun t => (μt t).expect (stateRemainder a)
  let H : ℕ → ℝ := fun t =>
    (μt t).expect (fun x => stateHazardEnergy a x L)
  have hdrift : ∀ t < T, Phi (t + 1) - Phi t = D t - R t := by
    intro t _
    calc
      Phi (t + 1) - Phi t =
          (μt t).expect (fun x =>
            ∑ y, K x y * (statePotential a y - statePotential a x)) := by
              simpa [Phi, μt] using
                K.expect_iterate_succ μ₀ t (statePotential a)
      _ = (μt t).expect
          (fun x => stateDrift a x - stateRemainder a x) := by
            apply congrArg (μt t).expect
            funext x
            exact kernel_drift_eq_stateDrift_sub_stateRemainder a ha hm x
      _ = D t - R t := by
            rw [(μt t).expect_sub]
  have hD : ∀ t < T,
      a * (H t / 100 - 103 / (300 * (m : ℝ) ^ 2)) ≤ D t := by
    intro t _
    calc
      a * (H t / 100 - 103 / (300 * (m : ℝ) ^ 2)) =
          (μt t).expect (fun x =>
            a * (stateHazardEnergy a x L / 100 -
              103 / (300 * (m : ℝ) ^ 2))) := by
                rw [show (μt t).expect (fun x =>
                    a * (stateHazardEnergy a x L / 100 -
                      103 / (300 * (m : ℝ) ^ 2))) =
                    a / 100 * H t -
                      a * (103 / (300 * (m : ℝ) ^ 2)) by
                  calc
                    _ = (μt t).expect (fun x =>
                        a / 100 * stateHazardEnergy a x L -
                          a * (103 / (300 * (m : ℝ) ^ 2))) := by
                          apply congrArg (μt t).expect
                          funext x
                          ring
                    _ = (μt t).expect
                          (fun x => a / 100 * stateHazardEnergy a x L) -
                        (μt t).expect
                          (fun _ => a * (103 / (300 * (m : ℝ) ^ 2))) :=
                      (μt t).expect_sub _ _
                    _ = a / 100 * H t -
                        a * (103 / (300 * (m : ℝ) ^ 2)) := by
                          rw [(μt t).expect_const_mul,
                            (μt t).expect_const]]
                ring
      _ ≤ D t := by
            dsimp [D]
            exact (μt t).expect_mono (stateDrift_lower_bound a ha hm)
  have hR : ∀ t < T, R t ≤ (L : ℝ) * H t := by
    intro t _
    calc
      R t ≤ (μt t).expect
          (fun x => (L : ℝ) * stateHazardEnergy a x L) := by
            dsimp [R]
            apply (μt t).expect_mono
            intro x
            exact (stateRemainder_bounds a ha hm x).2.1.trans
              (stateRemainder_bounds a ha hm x).2.2
      _ = (L : ℝ) * H t := by
            rw [(μt t).expect_const_mul]
  have hPhi : Phi T ≤ Phi 0 := by
    calc
      Phi T ≤ (μt T).expect
          (fun _ => μ₀.expect (statePotential a)) := by
            dsimp [Phi]
            exact (μt T).expect_mono hmax
      _ = μ₀.expect (statePotential a) := (μt T).expect_const _
      _ = Phi 0 := by
            simp [Phi, μt, K]
  have hmain :
      (a / 100 - (L : ℝ)) *
          ((∑ t ∈ Finset.range T, H t) / (T : ℝ)) ≤
        103 * a / (300 * (m : ℝ) ^ 2) := by
    have h :=
      finite_time_hazard_drift_inequality_of_terminal_le_initial
        Phi D R H hT hdrift hD hR hPhi
    calc
      _ ≤ a * (103 / (300 * (m : ℝ) ^ 2)) := h
      _ = 103 * a / (300 * (m : ℝ) ^ 2) := by ring
  have hHave : 0 ≤ (∑ t ∈ Finset.range T, H t) / (T : ℝ) := by
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro t _
      exact (μt t).expect_nonneg
        (fun x => stateHazardEnergy_nonneg a x L)
    · positivity
  have hbound :=
    stationary_hazard_bound ha (by exact_mod_cast hm)
      (Nat.cast_nonneg L) hHave haL hmain
  simpa [H, μt, K] using hbound

end HierarchicalDynamics

end

end FD1D
