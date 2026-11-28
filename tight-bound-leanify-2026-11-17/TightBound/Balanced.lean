import TightBound.CostBounds
import FD1D.Balanced

/-!
# Balanced initial count laws for every inventory size

For arbitrary `m`, divisibility by the leaf count need not hold.  We avoid
that restriction by taking the uniform law on the finite set of global
maximizers of the harmonic tree potential.  Child-subtree swaps preserve the
potential, so this law is tree invariant.  Its initial expected potential is
maximal, which removes the endpoint term from the finite-horizon energy
telescope.

The policy-independent maximizer construction and symmetry proof are adapted
from `FD1D/V5/Balanced.lean`. All energy and cost bounds below use the current
harmonic-feedback kernel and the constant 20.
-/

open FD1D

namespace TightBound.Balanced

noncomputable section

open scoped BigOperators

variable {L m : ℕ}

private theorem descendantLevelPotential_inventoryPerm_subtreeSwap
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) {r : ℕ} (hrn : r ≤ n) :
    (∑ w : DyadicNode ((d + 1) + r),
        (nodeMass ((d + 1) + r) w) ^ 2 *
          harmonicPotential (a / 2)
            ((Dynamics.aggregatedInventory
              (FD1D.TreeSymmetry.inventoryPerm
                (FD1D.TreeSymmetry.subtreeSwap v n) x)).count
                  ((d + 1) + r) w)) =
      ∑ w : DyadicNode ((d + 1) + r),
        (nodeMass ((d + 1) + r) w) ^ 2 *
          harmonicPotential (a / 2)
            ((Dynamics.aggregatedInventory x).count
              ((d + 1) + r) w) := by
  rw [← Equiv.sum_comp
    (FD1D.TreeSymmetry.subtreeSwap v r)
    (fun w : DyadicNode ((d + 1) + r) =>
      (nodeMass ((d + 1) + r) w) ^ 2 *
        harmonicPotential (a / 2)
          ((Dynamics.aggregatedInventory
            (FD1D.TreeSymmetry.inventoryPerm
              (FD1D.TreeSymmetry.subtreeSwap v n) x)).count
                ((d + 1) + r) w))]
  apply Finset.sum_congr rfl
  intro w hw
  have hcount :=
    FD1D.TreeSymmetry.stateAggregate_count_subtreeSwap
      v x hrn w
  have hmass :
      nodeMass ((d + 1) + r)
          (FD1D.TreeSymmetry.subtreeSwap v r w) =
        nodeMass ((d + 1) + r) w := by
    simp [nodeMass]
  rw [hmass]
  congr 2

private theorem levelPotential_inventoryPerm_subtreeSwap
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) (j : ℕ) (hj : j < (d + 1) + n) :
    (∑ w : DyadicNode (j + 1),
        (nodeMass (j + 1) w) ^ 2 *
          harmonicPotential (a / 2)
            ((Dynamics.aggregatedInventory
              (FD1D.TreeSymmetry.inventoryPerm
                (FD1D.TreeSymmetry.subtreeSwap v n) x)).count
                  (j + 1) w)) =
      ∑ w : DyadicNode (j + 1),
        (nodeMass (j + 1) w) ^ 2 *
          harmonicPotential (a / 2)
            ((Dynamics.aggregatedInventory x).count (j + 1) w) := by
  by_cases hjd : j < d
  · apply Finset.sum_congr rfl
    intro w hw
    congr 2
    simpa only
        [← FD1D.TreeSymmetry.stateAggregate_eq_aggregatedInventory] using
      FD1D.TreeSymmetry.stateAggregate_count_aboveSwap
        v x (show j + 1 ≤ d by omega) w
  · have hdj : d ≤ j := by omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hdj
    have hrn : r ≤ n := by omega
    have hdepth : (d + r) + 1 = (d + 1) + r := by omega
    have h :=
      descendantLevelPotential_inventoryPerm_subtreeSwap v x a hrn
    rw [← hdepth] at h
    exact h

private theorem statePotential_inventoryPerm_subtreeSwap
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) :
    Dynamics.statePotential a
        (FD1D.TreeSymmetry.inventoryPerm
          (FD1D.TreeSymmetry.subtreeSwap v n) x) =
      Dynamics.statePotential a x := by
  unfold Dynamics.statePotential globalHarmonicPotential Dynamics.countLabel
  apply Finset.sum_congr rfl
  intro j hj
  exact levelPotential_inventoryPerm_subtreeSwap
    v x a j (Finset.mem_range.mp hj)

/-- Swapping two child subtrees preserves the harmonic tree potential. -/
theorem statePotential_inventorySwap
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (a : ℝ) (x : InventoryState (DyadicNode L) m) :
    Dynamics.statePotential a
        (FD1D.TreeSymmetry.inventorySwap hdL v x) =
      Dynamics.statePotential a x := by
  obtain ⟨r, rfl⟩ :=
    Nat.exists_eq_add_of_le (show d + 1 ≤ L by omega)
  have hleaf :
      FD1D.TreeSymmetry.leafSwap
          (show d < (d + 1) + r by omega) v =
        FD1D.TreeSymmetry.subtreeSwap v r := by
    unfold FD1D.TreeSymmetry.leafSwap
    simpa using
      (FD1D.TreeSymmetry.leafSwapWithGap_rfl (n := r) v)
  rw [FD1D.TreeSymmetry.inventorySwap, hleaf]
  exact statePotential_inventoryPerm_subtreeSwap v x a

/-! ## The invariant law on potential maximizers -/

/-- All count states attaining the largest harmonic tree potential. -/
def potentialMaximizers (L m : ℕ) (a : ℝ) :
    Finset (InventoryState (DyadicNode L) m) :=
  Finset.univ.filter fun x =>
    ∀ y : InventoryState (DyadicNode L) m,
      Dynamics.statePotential a y ≤ Dynamics.statePotential a x

theorem mem_potentialMaximizers_iff
    (a : ℝ) (x : InventoryState (DyadicNode L) m) :
    x ∈ potentialMaximizers L m a ↔
      ∀ y : InventoryState (DyadicNode L) m,
        Dynamics.statePotential a y ≤ Dynamics.statePotential a x := by
  simp [potentialMaximizers]

theorem potentialMaximizers_nonempty (L m : ℕ) (a : ℝ) :
    (potentialMaximizers L m a).Nonempty := by
  classical
  obtain ⟨x, _hx, hmax⟩ :=
    Finset.exists_max_image
      (Finset.univ : Finset (InventoryState (DyadicNode L) m))
      (Dynamics.statePotential a) (by simp)
  refine ⟨x, (mem_potentialMaximizers_iff a x).2 ?_⟩
  intro y
  exact hmax y (by simp)

/-- Uniform probability law on the finite set of potential maximizers. -/
def law (L m : ℕ) (a : ℝ) :
    FiniteLaw (InventoryState (DyadicNode L) m) where
  mass x :=
    if x ∈ potentialMaximizers L m a then
      1 / ((potentialMaximizers L m a).card : ℝ)
    else 0
  mass_nonneg x := by
    split_ifs <;> positivity
  sum_mass := by
    classical
    let S := potentialMaximizers L m a
    have hS : S.Nonempty := potentialMaximizers_nonempty L m a
    have hcard : ((S.card : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr hS)
    change
      (∑ x : InventoryState (DyadicNode L) m,
        if x ∈ S then 1 / (S.card : ℝ) else 0) = 1
    calc
      (∑ x : InventoryState (DyadicNode L) m,
          if x ∈ S then 1 / (S.card : ℝ) else 0) =
          (1 / (S.card : ℝ)) *
            ∑ x : InventoryState (DyadicNode L) m,
              if x ∈ S then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        split_ifs <;> ring
      _ = (1 / (S.card : ℝ)) * (S.card : ℝ) := by
        congr 1
        simpa using
          (Finset.sum_boole
            (R := ℝ) (fun x : InventoryState (DyadicNode L) m => x ∈ S)
            Finset.univ)
      _ = 1 := by field_simp

@[simp]
theorem law_mass (L m : ℕ) (a : ℝ)
    (x : InventoryState (DyadicNode L) m) :
    (law L m a).mass x =
      if x ∈ potentialMaximizers L m a then
        1 / ((potentialMaximizers L m a).card : ℝ)
      else 0 :=
  rfl

/-- The maximizer law is invariant under every child-subtree swap. -/
theorem lawInvariant_inventorySwap
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d) (a : ℝ) :
    FiniteKernel.LawInvariant (law L m a)
      (FD1D.TreeSymmetry.inventorySwap hdL v) := by
  intro x
  have hmem :
      FD1D.TreeSymmetry.inventorySwap hdL v x ∈
          potentialMaximizers L m a ↔
        x ∈ potentialMaximizers L m a := by
    rw [mem_potentialMaximizers_iff, mem_potentialMaximizers_iff,
      statePotential_inventorySwap hdL v a x]
  simp only [law_mass]
  rw [if_congr hmem rfl rfl]

/-- Every state potential is bounded by the maximizer law's expectation. -/
theorem statePotential_le_law_expect
    (L m : ℕ) (a : ℝ)
    (x : InventoryState (DyadicNode L) m) :
    Dynamics.statePotential a x ≤
      (law L m a).expect (Dynamics.statePotential a) := by
  classical
  obtain ⟨z, hz⟩ := potentialMaximizers_nonempty L m a
  have hzmax :=
    (mem_potentialMaximizers_iff a z).1 hz
  have hexpect :
      (law L m a).expect (Dynamics.statePotential a) =
        Dynamics.statePotential a z := by
    unfold FiniteLaw.expect
    calc
      (∑ y, (law L m a).mass y * Dynamics.statePotential a y) =
          ∑ y, (law L m a).mass y * Dynamics.statePotential a z := by
        apply Finset.sum_congr rfl
        intro y hy
        by_cases hymem : y ∈ potentialMaximizers L m a
        · have hymax :=
            (mem_potentialMaximizers_iff a y).1 hymem
          have heq : Dynamics.statePotential a y =
              Dynamics.statePotential a z :=
            le_antisymm (hzmax y) (hymax z)
          rw [heq]
        · rw [law_mass, if_neg hymem]
          simp
      _ = Dynamics.statePotential a z := by
        rw [← Finset.sum_mul, (law L m a).sum_mass, one_mul]
  rw [hexpect]
  exact hzmax x


/-! All-horizon estimates with the current policy and constants. -/

/-- A maximal initial potential removes the endpoint term from the energy bound. -/
theorem finite_transport_energy_estimate_of_maximal_potential
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (haL : a = 48 * (L : ℝ))
    (μ₀ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hmax : ∀ x : InventoryState (DyadicNode L) m,
      Dynamics.statePotential a x ≤ μ₀.expect (Dynamics.statePotential a))
    (T : ℕ) (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
      ((Dynamics.kernel a ha hm).iterate t μ₀).expect
        (Dynamics.stateTransportEnergy a)) / (T : ℝ) ≤
      20 * a ^ 2 / (m : ℝ) ^ 2 := by
  have hmaster := Dynamics.master_energy_estimate a ha hm haL μ₀ T hT
  have hterminal :
      ((Dynamics.kernel a ha hm).iterate T μ₀).expect (Dynamics.statePotential a) ≤
        μ₀.expect (Dynamics.statePotential a) := by
    simpa only [FiniteLaw.expect_const] using
      ((Dynamics.kernel a ha hm).iterate T μ₀).expect_mono hmax
  have hcoef : 0 ≤ 960 * a / (17 * (T : ℝ)) := by positivity
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos hcoef (sub_nonpos.mpr hterminal)
  have hroot := mul_le_mul_of_nonneg_left (Dynamics.rootEnergy_le a ha hm)
    (show (0 : ℝ) ≤ 20 * a ^ 2 by positivity)
  simp only [mul_one_div] at hroot
  linarith

/-- RMS of the squared-cost envelope for any invariant, potential-maximal law. -/
theorem average_rms_squaredCostEnvelope_le_of_maximal_potential
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (haL : a = 48 * (L : ℝ))
    (μ₀ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hmax : ∀ x : InventoryState (DyadicNode L) m,
      Dynamics.statePotential a x ≤ μ₀.expect (Dynamics.statePotential a))
    (hinv : ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant μ₀ (TreeSymmetry.inventorySwap d.isLt v))
    (T : ℕ) (hT : 0 < T) :
    Real.sqrt ((∑ t ∈ Finset.range T,
      ((Dynamics.kernel a ha hm).iterate t μ₀).expect
        (Transport.stateSquaredCostEnvelope a)) / (T : ℝ)) ≤
      dyadicCellWidth L + Real.sqrt (5 / 3) * a / (m : ℝ) := by
  have hrms := Transport.sqrt_average_stateSquaredCostEnvelope_le a
    (fun t => (Dynamics.kernel a ha hm).iterate t μ₀) T hT
    (fun t => Transport.iterate_lawInvariant_of_swapInvariant a ha hm μ₀ hinv t)
  have henergy := finite_transport_energy_estimate_of_maximal_potential
    a ha hm haL μ₀ hmax T hT
  have hroot := Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left henergy (by norm_num : (0 : ℝ) ≤ 1 / 12))
  have hid : (1 / 12 : ℝ) * (20 * a ^ 2 / (m : ℝ) ^ 2) =
      (5 / 3 : ℝ) * (a / (m : ℝ)) ^ 2 := by ring
  rw [hid, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5 / 3),
    Real.sqrt_sq (by positivity : 0 ≤ a / (m : ℝ))] at hroot
  calc
    _ ≤ dyadicCellWidth L + Real.sqrt ((1 / 12) *
      ((∑ t ∈ Finset.range T, ((Dynamics.kernel a ha hm).iterate t μ₀).expect
        (Dynamics.stateTransportEnergy a)) / (T : ℝ))) := hrms
    _ ≤ dyadicCellWidth L + Real.sqrt (5 / 3) * (a / (m : ℝ)) :=
      add_le_add le_rfl hroot
    _ = _ := by ring

def parameterizedLaw (m : ℕ) :
    FiniteLaw (InventoryState (DyadicNode (treeDepth m)) m) :=
  law (treeDepth m) m (parameterA m : ℝ)

theorem parameterizedLaw_average_rms_squaredCostEnvelope_le
    {m T : ℕ} (hm : 2 ≤ m) (hT : 0 < T) :
    Real.sqrt ((∑ t ∈ Finset.range T,
      ((parameterizedKernel m hm).iterate t (parameterizedLaw m)).expect
        (parameterizedSquaredCostEnvelope m)) / (T : ℝ)) ≤
      1 / (m : ℝ) + Real.sqrt (5 / 3) * (parameterA m : ℝ) / (m : ℝ) := by
  have hbound := average_rms_squaredCostEnvelope_le_of_maximal_potential
    (parameterA m : ℝ) (parameterA_cast_pos hm) (by omega) (parameterA_eq_depth m)
    (parameterizedLaw m) (statePotential_le_law_expect _ _ _)
    (fun d v => lawInvariant_inventorySwap d.isLt v _) T hT
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hwidth : dyadicCellWidth (treeDepth m) ≤ 1 / (m : ℝ) := by
    change 1 / (leafCount m : ℝ) ≤ 1 / (m : ℝ)
    exact one_div_le_one_div_of_le hmR (by exact_mod_cast le_leafCount m)
  exact hbound.trans (add_le_add hwidth le_rfl)

/-- Equal leaf counts give a maximal initial potential whenever they are possible. -/
theorem equal_counts_maximal (hdiv : 2 ^ L ∣ m) (a : ℝ) (ha : 0 < a)
    (x : InventoryState (DyadicNode L) m) :
    Dynamics.statePotential a x ≤
      (FD1D.Balanced.law hdiv).expect (Dynamics.statePotential a) := by
  simp only [FD1D.Balanced.law, FiniteLaw.expect, FiniteLaw.mass_dirac,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simpa [Dynamics.statePotential, Dynamics.countLabel,
    HierarchicalDynamics.statePotential, HierarchicalDynamics.countLabel,
    Dynamics.aggregatedInventory] using
    FD1D.Balanced.statePotential_le_inventory hdiv (half_pos ha) x

theorem equal_counts_average_rms_squaredCostEnvelope_le
    (hdiv : 2 ^ L ∣ m) (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (haL : a = 48 * (L : ℝ)) (T : ℕ) (hT : 0 < T) :
    Real.sqrt ((∑ t ∈ Finset.range T,
      ((Dynamics.kernel a ha hm).iterate t (FD1D.Balanced.law hdiv)).expect
        (Transport.stateSquaredCostEnvelope a)) / (T : ℝ)) ≤
      dyadicCellWidth L + Real.sqrt (5 / 3) * a / (m : ℝ) :=
  average_rms_squaredCostEnvelope_le_of_maximal_potential a ha hm haL _
    (equal_counts_maximal hdiv a ha)
    (fun d v => FD1D.Balanced.lawInvariant_inventorySwap hdiv d.isLt v) T hT

end

end TightBound.Balanced
