import FD1D.Dynamics
import FD1D.Symmetry

namespace FD1D

noncomputable section

open scoped BigOperators

namespace Balanced

/-! ## Discrete concavity of the harmonic potential -/

/-- The harmonic potential with a supporting linear function at `k` removed. -/
def adjustedPotential (a : ℝ) (k n : ℕ) : ℝ :=
  harmonicPotential a n - (n : ℝ) / ((k : ℝ) + 1 + a)

private theorem adjustedPotential_succ_sub
    (a : ℝ) (k n : ℕ) :
    adjustedPotential a k (n + 1) - adjustedPotential a k n =
      1 / ((n : ℝ) + 1 + a) - 1 / ((k : ℝ) + 1 + a) := by
  rw [adjustedPotential, adjustedPotential, harmonicPotential_succ]
  push_cast
  ring

private theorem adjustedPotential_step_nonneg
    {a : ℝ} (ha : 0 < a) {k n : ℕ} (hnk : n < k) :
    adjustedPotential a k n ≤ adjustedPotential a k (n + 1) := by
  have hnpos : 0 < (n : ℝ) + 1 + a := by positivity
  have hnk' : (n : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Nat.le_of_lt hnk
  have hden :
      (n : ℝ) + 1 + a ≤ (k : ℝ) + 1 + a := by
    linarith
  have hinv :
      1 / ((k : ℝ) + 1 + a) ≤ 1 / ((n : ℝ) + 1 + a) :=
    one_div_le_one_div_of_le hnpos hden
  have hstep := adjustedPotential_succ_sub a k n
  linarith

private theorem adjustedPotential_step_nonpos
    {a : ℝ} (ha : 0 < a) {k n : ℕ} (hkn : k ≤ n) :
    adjustedPotential a k (n + 1) ≤ adjustedPotential a k n := by
  have hkpos : 0 < (k : ℝ) + 1 + a := by positivity
  have hkn' : (k : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hkn
  have hden :
      (k : ℝ) + 1 + a ≤ (n : ℝ) + 1 + a := by
    linarith
  have hinv :
      1 / ((n : ℝ) + 1 + a) ≤ 1 / ((k : ℝ) + 1 + a) :=
    one_div_le_one_div_of_le hkpos hden
  have hstep := adjustedPotential_succ_sub a k n
  linarith

/--
The adjusted harmonic potential is maximized at the supporting point `k`.
This is the decreasing-increment statement used in the balancing argument.
-/
theorem adjustedPotential_le_at
    {a : ℝ} (ha : 0 < a) (k n : ℕ) :
    adjustedPotential a k n ≤ adjustedPotential a k k := by
  rcases le_total n k with hnk | hkn
  · have hwalk :
        ∀ j, n ≤ j → j ≤ k →
          adjustedPotential a k n ≤ adjustedPotential a k j := by
      intro j hnj
      induction j, hnj using Nat.le_induction with
      | base =>
          intro _
          exact le_rfl
      | succ j hnj ih =>
          intro hjk
          exact (ih (by omega)).trans
            (adjustedPotential_step_nonneg ha (by omega))
    exact hwalk k hnk le_rfl
  · induction n, hkn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hkn ih =>
        exact (adjustedPotential_step_nonpos ha hkn).trans ih

/--
Among `Fintype.card ι` nonnegative integer counts with total
`Fintype.card ι * k`, equal counts maximize the sum of harmonic potentials.
-/
theorem sum_harmonicPotential_le_equal
    {ι : Type*} [Fintype ι]
    {a : ℝ} (ha : 0 < a) (f : ι → ℕ) (k : ℕ)
    (hsum : ∑ i, f i = Fintype.card ι * k) :
    ∑ i, harmonicPotential a (f i) ≤
      ∑ _i : ι, harmonicPotential a k := by
  have hadjusted :
      ∑ i, adjustedPotential a k (f i) ≤
        ∑ _i : ι, adjustedPotential a k k :=
    Finset.sum_le_sum fun i _ => adjustedPotential_le_at ha k (f i)
  have htotalNat :
      ∑ i, f i = ∑ _i : ι, k := by
    simpa using hsum
  have htotalReal :
      ∑ i, (f i : ℝ) = ∑ _i : ι, (k : ℝ) := by
    exact_mod_cast htotalNat
  have hlinear :
      ∑ i, (f i : ℝ) / ((k : ℝ) + 1 + a) =
        ∑ _i : ι, (k : ℝ) / ((k : ℝ) + 1 + a) := by
    rw [← Finset.sum_div, ← Finset.sum_div, htotalReal]
  simp only [adjustedPotential, Finset.sum_sub_distrib] at hadjusted
  linarith

/-! ## The equal-count inventory -/

/-- The fixed-total leaf inventory having the same count in every leaf. -/
def inventory {L m : ℕ} (hdiv : 2 ^ L ∣ m) :
    InventoryState (DyadicNode L) m where
  val _ := m / 2 ^ L
  property := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel hdiv

@[simp] theorem inventory_count
    {L m : ℕ} (hdiv : 2 ^ L ∣ m) (v : DyadicNode L) :
    (inventory hdiv).1 v = m / 2 ^ L :=
  rfl

/-- Every node at depth `d` contains the same number of balanced leaves. -/
theorem countLabel_inventory
    {L m : ℕ} (hdiv : 2 ^ L ∣ m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    HierarchicalDynamics.countLabel (inventory hdiv) d v =
      2 ^ (L - d) * (m / 2 ^ L) := by
  rw [HierarchicalDynamics.countLabel,
    HierarchicalDynamics.aggregatedInventory_count (inventory hdiv) hdL v]
  simp [inventory, card_leafBlock]

private theorem level_card_mul_balancedCount
    {L m : ℕ} (hdiv : 2 ^ L ∣ m)
    {d : ℕ} (hdL : d ≤ L) :
    Fintype.card (DyadicNode d) *
        (2 ^ (L - d) * (m / 2 ^ L)) = m := by
  rw [show Fintype.card (DyadicNode d) = 2 ^ d by simp]
  calc
    2 ^ d * (2 ^ (L - d) * (m / 2 ^ L)) =
        (2 ^ d * 2 ^ (L - d)) * (m / 2 ^ L) := by ac_rfl
    _ = 2 ^ L * (m / 2 ^ L) := by
      rw [← pow_add, Nat.add_sub_of_le hdL]
    _ = (m / 2 ^ L) * 2 ^ L := by ac_rfl
    _ = m := Nat.div_mul_cancel hdiv

/-- Paper form of the balanced aggregate count: every depth-`d` node has `m/2^d`. -/
theorem countLabel_inventory_eq_div
    {L m : ℕ} (hdiv : 2 ^ L ∣ m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    HierarchicalDynamics.countLabel (inventory hdiv) d v = m / 2 ^ d := by
  rw [countLabel_inventory hdiv hdL v]
  have htotal := level_card_mul_balancedCount hdiv hdL
  simp only [Fintype.card_fin] at htotal
  have hm :
      m = (2 ^ (L - d) * (m / 2 ^ L)) * 2 ^ d := by
    calc
      m = 2 ^ d * (2 ^ (L - d) * (m / 2 ^ L)) := htotal.symm
      _ = (2 ^ (L - d) * (m / 2 ^ L)) * 2 ^ d := by ac_rfl
  exact (Nat.div_eq_of_eq_mul_left (by positivity) hm).symm

/-- Equal counts maximize the harmonic-potential sum on every tree level. -/
theorem level_harmonicPotential_le_inventory
    {L m : ℕ} (hdiv : 2 ^ L ∣ m)
    {a : ℝ} (ha : 0 < a)
    (x : InventoryState (DyadicNode L) m)
    {d : ℕ} (hdL : d ≤ L) :
    ∑ v : DyadicNode d,
        harmonicPotential a (HierarchicalDynamics.countLabel x d v) ≤
      ∑ v : DyadicNode d,
        harmonicPotential a
          (HierarchicalDynamics.countLabel (inventory hdiv) d v) := by
  let k := 2 ^ (L - d) * (m / 2 ^ L)
  have hsum :
      ∑ v : DyadicNode d, HierarchicalDynamics.countLabel x d v =
        Fintype.card (DyadicNode d) * k := by
    calc
      ∑ v : DyadicNode d, HierarchicalDynamics.countLabel x d v = m := by
        exact (HierarchicalDynamics.aggregatedInventory x).level_count_eq hdL
      _ = Fintype.card (DyadicNode d) * k :=
        (level_card_mul_balancedCount hdiv hdL).symm
  have hmajor :=
    sum_harmonicPotential_le_equal ha
      (fun v : DyadicNode d => HierarchicalDynamics.countLabel x d v) k hsum
  simpa only [k, countLabel_inventory hdiv hdL] using hmajor

/--
The equal-leaf state globally maximizes the harmonic tree potential among all
fixed-total inventory states.
-/
theorem statePotential_le_inventory
    {L m : ℕ} (hdiv : 2 ^ L ∣ m)
    {a : ℝ} (ha : 0 < a)
    (x : InventoryState (DyadicNode L) m) :
    HierarchicalDynamics.statePotential a x ≤
      HierarchicalDynamics.statePotential a (inventory hdiv) := by
  unfold HierarchicalDynamics.statePotential globalHarmonicPotential
  apply Finset.sum_le_sum
  intro d hd
  have hdL : d + 1 ≤ L := by
    exact Nat.succ_le_iff.mpr (Finset.mem_range.mp hd)
  let c : ℝ := (((2 : ℝ) ^ (d + 1))⁻¹) ^ 2
  change
    ∑ v : DyadicNode (d + 1),
        c * harmonicPotential a (HierarchicalDynamics.countLabel x (d + 1) v) ≤
      ∑ v : DyadicNode (d + 1),
        c * harmonicPotential a
          (HierarchicalDynamics.countLabel (inventory hdiv) (d + 1) v)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (level_harmonicPotential_le_inventory hdiv ha x hdL) (sq_nonneg _)

/-! ## Tree invariance -/

/-- The equal-count state is fixed by every permutation of the leaves. -/
theorem inventoryPerm_eq
    {L m : ℕ} (hdiv : 2 ^ L ∣ m)
    (e : Equiv.Perm (DyadicNode L)) :
    TreeSymmetry.inventoryPerm e (inventory hdiv) = inventory hdiv := by
  apply InventoryState.ext
  intro v
  rfl

/-- In particular, every child-subtree swap fixes the equal-count state. -/
theorem inventorySwap_eq
    {d L m : ℕ} (hdiv : 2 ^ L ∣ m)
    (hdL : d < L) (v : DyadicNode d) :
    TreeSymmetry.inventorySwap hdL v (inventory hdiv) = inventory hdiv :=
  inventoryPerm_eq hdiv (TreeSymmetry.leafSwap hdL v)

/-- The point law concentrated on the equal-count state. -/
def law {L m : ℕ} (hdiv : 2 ^ L ∣ m) :
    FiniteLaw (InventoryState (DyadicNode L) m) :=
  FiniteLaw.dirac (inventory hdiv)

private theorem dirac_lawInvariant_of_fixed
    {α : Type*} [Fintype α] [DecidableEq α]
    (e : Equiv.Perm α) (x : α) (hfix : e x = x) :
    FiniteKernel.LawInvariant (FiniteLaw.dirac x) e := by
  intro y
  have heq : e y = x ↔ y = x := by
    constructor
    · intro h
      apply e.injective
      simpa [hfix] using h
    · rintro rfl
      exact hfix
  simp only [FiniteLaw.mass_dirac]
  simp [heq]

/-- The balanced point law is invariant under every leaf permutation. -/
theorem lawInvariant_inventoryPerm
    {L m : ℕ} (hdiv : 2 ^ L ∣ m)
    (e : Equiv.Perm (DyadicNode L)) :
    FiniteKernel.LawInvariant (law hdiv)
      (TreeSymmetry.inventoryPerm e) := by
  unfold law
  exact dirac_lawInvariant_of_fixed _ _
    (inventoryPerm_eq hdiv e)

/-- The balanced point law is invariant under every tree child swap. -/
theorem lawInvariant_inventorySwap
    {d L m : ℕ} (hdiv : 2 ^ L ∣ m)
    (hdL : d < L) (v : DyadicNode d) :
    FiniteKernel.LawInvariant (law hdiv)
      (TreeSymmetry.inventorySwap hdL v) := by
  exact lawInvariant_inventoryPerm hdiv (TreeSymmetry.leafSwap hdL v)

/-- Equivariance of a kernel propagates balanced tree invariance to every iterate. -/
theorem iterate_lawInvariant_inventorySwap
    {d L m : ℕ} (hdiv : 2 ^ L ∣ m)
    (K : FiniteKernel (InventoryState (DyadicNode L) m))
    (hdL : d < L) (v : DyadicNode d)
    (hK : K.Equivariant (TreeSymmetry.inventorySwap hdL v))
    (n : ℕ) :
    FiniteKernel.LawInvariant (K.iterate n (law hdiv))
      (TreeSymmetry.inventorySwap hdL v) :=
  FiniteKernel.iterate_lawInvariant hK
    (lawInvariant_inventorySwap hdiv hdL v) n

end Balanced

end

end FD1D
