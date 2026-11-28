import TightBound.Local
import TightBound.TreeEstimates

/-! The concrete harmonic-feedback policy on the complete dyadic tree. -/

open FD1D
open scoped BigOperators

namespace TightBound.TreePolicy

noncomputable section

variable {L m : ℕ}

def inventory (I : AggregatedInventory L m) (d : ℕ) (v : DyadicNode d) : ℝ :=
  I.count d v

def intervalMass (d : ℕ) (v : DyadicNode d) : ℝ := nodeMass d v

def rate (I : AggregatedInventory L m) (a : ℝ) (d : ℕ) (v : DyadicNode d) : ℝ :=
  Local.h a (intervalMass d v) (I.count d v)

abbrev regularizedMass := @rate

private def childMass (a p q : ℝ) (x y : ℕ) (side : Fin 2) : ℝ :=
  if side = 0 then Local.massLeft a p q x y else Local.massRight a p q x y

/-- Deletion masses propagated by the harmonic-feedback split.
The unused zero-total case is assigned zero mass. -/
def deletionMass (I : AggregatedInventory L m) (a : ℝ) :
    ∀ d, DyadicNode d → ℝ
  | 0, _ => if m = 0 then 0 else 1
  | d + 1, w =>
      let z := (childrenEquiv d).symm w
      childMass a (intervalMass d z.1) (deletionMass I a d z.1)
        (I.count (d + 1) (leftChild z.1))
        (I.count (d + 1) (rightChild z.1)) z.2

def discrepancy (I : AggregatedInventory L m) (a : ℝ) (d : ℕ)
    (v : DyadicNode d) : ℝ :=
  Local.discrepancy a (intervalMass d v) (deletionMass I a d v)

def bellmanValue (I : AggregatedInventory L m) (a : ℝ) (d : ℕ)
    (v : DyadicNode d) : ℝ :=
  Local.B (rate I a d v) (discrepancy I a d v)

def imbalance (I : AggregatedInventory L m) (a : ℝ) (d : ℕ)
    (v : DyadicNode d) : ℝ :=
  deletionMass I a (d + 1) (leftChild v) -
    deletionMass I a (d + 1) (rightChild v)

@[simp] theorem intervalMass_root : intervalMass 0 dyadicRoot = 1 := by
  simp [intervalMass]

@[simp] theorem intervalMass_leftChild (d : ℕ) (v : DyadicNode d) :
    intervalMass (d + 1) (leftChild v) = intervalMass d v / 2 := by
  simp [intervalMass]

@[simp] theorem intervalMass_rightChild (d : ℕ) (v : DyadicNode d) :
    intervalMass (d + 1) (rightChild v) = intervalMass d v / 2 := by
  simp [intervalMass]

@[simp] theorem deletionMass_leftChild (I : AggregatedInventory L m) (a : ℝ)
    (d : ℕ) (v : DyadicNode d) :
    deletionMass I a (d + 1) (leftChild v) =
      Local.massLeft a (intervalMass d v) (deletionMass I a d v)
        (I.count (d + 1) (leftChild v))
        (I.count (d + 1) (rightChild v)) := by
  simp [deletionMass, childMass, leftChild]

@[simp] theorem deletionMass_rightChild (I : AggregatedInventory L m) (a : ℝ)
    (d : ℕ) (v : DyadicNode d) :
    deletionMass I a (d + 1) (rightChild v) =
      Local.massRight a (intervalMass d v) (deletionMass I a d v)
        (I.count (d + 1) (leftChild v))
        (I.count (d + 1) (rightChild v)) := by
  simp [deletionMass, childMass, rightChild, show (1 : Fin 2) ≠ 0 by decide]

theorem deletionMass_children (I : AggregatedInventory L m) (a : ℝ)
    (d : ℕ) (_hdL : d < L) (v : DyadicNode d) :
    deletionMass I a d v =
      deletionMass I a (d + 1) (leftChild v) +
        deletionMass I a (d + 1) (rightChild v) := by
  rw [deletionMass_leftChild, deletionMass_rightChild, Local.mass_sum]

theorem deletionMass_root (I : AggregatedInventory L m) (a : ℝ) (hm : 0 < m) :
    deletionMass I a 0 dyadicRoot = 1 := by
  simp [deletionMass, hm.ne']

theorem inventory_children (I : AggregatedInventory L m)
    (d : ℕ) (hdL : d < L) (v : DyadicNode d) :
    inventory I d v = inventory I (d + 1) (leftChild v) +
      inventory I (d + 1) (rightChild v) := by
  unfold inventory
  exact_mod_cast I.count_children d hdL v

theorem rate_pos (I : AggregatedInventory L m) {a : ℝ}
    (ha : 0 < a) (d : ℕ) (v : DyadicNode d) :
    0 < rate I a d v := Local.h_pos ha (nodeMass_pos d v) _

theorem intervalMass_eq_count_add_half_mul_rate
    (I : AggregatedInventory L m) {a : ℝ} (ha : 0 < a)
    (d : ℕ) (v : DyadicNode d) :
    intervalMass d v = (inventory I d v + a / 2) * rate I a d v := by
  exact (Local.h_mul_denominator ha (I.count d v)).symm.trans (mul_comm _ _)

theorem intervalMass_le_count_add_half_mul_rate
    (I : AggregatedInventory L m) {a : ℝ} (ha : 0 < a)
    (_hm : 0 < m) {d : ℕ} (_hdL : d ≤ L) (v : DyadicNode d) :
    intervalMass d v ≤ (inventory I d v + a / 2) * rate I a d v :=
  (intervalMass_eq_count_add_half_mul_rate I ha d v).le

theorem inventory_mul_rate_le_deletionMass
    (I : AggregatedInventory L m) {a : ℝ} (ha : 0 < a) (hm : 0 < m) :
    ∀ d, d ≤ L → ∀ v, inventory I d v * rate I a d v ≤ deletionMass I a d v := by
  intro d
  induction d with
  | zero =>
      intro _ v
      have hv : v = dyadicRoot := Fin.eq_zero v
      subst v
      rw [deletionMass_root I a hm]
      have hid := intervalMass_eq_count_add_half_mul_rate I ha 0 dyadicRoot
      rw [intervalMass_root] at hid
      have hp := rate_pos I ha 0 dyadicRoot
      nlinarith [mul_nonneg ha.le hp.le]
  | succ d ih =>
      intro hdL w
      let z := (childrenEquiv d).symm w
      have hz := (childrenEquiv d).apply_symm_apply w
      have hp := ih (by omega) z.1
      have hc := I.count_children d (by omega) z.1
      have hp' :
          ((I.count (d + 1) (leftChild z.1) +
              I.count (d + 1) (rightChild z.1) : ℕ) : ℝ) *
            Local.h a (intervalMass d z.1)
              (I.count (d + 1) (leftChild z.1) +
                I.count (d + 1) (rightChild z.1)) ≤ deletionMass I a d z.1 := by
        simpa only [inventory, rate, hc] using hp
      have hs := Local.local_invariants ha (nodeMass_pos d z.1) _ _ hp'
      change childrenEquiv d z = w at hz
      rw [← hz]
      rcases z with ⟨v, side⟩
      fin_cases side
      · change inventory I (d + 1) (leftChild v) * rate I a (d + 1) (leftChild v) ≤
          deletionMass I a (d + 1) (leftChild v)
        simpa only [inventory, rate, intervalMass_leftChild,
          deletionMass_leftChild, intervalMass, nodeMass_leftChild] using hs.1
      · change inventory I (d + 1) (rightChild v) * rate I a (d + 1) (rightChild v) ≤
          deletionMass I a (d + 1) (rightChild v)
        simpa only [inventory, rate, intervalMass_rightChild,
          deletionMass_rightChild, intervalMass, nodeMass_rightChild] using hs.2

theorem discrepancy_le_half (I : AggregatedInventory L m) {a : ℝ}
    (ha : 0 < a) (hm : 0 < m) {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    discrepancy I a d v ≤ rate I a d v / 2 :=
  (Local.invariant_iff ha _).mp (inventory_mul_rate_le_deletionMass I ha hm d hdL v)

theorem deletionMass_nonneg (I : AggregatedInventory L m) {a : ℝ}
    (ha : 0 < a) (hm : 0 < m) {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    0 ≤ deletionMass I a d v :=
  (mul_nonneg (Nat.cast_nonneg _) (rate_pos I ha d v).le).trans
    (inventory_mul_rate_le_deletionMass I ha hm d hdL v)

theorem deletionMass_eq_zero_of_count_eq_zero
    (I : AggregatedInventory L m) (a : ℝ) :
    ∀ d, d ≤ L → ∀ v, I.count d v = 0 → deletionMass I a d v = 0 := by
  intro d
  induction d with
  | zero =>
      intro _ v hv
      have hv' : v = dyadicRoot := Fin.eq_zero v
      subst v
      rw [I.count_root] at hv
      simp [deletionMass, hv]
  | succ d ih =>
      intro hdL w hw
      let z := (childrenEquiv d).symm w
      have hz : childrenEquiv d z = w := (childrenEquiv d).apply_symm_apply w
      have hempty :
          I.count (d + 1) (leftChild z.1) +
            I.count (d + 1) (rightChild z.1) = 0 → deletionMass I a d z.1 = 0 := by
        intro hzero
        apply ih (by omega)
        rw [I.count_children d (by omega) z.1]
        exact hzero
      have hs := Local.mass_zero_of_count_zero a (intervalMass d z.1)
        (deletionMass I a d z.1) _ _ hempty
      rw [← hz] at hw ⊢
      rcases z with ⟨v, side⟩
      fin_cases side
      · change deletionMass I a (d + 1) (leftChild v) = 0
        rw [deletionMass_leftChild]
        exact hs.1 hw
      · change deletionMass I a (d + 1) (rightChild v) = 0
        rw [deletionMass_rightChild]
        exact hs.2 hw

theorem leaf_deletionMass_eq_zero_of_count_eq_zero
    (I : AggregatedInventory L m) (a : ℝ) (v : DyadicNode L)
    (hv : I.count L v = 0) : deletionMass I a L v = 0 :=
  deletionMass_eq_zero_of_count_eq_zero I a L le_rfl v hv

theorem leaf_deletionMass_pos_of_count_pos
    (I : AggregatedInventory L m) {a : ℝ} (ha : 0 < a) (hm : 0 < m)
    (v : DyadicNode L) (hv : 0 < I.count L v) : 0 < deletionMass I a L v :=
  (mul_pos (show (0 : ℝ) < inventory I L v by unfold inventory; exact_mod_cast hv)
    (rate_pos I ha L v)).trans_le
    (inventory_mul_rate_le_deletionMass I ha hm L le_rfl v)

theorem sum_deletionMass (I : AggregatedInventory L m) {a : ℝ}
    (_ha : 0 < a) (hm : 0 < m) {d : ℕ} (hdL : d ≤ L) :
    ∑ v, deletionMass I a d v = 1 := by
  let q : CoherentTreeLabel L ℝ :=
    { value := deletionMass I a
      children := deletionMass_children I a }
  change levelSum q.value d = 1
  rw [q.levelSum_eq_root hdL]
  exact deletionMass_root I a hm

theorem discrepancy_root (I : AggregatedInventory L m) {a : ℝ}
    (_ha : 0 < a) (hm : 0 < m) : discrepancy I a 0 dyadicRoot = 0 := by
  simp [discrepancy, Local.discrepancy, deletionMass_root I a hm]

theorem rate_root (I : AggregatedInventory L m) (a : ℝ) :
    rate I a 0 dyadicRoot = 1 / ((m : ℝ) + a / 2) := by
  simp [rate, Local.h, I.count_root]

theorem bellmanValue_nonpos (I : AggregatedInventory L m) {a : ℝ}
    (ha : 0 < a) (hm : 0 < m) {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    bellmanValue I a d v ≤ 0 :=
  LocalAlgebra.B_nonpos (rate_pos I ha d v).le (discrepancy_le_half I ha hm hdL v)

theorem bellmanValue_root_eq (I : AggregatedInventory L m) {a : ℝ}
    (ha : 0 < a) (hm : 0 < m) :
    bellmanValue I a 0 dyadicRoot = -(rate I a 0 dyadicRoot ^ 2) / 3 := by
  rw [bellmanValue, discrepancy_root I ha hm]
  exact LocalAlgebra.B_root _

private theorem parent_local_hypotheses (I : AggregatedInventory L m) {a : ℝ}
    (ha : 0 < a) (hm : 0 < m) (d : ℕ) (hdL : d < L) (v : DyadicNode d) :
    let x := I.count (d + 1) (leftChild v)
    let y := I.count (d + 1) (rightChild v)
    ((x + y : ℕ) : ℝ) * Local.h a (intervalMass d v) (x + y) ≤
        deletionMass I a d v ∧
      (x + y = 0 → deletionMass I a d v = 0) := by
  dsimp
  rw [← I.count_children d hdL v]
  exact ⟨inventory_mul_rate_le_deletionMass I ha hm d hdL.le v,
    deletionMass_eq_zero_of_count_eq_zero I a d hdL.le v⟩

theorem local_bellman_inequality (I : AggregatedInventory L m) {a : ℝ}
    (ha : 0 < a) (hm : 0 < m) (d : ℕ) (hdL : d < L) (v : DyadicNode d) :
    imbalance I a d v ^ 2 / (30 * a ^ 2) ≤
      childAverage (fun d v => discrepancy I a d v * rate I a d v) d v +
        childAverage (bellmanValue I a) d v - bellmanValue I a d v := by
  obtain ⟨hq, he⟩ := parent_local_hypotheses I ha hm d hdL v
  have hs := Local.local_bellman_inequality ha (nodeMass_pos d v) _ _ hq he
  simp only [childAverage, imbalance, bellmanValue, discrepancy, rate,
    intervalMass_leftChild, intervalMass_rightChild,
    deletionMass_leftChild, deletionMass_rightChild, I.count_children d hdL v, intervalMass, nodeMass_leftChild, nodeMass_rightChild]
  convert hs using 1 <;> ring

theorem local_rate_inequality (I : AggregatedInventory L m) {a : ℝ}
    (ha : 0 < a) (hm : 0 < m) (d : ℕ) (hdL : d < L) (v : DyadicNode d) :
    childAverage (fun d v => rate I a d v ^ 2) d v - rate I a d v ^ 2 ≤
      3 * imbalance I a d v ^ 2 / (4 * a ^ 2) := by
  obtain ⟨hq, he⟩ := parent_local_hypotheses I ha hm d hdL v
  have hs := Local.local_rate_inequality ha (nodeMass_pos d v) _ _ hq he
  simpa only [childAverage, imbalance, rate, intervalMass_leftChild,
    intervalMass_rightChild, deletionMass_leftChild, deletionMass_rightChild,
    I.count_children d hdL v, intervalMass, nodeMass_leftChild, nodeMass_rightChild] using hs

def transportEnergy (I : AggregatedInventory L m) (a : ℝ) : ℝ :=
  internalWeightedSum (fun d v => imbalance I a d v ^ 2) L

def restoringDrift (I : AggregatedInventory L m) (a : ℝ) : ℝ :=
  bellmanDrift L (a / 2) (inventory I) (deletionMass I a)

theorem restoringDrift_div (I : AggregatedInventory L m) {a : ℝ} (_ha : 0 < a) :
    restoringDrift I a / a =
      nonrootWeightedSum (fun d v => discrepancy I a d v * rate I a d v) L := by
  unfold restoringDrift bellmanDrift nonrootWeightedSum weightedLevel
  unfold discrepancy Local.discrepancy rate Local.h intervalMass inventory
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem deterministic_aggregate_estimate
    (I : AggregatedInventory L m) {a : ℝ} (ha : 0 < a) (hm : 0 < m) :
    transportEnergy I a / (30 * a) - a * rate I a 0 dyadicRoot ^ 2 / 3 ≤
      restoringDrift I a := by
  have hs := TightBound.aggregate_local_bellman L ha (rate I a)
    (discrepancy I a) (imbalance I a) (bellmanValue I a)
    (local_bellman_inequality I ha hm)
    (bellmanValue_nonpos I ha hm le_rfl)
    (bellmanValue_root_eq I ha hm)
  rw [← restoringDrift_div I ha] at hs
  change transportEnergy I a / (30 * a ^ 2) - rate I a 0 dyadicRoot ^ 2 / 3 ≤
    restoringDrift I a / a at hs
  have hm' := (le_div_iff₀ ha).mp hs
  calc
    transportEnergy I a / (30 * a) - a * rate I a 0 dyadicRoot ^ 2 / 3 =
        (transportEnergy I a / (30 * a ^ 2) - rate I a 0 dyadicRoot ^ 2 / 3) * a := by
      field_simp [ha.ne']
      <;> ring
    _ ≤ restoringDrift I a := hm'

theorem rateEnergy_bound (I : AggregatedInventory L m) {a : ℝ}
    (ha : 0 < a) (hm : 0 < m) {k : ℕ} (hk : k ≤ L) :
    hazardEnergy (rate I a) k ≤ rate I a 0 dyadicRoot ^ 2 +
      3 * transportEnergy I a / (4 * a ^ 2) :=
  TightBound.level_energy_bound L ha (rate I a) (imbalance I a)
    (local_rate_inequality I ha hm) hk

end

end TightBound.TreePolicy
