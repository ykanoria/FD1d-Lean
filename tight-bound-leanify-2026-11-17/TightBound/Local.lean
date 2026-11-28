import TightBound.LocalAlgebra
import Mathlib.Tactic.FieldSimp

namespace TightBound.Local

noncomputable section

/-- Regularized inverse inventory from the November 17 manuscript. -/
def h (a p : ℝ) (N : ℕ) : ℝ := p / ((N : ℝ) + a / 2)

def discrepancy (a p q : ℝ) : ℝ := (p - q) / a

abbrev B := LocalAlgebra.B

/-- The spatially left deletion mass, including forced empty-child routing. -/
def massLeft (a p q : ℝ) (x y : ℕ) : ℝ :=
  if y = 0 then q else if x = 0 then 0
  else (q + a * (h a (p / 2) y - h a (p / 2) x)) / 2

def massRight (a p q : ℝ) (x y : ℕ) : ℝ :=
  q - massLeft a p q x y

theorem mass_sum (a p q : ℝ) (x y : ℕ) :
    massLeft a p q x y + massRight a p q x y = q := by
  unfold massRight
  ring

theorem h_pos {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (N : ℕ) :
    0 < h a p N := by
  unfold h
  positivity

theorem h_mul_denominator {a p : ℝ} (ha : 0 < a) (N : ℕ) :
    h a p N * ((N : ℝ) + a / 2) = p := by
  unfold h
  have hn : (N : ℝ) + a / 2 ≠ 0 := by positivity
  exact div_mul_cancel₀ p hn

theorem h_child_ge_half {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (x y : ℕ) :
    h a p (x + y) / 2 ≤ h a (p / 2) x := by
  unfold h
  rw [div_div]
  apply (div_le_div_iff₀ (by positivity)
    (by positivity : (0 : ℝ) < (x : ℝ) + a / 2)).2
  push_cast
  nlinarith [mul_nonneg hp.le (Nat.cast_nonneg y : (0 : ℝ) ≤ y)]

theorem h_child_same {a p : ℝ} (ha : 0 < a) (N : ℕ) :
    h a (p / 2) N = h a p N / 2 := by
  unfold h
  ring

theorem invariant_iff {a p q : ℝ} (ha : 0 < a) (N : ℕ) :
    (N : ℝ) * h a p N ≤ q ↔ discrepancy a p q ≤ h a p N / 2 := by
  have hid := h_mul_denominator (p := p) ha N
  unfold discrepancy
  rw [div_le_iff₀ ha]
  constructor <;> intro hh <;> nlinarith

theorem local_invariants {a p q : ℝ} (ha : 0 < a) (hp : 0 < p)
    (x y : ℕ) (hq : ((x + y : ℕ) : ℝ) * h a p (x + y) ≤ q) :
    (x : ℝ) * h a (p / 2) x ≤ massLeft a p q x y ∧
      (y : ℝ) * h a (p / 2) y ≤ massRight a p q x y := by
  have hh : 0 ≤ h a p (x + y) := (h_pos ha hp _).le
  have hq0 : 0 ≤ q := (mul_nonneg (Nat.cast_nonneg _) hh).trans hq
  by_cases hy : y = 0
  · subst y
    simp only [Nat.add_zero] at hq
    simp only [massRight, massLeft, ↓reduceIte, sub_self, Nat.cast_zero, zero_mul]
    rw [h_child_same ha]
    constructor
    · have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      have hhx : 0 ≤ h a p x := (h_pos ha hp x).le
      nlinarith [mul_nonneg hx hhx]
    · exact le_rfl
  · by_cases hx : x = 0
    · subst x
      simp only [Nat.zero_add] at hq
      simp only [massRight, massLeft, if_neg hy, ↓reduceIte, sub_zero,
        Nat.cast_zero, zero_mul]
      rw [h_child_same ha]
      constructor
      · exact le_rfl
      · have hy' : (0 : ℝ) ≤ y := Nat.cast_nonneg y
        have hhy : 0 ≤ h a p y := (h_pos ha hp y).le
        nlinarith [mul_nonneg hy' hhy]
    · have hL := h_child_ge_half ha hp x y
      have hR := h_child_ge_half ha hp y x
      rw [Nat.add_comm y x] at hR
      have hparent := (invariant_iff ha (x + y)).mp hq
      have hdx := h_mul_denominator (p := p / 2) ha x
      have hdy := h_mul_denominator (p := p / 2) ha y
      have hdpar := h_mul_denominator (p := p) ha (x + y)
      have htq : p - q ≤ a * h a p (x + y) / 2 := by
        have := (div_le_iff₀ ha).mp hparent
        unfold discrepancy at this
        nlinarith
      simp only [massLeft, if_neg hy, if_neg hx, massRight]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hL ha.le,
        mul_le_mul_of_nonneg_left hR ha.le]

theorem mass_nonneg {a p q : ℝ} (ha : 0 < a) (hp : 0 < p)
    (x y : ℕ) (hq : ((x + y : ℕ) : ℝ) * h a p (x + y) ≤ q) :
    0 ≤ massLeft a p q x y ∧ 0 ≤ massRight a p q x y := by
  have hi := local_invariants ha hp x y hq
  exact ⟨(mul_nonneg (Nat.cast_nonneg _) (h_pos ha (half_pos hp) _).le).trans hi.1,
    (mul_nonneg (Nat.cast_nonneg _) (h_pos ha (half_pos hp) _).le).trans hi.2⟩

theorem mass_pos_of_count_pos {a p q : ℝ} (ha : 0 < a) (hp : 0 < p)
    (x y : ℕ) (hq : ((x + y : ℕ) : ℝ) * h a p (x + y) ≤ q) :
    (0 < x → 0 < massLeft a p q x y) ∧
      (0 < y → 0 < massRight a p q x y) := by
  have hi := local_invariants ha hp x y hq
  constructor
  · intro hx
    exact (mul_pos (by exact_mod_cast hx) (h_pos ha (half_pos hp) _)).trans_le hi.1
  · intro hy
    exact (mul_pos (by exact_mod_cast hy) (h_pos ha (half_pos hp) _)).trans_le hi.2

theorem mass_zero_of_count_zero (a p q : ℝ) (x y : ℕ)
    (hempty : x + y = 0 → q = 0) :
    (x = 0 → massLeft a p q x y = 0) ∧
      (y = 0 → massRight a p q x y = 0) := by
  constructor
  · intro hx
    subst x
    by_cases hy : y = 0
    · subst y
      simp [massLeft, hempty rfl]
    · simp [massLeft, hy]
  · intro hy
    simp [massRight, massLeft, hy]

theorem massLeft_swap (a p q : ℝ) (x y : ℕ)
    (hempty : x + y = 0 → q = 0) :
    massLeft a p q y x = massRight a p q x y := by
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · subst x; subst y
      simp [massLeft, massRight, hempty rfl]
    · simp [massLeft, massRight, hx, hy]
  · by_cases hy : y = 0
    · simp [massLeft, massRight, hx, hy]
    · simp only [massLeft, massRight, if_neg hx, if_neg hy]
      ring

theorem massRight_swap (a p q : ℝ) (x y : ℕ)
    (hempty : x + y = 0 → q = 0) :
    massRight a p q y x = massLeft a p q x y := by
  rw [massRight, massLeft_swap a p q x y hempty, massRight]
  ring

theorem harmonic_data {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (x y : ℕ) :
    let parent := h a p (x + y)
    let K := p / ((x : ℝ) + y + a)
    let H := (h a (p / 2) x + h a (p / 2) y) / 2
    let w := (h a (p / 2) y - h a (p / 2) x) / 2
    0 ≤ K ∧ K ≤ parent ∧ parent ≤ 2 * K ∧ K ≤ H ∧
      w ^ 2 = H * (H - K) := by
  dsimp
  have hd : (0 : ℝ) < (x : ℝ) + y + a := by positivity
  have hdh : (0 : ℝ) < ((x + y : ℕ) : ℝ) + a / 2 := by positivity
  have hdx : (0 : ℝ) < (x : ℝ) + a / 2 := by positivity
  have hdy : (0 : ℝ) < (y : ℝ) + a / 2 := by positivity
  have heq :
      ((h a (p / 2) y - h a (p / 2) x) / 2) ^ 2 =
        ((h a (p / 2) x + h a (p / 2) y) / 2) *
          ((h a (p / 2) x + h a (p / 2) y) / 2 -
            p / ((x : ℝ) + y + a)) := by
    unfold h
    field_simp [hd.ne', hdx.ne', hdy.ne']
    ring
  have hH : 0 < (h a (p / 2) x + h a (p / 2) y) / 2 := by
    exact half_pos (add_pos (h_pos ha (half_pos hp) x) (h_pos ha (half_pos hp) y))
  refine ⟨(div_pos hp hd).le, ?_, ?_, ?_, heq⟩
  · unfold h
    apply (div_le_div_iff₀ hd hdh).2
    push_cast
    nlinarith
  · unfold h
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hdh hd).2
    push_cast
    nlinarith [mul_nonneg hp.le (Nat.cast_nonneg x : (0 : ℝ) ≤ x),
      mul_nonneg hp.le (Nat.cast_nonneg y : (0 : ℝ) ≤ y)]
  · nlinarith [sq_nonneg ((h a (p / 2) y - h a (p / 2) x) / 2)]

theorem h_half_le_empty {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (N : ℕ) :
    h a p N / 2 ≤ p / a := by
  apply (le_div_iff₀ ha).2
  have hid := h_mul_denominator (p := p) ha N
  have hn := mul_nonneg (h_pos ha hp N).le (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  nlinarith

theorem h_empty (a p : ℝ) :
    h a (p / 2) 0 = p / a := by
  unfold h
  simp only [Nat.cast_zero, zero_add]
  ring

theorem occupied_coordinates {a p q : ℝ} (ha : 0 < a)
    (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    let H := (h a (p / 2) x + h a (p / 2) y) / 2
    let w := (h a (p / 2) y - h a (p / 2) x) / 2
    h a (p / 2) x = H - w ∧
    h a (p / 2) y = H + w ∧
    discrepancy a (p / 2) (massLeft a p q x y) =
      discrepancy a p q / 2 - w ∧
    discrepancy a (p / 2) (massRight a p q x y) =
      discrepancy a p q / 2 + w ∧
    (massLeft a p q x y - massRight a p q x y) / a = 2 * w := by
  dsimp
  simp only [discrepancy, massRight, massLeft, if_neg hx, if_neg hy]
  constructor
  · ring
  constructor
  · ring
  constructor
  · field_simp [ha.ne']
    ring
  constructor
  · field_simp [ha.ne']
    ring
  · field_simp [ha.ne']
    ring

theorem local_estimates_of_right_empty {a p q : ℝ} (ha : 0 < a) (hp : 0 < p)
    (x : ℕ) (hq : (x : ℝ) * h a p x ≤ q) :
    (massLeft a p q x 0 - massRight a p q x 0) ^ 2 / (30 * a ^ 2) ≤
      LocalAlgebra.residual (h a p x) (discrepancy a p q)
        (h a (p / 2) x) (discrepancy a (p / 2) (massLeft a p q x 0))
        (h a (p / 2) 0) (discrepancy a (p / 2) (massRight a p q x 0)) ∧
    ((h a (p / 2) x) ^ 2 + (h a (p / 2) 0) ^ 2) / 2 -
      (h a p x) ^ 2 ≤
        3 * (massLeft a p q x 0 - massRight a p q x 0) ^ 2 / (4 * a ^ 2) := by
  have hi := (invariant_iff ha x).mp hq
  have hP := h_half_le_empty ha hp x
  have hh := (h_pos ha hp x).le
  have hbell := LocalAlgebra.empty_bellman hh hP hi
  have hrate := LocalAlgebra.empty_rate hh hP hi
  have hcoord :
      discrepancy a (p / 2) q = discrepancy a p q - (p / a) / 2 := by
    unfold discrepancy
    ring
  have hcoord0 : discrepancy a (p / 2) 0 = (p / a) / 2 := by
    unfold discrepancy
    ring
  have hnorm : p / a - discrepancy a p q = q / a := by
    unfold discrepancy
    ring
  rw [hnorm] at hbell hrate
  simp only [massRight, massLeft, ↓reduceIte, sub_self, sub_zero]
  rw [h_child_same ha, h_empty, hcoord, hcoord0]
  constructor
  · convert hbell using 1 <;> field_simp <;> ring
  · convert hrate using 1 <;> field_simp <;> ring

theorem local_estimates {a p q : ℝ} (ha : 0 < a) (hp : 0 < p)
    (x y : ℕ) (hq : ((x + y : ℕ) : ℝ) * h a p (x + y) ≤ q)
    (hempty : x + y = 0 → q = 0) :
    (massLeft a p q x y - massRight a p q x y) ^ 2 / (30 * a ^ 2) ≤
      LocalAlgebra.residual (h a p (x + y)) (discrepancy a p q)
        (h a (p / 2) x) (discrepancy a (p / 2) (massLeft a p q x y))
        (h a (p / 2) y) (discrepancy a (p / 2) (massRight a p q x y)) ∧
    ((h a (p / 2) x) ^ 2 + (h a (p / 2) y) ^ 2) / 2 -
      (h a p (x + y)) ^ 2 ≤
        3 * (massLeft a p q x y - massRight a p q x y) ^ 2 / (4 * a ^ 2) := by
  by_cases hy : y = 0
  · subst y
    simpa only [Nat.add_zero] using local_estimates_of_right_empty ha hp x hq
  · by_cases hx : x = 0
    · subst x
      have hs := local_estimates_of_right_empty ha hp y (by simpa using hq)
      have hswL := massLeft_swap a p q 0 y hempty
      have hswR := massRight_swap a p q 0 y hempty
      rw [hswL, hswR, LocalAlgebra.residual_swap] at hs
      simpa only [Nat.zero_add, Nat.add_zero, add_comm, sub_sq_comm] using hs
    · obtain ⟨hK, hKh, hhK, hKH, hw⟩ := harmonic_data ha hp x y
      obtain ⟨hL, hR, htL, htR, hb⟩ := occupied_coordinates ha x y hx hy
      have hbell := LocalAlgebra.occupied_bellman (t := discrepancy a p q)
        hK hKh hhK hKH hw
      have hrate := LocalAlgebra.occupied_rate hK hKh hKH hw
      rw [← hL, ← hR, ← htL, ← htR, ← hb] at hbell
      rw [← hL, ← hR, ← hb] at hrate
      constructor
      · convert hbell using 1 <;> field_simp <;> ring
      · convert hrate using 1 <;> field_simp <;> ring

theorem local_bellman_inequality {a p q : ℝ} (ha : 0 < a) (hp : 0 < p)
    (x y : ℕ) (hq : ((x + y : ℕ) : ℝ) * h a p (x + y) ≤ q)
    (hempty : x + y = 0 → q = 0) :
    (massLeft a p q x y - massRight a p q x y) ^ 2 / (30 * a ^ 2) ≤
      ((discrepancy a (p / 2) (massLeft a p q x y) * h a (p / 2) x +
          B (h a (p / 2) x) (discrepancy a (p / 2) (massLeft a p q x y))) +
        (discrepancy a (p / 2) (massRight a p q x y) * h a (p / 2) y +
          B (h a (p / 2) y) (discrepancy a (p / 2) (massRight a p q x y)))) / 2 -
        B (h a p (x + y)) (discrepancy a p q) :=
  (local_estimates ha hp x y hq hempty).1

theorem local_rate_inequality {a p q : ℝ} (ha : 0 < a) (hp : 0 < p)
    (x y : ℕ) (hq : ((x + y : ℕ) : ℝ) * h a p (x + y) ≤ q)
    (hempty : x + y = 0 → q = 0) :
    ((h a (p / 2) x) ^ 2 + (h a (p / 2) y) ^ 2) / 2 -
      (h a p (x + y)) ^ 2 ≤
        3 * (massLeft a p q x y - massRight a p q x y) ^ 2 / (4 * a ^ 2) :=
  (local_estimates ha hp x y hq hempty).2

end
end TightBound.Local
