import TightBound.Implementation

open FD1D

namespace TightBound.Implementation.CountTree

noncomputable section

variable {α : Type*}

theorem itemsAt_popAt {L : ℕ} (t : CountTree α L) (i j : DyadicNode L) :
    ((t.popAt i).value.itemsAt j) =
      if j = i then (t.itemsAt j).tail else t.itemsAt j := by
  induction t with
  | leaf n xs =>
      have hj : j = i := Fin.ext (by have := j.isLt; have := i.isLt; simp at *)
      simp [popAt, itemsAt, hj]
  | @branch L n l r il ir =>
      obtain ⟨i, rfl⟩ := (dyadicLeafSumEquiv L).surjective i
      obtain ⟨j, rfl⟩ := (dyadicLeafSumEquiv L).surjective j
      cases i <;> cases j <;> simp [popAt, itemsAt, il, ir]

theorem itemsAt_pushAt {L : ℕ} (a : α) (t : CountTree α L) (i j : DyadicNode L) :
    ((t.pushAt a i).value.itemsAt j) =
      if j = i then a :: t.itemsAt j else t.itemsAt j := by
  induction t with
  | leaf n xs =>
      have hj : j = i := Fin.ext (by have := j.isLt; have := i.isLt; simp at *)
      simp [pushAt, itemsAt, hj]
  | @branch L n l r il ir =>
      obtain ⟨i, rfl⟩ := (dyadicLeafSumEquiv L).surjective i
      obtain ⟨j, rfl⟩ := (dyadicLeafSumEquiv L).surjective j
      cases i <;> cases j <;> simp [pushAt, itemsAt, il, ir]

theorem itemsAt_length_le_total {L : ℕ} (t : CountTree α L) (ht : t.Valid)
    (i : DyadicNode L) : (t.itemsAt i).length ≤ t.total := by
  rw [t.total_eq_size ht, ← t.sum_itemsAt_length]
  exact Finset.single_le_sum (f := fun i => (t.itemsAt i).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem total_pos_of_itemsAt_ne_nil {L : ℕ} (t : CountTree α L)
    (ht : t.Valid) (i : DyadicNode L) (hi : t.itemsAt i ≠ []) :
    0 < t.total := by
  have h := t.itemsAt_length_le_total ht i
  have hp := List.length_pos_iff.mpr hi
  omega

theorem popAt_valid {L : ℕ} (t : CountTree α L) (ht : t.Valid)
    (i : DyadicNode L) (hi : t.itemsAt i ≠ []) :
    (t.popAt i).value.Valid := by
  induction t with
  | leaf n xs =>
      simp only [Valid, popAt, List.length_tail] at ht ⊢
      omega
  | @branch L n l r il ir =>
      have hn := ht.1
      obtain ⟨i, rfl⟩ := (dyadicLeafSumEquiv L).surjective i
      cases i with
      | inl i =>
          have hp := l.total_pos_of_itemsAt_ne_nil ht.2.1 i (by simpa using hi)
          have hv := il ht.2.1 i (by simpa using hi)
          simp only [popAt, Equiv.symm_apply_apply, Valid]
          exact ⟨by rw [popAt_total]; change n - 1 = l.total - 1 + r.total; omega,
            hv, ht.2.2⟩
      | inr i =>
          have hp := r.total_pos_of_itemsAt_ne_nil ht.2.2 i (by simpa using hi)
          have hv := ir ht.2.2 i (by simpa using hi)
          simp only [popAt, Equiv.symm_apply_apply, Valid]
          exact ⟨by rw [popAt_total]; change n - 1 = l.total + (r.total - 1); omega,
            ht.2.1, hv⟩

theorem pushAt_valid {L : ℕ} (a : α) (t : CountTree α L) (ht : t.Valid)
    (i : DyadicNode L) : (t.pushAt a i).value.Valid := by
  induction t with
  | leaf n xs => simp_all [Valid, pushAt]
  | @branch L n l r il ir =>
      have hn := ht.1
      obtain ⟨i, rfl⟩ := (dyadicLeafSumEquiv L).surjective i
      cases i with
      | inl i =>
          simp only [pushAt, Equiv.symm_apply_apply, Valid]
          exact ⟨by rw [pushAt_total]; change n + 1 = l.total + 1 + r.total; omega,
            il ht.2.1 i, ht.2.2⟩
      | inr i =>
          simp only [pushAt, Equiv.symm_apply_apply, Valid]
          exact ⟨by rw [pushAt_total]; change n + 1 = l.total + (r.total + 1); omega,
            ht.2.1, ir ht.2.2 i⟩

theorem popAt_size {L : ℕ} (t : CountTree α L) (ht : t.Valid)
    (i : DyadicNode L) (hi : t.itemsAt i ≠ []) :
    (t.popAt i).value.size = t.size - 1 := by
  rw [← total_eq_size _ (t.popAt_valid ht i hi), popAt_total, total_eq_size _ ht]

theorem pushAt_size {L : ℕ} (a : α) (t : CountTree α L) (ht : t.Valid)
    (i : DyadicNode L) : (t.pushAt a i).value.size = t.size + 1 := by
  rw [← total_eq_size _ (t.pushAt_valid a ht i), pushAt_total, total_eq_size _ ht]

/-- Build caches from actual lists. This is an initialization operation, not
part of the per-period cost theorem. -/
def ofLists : (L : ℕ) → (DyadicNode L → List α) → CountTree α L
  | 0, f => .leaf (f 0).length (f 0)
  | L + 1, f =>
      let l := ofLists L (fun i => f (dyadicLeafSumEquiv L (.inl i)))
      let r := ofLists L (fun i => f (dyadicLeafSumEquiv L (.inr i)))
      .branch (l.total + r.total) l r

@[simp] theorem ofLists_itemsAt (L : ℕ) (f : DyadicNode L → List α)
    (i : DyadicNode L) : (ofLists L f).itemsAt i = f i := by
  induction L with
  | zero =>
      have hi : i = 0 := Fin.ext (by have := i.isLt; simp at *)
      simp [ofLists, itemsAt, hi]
  | succ L ih =>
      obtain ⟨i, rfl⟩ := (dyadicLeafSumEquiv L).surjective i
      cases i <;> simp [ofLists, ih]

theorem ofLists_valid (L : ℕ) (f : DyadicNode L → List α) :
    (ofLists L f).Valid := by
  induction L with
  | zero => rfl
  | succ L ih => exact ⟨rfl, ih _, ih _⟩

end

end TightBound.Implementation.CountTree
