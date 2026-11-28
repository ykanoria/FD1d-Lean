import TightBound.ImplementationInvariants
import TightBound.BoundaryImplementation

open FD1D

namespace TightBound.Implementation

noncomputable section

namespace CountTree

variable {α : Type*}

theorem ext_valid {L : ℕ} (t u : CountTree α L) (ht : t.Valid) (hu : u.Valid)
    (h : ∀ i, t.itemsAt i = u.itemsAt i) : t = u := by
  induction t with
  | leaf n xs =>
      cases u with
      | leaf k ys =>
          have hxy := h 0
          simp only [itemsAt] at hxy
          subst ys
          have hnk : n = k := ht.trans hu.symm
          exact congrArg (fun a => CountTree.leaf a xs) hnk
  | @branch L n l r il ir =>
      cases u with
      | branch k s t =>
          have hl : l = s := il s ht.2.1 hu.2.1
            (fun i => by simpa using h (dyadicLeafSumEquiv L (.inl i)))
          have hr : r = t := ir t ht.2.2 hu.2.2
            (fun i => by simpa using h (dyadicLeafSumEquiv L (.inr i)))
          subst s
          subst t
          have hnk : n = k := ht.1.trans hu.1.symm
          subst k
          rfl

def insertLabels {L : ℕ} (leaf : α → DyadicNode L) (t : CountTree α L)
    (xs : List α) : CountTree α L :=
  xs.foldl (fun t a => (t.pushAt a (leaf a)).value) t

theorem insertLabels_itemsAt {L : ℕ} (leaf : α → DyadicNode L)
    (t : CountTree α L) (xs : List α) (i : DyadicNode L) :
    (insertLabels leaf t xs).itemsAt i =
      xs.reverse.filter (fun a => leaf a = i) ++ t.itemsAt i := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih =>
      simp only [insertLabels, List.foldl_cons] at *
      rw [ih, itemsAt_pushAt]
      by_cases ha : leaf a = i
      · simp [List.reverse_cons, ha, eq_comm, List.filter_append, List.append_assoc]
      · simp [List.reverse_cons, ha, Ne.symm ha, List.filter_append]

theorem insertLabels_valid {L : ℕ} (leaf : α → DyadicNode L)
    (t : CountTree α L) (ht : t.Valid) (xs : List α) :
    (insertLabels leaf t xs).Valid := by
  induction xs generalizing t with
  | nil => exact ht
  | cons a xs ih =>
      exact ih _ (t.pushAt_valid a ht (leaf a))

theorem insertLabels_size {L : ℕ} (leaf : α → DyadicNode L)
    (t : CountTree α L) (ht : t.Valid) (xs : List α) :
    (insertLabels leaf t xs).size = t.size + xs.length := by
  induction xs generalizing t with
  | nil => simp [insertLabels]
  | cons a xs ih =>
      change (insertLabels leaf (t.pushAt a (leaf a)).value xs).size = _
      rw [ih _ (t.pushAt_valid a ht (leaf a)), pushAt_size a t ht]
      simp [List.length_cons]
      omega

theorem insertLabels_empty {L : ℕ} (leaf : α → DyadicNode L) (xs : List α) :
    insertLabels leaf (ofLists L (fun _ => [])) xs =
      ofLists L (fun i => xs.reverse.filter (fun a => leaf a = i)) := by
  apply ext_valid _ _ (insertLabels_valid leaf _ (ofLists_valid _ _) xs)
    (ofLists_valid _ _)
  intro i
  simp [insertLabels_itemsAt]

end CountTree

/-- During the first `m` periods, original slot `j` is matched and replaced.
Only replenished labels are in the tree. Insertion is done immediately,
so period `m` never performs an uncharged tree rebuild. The two additional
RAM operations read the old coordinate for matching and overwrite that slot
with the new coordinate. Evaluating the external distance reward is not
required to make the matching decision. -/
def refreshInsert {L m : ℕ} (s : State L m) (j : Fin m) (v : ℝ) : Run (State L m) :=
  let b := arrival L 1 v
  let inserted := s.tree.pushAt j b.value
  ⟨⟨inserted.value, Function.update s.location j v⟩, b.work + inserted.work + 2⟩

theorem refreshInsert_work {L m : ℕ} (s : State L m) (j : Fin m) (v : ℝ) :
    (refreshInsert s j v).work ≤ 16 * L + 10 := by
  have h := arrival_work L 1 v
  simp only [refreshInsert, CountTree.pushAt_work]
  omega

theorem refreshInsert_tree {L m : ℕ} (s : State L m) (j : Fin m) (v : unitInterval) :
    (refreshInsert s j v).value.tree =
      (s.tree.pushAt j (RightBoundary.leaf L v)).value := by
  simp [refreshInsert, arrival_value]

theorem refreshInsert_location {L m : ℕ} (s : State L m) (j : Fin m) (v : ℝ) :
    (refreshInsert s j v).value.location = Function.update s.location j v := rfl

/-- The actual refresh execution, in the order of the supplied label list. -/
def refreshRun {L m : ℕ} (s : State L m) (v : Fin m → unitInterval)
    (xs : List (Fin m)) : State L m :=
  xs.foldl (fun s j => (refreshInsert s j (v j)).value) s

theorem refreshRun_tree {L m : ℕ} (s : State L m) (v : Fin m → unitInterval)
    (xs : List (Fin m)) :
    (refreshRun s v xs).tree =
      CountTree.insertLabels (fun j => RightBoundary.leaf L (v j)) s.tree xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons j xs ih =>
      change (refreshRun (refreshInsert s j (v j)).value v xs).tree = _
      rw [ih, refreshInsert_tree]
      rfl

theorem refreshRun_location {L m : ℕ} (s : State L m) (v : Fin m → unitInterval)
    (xs : List (Fin m)) (j : Fin m) :
    (refreshRun s v xs).location j =
      if j ∈ xs then (v j : ℝ) else s.location j := by
  induction xs generalizing s with
  | nil => simp [refreshRun]
  | cons k xs ih =>
      change (refreshRun (refreshInsert s k (v k)).value v xs).location j = _
      rw [ih, refreshInsert_location]
      by_cases hj : j ∈ xs
      · simp [hj]
      · by_cases hjk : j = k
        · subst k; simp [hj]
        · simp [hj, hjk, Function.update_of_ne hjk]

theorem refreshRun_location_of_not_mem {L m : ℕ} (s : State L m)
    (v : Fin m → unitInterval) (xs : List (Fin m)) (j : Fin m)
    (hj : j ∉ xs) :
    (refreshRun s v xs).location j = s.location j := by
  simp [refreshRun_location, hj]

/-- A prefix of the fixed refresh order has touched only smaller labels. -/
theorem refreshRun_prefix_location {L m : ℕ} (s : State L m)
    (v : Fin m → unitInterval) (k : ℕ) (j : Fin m) (hj : k ≤ j.val) :
    (refreshRun s v ((List.finRange m).take k)).location j = s.location j := by
  apply refreshRun_location_of_not_mem
  rw [List.mem_take_iff_idxOf_lt (List.mem_finRange j)]
  simpa using Nat.not_lt.mpr hj

/-- The coordinate read for the current matching is still the original
coordinate: the current label has not been overwritten by earlier periods. -/
theorem refreshRun_before_label {L m : ℕ} (s : State L m)
    (v : Fin m → unitInterval) (j : Fin m) :
    (refreshRun s v ((List.finRange m).take j.val)).location j = s.location j :=
  refreshRun_prefix_location s v j.val j le_rfl

/-- Actual matching distance during a refresh period, before the selected
slot is overwritten by the independent replenishment. -/
def refreshMatchingCost {L m : ℕ} (s : State L m) (j : Fin m) (u : ℝ) : ℝ :=
  |u - s.location j|

theorem refreshMatchingCost_before_label {L m : ℕ} (s : State L m)
    (v : Fin m → unitInterval) (j : Fin m) (u : ℝ) :
    refreshMatchingCost (refreshRun s v ((List.finRange m).take j.val)) j u =
      |u - s.location j| := by
  simp only [refreshMatchingCost, refreshRun_before_label]

theorem refreshMatchingCost_sum {L m : ℕ} (s : State L m)
    (v : Fin m → unitInterval) (demand : Fin m → ℝ) :
    (∑ j, refreshMatchingCost
      (refreshRun s v ((List.finRange m).take j.val)) j (demand j)) =
      ∑ j, |demand j - s.location j| := by
  apply Finset.sum_congr rfl
  intro j _
  exact refreshMatchingCost_before_label s v j (demand j)

theorem refreshRun_all_location {L m : ℕ} (s : State L m) (v : Fin m → unitInterval) :
    (refreshRun s v (List.finRange m)).location = fun j => (v j : ℝ) := by
  funext j
  simp [refreshRun_location]

theorem refreshRun_all_tree {L m : ℕ} (s₀ : Fin m → ℝ)
    (v : Fin m → unitInterval) :
    (refreshRun ⟨CountTree.ofLists L (fun _ => []), s₀⟩ v (List.finRange m)).tree =
      CountTree.ofLists L (fun i =>
        (List.finRange m).reverse.filter (fun j => RightBoundary.leaf L (v j) = i)) := by
  rw [refreshRun_tree, CountTree.insertLabels_empty]

theorem parameterized_refreshInsert_work {m : ℕ} (hm : 2 ≤ m)
    (s : State (treeDepth m) m) (j : Fin m) (v : ℝ) :
    ((refreshInsert s j v).work : ℝ) ≤
      (180 / Real.log 2) * Real.log (m : ℝ) := by
  have hwork := refreshInsert_work s j v
  have hbudget := hierarchicalOperationCount_cast_le_log hm
  have hnat : (refreshInsert s j v).work ≤ 3 * hierarchicalOperationCount m := by
    unfold hierarchicalOperationCount
    omega
  have hr : ((refreshInsert s j v).work : ℝ) ≤
      3 * (hierarchicalOperationCount m : ℝ) := by exact_mod_cast hnat
  have he : (180 / Real.log 2) * Real.log (m : ℝ) =
      3 * ((60 / Real.log 2) * Real.log (m : ℝ)) := by ring
  rw [he]
  nlinarith

end

end TightBound.Implementation
