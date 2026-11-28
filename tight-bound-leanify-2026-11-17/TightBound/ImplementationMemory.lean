import TightBound.ImplementationRefresh

open FD1D

namespace TightBound.Implementation

noncomputable section

namespace CountTree

variable {α : Type*}

/-- Space for the evaluator's continuation frames and scalar registers.
At each depth we reserve twelve words: the fixed dyadic offset stored by
setup, both child/parent pointers, return address and branch tag, cached
count, and the scalar/address temporaries. Exactly one word of this
twelve-word allowance at every depth belongs to the precomputed offset
table; the remaining eleven cover the frame and temporary registers.
The traversals in a period run sequentially, so only one such stack is live.
This deliberately also charges frames that a tail-call implementation can
eliminate. -/
def frameWords : {L : ℕ} → CountTree α L → ℕ
  | _, .leaf _ _ => 12
  | _, .branch _ l r => 12 + max l.frameWords r.frameWords

theorem frameWords_eq {L : ℕ} (t : CountTree α L) :
    t.frameWords = 12 * (L + 1) := by
  induction t with
  | leaf => rfl
  | branch n l r il ir =>
      simp only [frameWords, il, ir, max_self]
      omega

theorem depth_le_leaves (L : ℕ) : L + 1 ≤ 2 ^ L := by
  induction L with
  | zero => norm_num
  | succ L ih =>
      rw [pow_succ]
      have hp := Nat.two_pow_pos L
      omega

end CountTree

/-- A conservative peak live-storage account for one actual period. It even
retains the old tree and the intermediate popped tree alongside the final
tree; an in-place implementation can recycle these records. Ghost proofs,
certification labels and the mathematical probability law are not stored by
the raw program. -/
def stepPeakWords {L m : ℕ} (a : ℝ) (s : State L m) (fallback : Fin m)
    (u v : ℝ) : ℕ :=
  let d := (s.tree.select a 1 1 (effectiveDemand u)).value
  let removed := (s.tree.popAt d).value
  storage s + (m + removed.words) + storage (step a s fallback u v).value +
    s.tree.frameWords

theorem step_size {L m : ℕ} (a : ℝ) (s : State L m) (fallback : Fin m)
    (u v : ℝ) (ht : s.tree.Valid) (hs : s.tree.size = m)
    (hne : s.tree.itemsAt (s.tree.select a 1 1 (effectiveDemand u)).value ≠ []) :
    (step a s fallback u v).value.tree.size = m := by
  have hpos := s.tree.total_pos_of_itemsAt_ne_nil ht _ hne
  have hvalid := s.tree.popAt_valid ht _ hne
  simp only [step]
  rw [CountTree.pushAt_size _ _ hvalid, CountTree.popAt_size _ ht _ hne]
  rw [s.tree.total_eq_size ht] at hpos
  omega

theorem step_valid {L m : ℕ} (a : ℝ) (s : State L m) (fallback : Fin m)
    (u v : ℝ) (ht : s.tree.Valid)
    (hne : s.tree.itemsAt (s.tree.select a 1 1 (effectiveDemand u)).value ≠ []) :
    (step a s fallback u v).value.tree.Valid := by
  exact CountTree.pushAt_valid _ _ (s.tree.popAt_valid ht _ hne) _

theorem parameterized_stepPeakWords {m : ℕ} (hm : 2 ≤ m)
    (s : State (treeDepth m) m) (fallback : Fin m) (u v : ℝ)
    (ht : s.tree.Valid) (hs : s.tree.size = m)
    (hne : s.tree.itemsAt
      (s.tree.select (parameterA m) 1 1 (effectiveDemand u)).value ≠ []) :
    stepPeakWords (parameterA m) s fallback u v ≤ 69 * m := by
  have hold := parameterized_storage hm s hs
  have hnew := parameterized_storage hm (step (parameterA m) s fallback u v).value
    (step_size _ s fallback u v ht hs hne)
  have hpop := CountTree.popAt_size s.tree ht
    (s.tree.select (parameterA m) 1 1 (effectiveDemand u)).value hne
  have hw := CountTree.words_bound
    (s.tree.popAt (s.tree.select (parameterA m) 1 1 (effectiveDemand u)).value).value
  have hn := leafCount_lt_two_mul hm
  rw [leafCount] at hn
  rw [pow_succ] at hw
  have hf := CountTree.depth_le_leaves (treeDepth m)
  unfold stepPeakWords
  rw [CountTree.frameWords_eq]
  dsimp
  omega

/-- During refresh there are at most `m` inserted labels. Both source and
destination representations and the insertion traversal stack are counted. -/
def refreshPeakWords {L m : ℕ} (s : State L m) (j : Fin m) (v : ℝ) : ℕ :=
  storage s + storage (refreshInsert s j v).value + s.tree.frameWords

theorem parameterized_storage_le {m : ℕ} (hm : 2 ≤ m)
    (s : State (treeDepth m) m) (hs : s.tree.size ≤ m) :
    storage s ≤ 15 * m := by
  have hw := s.tree.words_bound
  have hn := leafCount_lt_two_mul hm
  rw [leafCount] at hn
  rw [pow_succ] at hw
  unfold storage
  omega

theorem parameterized_refreshPeakWords {m : ℕ} (hm : 2 ≤ m)
    (s : State (treeDepth m) m) (j : Fin m) (v : ℝ)
    (ht : s.tree.Valid) (hs : s.tree.size < m) :
    refreshPeakWords s j v ≤ 54 * m := by
  have hold := parameterized_storage_le hm s (Nat.le_of_lt hs)
  have hsize : (refreshInsert s j v).value.tree.size ≤ m := by
    change (s.tree.pushAt j (arrival (treeDepth m) 1 v).value).value.size ≤ m
    rw [CountTree.pushAt_size _ _ ht]
    omega
  have hnew := parameterized_storage_le hm (refreshInsert s j v).value hsize
  have hn := leafCount_lt_two_mul hm
  rw [leafCount] at hn
  have hf := CountTree.depth_le_leaves (treeDepth m)
  unfold refreshPeakWords
  rw [CountTree.frameWords_eq]
  omega

/-- Before the first arrival the old supply slots are present, while the
tree's lists are empty. Each period inserts its new supply immediately. -/
def refreshStart (L : ℕ) {m : ℕ} (s₀ : Fin m → ℝ) : State L m :=
  ⟨CountTree.ofLists L (fun _ => []), s₀⟩

theorem refresh_prefix_original_location {L m : ℕ} (s₀ : Fin m → ℝ)
    (v : Fin m → unitInterval) (k : ℕ) (hk : k < m) :
    (refreshRun (refreshStart L s₀) v ((List.finRange m).take k)).location
      ⟨k, hk⟩ = s₀ ⟨k, hk⟩ := by
  exact refreshRun_prefix_location (refreshStart L s₀) v k ⟨k, hk⟩ le_rfl

theorem refresh_prefix_matching_cost {L m : ℕ} (s₀ : Fin m → ℝ)
    (v : Fin m → unitInterval) (k : ℕ) (hk : k < m) (u : ℝ) :
    refreshMatchingCost
      (refreshRun (refreshStart L s₀) v ((List.finRange m).take k)) ⟨k, hk⟩ u =
      |u - s₀ ⟨k, hk⟩| := by
  simp only [refreshMatchingCost, refresh_prefix_original_location]

theorem refreshRun_valid {L m : ℕ} (s₀ : Fin m → ℝ)
    (v : Fin m → unitInterval) (xs : List (Fin m)) :
    (refreshRun (refreshStart L s₀) v xs).tree.Valid := by
  rw [refreshRun_tree]
  exact CountTree.insertLabels_valid _ _ (CountTree.ofLists_valid _ _) _

theorem refreshRun_size {L m : ℕ} (s₀ : Fin m → ℝ)
    (v : Fin m → unitInterval) (xs : List (Fin m)) :
    (refreshRun (refreshStart L s₀) v xs).tree.size = xs.length := by
  rw [refreshRun_tree]
  change (CountTree.insertLabels _ (CountTree.ofLists L (fun _ => [])) xs).size = _
  rw [CountTree.insertLabels_size _ _ (CountTree.ofLists_valid _ _)]
  have hempty : (CountTree.ofLists L (fun _ => ([] : List (Fin m)))).size = 0 := by
    rw [← CountTree.sum_itemsAt_length]
    simp
  simpa [refreshStart, hempty]

/-- Resource bound at each actual first-phase insertion, including its
already-stored earlier replenishments and traversal workspace. -/
theorem refresh_prefix_resources {m : ℕ} (hm : 2 ≤ m)
    (s₀ : Fin m → ℝ) (v : Fin m → unitInterval) (k : ℕ) (hk : k < m) :
    let s := refreshRun (refreshStart (treeDepth m) s₀) v ((List.finRange m).take k)
    let j : Fin m := ⟨k, hk⟩
    ((refreshInsert s j (v j)).work : ℝ) ≤
        (180 / Real.log 2) * Real.log (m : ℝ) ∧
      refreshPeakWords s j (v j) ≤ 54 * m := by
  dsimp
  constructor
  · exact parameterized_refreshInsert_work hm _ _ _
  · apply parameterized_refreshPeakWords hm _ _ _
      (refreshRun_valid _ _ _)
    rw [refreshRun_size]
    simp only [List.length_take, List.length_finRange]
    omega

end

end TightBound.Implementation
