import TightBound.ImplementationRefinement
import TightBound.BoundaryImplementation
import TightBound.ImplementationCost
import TightBound.BoundaryConvention
import TightBound.ImplementationTrajectory

open FD1D MeasureTheory ProbabilityTheory Set

noncomputable section

namespace TightBound.Implementation

variable {L m : ℕ}

instance countableCountTree {α : Type*} [Countable α] (L : ℕ) :
    Countable (CountTree α L) := by
  induction L with
  | zero =>
      let encode : CountTree α 0 → ℕ × List α := fun t =>
        match t with | .leaf n xs => (n, xs)
      apply Function.Injective.countable (f := encode)
      intro a b h
      cases a
      cases b
      simpa [encode] using h
  | succ L ih =>
      let encode : CountTree α (L+1) → ℕ × CountTree α L × CountTree α L := fun t =>
        match t with | .branch n l r => (n, l, r)
      apply Function.Injective.countable (f := encode)
      intro a b h
      cases a
      cases b
      simpa [encode] using h

instance measurableSpaceCountTree {α : Type*} (L : ℕ) :
    MeasurableSpace (CountTree α L) := ⊤

instance measurableSingletonCountTree {α : Type*} (L : ℕ) :
    MeasurableSingletonClass (CountTree α L) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

abbrev StateData (L m : ℕ) :=
  CountTree (Fin m) L × SpatialState m × (Fin m → DyadicNode L)

/-- The stored lists partition live labels, contain no duplicates, and agree
with the exact half-open spatial cell assignment. -/
structure StateInvariant (d : StateData L m) : Prop where
  cache_valid : d.1.Valid
  list_nodup : ∀ i, (d.1.itemsAt i).Nodup
  list_mem : ∀ i j, j ∈ d.1.itemsAt i ↔ d.2.2 j = i
  cell_mem : ∀ j, (d.2.1 j : ℝ) ∈ RightBoundary.cell (d.2.2 j)

abbrev CertifiedState (L m : ℕ) := {d : StateData L m // StateInvariant d}

namespace CertifiedState

def raw (s : CertifiedState L m) : State L m :=
  ⟨s.val.1, fun j => (s.val.2.1 j : ℝ)⟩

def configuration (s : CertifiedState L m) : SupplyConfiguration L m where
  location j := s.val.2.1 j
  leaf := s.val.2.2
  location_mem_unit j := (s.val.2.1 j).property
  location_mem_cell j := RightBoundary.cell_subset_dyadicCell _ (s.property.cell_mem j)

def count (s : CertifiedState L m) : InventoryState (DyadicNode L) m :=
  s.configuration.countState

def head (s : CertifiedState L m) (fallback : Fin m) (i : DyadicNode L) : Fin m :=
  (s.val.1.itemsAt i).head?.getD fallback

theorem head_valid (s : CertifiedState L m) (fallback : Fin m) :
    ValidRepresentatives s.configuration (s.head fallback) := by
  intro i hi
  obtain ⟨j, hj⟩ := hi
  have hmem : j ∈ s.val.1.itemsAt i := (s.property.list_mem i j).mpr hj
  apply (s.property.list_mem i _).mp
  unfold head
  cases hs : s.val.1.itemsAt i with
  | nil => simp [hs] at hmem
  | cons b bs => simp

theorem list_length (s : CertifiedState L m) (i : DyadicNode L) :
    (s.val.1.itemsAt i).length = s.count.val i := by
  classical
  change _ = (Finset.univ.filter fun j => s.val.2.2 j = i).card
  rw [← List.toFinset_card_of_nodup (s.property.list_nodup i)]
  congr 1
  ext j
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact s.property.list_mem i j

theorem tree_size (s : CertifiedState L m) : s.val.1.size = m := by
  rw [← CountTree.sum_itemsAt_length]
  simp_rw [s.list_length]
  exact s.count.property

theorem tree_total (s : CertifiedState L m) : s.val.1.total = m := by
  rw [s.val.1.total_eq_size s.property.cache_valid, s.tree_size]

theorem measurable_tree : Measurable (fun s : CertifiedState L m => s.val.1) :=
  measurable_fst.comp measurable_subtype_coe

theorem measurable_locations : Measurable (fun s : CertifiedState L m => s.val.2.1) :=
  (measurable_fst.comp measurable_snd).comp measurable_subtype_coe

theorem measurable_leaves : Measurable (fun s : CertifiedState L m => s.val.2.2) :=
  (measurable_snd.comp measurable_snd).comp measurable_subtype_coe

theorem measurable_count : Measurable (count : CertifiedState L m → _) := by
  let f : (Fin m → DyadicNode L) → InventoryState (DyadicNode L) m := assignmentState
  have hf : Measurable f := measurable_of_finite _
  convert hf.comp measurable_leaves using 1
  funext s
  apply InventoryState.ext
  intro i
  rfl


def poppedTree (s : CertifiedState L m) (d : DyadicNode L) : CountTree (Fin m) L :=
  (s.val.1.popAt d).value

theorem popped_nodup (s : CertifiedState L m) (d i : DyadicNode L) :
    ((s.poppedTree d).itemsAt i).Nodup := by
  rw [poppedTree, CountTree.itemsAt_popAt]
  split_ifs
  · exact (s.property.list_nodup i).tail
  · exact s.property.list_nodup i

theorem popped_mem (s : CertifiedState L m) (fallback : Fin m)
    (d : DyadicNode L) (hd : ∃ j, s.configuration.leaf j = d)
    (i : DyadicNode L) (k : Fin m) :
    k ∈ (s.poppedTree d).itemsAt i ↔
      s.val.2.2 k = i ∧ k ≠ s.head fallback d := by
  have hhead : s.val.2.2 (s.head fallback d) = d := s.head_valid fallback d hd
  rw [poppedTree, CountTree.itemsAt_popAt]
  by_cases hi : i = d
  · subst i
    rw [if_pos rfl]
    have hmem := (s.property.list_mem d (s.head fallback d)).mpr hhead
    have hnodup := s.property.list_nodup d
    have hiff := s.property.list_mem d k
    cases hs : s.val.1.itemsAt d with
    | nil => simp [hs] at hmem
    | cons b bs =>
        have hsel : s.head fallback d = b := by simp [head, hs]
        rw [hsel]
        simp only [hs, List.nodup_cons] at hnodup
        simp only [hs, List.mem_cons] at hiff
        simp only [List.tail_cons]
        constructor
        · intro hk
          refine ⟨hiff.mp (Or.inr hk), ?_⟩
          intro h
          exact hnodup.1 (h ▸ hk)
        · rintro ⟨hk, hne⟩
          rcases hiff.mpr hk with hk | hk
          · exact False.elim (hne hk)
          · exact hk
  · rw [if_neg hi, s.property.list_mem]
    constructor
    · intro hk
      refine ⟨hk, ?_⟩
      intro h
      subst k
      exact hi (hk.symm.trans hhead)
    · exact And.left

/-- Move an occupied list head into another leaf, overwriting that very label's
coordinate. This helper is the physical update used by the executable step. -/
def replaceHead (s : CertifiedState L m) (fallback : Fin m)
    (d b : DyadicNode L) (v : unitInterval)
    (hd : ∃ j, s.configuration.leaf j = d)
    (hv : (v : ℝ) ∈ RightBoundary.cell b) : CertifiedState L m := by
  let j := s.head fallback d
  let t := (s.poppedTree d).pushAt j b
  refine ⟨(t.value, Function.update s.val.2.1 j v,
    Function.update s.val.2.2 j b), ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply CountTree.pushAt_valid
    apply CountTree.popAt_valid _ s.property.cache_valid
    have hj : j ∈ s.val.1.itemsAt d :=
      (s.property.list_mem d j).mpr (s.head_valid fallback d hd)
    exact List.ne_nil_of_mem hj
  · intro i
    change ((s.poppedTree d).pushAt j b).value.itemsAt i |>.Nodup
    rw [CountTree.itemsAt_pushAt]
    split_ifs
    · apply List.nodup_cons.mpr
      refine ⟨?_, s.popped_nodup d i⟩
      intro hj
      have h := (s.popped_mem fallback d hd i j).mp hj
      exact h.2 rfl
    · exact s.popped_nodup d i
  · intro i k
    change k ∈ ((s.poppedTree d).pushAt j b).value.itemsAt i ↔
      Function.update s.val.2.2 j b k = i
    rw [CountTree.itemsAt_pushAt]
    by_cases hkj : k = j
    · subst k
      rw [Function.update_self]
      by_cases hib : i = b
      · simp [hib]
      · rw [if_neg hib, s.popped_mem fallback d hd]
        simp only [j, ne_eq, not_true_eq_false, and_false, false_iff]
        exact Ne.symm hib
    · rw [Function.update_of_ne hkj]
      by_cases hib : i = b
      · rw [if_pos hib, List.mem_cons, s.popped_mem fallback d hd]
        simp [hkj, j] at *
      · rw [if_neg hib, s.popped_mem fallback d hd]
        simp [j, hkj]
  · intro k
    change (Function.update s.val.2.1 j v k : ℝ) ∈
      RightBoundary.cell (Function.update s.val.2.2 j b k)
    by_cases hk : k = j
    · subst k
      simp only [Function.update_self]
      exact hv
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
      exact s.property.cell_mem k

@[simp] theorem replaceHead_tree (s : CertifiedState L m) (fallback : Fin m)
    (d b : DyadicNode L) (v : unitInterval)
    (hd : ∃ j, s.configuration.leaf j = d) (hv : (v : ℝ) ∈ RightBoundary.cell b) :
    (s.replaceHead fallback d b v hd hv).val.1 =
      ((s.val.1.popAt d).value.pushAt (s.head fallback d) b).value := rfl

@[simp] theorem replaceHead_locations (s : CertifiedState L m) (fallback : Fin m)
    (d b : DyadicNode L) (v : unitInterval)
    (hd : ∃ j, s.configuration.leaf j = d) (hv : (v : ℝ) ∈ RightBoundary.cell b) :
    (s.replaceHead fallback d b v hd hv).val.2.1 =
      Function.update s.val.2.1 (s.head fallback d) v := rfl

@[simp] theorem replaceHead_leaves (s : CertifiedState L m) (fallback : Fin m)
    (d b : DyadicNode L) (v : unitInterval)
    (hd : ∃ j, s.configuration.leaf j = d) (hv : (v : ℝ) ∈ RightBoundary.cell b) :
    (s.replaceHead fallback d b v hd hv).val.2.2 =
      Function.update s.val.2.2 (s.head fallback d) b := rfl

theorem replaceHead_count (s : CertifiedState L m) (fallback : Fin m)
    (d b : DyadicNode L) (v : unitInterval)
    (hd : ∃ j, s.configuration.leaf j = d) (hv : (v : ℝ) ∈ RightBoundary.cell b) :
    (s.replaceHead fallback d b v hd hv).count = InventoryState.move s.count d b := by
  have hmem : s.head fallback d ∈ s.val.1.itemsAt d :=
    (s.property.list_mem d _).mpr (s.head_valid fallback d hd)
  have hpos : 0 < s.count.val d := by
    rw [← s.list_length]
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
  apply InventoryState.ext
  intro i
  rw [InventoryState.move_apply_of_pos s.count hpos]
  rw [← (s.replaceHead fallback d b v hd hv).list_length]
  rw [replaceHead_tree, CountTree.itemsAt_pushAt]
  by_cases hib : i = b <;> by_cases hid : i = d
  · simp only [if_pos hib, List.length_cons, CountTree.itemsAt_popAt, if_pos hid,
      List.length_tail, s.list_length]
    subst i
    subst b
    omega
  · simp only [if_pos hib, List.length_cons, CountTree.itemsAt_popAt, if_neg hid,
      s.list_length]
    omega
  · simp only [if_neg hib, CountTree.itemsAt_popAt, if_pos hid, List.length_tail,
      s.list_length]
    omega
  · simp only [if_neg hib, CountTree.itemsAt_popAt, if_neg hid, s.list_length]
    omega

/-- Initialize the lists in decreasing label order, retaining all given
supply coordinates and the manuscript's exact half-open cell assignment. -/
def initialState (L : ℕ) (s : SpatialState m) : CertifiedState L m := by
  let labels : Fin m → DyadicNode L := fun j => RightBoundary.leaf L (s j)
  let lists := fun i => (List.finRange m).reverse.filter (fun j => labels j = i)
  refine ⟨(CountTree.ofLists L lists, s, labels), ?_⟩
  refine ⟨CountTree.ofLists_valid L lists, ?_, ?_, ?_⟩
  · intro i
    rw [CountTree.ofLists_itemsAt]
    exact (List.nodup_reverse.mpr (List.nodup_finRange m)).filter _
  · intro i j
    simp [CountTree.ofLists_itemsAt, lists]
  · intro j
    exact (RightBoundary.leaf_eq_iff_mem_cell L (s j) _).mp rfl

@[simp] theorem initialize_locations (L : ℕ) (s : SpatialState m) :
    (initialState L s).val.2.1 = s := rfl

@[simp] theorem initialize_count (L : ℕ) (s : SpatialState m) :
    (initialState L s).count = (RightBoundary.configuration L s).countState := rfl


theorem massTree_eq (s : CertifiedState L m) (a : ℝ) (hm : 0 < m) :
    s.val.1.massTree a 1 1 = Dynamics.stateDyadicMass a s.count :=
  CountTree.massTree_eq_stateDyadicMass a s.count hm s.val.1
    s.property.cache_valid s.list_length

def departure (s : CertifiedState L m) (a : ℝ) (u : unitInterval) : DyadicNode L :=
  (s.val.1.select a 1 1 (effectiveDemand (u : ℝ))).value

theorem departure_occupied (s : CertifiedState L m) (a : ℝ) (ha : 0 < a)
    (hm : 0 < m) (u : unitInterval) :
    ∃ j, s.configuration.leaf j = s.departure a u := by
  have hq := Dynamics.stateDyadicMass_isProbability a ha hm s.count
  have hs : s.configuration.Supports (Dynamics.stateDyadicMass a s.count) :=
    s.configuration.supports_of_deletionRule _ (Dynamics.deletionRule a ha hm)
      (Dynamics.stateDyadicMass_leafMass_eq_deletionRule a ha hm s.count)
  apply hs
  rw [departure, CountTree.select_value, s.massTree_eq a hm]
  apply RightBoundary.selectedIndex_leafMass_pos
  · unfold effectiveDemand
    split_ifs <;> first | exact u.property.1 | norm_num
  · rw [hq.total_eq_one]
    unfold effectiveDemand
    split_ifs with hu <;> first | exact hu | norm_num

/-- The certified physical step runs exactly the charged tree/list algorithm. -/
def step (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m)
    (p : CertifiedState L m × ContinuousProcess.Noise) : CertifiedState L m :=
  p.1.replaceHead fallback (p.1.departure a p.2.1)
    (arrival L 1 (p.2.2 : ℝ)).value p.2.2
    (p.1.departure_occupied a ha hm p.2.1)
    (by rw [arrival_value]; exact (RightBoundary.leaf_eq_iff_mem_cell L p.2.2 _).mp rfl)

private theorem raw_ext {x y : State L m}
    (ht : x.tree = y.tree) (hl : x.location = y.location) : x = y := by
  cases x
  cases y
  simp_all

@[simp] theorem step_raw (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m)
    (p : CertifiedState L m × ContinuousProcess.Noise) :
    (step a ha hm fallback p).raw =
      (Implementation.step a p.1.raw fallback (p.2.1 : ℝ) (p.2.2 : ℝ)).value := by
  apply raw_ext
  · simp [step, raw, Implementation.step, head, departure, CountTree.peek_value]
  · funext j
    simp only [step, raw, Implementation.step, head, departure, CountTree.peek_value,
      replaceHead_locations]
    exact Function.apply_update (fun _ (x : unitInterval) => (x : ℝ)) _ _ _ _

@[simp] theorem step_tree (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m)
    (p : CertifiedState L m × ContinuousProcess.Noise) :
    (step a ha hm fallback p).val.1 =
      (Implementation.step a p.1.raw fallback (p.2.1 : ℝ) (p.2.2 : ℝ)).value.tree := by
  exact congrArg State.tree (step_raw a ha hm fallback p)

@[simp] theorem step_locations (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m)
    (p : CertifiedState L m × ContinuousProcess.Noise) :
    (step a ha hm fallback p).val.2.1 = Function.update p.1.val.2.1
      (Implementation.selected a p.1.raw fallback (p.2.1 : ℝ)).value p.2.2 := by
  simp [step, Implementation.selected, head, departure, raw, CountTree.peek_value]

@[simp] theorem step_leaves (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m)
    (p : CertifiedState L m × ContinuousProcess.Noise) :
    (step a ha hm fallback p).val.2.2 = Function.update p.1.val.2.2
      (Implementation.selected a p.1.raw fallback (p.2.1 : ℝ)).value
        (RightBoundary.leaf L p.2.2) := by
  simp [step, Implementation.selected, head, departure, raw, CountTree.peek_value, arrival_value]

theorem step_count (a : ℝ) (ha : 0 < a) (hm : 0 < m) (fallback : Fin m)
    (p : CertifiedState L m × ContinuousProcess.Noise) :
    (step a ha hm fallback p).count = InventoryState.move p.1.count
      (p.1.departure a p.2.1) (RightBoundary.leaf L p.2.2) := by
  rw [step, replaceHead_count, arrival_value]

end CertifiedState

end TightBound.Implementation
