import TightBound.ImplementationInvariants

open FD1D

namespace TightBound.Implementation.CountTree

noncomputable section

variable {α : Type*} {L m : ℕ}

/-- Global leaf addressed by an offset below a node. -/
def leafAddress {d k L : ℕ} (h : d + k = L) (v : DyadicNode d)
    (i : DyadicNode k) : DyadicNode L :=
  ⟨v.val * 2 ^ k + i.val, by
    rw [← h, pow_add]
    calc
      v.val * 2 ^ k + i.val < (v.val + 1) * 2 ^ k := by
        have hi := i.isLt
        rw [Nat.add_mul, one_mul]
        omega
      _ ≤ 2 ^ d * 2 ^ k := Nat.mul_le_mul_right _ v.isLt⟩

theorem leafAddress_left {d k L : ℕ} (h : d + (k + 1) = L)
    (v : DyadicNode d) (i : DyadicNode k) :
    leafAddress (by omega : (d + 1) + k = L) (leftChild v) i =
      leafAddress h v (dyadicLeafSumEquiv k (.inl i)) := by
  apply Fin.ext
  simp [leafAddress, pow_succ]
  ring

theorem leafAddress_right {d k L : ℕ} (h : d + (k + 1) = L)
    (v : DyadicNode d) (i : DyadicNode k) :
    leafAddress (by omega : (d + 1) + k = L) (rightChild v) i =
      leafAddress h v (dyadicLeafSumEquiv k (.inr i)) := by
  apply Fin.ext
  simp [leafAddress, pow_succ]
  ring

/-- A valid cache is exactly the aggregate of its actual leaf lists. -/
theorem cache_eq_aggregate
    (x : InventoryState (DyadicNode L) m) {k : ℕ} (t : CountTree α k)
    (ht : t.Valid) {d : ℕ} (h : d + k = L) (v : DyadicNode d)
    (hl : ∀ i, (t.itemsAt i).length = x.1 (leafAddress h v i)) :
    t.total = (Dynamics.aggregatedInventory x).count d v := by
  induction t generalizing d with
  | leaf n xs =>
      have hd : d = L := by omega
      subst d
      have hi := hl 0
      have he : leafAddress h v (0 : DyadicNode 0) = v := by
        apply Fin.ext
        simp [leafAddress]
      rw [he] at hi
      simpa only [total, Dynamics.aggregatedInventory_leaf_count] using ht.trans hi
  | @branch k n l r il ir =>
      have hleft : ∀ i, (l.itemsAt i).length =
          x.1 (leafAddress (by omega : (d + 1) + k = L) (leftChild v) i) := by
        intro i
        rw [leafAddress_left h]
        simpa using hl (dyadicLeafSumEquiv k (.inl i))
      have hright : ∀ i, (r.itemsAt i).length =
          x.1 (leafAddress (by omega : (d + 1) + k = L) (rightChild v) i) := by
        intro i
        rw [leafAddress_right h]
        simpa using hl (dyadicLeafSumEquiv k (.inr i))
      change n = _
      rw [(Dynamics.aggregatedInventory x).count_children d (by omega) v, ht.1,
        il ht.2.1 (by omega) (leftChild v) hleft,
        ir ht.2.2 (by omega) (rightChild v) hright]

/-- The cached-count implementation constructs the mathematical harmonic
deletion masses, not a separately stipulated probability tree. -/
theorem massTree_eq_stateDyadicMassAt
    (a : ℝ) (x : InventoryState (DyadicNode L) m) {k : ℕ}
    (t : CountTree α k) (ht : t.Valid) {d : ℕ} (h : d + k = L)
    (v : DyadicNode d)
    (hl : ∀ i, (t.itemsAt i).length = x.1 (leafAddress h v i)) :
    t.massTree a (nodeMass d v) (Dynamics.deletionLabel a x d v) =
      Transport.stateDyadicMassAt a x d k v := by
  induction t generalizing d with
  | leaf n xs => rfl
  | @branch k n l r il ir =>
      have hleft : ∀ i, (l.itemsAt i).length =
          x.1 (leafAddress (by omega : (d + 1) + k = L) (leftChild v) i) := by
        intro i
        rw [leafAddress_left h]
        simpa using hl (dyadicLeafSumEquiv k (.inl i))
      have hright : ∀ i, (r.itemsAt i).length =
          x.1 (leafAddress (by omega : (d + 1) + k = L) (rightChild v) i) := by
        intro i
        rw [leafAddress_right h]
        simpa using hl (dyadicLeafSumEquiv k (.inr i))
      have hcl := cache_eq_aggregate x l ht.2.1 (by omega) (leftChild v) hleft
      have hcr := cache_eq_aggregate x r ht.2.2 (by omega) (rightChild v) hright
      have hml : Local.massLeft a (nodeMass d v)
          (Dynamics.deletionLabel a x d v) l.total r.total =
          Dynamics.deletionLabel a x (d + 1) (leftChild v) := by
        rw [hcl, hcr]
        exact (TreePolicy.deletionMass_leftChild _ a d v).symm
      have hmr : Dynamics.deletionLabel a x d v -
          Local.massLeft a (nodeMass d v)
            (Dynamics.deletionLabel a x d v) l.total r.total =
          Dynamics.deletionLabel a x (d + 1) (rightChild v) := by
        rw [hcl, hcr]
        exact (TreePolicy.deletionMass_rightChild _ a d v).symm
      rw [hml] at hmr
      simp only [massTree, Transport.stateDyadicMassAt_succ, hml, hmr]
      congr 1
      · simpa only [nodeMass_leftChild] using il ht.2.1 (by omega) (leftChild v) hleft
      · simpa only [nodeMass_rightChild] using ir ht.2.2 (by omega) (rightChild v) hright

theorem massTree_eq_stateDyadicMass
    (a : ℝ) (x : InventoryState (DyadicNode L) m) (hm : 0 < m)
    (t : CountTree α L) (ht : t.Valid)
    (hl : ∀ i, (t.itemsAt i).length = x.1 i) :
    t.massTree a 1 1 = Dynamics.stateDyadicMass a x := by
  have h := massTree_eq_stateDyadicMassAt a x t ht (by omega : 0 + L = L)
    dyadicRoot (by
      intro i
      have he : leafAddress (by omega : 0 + L = L) dyadicRoot i = i := by
        apply Fin.ext
        simp [leafAddress, dyadicRoot]
      rw [he]
      exact hl i)
  simpa [Transport.stateDyadicMass, Dynamics.stateDyadicMass,
    Dynamics.deletionLabel, TreePolicy.deletionMass_root _ a hm] using h

end

end TightBound.Implementation.CountTree
