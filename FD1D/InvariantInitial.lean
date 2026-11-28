import FD1D.InvariantTransport

namespace FD1D

noncomputable section

namespace HierarchicalDynamics

/-!
# Transport symmetry from an invariant initial law

The concrete kernel preserves invariance under every child-subtree swap.
Consequently, any such initial count law gives the same complete Haar
cross-term cancellation as the refreshed law, both at each time and after
adjoining a uniformly sampled time coordinate.
-/

/-- Every iterate of the concrete kernel preserves all child-subtree swap
invariances of the initial count law. -/
theorem concrete_iterate_lawInvariant_of_swapInvariant
    {L m : ℕ} (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hinv : ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant μ
        (TreeSymmetry.inventorySwap d.isLt v))
    (n : ℕ) :
    ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant
        ((kernel (L := L) (m := m) a ha hm).iterate n μ)
        (TreeSymmetry.inventorySwap d.isLt v) := by
  intro d v
  exact FiniteKernel.iterate_lawInvariant
    (TreeSymmetry.concrete_kernel_equivariant d.isLt v a ha hm)
    (hinv d v) n

/-- Every concrete-kernel iterate from a swap-invariant initial law has the
complete Haar cross-term symmetry. -/
theorem concrete_iterate_haar_crossTerm_symmetry_of_swapInvariant
    {L m : ℕ} (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hinv : ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant μ
        (TreeSymmetry.inventorySwap d.isLt v))
    (n : ℕ) :
    ∀ i j, i ≠ j →
      IntervalsSeparated (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) i j ∨
        ((kernel (L := L) (m := m) a ha hm).iterate n μ).OddSymmetry
          (fun x =>
            stateHaarCoefficient a x i *
              stateHaarCoefficient a x j) := by
  apply concrete_haar_crossTerm_symmetry_of_swapInvariant a ha
  exact concrete_iterate_lawInvariant_of_swapInvariant
    a ha hm μ hinv n

/-- The uniform mixture of the first `T` concrete-kernel iterates from a
swap-invariant initial law has the time-lifted complete Haar cross-term
symmetry. -/
theorem concrete_timeAverage_haar_crossTerm_symmetry_of_swapInvariant
    {L m T : ℕ} (a : ℝ) (ha : 0 < a) (hm : 0 < m) (hT : 0 < T)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hinv : ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant μ
        (TreeSymmetry.inventorySwap d.isLt v)) :
    ∀ i j, i ≠ j →
      IntervalsSeparated (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) i j ∨
        (FiniteLaw.timeAverage hT (fun t : Fin T =>
          (kernel (L := L) (m := m) a ha hm).iterate t.val μ)).OddSymmetry
            (fun z =>
              stateHaarCoefficient a z.2 i *
                stateHaarCoefficient a z.2 j) := by
  apply completeHaar_crossTerm_symmetry_of_invariant_swaps
    (FiniteLaw.timeAverage hT (fun t : Fin T =>
      (kernel (L := L) (m := m) a ha hm).iterate t.val μ))
    (fun z i => stateHaarCoefficient a z.2 i)
    (fun d v => FiniteLaw.timeLiftPerm (T := T)
      (TreeSymmetry.inventorySwap d.isLt v))
  · intro d v
    apply FiniteLaw.timeAverage_lawInvariant
    intro t
    exact concrete_iterate_lawInvariant_of_swapInvariant
      a ha hm μ hinv t.val d v
  · intro d v z
    rcases z with ⟨t, x⟩
    change stateHaarCoefficient a
        (TreeSymmetry.inventorySwap d.isLt v x) ⟨d, v⟩ =
      -stateHaarCoefficient a x ⟨d, v⟩
    simpa only [stateHaarCoefficient,
      stateDyadicMass_nodeCoefficient a ha] using
        concrete_haarCoefficient_swapNode a ha ⟨d, v⟩ x
  · intro d v k w hkd z
    rcases z with ⟨t, x⟩
    change stateHaarCoefficient a
        (TreeSymmetry.inventorySwap d.isLt v x) ⟨k, w⟩ =
      stateHaarCoefficient a x ⟨k, w⟩
    simpa only [stateHaarCoefficient,
      stateDyadicMass_nodeCoefficient a ha] using
        concrete_haarCoefficient_strictAncestor
          a ha ⟨d, v⟩ ⟨k, w⟩ hkd x

end HierarchicalDynamics

end

end FD1D
