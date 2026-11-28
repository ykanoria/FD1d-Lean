import FD1D.ConcreteTransport
import FD1D.Initialization
import FD1D.Realization

namespace FD1D

noncomputable section

open scoped BigOperators

/-!
# Finite-history spatial evolution

This module constructs the finite path law of the leaf-count chain directly.
A history starts from a uniformly sampled labeled dyadic assignment and is
extended by a deleted leaf and an independently uniform arrival leaf.

Spatial locations are kept separate from this finite law.  A
`SpatialEvolution` certifies that one concrete `SupplyConfiguration` over
each history has the prescribed initial count state and follows the appended
delete/arrive move at every step.
-/

namespace HierarchicalDynamics

variable {L m : ℕ}

/-- A length-`t` finite history: an initial labeled assignment followed by
`t` deleted/arrived leaf pairs.  The indexed constructors make histories of
different lengths disjoint. -/
inductive FiniteHistory (L m : ℕ) : ℕ → Type
  | initial (assignment : DyadicAssignment L m) : FiniteHistory L m 0
  | extend {t : ℕ} (history : FiniteHistory L m t)
      (deleted arrived : DyadicNode L) : FiniteHistory L m (t + 1)
  deriving DecidableEq

namespace FiniteHistory

/-- The count state determined pathwise by a finite history. -/
def countState : {t : ℕ} → FiniteHistory L m t →
    InventoryState (DyadicNode L) m
  | 0, .initial assignment => assignmentState assignment
  | _ + 1, .extend h deleted arrived =>
      InventoryState.move (countState h) deleted arrived

@[simp]
theorem countState_zero (assignment : DyadicAssignment L m) :
    countState (.initial assignment) = assignmentState assignment :=
  rfl

@[simp]
theorem countState_extend {t : ℕ} (h : FiniteHistory L m t)
    (deleted arrived : DyadicNode L) :
    countState (.extend h deleted arrived) =
      InventoryState.move (countState h) deleted arrived :=
  rfl

/-- Length-zero histories are equivalent to their initial assignments. -/
def initialEquiv :
    DyadicAssignment L m ≃ FiniteHistory L m 0 where
  toFun := .initial
  invFun
    | .initial assignment => assignment
  left_inv _ := rfl
  right_inv
    | .initial _ => rfl

/-- A successor history is equivalently a shorter history together with its
last deleted/arrived leaf pair. -/
def extendEquiv {t : ℕ} :
    (FiniteHistory L m t × (DyadicNode L × DyadicNode L)) ≃
      FiniteHistory L m (t + 1) where
  toFun
    | (h, deleted, arrived) => .extend h deleted arrived
  invFun
    | .extend h deleted arrived => (h, deleted, arrived)
  left_inv
    | (_h, _deleted, _arrived) => rfl
  right_inv
    | .extend _h _deleted _arrived => rfl

end FiniteHistory

instance finiteHistoryFintype (L m : ℕ) :
    ∀ t, Fintype (FiniteHistory L m t)
  | 0 =>
      Fintype.ofEquiv (DyadicAssignment L m)
        (FiniteHistory.initialEquiv (L := L) (m := m))
  | t + 1 =>
      letI := finiteHistoryFintype L m t
      Fintype.ofEquiv
        (FiniteHistory L m t × (DyadicNode L × DyadicNode L))
        (FiniteHistory.extendEquiv (L := L) (m := m) (t := t))

/--
A concrete spatial configuration over every finite history, certified to
project to the history's initial assignment and each subsequent count move.
-/
structure SpatialEvolution (L m : ℕ) where
  configuration :
    {t : ℕ} → FiniteHistory L m t → SupplyConfiguration L m
  initial_countState :
    ∀ assignment : DyadicAssignment L m,
      (configuration (.initial assignment)).countState =
        assignmentState assignment
  next_countState :
    ∀ {t : ℕ} (h : FiniteHistory L m t)
      (deleted arrived : DyadicNode L),
      (configuration (.extend h deleted arrived)).countState =
        InventoryState.move (configuration h).countState deleted arrived

namespace SpatialEvolution

/-- Every certified configuration projects to the recursively defined
history count state. -/
@[simp]
  theorem configuration_countState (E : SpatialEvolution L m) :
    ∀ {t : ℕ} (h : FiniteHistory L m t),
      (E.configuration h).countState = FiniteHistory.countState h
  | 0, .initial assignment => E.initial_countState assignment
  | _ + 1, .extend h deleted arrived => by
      rw [E.next_countState, E.configuration_countState h]
      rfl

/-- A canonical certificate exists by realizing the recursive count state
at every history. -/
noncomputable def canonical : SpatialEvolution L m where
  configuration h :=
    SupplyConfiguration.ofCountState (FiniteHistory.countState h)
  initial_countState assignment := by simp
  next_countState h deleted arrived := by simp

end SpatialEvolution

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Expectation commutes with pushforward of a finite law. -/
theorem finiteLaw_expect_map [DecidableEq β] (μ : FiniteLaw α)
    (f : α → β) (g : β → ℝ) :
    (μ.map f).expect g = μ.expect (fun x => g (f x)) := by
  classical
  rw [FiniteLaw.expect, FiniteLaw.expect]
  simp only [FiniteLaw.mass_map]
  calc
    (∑ y, (∑ x with f x = y, μ.mass x) * g y) =
        ∑ y, ∑ x with f x = y, μ.mass x * g (f x) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = ∑ x, μ.mass x * g (f x) := by
      rw [Finset.sum_fiberwise_of_maps_to
        (t := Finset.univ) (s := Finset.univ)
        (g := f) (f := fun x => μ.mass x * g (f x)) (by simp)]

/-- The expectation of a singleton indicator is its probability mass. -/
theorem finiteLaw_expect_indicator_eq_mass [DecidableEq α]
    (μ : FiniteLaw α) (y : α) :
    μ.expect (fun x => if x = y then 1 else 0) = μ.mass y := by
  simp [FiniteLaw.expect]

variable {γ : Type*} [Fintype γ]

/-- Pushforwards compose. -/
theorem finiteLaw_map_map [DecidableEq β] [DecidableEq γ]
    (μ : FiniteLaw α) (f : α → β) (g : β → γ) :
    (μ.map f).map g = μ.map (fun x => g (f x)) := by
  apply FiniteLaw.ext
  intro z
  calc
    ((μ.map f).map g).mass z =
        ((μ.map f).map g).expect
          (fun y => if y = z then 1 else 0) :=
      (finiteLaw_expect_indicator_eq_mass _ z).symm
    _ = μ.expect (fun x => if g (f x) = z then 1 else 0) := by
      rw [finiteLaw_expect_map, finiteLaw_expect_map]
    _ = (μ.map (fun x => g (f x))).expect
          (fun y => if y = z then 1 else 0) := by
      rw [finiteLaw_expect_map]
    _ = (μ.map (fun x => g (f x))).mass z :=
      finiteLaw_expect_indicator_eq_mass _ z

/--
The concrete finite path law.  Initially every labeled leaf assignment is
uniform.  Given a history, the next deleted leaf has `deletionRule`
probability at its count state and the arrival leaf is independently uniform.
-/
def finiteHistoryLaw (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    (t : ℕ) → FiniteLaw (FiniteHistory L m t)
  | 0 =>
      (FiniteLaw.uniform : FiniteLaw (DyadicAssignment L m)).map
        FiniteHistory.initial
  | t + 1 =>
      let μ := finiteHistoryLaw a ha hm t
      let R := deletionRule (L := L) (m := m) a ha hm
      {
        mass := fun
          | .extend h deleted _ =>
              μ.mass h * R.prob (FiniteHistory.countState h) deleted *
                (1 / Fintype.card (DyadicNode L) : ℝ)
        mass_nonneg := fun
          | .extend h deleted _ =>
              mul_nonneg
                (mul_nonneg (μ.mass_nonneg h)
                  (R.nonneg (FiniteHistory.countState h) deleted))
                (by positivity)
        sum_mass := by
          rw [← (FiniteHistory.extendEquiv
            (L := L) (m := m) (t := t)).sum_comp]
          simp_rw [Fintype.sum_prod_type]
          simp only [FiniteHistory.extendEquiv]
          change
            (∑ h : FiniteHistory L m t,
              ∑ deleted : DyadicNode L,
                ∑ _arrived : DyadicNode L,
                  μ.mass h *
                      R.prob (FiniteHistory.countState h) deleted *
                    (1 / Fintype.card (DyadicNode L) : ℝ)) = 1
          have huniform :
              (∑ _ : DyadicNode L,
                (1 / Fintype.card (DyadicNode L) : ℝ)) = 1 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hcard :
                (Fintype.card (DyadicNode L) : ℝ) ≠ 0 := by
              exact_mod_cast Fintype.card_ne_zero
            field_simp
          have harrival (h : FiniteHistory L m t)
              (deleted : DyadicNode L) :
              (∑ _arrived : DyadicNode L,
                μ.mass h *
                    R.prob (FiniteHistory.countState h) deleted *
                  (1 / Fintype.card (DyadicNode L) : ℝ)) =
                μ.mass h *
                  R.prob (FiniteHistory.countState h) deleted := by
            calc
              _ = (μ.mass h *
                    R.prob (FiniteHistory.countState h) deleted) *
                    (∑ _arrived : DyadicNode L,
                      (1 / Fintype.card (DyadicNode L) : ℝ)) := by
                rw [Finset.mul_sum]
              _ = _ := by rw [huniform, mul_one]
          have hdeletion (h : FiniteHistory L m t) :
              (∑ deleted : DyadicNode L,
                μ.mass h *
                  R.prob (FiniteHistory.countState h) deleted) =
                μ.mass h := by
            calc
              _ = μ.mass h *
                  (∑ deleted : DyadicNode L,
                    R.prob (FiniteHistory.countState h) deleted) := by
                rw [Finset.mul_sum]
              _ = _ := by rw [R.sum_prob, mul_one]
          calc
            _ = ∑ h : FiniteHistory L m t,
                  ∑ deleted : DyadicNode L,
                    μ.mass h *
                      R.prob (FiniteHistory.countState h) deleted := by
              apply Finset.sum_congr rfl
              intro h _
              apply Finset.sum_congr rfl
              intro deleted _
              exact harrival h deleted
            _ = ∑ h : FiniteHistory L m t, μ.mass h := by
              apply Finset.sum_congr rfl
              intro h _
              exact hdeletion h
            _ = 1 := μ.sum_mass
      }

@[simp]
theorem finiteHistoryLaw_zero_mass
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (assignment : DyadicAssignment L m) :
    (finiteHistoryLaw a ha hm 0).mass (.initial assignment) =
      (1 / Fintype.card (DyadicAssignment L m) : ℝ) :=
  by
    rw [finiteHistoryLaw, FiniteLaw.mass_map]
    have hf :
        Finset.univ.filter
            (fun x : DyadicAssignment L m =>
              FiniteHistory.initial x =
                FiniteHistory.initial assignment) =
          {assignment} := by
      ext x
      simp
    rw [hf]
    simp

@[simp]
theorem finiteHistoryLaw_succ_mass
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) {t : ℕ}
    (h : FiniteHistory L m t) (deleted arrived : DyadicNode L) :
    (finiteHistoryLaw a ha hm (t + 1)).mass
        (.extend h deleted arrived) =
      (finiteHistoryLaw a ha hm t).mass h *
        (deletionRule a ha hm).prob
          (FiniteHistory.countState h) deleted *
        (1 / Fintype.card (DyadicNode L) : ℝ) :=
  rfl

private theorem finiteHistoryLaw_expect_indicator_succ
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (t : ℕ)
    (y : InventoryState (DyadicNode L) m) :
    (finiteHistoryLaw a ha hm (t + 1)).expect
        (fun h => if FiniteHistory.countState h = y then 1 else 0) =
      (finiteHistoryLaw a ha hm t).expect
        (fun h => kernel a ha hm (FiniteHistory.countState h) y) := by
  rw [FiniteLaw.expect]
  rw [← (FiniteHistory.extendEquiv
    (L := L) (m := m) (t := t)).sum_comp]
  simp_rw [Fintype.sum_prod_type]
  simp only [FiniteHistory.extendEquiv]
  rw [FiniteLaw.expect]
  apply Finset.sum_congr rfl
  intro h _
  change
    (∑ deleted, ∑ arrived,
      ((finiteHistoryLaw a ha hm t).mass h *
          (deletionRule a ha hm).prob
            (FiniteHistory.countState h) deleted *
          (1 / Fintype.card (DyadicNode L) : ℝ)) *
        (if InventoryState.move (FiniteHistory.countState h)
            deleted arrived = y then 1 else 0)) =
      (finiteHistoryLaw a ha hm t).mass h *
        (deletionRule a ha hm).kernel
          (FiniteHistory.countState h) y
  rw [DeletionRule.kernel_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro deleted _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro arrived _
  by_cases hmove :
      InventoryState.move (FiniteHistory.countState h)
        deleted arrived = y
  · simp [hmove]
    ring
  · simp [hmove]

/-- One path extension pushes forward to one step of the concrete count
kernel. -/
theorem finiteHistoryLaw_countState_succ
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (t : ℕ) :
    (finiteHistoryLaw a ha hm (t + 1)).map
        FiniteHistory.countState =
      (kernel (L := L) (m := m) a ha hm).step
        ((finiteHistoryLaw a ha hm t).map
          FiniteHistory.countState) := by
  apply FiniteLaw.ext
  intro y
  calc
    ((finiteHistoryLaw a ha hm (t + 1)).map
        FiniteHistory.countState).mass y =
        ((finiteHistoryLaw a ha hm (t + 1)).map
          FiniteHistory.countState).expect
            (fun x => if x = y then 1 else 0) :=
      (finiteLaw_expect_indicator_eq_mass _ y).symm
    _ = (finiteHistoryLaw a ha hm (t + 1)).expect
          (fun h =>
            if FiniteHistory.countState h = y then 1 else 0) := by
      rw [finiteLaw_expect_map]
    _ = (finiteHistoryLaw a ha hm t).expect
          (fun h =>
            kernel a ha hm (FiniteHistory.countState h) y) :=
      finiteHistoryLaw_expect_indicator_succ a ha hm t y
    _ = ((finiteHistoryLaw a ha hm t).map
          FiniteHistory.countState).expect
            (fun x => kernel a ha hm x y) := by
      rw [finiteLaw_expect_map]
    _ = ((kernel (L := L) (m := m) a ha hm).step
          ((finiteHistoryLaw a ha hm t).map
            FiniteHistory.countState)).mass y :=
      rfl

/-- The exact count-state marginal of the length-`t` history law is the
`t`-fold concrete kernel iterate from the refreshed law. -/
theorem finiteHistoryLaw_countState
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    ∀ t : ℕ,
      (finiteHistoryLaw a ha hm t).map
          FiniteHistory.countState =
        (kernel (L := L) (m := m) a ha hm).iterate t
          (refreshedLaw L m)
  | 0 => by
      change
        (((FiniteLaw.uniform :
            FiniteLaw (DyadicAssignment L m)).map
              FiniteHistory.initial).map
                FiniteHistory.countState) =
          (FiniteLaw.uniform :
            FiniteLaw (DyadicAssignment L m)).map assignmentState
      rw [finiteLaw_map_map]
      rfl
  | t + 1 => by
      rw [finiteHistoryLaw_countState_succ a ha hm t,
        finiteHistoryLaw_countState a ha hm t]
      rfl

/-- Mapping a certified spatial history to its configuration's count state
has exactly the refreshed count-chain iterate law. -/
theorem SpatialEvolution.configuration_countState_law
    (E : SpatialEvolution L m)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (t : ℕ) :
    (finiteHistoryLaw a ha hm t).map
        (fun h => (E.configuration h).countState) =
      (kernel (L := L) (m := m) a ha hm).iterate t
        (refreshedLaw L m) := by
  have hstate :
      (fun h : FiniteHistory L m t =>
        (E.configuration h).countState) =
      FiniteHistory.countState := by
    funext h
    exact E.configuration_countState h
  rw [hstate]
  exact finiteHistoryLaw_countState a ha hm t

/-- The state-only one-cell Haar transport majorant. -/
def stateTransportEnvelope (a : ℝ)
    (x : InventoryState (DyadicNode L) m) : ℝ :=
  1 / ((2 ^ L : ℕ) : ℝ) +
    cdfTransportArea
      (haarCombination (haarNodeLeft (L := L))
        (haarNodeWidth (L := L)) (stateHaarCoefficient a x))

/-- One-period actual configured cost at a certified finite history. -/
def SpatialEvolution.configuredCost
    (E : SpatialEvolution L m) (a : ℝ) (hm : 0 < m)
    {t : ℕ} (h : FiniteHistory L m t) : ℝ :=
  (E.configuration h).expectedActualDistance
    (stateDyadicMass a (E.configuration h).countState)
    (SupplyConfiguration.canonicalFallback hm)

/-- Every certified history's actual configured cost is bounded by the
state-only transport envelope at its recursive count state. -/
theorem SpatialEvolution.configuredCost_le_stateTransportEnvelope
    (E : SpatialEvolution L m)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    {t : ℕ} (h : FiniteHistory L m t) :
    E.configuredCost a hm h ≤
      stateTransportEnvelope a (FiniteHistory.countState h) := by
  simpa [SpatialEvolution.configuredCost, stateTransportEnvelope,
    E.configuration_countState h] using
    (stateActualCost_pointwise a ha hm (E.configuration h)
      (SupplyConfiguration.canonicalFallback hm))

/--
The expected actual configured cost under the finite history law is bounded
by the corresponding refreshed count-iterate expectation of the state-only
transport envelope.
-/
theorem SpatialEvolution.expected_configuredCost_le_transportEnvelope
    (E : SpatialEvolution L m)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) (t : ℕ) :
    (finiteHistoryLaw a ha hm t).expect
        (E.configuredCost a hm) ≤
      ((kernel (L := L) (m := m) a ha hm).iterate t
        (refreshedLaw L m)).expect (stateTransportEnvelope a) := by
  calc
    (finiteHistoryLaw a ha hm t).expect
        (E.configuredCost a hm) ≤
        (finiteHistoryLaw a ha hm t).expect
          (fun h =>
            stateTransportEnvelope a (FiniteHistory.countState h)) :=
      (finiteHistoryLaw a ha hm t).expect_mono
        (E.configuredCost_le_stateTransportEnvelope a ha hm)
    _ = ((finiteHistoryLaw a ha hm t).map
          FiniteHistory.countState).expect
            (stateTransportEnvelope a) := by
      rw [finiteLaw_expect_map]
    _ = ((kernel (L := L) (m := m) a ha hm).iterate t
          (refreshedLaw L m)).expect (stateTransportEnvelope a) := by
      rw [finiteHistoryLaw_countState a ha hm t]

end HierarchicalDynamics

end

end FD1D
