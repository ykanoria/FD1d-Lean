import TightBound.Process
import TightBound.Complexity

/-!
An explicit real-RAM implementation.  Tree records cache their inventory;
leaf records point to singly linked lists.  Reading a field, following or
writing a pointer, and one scalar arithmetic/comparison operation each cost
one unit.  Lists below denote the contents reachable from those pointers;
`head`, `tail`, and `cons` are the linked-list primitives, not array scans.
The dyadic index equivalences use the fixed offsets `2^k` of the complete
tree. Setup stores these per-depth offsets; an index conversion reads that
offset and performs its comparison/addition/subtraction. It does not
recompute exponentiation during a period. The per-depth storage is included
in the evaluator workspace account in `ImplementationMemory.lean`.
-/

open FD1D

namespace TightBound.Implementation

noncomputable section

universe u

structure Run (α : Type*) where
  value : α
  work : ℕ

/-- Expressions make the arithmetic accounting inspectable. Constants are
already-loaded registers; each arithmetic node is one real-RAM operation. -/
inductive Arithmetic where
  | register : ℝ → Arithmetic
  | add : Arithmetic → Arithmetic → Arithmetic
  | sub : Arithmetic → Arithmetic → Arithmetic
  | mul : Arithmetic → Arithmetic → Arithmetic
  | div : Arithmetic → Arithmetic → Arithmetic

def Arithmetic.eval : Arithmetic → ℝ
  | .register x => x
  | .add x y => x.eval + y.eval
  | .sub x y => x.eval - y.eval
  | .mul x y => x.eval * y.eval
  | .div x y => x.eval / y.eval

def Arithmetic.work : Arithmetic → ℕ
  | .register _ => 0
  | .add x y | .sub x y | .mul x y | .div x y => x.work + y.work + 1

def harmonicExpression (a p q : ℝ) (x y : ℕ) : Arithmetic :=
  .div
    (.add (.register q)
      (.mul (.register a)
        (.sub
          (.div (.div (.register p) (.register 2))
            (.add (.register y) (.div (.register a) (.register 2))))
          (.div (.div (.register p) (.register 2))
            (.add (.register x) (.div (.register a) (.register 2)))))))
    (.register 2)

def split (a p q : ℝ) (x y : ℕ) : Run ℝ :=
  if y = 0 then ⟨q, 1⟩
  else if x = 0 then ⟨0, 2⟩
  else ⟨(harmonicExpression a p q x y).eval,
    2 + (harmonicExpression a p q x y).work⟩

@[simp] theorem split_value (a p q : ℝ) (x y : ℕ) :
    (split a p q x y).value = Local.massLeft a p q x y := by
  unfold split Local.massLeft
  split_ifs <;> simp [harmonicExpression, Arithmetic.eval, Local.h]

theorem split_work (a p q : ℝ) (x y : ℕ) :
    (split a p q x y).work ≤ 14 := by
  simp only [split]
  split_ifs <;> norm_num [harmonicExpression, Arithmetic.work]

/-- Every tree node has its subtree count cached. -/
inductive CountTree (α : Type u) : ℕ → Type u
  | leaf (cached : ℕ) (items : List α) : CountTree α 0
  | branch {L : ℕ} (cached : ℕ) (left right : CountTree α L) : CountTree α (L + 1)

namespace CountTree

variable {α : Type*}

def total : {L : ℕ} → CountTree α L → ℕ
  | _, .leaf n _ => n
  | _, .branch n _ _ => n

def size : {L : ℕ} → CountTree α L → ℕ
  | _, .leaf _ xs => xs.length
  | _, .branch _ l r => l.size + r.size

def Valid : {L : ℕ} → CountTree α L → Prop
  | _, .leaf n xs => n = xs.length
  | _, .branch n l r => n = l.total + r.total ∧ l.Valid ∧ r.Valid

theorem total_eq_size {L : ℕ} (t : CountTree α L) (ht : t.Valid) :
    t.total = t.size := by
  induction t with
  | leaf n xs => exact ht
  | branch n l r il ir =>
      exact ht.1.trans (congrArg₂ (· + ·) (il ht.2.1) (ir ht.2.2))

def itemsAt : {L : ℕ} → CountTree α L → DyadicNode L → List α
  | 0, .leaf _ xs, _ => xs
  | L + 1, .branch _ l r, i =>
      match (dyadicLeafSumEquiv L).symm i with
      | .inl j => l.itemsAt j
      | .inr j => r.itemsAt j

@[simp] theorem itemsAt_left {L : ℕ} (n : ℕ) (l r : CountTree α L)
    (i : DyadicNode L) :
    (CountTree.branch n l r).itemsAt (dyadicLeafSumEquiv L (.inl i)) = l.itemsAt i := by
  simp [itemsAt]

@[simp] theorem itemsAt_right {L : ℕ} (n : ℕ) (l r : CountTree α L)
    (i : DyadicNode L) :
    (CountTree.branch n l r).itemsAt (dyadicLeafSumEquiv L (.inr i)) = r.itemsAt i := by
  simp [itemsAt]

theorem sum_itemsAt_length {L : ℕ} (t : CountTree α L) :
    ∑ i, (t.itemsAt i).length = t.size := by
  induction t with
  | leaf n xs => simp [itemsAt, size]
  | @branch L n l r il ir =>
      rw [← (dyadicLeafSumEquiv L).sum_comp]
      simpa [Fintype.sum_sum_type, size] using congrArg₂ (· + ·) il ir

/-- The mathematical mass tree represented by the cached counts. -/
def massTree (a : ℝ) : {L : ℕ} → CountTree α L → ℝ → ℝ → DyadicMass L
  | 0, .leaf _ _, _, q => .leaf q
  | L + 1, .branch _ l r, p, q =>
      let ql := Local.massLeft a p q l.total r.total
      .branch (l.massTree a (p / 2) ql) (r.massTree a (p / 2) (q - ql))

@[simp] theorem massTree_total {L : ℕ} (a : ℝ) (t : CountTree α L) (p q : ℝ) :
    (t.massTree a p q).total = q := by
  induction t generalizing p q with
  | leaf => rfl
  | branch n l r il ir => simp [massTree, DyadicMass.total, il, ir]

/-- Strict left descent, exactly as in the manuscript. The per-level overhead
charges two child-pointer reads, two cached-count reads, the current dyadic
offset-table read, width division, comparison, address bookkeeping and
continuation control. The right branch
also subtracts from the carried mass and demand. The arithmetic expression
inside `split` is charged separately. -/
def select (a : ℝ) : {L : ℕ} → CountTree α L → ℝ → ℝ → ℝ → Run (DyadicNode L)
  | 0, .leaf _ _, _, _, _ => ⟨0, 0⟩
  | L + 1, .branch _ l r, p, q, u =>
      let s := split a p q l.total r.total
      if u < s.value then
        let child := l.select a (p / 2) s.value u
        ⟨dyadicLeafSumEquiv L (.inl child.value), s.work + child.work + 10⟩
      else
        let child := r.select a (p / 2) (q - s.value) (u - s.value)
        ⟨dyadicLeafSumEquiv L (.inr child.value), s.work + child.work + 12⟩

theorem select_work {L : ℕ} (a : ℝ) (t : CountTree α L) (p q u : ℝ) :
    (t.select a p q u).work ≤ 26 * L := by
  induction t generalizing p q u with
  | leaf => simp [select]
  | @branch L n l r il ir =>
      have hs := split_work a p q l.total r.total
      simp only [select]
      split_ifs
      · have hi := il (p / 2) (split a p q l.total r.total).value u
        dsimp at hi ⊢
        omega
      · have hi := ir (p / 2) (q - (split a p q l.total r.total).value)
          (u - (split a p q l.total r.total).value)
        dsimp at hi ⊢
        omega

/-- Read the list head at a leaf. Each internal record charges the current
offset-table read, comparison, index arithmetic, pointer read and control
(five); the leaf reads the head pointer
and then its stored label. -/
def peek : {L : ℕ} → CountTree α L → DyadicNode L → Run (Option α)
  | 0, .leaf _ xs, _ => ⟨xs.head?, 2⟩
  | L + 1, .branch _ l r, i =>
      match (dyadicLeafSumEquiv L).symm i with
      | .inl j => let s := l.peek j; ⟨s.value, s.work + 5⟩
      | .inr j => let s := r.peek j; ⟨s.value, s.work + 5⟩

@[simp] theorem peek_value {L : ℕ} (t : CountTree α L) (i : DyadicNode L) :
    (t.peek i).value = (t.itemsAt i).head? := by
  induction t with
  | leaf => rfl
  | branch n l r il ir =>
      simp only [peek, itemsAt]
      split <;> simp_all

theorem peek_work {L : ℕ} (t : CountTree α L) (i : DyadicNode L) :
    (t.peek i).work = 5 * L + 2 := by
  induction t with
  | leaf => rfl
  | branch n l r il ir =>
      simp only [peek]
      split <;> simp_all <;> omega

/-- Remove the head and decrement the cached count on precisely one path.
The leaf charges count read/subtract/write, head read, next-pointer read,
head write, and cell recycling (seven). Each ancestor charges count
read/subtract/write, child-pointer read/write, the current offset-table read,
comparison, index arithmetic, and continuation control (nine). -/
def popAt : {L : ℕ} → CountTree α L → DyadicNode L → Run (CountTree α L)
  | 0, .leaf n xs, _ => ⟨.leaf (n - 1) xs.tail, 7⟩
  | L + 1, .branch n l r, i =>
      match (dyadicLeafSumEquiv L).symm i with
      | .inl j =>
          let s := l.popAt j
          ⟨.branch (n - 1) s.value r, s.work + 9⟩
      | .inr j =>
          let s := r.popAt j
          ⟨.branch (n - 1) l s.value, s.work + 9⟩

/-- Insert at the linked-list head and increment caches on one path.
The leaf charges count read/add/write, head read/write, acquiring the
recycled cell, and writing its label and next pointer (eight). Ancestors
have the same nine primitive operations as in `popAt`, including the current
offset-table read. -/
def pushAt (item : α) : {L : ℕ} → CountTree α L → DyadicNode L → Run (CountTree α L)
  | 0, .leaf n xs, _ => ⟨.leaf (n + 1) (item :: xs), 8⟩
  | L + 1, .branch n l r, i =>
      match (dyadicLeafSumEquiv L).symm i with
      | .inl j =>
          let s := l.pushAt item j
          ⟨.branch (n + 1) s.value r, s.work + 9⟩
      | .inr j =>
          let s := r.pushAt item j
          ⟨.branch (n + 1) l s.value, s.work + 9⟩

theorem popAt_work {L : ℕ} (t : CountTree α L) (i : DyadicNode L) :
    (t.popAt i).work = 9 * L + 7 := by
  induction t with
  | leaf => rfl
  | branch n l r il ir =>
      simp only [popAt]
      split <;> simp_all <;> omega

theorem pushAt_work {L : ℕ} (item : α) (t : CountTree α L) (i : DyadicNode L) :
    (t.pushAt item i).work = 9 * L + 8 := by
  induction t with
  | leaf => rfl
  | branch n l r il ir =>
      simp only [pushAt]
      split <;> simp_all <;> omega

theorem popAt_total {L : ℕ} (t : CountTree α L) (i : DyadicNode L) :
    (t.popAt i).value.total = t.total - 1 := by
  cases t with
  | leaf => rfl
  | branch n l r =>
      simp only [popAt]
      split <;> rfl

theorem pushAt_total {L : ℕ} (item : α) (t : CountTree α L) (i : DyadicNode L) :
    (t.pushAt item i).value.total = t.total + 1 := by
  cases t with
  | leaf => rfl
  | branch n l r =>
      simp only [pushAt]
      split <;> rfl

/-- Count words in the represented storage: cached count plus list pointer
at a leaf; cached count plus two child pointers at an internal node; label
plus next pointer for every live supply-list cell. -/
def words : {L : ℕ} → CountTree α L → ℕ
  | _, .leaf _ xs => 2 + 2 * xs.length
  | _, .branch _ l r => 3 + l.words + r.words

theorem words_bound {L : ℕ} (t : CountTree α L) :
    t.words ≤ 3 * (2 ^ (L + 1) - 1) + 2 * t.size := by
  induction t with
  | leaf n xs => simp [words, size]
  | @branch L n l r il ir =>
      simp only [words, size]
      have hp := Nat.two_pow_pos (L + 1)
      rw [pow_succ (2 : ℕ) (L + 1)]
      omega

end CountTree

/-- Strict dyadic locator for a replenishment, carrying the current width.
Each level charges half-width division, the current offset-table read,
comparison, returned leaf-index/address arithmetic and continuation/control
bookkeeping (six operations). Going right
also subtracts the half-width from the residual (seven). The half-width is
computed once and retained in a register. -/
def arrival : (L : ℕ) → ℝ → ℝ → Run (DyadicNode L)
  | 0, _, _ => ⟨0, 0⟩
  | L + 1, p, u =>
      let half := p / 2
      if u < half then
        let s := arrival L half u
        ⟨dyadicLeafSumEquiv L (.inl s.value), s.work + 6⟩
      else
        let s := arrival L half (u - half)
        ⟨dyadicLeafSumEquiv L (.inr s.value), s.work + 7⟩

theorem arrival_work (L : ℕ) (p u : ℝ) :
    (arrival L p u).work ≤ 7 * L := by
  induction L generalizing p u with
  | zero => simp [arrival]
  | succ L ih =>
      simp only [arrival]
      split_ifs
      · have h := ih (p / 2) u
        dsimp at h ⊢
        omega
      · have h := ih (p / 2) (u - p / 2)
        dsimp at h ⊢
        omega

/-- A physical supply array and the actual linked lists used for selection. -/
structure State (L m : ℕ) where
  tree : CountTree (Fin m) L
  location : Fin m → ℝ

/-- The endpoint `1` has probability zero; route it through the first nonempty
quantile interval so the list operation is feasible on the entire unit interval. -/
def effectiveDemand (u : ℝ) : ℝ := if u < 1 then u else 0

def selected {L m : ℕ} (a : ℝ) (s : State L m) (fallback : Fin m) (u : ℝ) :
    Run (Fin m) :=
  let i := s.tree.select a 1 1 (effectiveDemand u)
  let j := s.tree.peek i.value
  ⟨j.value.getD fallback, i.work + j.work + 2⟩

/-- One period of the manuscript's policy. The departing list head is moved
to the arrival leaf; its supply-array slot is overwritten by the replenishment.
The fallback totalizes an empty selected list and is charged as an ordinary
label read. Feasibility rules out this case on the stochastic execution. -/
def step {L m : ℕ} (a : ℝ) (s : State L m) (fallback : Fin m) (u v : ℝ) :
    Run (State L m) :=
  let d := s.tree.select a 1 1 (effectiveDemand u)
  let j := s.tree.peek d.value
  let label := j.value.getD fallback
  let b := arrival L 1 v
  let removed := s.tree.popAt d.value
  let inserted := removed.value.pushAt label b.value
  ⟨⟨inserted.value, Function.update s.location label v⟩,
    d.work + j.work + b.work + removed.work + inserted.work + 10⟩

def cost {L m : ℕ} (a : ℝ) (s : State L m) (fallback : Fin m) (u : ℝ) : ℝ :=
  |s.location (selected a s fallback u).value - u|

theorem step_work {L m : ℕ} (a : ℝ) (s : State L m) (fallback : Fin m) (u v : ℝ) :
    (step a s fallback u v).work ≤ 56 * L + 27 := by
  have hd := CountTree.select_work a s.tree 1 1 (effectiveDemand u)
  have hb := arrival_work L 1 v
  simp only [step, CountTree.peek_work, CountTree.popAt_work, CountTree.pushAt_work]
  omega

theorem step_location_selected {L m : ℕ} (a : ℝ) (s : State L m)
    (fallback : Fin m) (u v : ℝ) :
    (step a s fallback u v).value.location (selected a s fallback u).value = v := by
  simp [step, selected]

theorem step_location_other {L m : ℕ} (a : ℝ) (s : State L m)
    (fallback : Fin m) (u v : ℝ) (j : Fin m)
    (hj : j ≠ (selected a s fallback u).value) :
    (step a s fallback u v).value.location j = s.location j := by
  simpa [step, selected] using Function.update_of_ne hj v s.location

/-- Persistent storage includes the coordinate array and every reachable
tree and linked-list cell. -/
def storage {L m : ℕ} (s : State L m) : ℕ := m + s.tree.words

theorem storage_bound {L m : ℕ} (s : State L m) (hsize : s.tree.size = m) :
    storage s ≤ 3 * m + 3 * (2 ^ (L + 1) - 1) := by
  have hw := s.tree.words_bound
  unfold storage
  omega

theorem parameterized_step_work {m : ℕ} (hm : 2 ≤ m)
    (s : State (treeDepth m) m) (fallback : Fin m) (u v : ℝ) :
    ((step (parameterA m) s fallback u v).work : ℝ) ≤
      (180 / Real.log 2) * Real.log (m : ℝ) := by
  have hwork := step_work (parameterA m : ℝ) s fallback u v
  have hbudget := hierarchicalOperationCount_cast_le_log hm
  have hnat : (step (parameterA m) s fallback u v).work ≤
      3 * hierarchicalOperationCount m := by
    unfold hierarchicalOperationCount
    omega
  have hr : ((step (parameterA m) s fallback u v).work : ℝ) ≤
      3 * (hierarchicalOperationCount m : ℝ) := by exact_mod_cast hnat
  have he : (180 / Real.log 2) * Real.log (m : ℝ) =
      3 * ((60 / Real.log 2) * Real.log (m : ℝ)) := by ring
  rw [he]
  nlinarith

theorem parameterized_storage {m : ℕ} (hm : 2 ≤ m)
    (s : State (treeDepth m) m) (hsize : s.tree.size = m) :
    storage s ≤ 15 * m := by
  have h := storage_bound s hsize
  have hn := leafCount_lt_two_mul hm
  rw [leafCount] at hn
  rw [pow_succ] at h
  omega

end

end TightBound.Implementation
