import ShapleySigned.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exact zero-boundary relaxation for weakly balanced signed interactions,
and a nonnegative directed cut representation for quadratic energies. -/

open scoped BigOperators

namespace ShapleySigned

variable {V E L K : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [DecidableEq L] [Fintype L]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def bit (S : Finset V) (i : V) : K := if i ∈ S then 1 else 0

omit [Fintype V] in
theorem bit_nonneg (S : Finset V) (i : V) : (0 : K) ≤ bit S i := by
  unfold bit; split <;> norm_num

omit [Fintype V] in
theorem bit_le_one (S : Finset V) (i : V) : (bit S i : K) ≤ 1 := by
  unfold bit; split <;> norm_num

def energy (u v : E → V) (A : V → K) (g : E → K) (S : Finset V) : K :=
  (∑ i, A i * bit S i) - ∑ e, g e * (bit S (u e) * bit S (v e))

def posPart (g : E → K) (e : E) : K := max (g e) 0

/-- A supplied label map certifies that positive interactions do not cross
clusters and negative interactions do not lie within a cluster. -/
def GoodLabels (u v : E → V) (g : E → K) (lab : V → L) : Prop :=
  ∀ e, (lab (u e) = lab (v e) → 0 ≤ g e) ∧
        (lab (u e) ≠ lab (v e) → g e ≤ 0)

def part (S : Finset V) (lab : V → L) (j : L) : Finset V :=
  S.filter (fun i => lab i = j)

omit [Fintype V] [Fintype L] [LinearOrder K] [IsStrictOrderedRing K] in
theorem bit_part (S : Finset V) (lab : V → L) (j : L) (i : V) :
    (bit (part S lab j) i : K) = if lab i = j then bit S i else 0 := by
  by_cases h₁ : lab i = j <;> by_cases h₂ : i ∈ S <;>
    simp [bit, part, h₁, h₂]

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem sum_bits_partition (S : Finset V) (lab : V → L) (i : V) :
    (∑ j : L, bit (part S lab j) i : K) = bit S i := by
  classical
  simp [bit_part]

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem sum_pairs_partition (S : Finset V) (lab : V → L) (i k : V) :
    (∑ j : L, (bit (part S lab j) i : K) * bit (part S lab j) k) =
      if lab i = lab k then bit S i * bit S k else 0 := by
  classical
  have hmul : ∀ j : L, (bit (part S lab j) i : K) * bit (part S lab j) k =
      if lab i = j ∧ lab k = j then bit S i * bit S k else 0 := by
    intro j
    by_cases hi : lab i = j <;> by_cases hk : lab k = j <;>
      simp [bit_part, hi, hk]
  simp_rw [hmul]
  by_cases he : lab i = lab k
  · simp [he]
  · simp only [he, ite_false]
    apply Finset.sum_eq_zero
    intro j _
    have hn : ¬(lab i = j ∧ lab k = j) := fun h => he (h.1.trans h.2.symm)
    simp [hn]

theorem relax_le_energy (u v : E → V) (A : V → K) (g : E → K) (S : Finset V) :
    energy u v A (posPart g) S ≤ energy u v A g S := by
  unfold energy
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro e _
  exact mul_le_mul_of_nonneg_right (le_max_left (g e) 0)
    (mul_nonneg (bit_nonneg S (u e)) (bit_nonneg S (v e)))

omit [Fintype L] [IsStrictOrderedRing K] in
theorem part_energy_eq (u v : E → V) (A : V → K) (g : E → K)
    (lab : V → L) (h : GoodLabels u v g lab) (S : Finset V) (j : L) :
    energy u v A g (part S lab j) = energy u v A (posPart g) (part S lab j) := by
  unfold energy
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  by_cases hu : lab (u e) = j <;> by_cases hv : lab (v e) = j
  · have hh := (h e).1 (hu.trans hv.symm)
    simp [posPart, max_eq_left hh]
  · simp [bit_part, hv]
  · simp [bit_part, hu]
  · simp [bit_part, hu]

omit [IsStrictOrderedRing K] in
theorem relaxed_partition (u v : E → V) (A : V → K) (g : E → K)
    (lab : V → L) (h : GoodLabels u v g lab) (S : Finset V) :
    energy u v A (posPart g) S = ∑ j : L, energy u v A (posPart g) (part S lab j) := by
  classical
  have hun : (∑ j : L, ∑ i : V, A i * bit (part S lab j) i) = ∑ i : V, A i * bit S i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, sum_bits_partition]
  have hed : (∑ j : L, ∑ e : E, posPart g e * (bit (part S lab j) (u e) * bit (part S lab j) (v e))) =
      ∑ e : E, posPart g e * (bit S (u e) * bit S (v e)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Finset.mul_sum, sum_pairs_partition]
    by_cases he : lab (u e) = lab (v e)
    · simp [he]
    · have hz := max_eq_right ((h e).2 he)
      simp [he, posPart, hz]
  unfold energy
  rw [Finset.sum_sub_distrib, hun, hed]

/-- Exact decision at the zero boundary, despite possibly unbalanced
(in the strong switching sense) negative interactions between clusters. -/
theorem weak_balance_energy_iff (u v : E → V) (A : V → K) (g : E → K)
    (lab : V → L) (h : GoodLabels u v g lab) :
    (∀ S, 0 ≤ energy u v A g S) ↔ (∀ S, 0 ≤ energy u v A (posPart g) S) := by
  constructor
  · intro hall S
    rw [relaxed_partition u v A g lab h S]
    apply Finset.sum_nonneg
    intro j _
    rw [← part_energy_eq u v A g lab h S j]
    exact hall _
  · intro hall S
    exact le_trans (hall S) (relax_le_energy u v A g S)

/-- A violated relaxed cut produces an actual violated component. -/
theorem weak_balance_witness (u v : E → V) (A : V → K) (g : E → K)
    (lab : V → L) (h : GoodLabels u v g lab) (S : Finset V)
    (hS : energy u v A (posPart g) S < 0) :
    ∃ j : L, energy u v A g (part S lab j) < 0 := by
  classical
  by_contra hn
  have hnone : ∀ j : L, 0 ≤ energy u v A g (part S lab j) :=
    fun j => le_of_not_gt (fun hj => hn ⟨j, hj⟩)
  have hsum : 0 ≤ ∑ j : L, energy u v A (posPart g) (part S lab j) := by
    apply Finset.sum_nonneg
    intro j _
    rw [← part_energy_eq u v A g lab h S j]
    exact hnone j
  rw [← relaxed_partition u v A g lab h S] at hsum
  exact (not_lt_of_ge hsum) hS

/-- For a tight relaxed coalition at a feasible parameter every component
intersection is also tight in the actual energy. -/
theorem weak_balance_tight (u v : E → V) (A : V → K) (g : E → K)
    (lab : V → L) (h : GoodLabels u v g lab) (S : Finset V)
    (hall : ∀ T, 0 ≤ energy u v A (posPart g) T)
    (hS : energy u v A (posPart g) S = 0) (j : L) :
    energy u v A g (part S lab j) = 0 := by
  classical
  rw [part_energy_eq u v A g lab h]
  have hsum : (∑ k : L, energy u v A (posPart g) (part S lab k)) = 0 :=
    (relaxed_partition u v A g lab h S).symm.trans hS
  have hle := Finset.single_le_sum (f := fun k : L => energy u v A (posPart g) (part S lab k))
    (fun k _ => hall (part S lab k)) (Finset.mem_univ j)
  rw [hsum] at hle
  exact le_antisymm hle (hall (part S lab j))

def outgoing (u : E → V) (g : E → K) (i : V) : K :=
  ∑ e, if u e = i then g e else 0

def shifted (u : E → V) (A : V → K) (g : E → K) (i : V) : K :=
  A i - outgoing u g i

def cutOffset (u : E → V) (A : V → K) (g : E → K) : K :=
  ∑ i, max (-(shifted u A g i)) 0

/-- Directed source/sink cut with `S` the set of source-side ordinary
vertices; `u e → v e` are the once-oriented interaction arcs. -/
def cutCost (u v : E → V) (A : V → K) (g : E → K) (S : Finset V) : K :=
  (∑ e, g e * (bit S (u e) * (1 - bit S (v e)))) +
    ∑ i, (max (shifted u A g i) 0 * bit S i +
       max (-(shifted u A g i)) 0 * (1 - bit S i))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem sum_outgoing (u : E → V) (g : E → K) (S : Finset V) :
    (∑ i, outgoing u g i * bit S i) = ∑ e, g e * bit S (u e) := by
  classical
  unfold outgoing
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [ite_mul]

private theorem unary_identity (p x : K) :
    max p 0 * x + max (-p) 0 * (1-x) = p*x + max (-p) 0 := by
  by_cases h : 0 ≤ p
  · have hn : -p ≤ 0 := neg_nonpos.mpr h
    simp [max_eq_left h, max_eq_right hn]
  · have hp : p ≤ 0 := le_of_lt (lt_of_not_ge h)
    have hn : 0 ≤ -p := neg_nonneg.mpr hp
    rw [max_eq_right hp, max_eq_left hn]
    ring

/-- Exact energy = cut capacity minus offset identity. Nonnegativity of
`g` is needed for genuine capacities, not for this algebraic identity. -/
theorem energy_eq_cut (u v : E → V) (A : V → K) (g : E → K) (S : Finset V) :
    energy u v A g S = cutCost u v A g S - cutOffset u A g := by
  have hlin : (∑ i, shifted u A g i * bit S i) =
      (∑ i, A i * bit S i) - ∑ e, g e * bit S (u e) := by
    simp_rw [shifted, sub_mul]
    rw [Finset.sum_sub_distrib, sum_outgoing]
  have hu : (∑ i, (max (shifted u A g i) 0 * bit S i + max (-(shifted u A g i)) 0 * (1 - bit S i))) =
      (∑ i, shifted u A g i * bit S i) + cutOffset u A g := by
    simp_rw [unary_identity]
    rw [Finset.sum_add_distrib, cutOffset]
  have he : (∑ e, g e * (bit S (u e) * (1 - bit S (v e)))) =
      (∑ e, g e * bit S (u e)) - ∑ e, g e * (bit S (u e) * bit S (v e)) := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  unfold energy cutCost
  rw [hu, he, hlin]
  ring

theorem cutCost_nonneg (u v : E → V) (A : V → K) (g : E → K)
    (hg : ∀ e, 0 ≤ g e) (S : Finset V) : 0 ≤ cutCost u v A g S := by
  unfold cutCost
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro e _
    exact mul_nonneg (hg e) (mul_nonneg (bit_nonneg _ _) (sub_nonneg.mpr (bit_le_one _ _)))
  · apply Finset.sum_nonneg
    intro i _
    exact add_nonneg (mul_nonneg (le_max_right _ _) (bit_nonneg _ _))
      (mul_nonneg (le_max_right _ _) (sub_nonneg.mpr (bit_le_one _ _)))

theorem energy_nonneg_iff_cut (u v : E → V) (A : V → K) (g : E → K) :
    (∀ S, 0 ≤ energy u v A g S) ↔ (∀ S, cutOffset u A g ≤ cutCost u v A g S) := by
  simp_rw [energy_eq_cut, sub_nonneg]

end ShapleySigned
