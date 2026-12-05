import ShapleySigned.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp

/-! Connect the explicit dividend formula to the standard random-order
definition of Shapley, including negative dividends. This avoids taking the
identification of the allocation with Shapley as an extra assumption. -/

open scoped BigOperators

namespace ShapleySigned

noncomputable section

variable {V I P H K : Type*} [DecidableEq V] [Fintype V]
variable [Fintype I] [Fintype P] [Fintype H]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev PlayerOrder (V : Type*) [Fintype V] := V ≃ Fin (Fintype.card V)

def predecessors (o : PlayerOrder V) (i : V) : Finset V :=
  Finset.univ.filter (fun j => o j < o i)

omit [DecidableEq V] in
theorem mem_predecessors (o : PlayerOrder V) (i j : V) :
    j ∈ predecessors o i ↔ o j < o i := by simp [predecessors]

def randomShapley (v : Finset V → K) (i : V) : K :=
  (∑ o : PlayerOrder V, (v (insert i (predecessors o i)) - v (predecessors o i))) /
      (Fintype.card (PlayerOrder V) : K)

def LastIn (A : Finset V) (o : PlayerOrder V) (i : V) : Prop :=
  i ∈ A ∧ ∀ j ∈ A, o j ≤ o i

def lastPayment (A : Finset V) (d : K) (o : PlayerOrder V) (i : V) : K := by
  classical
  exact if LastIn A o i then d else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem term_marginal (A : Finset V) (d : K) (o : PlayerOrder V) (i : V) :
    termWorth A (insert i (predecessors o i)) d - termWorth A (predecessors o i) d =
      lastPayment A d o i := by
  classical
  by_cases hi : i ∈ A
  · have hn : ¬ A ⊆ predecessors o i := fun h => (lt_irrefl (o i)) ((mem_predecessors o i i).mp (h hi))
    have he : A ⊆ insert i (predecessors o i) ↔ LastIn A o i := by
      constructor
      · intro h
        refine ⟨hi, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp (h hj) with rfl | hj'
        · exact le_rfl
        · exact le_of_lt ((mem_predecessors o i j).mp hj')
      · rintro ⟨_,h⟩ j hj
        by_cases heq : j = i
        · exact Finset.mem_insert.mpr (Or.inl heq)
        · apply Finset.mem_insert.mpr
          right
          exact (mem_predecessors o i j).mpr (lt_of_le_of_ne (h j hj) (fun h' => heq (o.injective h')))
    by_cases hlast : LastIn A o i
    · simp [termWorth, lastPayment, hn, he.mpr hlast, hlast]
    · have hn' : ¬ A ⊆ insert i (predecessors o i) := fun h => hlast (he.mp h)
      simp [termWorth, lastPayment, hn, hn', hlast]
  · have hl : ¬ LastIn A o i := fun h => hi h.1
    have he : A ⊆ insert i (predecessors o i) ↔ A ⊆ predecessors o i := by
      constructor
      · intro h j hj
        rcases Finset.mem_insert.mp (h hj) with rfl | hj'
        · exact (hi hj).elim
        · exact hj'
      · intro h j hj
        exact Finset.mem_insert.mpr (Or.inr (h hj))
    by_cases h : A ⊆ predecessors o i
    · simp [termWorth, lastPayment, he.mpr h, h, hl]
    · have hn' : ¬ A ⊆ insert i (predecessors o i) := fun hp => h (he.mp hp)
      simp [termWorth, lastPayment, hn', h, hl]

omit [Fintype V] in
private theorem swap_mem {A : Finset V} {i j k : V} (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A) :
    Equiv.swap i j k ∈ A := by
  by_cases hki : k = i
  · subst k; simpa using hj
  · by_cases hkj : k = j
    · subst k; simpa using hi
    · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]; exact hk

def swapOrder (i j : V) : PlayerOrder V ≃ PlayerOrder V :=
  (Equiv.swap i j).equivCongr (Equiv.refl _)

@[simp] theorem swapOrder_apply (i j k : V) (o : PlayerOrder V) :
    swapOrder i j o k = o (Equiv.swap i j k) := by simp [swapOrder]

theorem last_swap {A : Finset V} {i j : V} (hi : i ∈ A) (hj : j ∈ A) (o : PlayerOrder V) :
    LastIn A (swapOrder i j o) j ↔ LastIn A o i := by
  constructor
  · rintro ⟨_,h⟩
    refine ⟨hi, ?_⟩
    intro k hk
    simpa [Equiv.swap_apply_self] using h (Equiv.swap i j k) (swap_mem hi hj hk)
  · rintro ⟨_,h⟩
    refine ⟨hj, ?_⟩
    intro k hk
    simpa using h (Equiv.swap i j k) (swap_mem hi hj hk)

def totalLast (A : Finset V) (d : K) (i : V) : K := ∑ o : PlayerOrder V, lastPayment A d o i

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem totalLast_equal (A : Finset V) (d : K) (i j : V) (hi : i ∈ A) (hj : j ∈ A) :
    totalLast A d i = totalLast A d j := by
  classical
  unfold totalLast
  apply Fintype.sum_equiv (swapOrder i j)
  intro o
  simp [lastPayment, last_swap hi hj o]

omit [DecidableEq V] in
theorem unique_last (A : Finset V) (hA : A.Nonempty) (o : PlayerOrder V) :
    ∃ i ∈ A, LastIn A o i ∧ ∀ j, LastIn A o j → j = i := by
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image A o hA
  refine ⟨i,hi,⟨hi,hmax⟩,?_⟩
  rintro j ⟨hj,h⟩
  exact o.injective (le_antisymm (hmax j hj) (h i hi))

omit [DecidableEq V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem sum_lastPayment (A : Finset V) (hA : A.Nonempty) (d : K) (o : PlayerOrder V) :
    (∑ i ∈ A, lastPayment A d o i) = d := by
  classical
  obtain ⟨i,hi,hI,hu⟩ := unique_last A hA o
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [lastPayment, hI]
  · intro j _ hji
    have hj : ¬ LastIn A o j := fun h => hji (hu j h)
    simp [lastPayment, hj]

/-- A unanimity dividend of either sign assigns `d / |A|` per member under
the actual random-order Shapley definition. -/
theorem random_term_share (A : Finset V) (hA : A.Nonempty) (d : K) (i : V) :
    randomShapley (fun S => termWorth A S d) i = termShare A d i := by
  classical
  unfold randomShapley
  simp_rw [term_marginal]
  change totalLast A d i / (Fintype.card (PlayerOrder V) : K) = termShare A d i
  by_cases hi : i ∈ A
  · have hsum : (∑ j ∈ A, totalLast A d j) = (A.card : K) * totalLast A d i := by
      calc
        _ = ∑ _j ∈ A, totalLast A d i := by
          apply Finset.sum_congr rfl
          intro j hj
          exact totalLast_equal A d j i hj hi
        _ = _ := by simp [nsmul_eq_mul]
    have hsum' : (∑ j ∈ A, totalLast A d j) = (Fintype.card (PlayerOrder V) : K) * d := by
      unfold totalLast
      rw [Finset.sum_comm]
      simp_rw [sum_lastPayment A hA d]
      simp [nsmul_eq_mul]
    have hcross := hsum.symm.trans hsum'
    have hcardA : (A.card : K) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA)
    have hcardO : (Fintype.card (PlayerOrder V) : K) ≠ 0 := by
      have : Nonempty (PlayerOrder V) := ⟨Fintype.equivFin V⟩
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [termShare, hi, ite_true]
    apply (div_eq_div_iff hcardO hcardA).mpr
    simpa [mul_comm] using hcross
  · have hlast : ∀ o : PlayerOrder V, ¬ LastIn A o i := fun _ h => hi h.1
    simp [totalLast, lastPayment, hlast, termShare, hi]

theorem random_indexed_share (D : I → Finset V) (d : I → K)
    (hD : ∀ e, (D e).Nonempty) (i : V) :
    randomShapley (worth D d) i = shapley D d i := by
  classical
  unfold randomShapley worth shapley
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  exact random_term_share (D e) (hD e) (d e) i

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem random_sub_mul (v w : Finset V → K) (lam : K) (i : V) :
    randomShapley (fun S => v S - lam * w S) i = randomShapley v i - lam * randomShapley w i := by
  classical
  unfold randomShapley
  have h : ∀ o : PlayerOrder V,
      (v (insert i (predecessors o i)) - lam * w (insert i (predecessors o i))) -
        (v (predecessors o i) - lam * w (predecessors o i)) =
      (v (insert i (predecessors o i)) - v (predecessors o i)) -
        lam * (w (insert i (predecessors o i)) - w (predecessors o i)) := by
    intro o
    ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- The signed-pair/triple model's explicit allocation is the standard
random-permutation Shapley value of its actual characteristic function. -/
theorem signedShapley_eq_random (pairs : P → Finset V) (triples : H → Finset V)
    (w : P → K) (b : H → K) (lam : K)
    (hp : ∀ e, (pairs e).card = 2) (ht : ∀ e, (triples e).card = 3) (i : V) :
    signedShapley pairs triples w b lam i = randomShapley (signedWorth pairs triples w b lam) i := by
  have hpn : ∀ e, (pairs e).Nonempty := fun e => Finset.card_ne_zero.mp (by rw [hp e]; decide)
  have htn : ∀ e, (triples e).Nonempty := fun e => Finset.card_ne_zero.mp (by rw [ht e]; decide)
  unfold signedWorth signedShapley
  rw [random_sub_mul, random_indexed_share pairs w hpn, random_indexed_share triples b htn]

end
end ShapleySigned
