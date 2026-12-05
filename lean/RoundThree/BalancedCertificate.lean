import ShapleySigned.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.BooleanAlgebra

/-! Explicit short balanced obstruction used by the star-core criterion.
The worth function is arbitrary. No external core-emptiness theorem is
needed to validate the displayed coalition certificate. -/

open scoped BigOperators

namespace ShapleySigned.RoundThree.BalancedCertificate

variable {V K : Type*} [DecidableEq V] [Fintype V]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem core_complement_pair (v : Finset V → K) (p : V → K) (hc : inCore v p)
    (T : Finset V) : v T + v Tᶜ ≤ v Finset.univ := by
  have h := add_le_add (hc.2 T) (hc.2 Tᶜ)
  rwa [Finset.sum_add_sum_compl T p, hc.1] at h

/-- The short obstruction inequality follows by adding precisely the
coalition inequalities used in the proposed balanced multiset. -/
theorem core_explicit_obstruction_le (v : Finset V → K) (p : V → K) (hc : inCore v p)
    (T J : Finset V) (hd : Disjoint T J) :
    v (T ∪ J) + v Tᶜ + (∑ i ∈ J, v ({i} : Finset V)ᶜ) ≤ ((J.card : K)+1)*v Finset.univ := by
  have hT := hc.2 (T ∪ J)
  rw [Finset.sum_union hd] at hT
  have hC := hc.2 Tᶜ
  have hs := Finset.sum_add_sum_compl T p
  rw [hc.1] at hs
  have hJ : (∑ i ∈ J, v ({i} : Finset V)ᶜ) ≤ ∑ i ∈ J, ∑ j ∈ ({i} : Finset V)ᶜ, p j := by
    apply Finset.sum_le_sum
    intro i _
    exact hc.2 _
  have hsingle (i : V) : (∑ j ∈ ({i} : Finset V)ᶜ, p j) = v Finset.univ - p i := by
    have h := Finset.sum_add_sum_compl ({i} : Finset V) p
    rw [hc.1] at h
    simp only [Finset.sum_singleton] at h
    linarith only [h]
  simp_rw [hsingle, Finset.sum_sub_distrib] at hJ
  rw [Finset.sum_const, nsmul_eq_mul] at hJ
  linarith only [hT,hC,hs,hJ]

theorem explicit_obstruction_no_core (v : Finset V → K) (T J : Finset V) (hd : Disjoint T J)
    (hbad : ((J.card : K)+1)*v Finset.univ < v (T ∪ J) + v Tᶜ + (∑ i ∈ J, v ({i} : Finset V)ᶜ)) :
    ¬ ∃ p : V → K, inCore v p := by
  rintro ⟨p,hp⟩
  exact (not_lt_of_ge (core_explicit_obstruction_le v p hp T J hd)) hbad

#print axioms core_complement_pair
#print axioms core_explicit_obstruction_le
#print axioms explicit_obstruction_no_core

end ShapleySigned.RoundThree.BalancedCertificate
