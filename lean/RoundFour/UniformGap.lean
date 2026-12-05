module
public import RoundFour.Bounds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

/-! Arithmetic and finite averaging steps of the Cartesian section decoder.
The actual product-graph enumeration and variance inequality are supplied in
the paper; this module proves the gap and the finite-witness inference. -/

open scoped BigOperators

namespace ShapleySigned.RoundFour

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem complete_t_bounds {n m : K} (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n) :
    0 ≤ (n-m)/(n-1) ∧ (n-m)/(n-1) ≤ 1 := by
  have hd : 0 < n-1 := by linarith
  constructor
  · exact div_nonneg (sub_nonneg.mpr hmn) hd.le
  · apply (div_le_iff₀ hd).2
    linarith

theorem complete_t_smaller {n m : K} (hn : 2 ≤ n) (hm : m ≤ n/2) :
    (1/2:K) ≤ (n-m)/(n-1) := by
  have hd : 0 < n-1 := by linarith
  apply (le_div_iff₀ hd).2
  linarith

theorem tensor_no_baseline {M d e W : K} (hM : 0 ≤ M) (hd : e ≤ d)
    (hW : M*e ≤ W) (hpos : 0 < d+3*e) : baseline M ≤ 3*(M*d+W)/(d+3*e) := by
  unfold baseline
  apply (le_div_iff₀ hpos).2
  have h := mul_nonneg hM (sub_nonneg.mpr hd)
  nlinarith only [h,hW]

theorem tensor_yes_strict_gap {M a k r d e W s : K} (hM : 0 < M) (hr : 0 < r)
    (hd : 0 < d) (hden : 0 < d+3*e) (he : (1-s)*d ≤ e) (hW : W ≤ k*a*d)
    (hgap : r*(M+k*a) < (M/2)*(4-3*s)) :
    r*(3*(M*d+W)/(d+3*e)) < baseline M := by
  unfold baseline
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ hden).2
  have h1 := mul_le_mul_of_nonneg_left hW hr.le
  have h2 := mul_le_mul_of_nonneg_left he hM.le
  have h3 := mul_lt_mul_of_pos_right hgap hd
  nlinarith only [h1,h2,h3]

variable {I : Type*} [Fintype I]

theorem some_section_small {M : K} (E Var : I → K) (hE : ∀ i, 0 ≤ E i)
    (hVar : ∀ i, 0 ≤ Var i)
    (h : (∑ i, E i) < 2*M*(∑ i, Var i)) :
    ∃ i, 0 < Var i ∧ E i < 2*M*Var i := by
  classical
  by_contra hn
  have hle : ∀ i, 2*M*Var i ≤ E i := by
    intro i
    by_cases hi : 0 < Var i
    · by_contra hbad
      exact hn ⟨i,hi,lt_of_not_ge hbad⟩
    · have hz : Var i = 0 := le_antisymm (le_of_not_gt hi) (hVar i)
      simpa [hz] using hE i
  have hsum : (∑ i, 2*M*Var i) ≤ ∑ i, E i := Finset.sum_le_sum (fun i _ => hle i)
  rw [← Finset.mul_sum] at hsum
  exact (not_le_of_gt h) hsum

theorem section_ratio_small {M : K} (E Var : I → K) (hE : ∀ i, 0 ≤ E i)
    (hVar : ∀ i, 0 ≤ Var i)
    (h : (∑ i, E i) < 2*M*(∑ i, Var i)) :
    ∃ i, 0 < Var i ∧ E i/Var i < 2*M := by
  obtain ⟨i,hi,hcost⟩ := some_section_small E Var hE hVar h
  exact ⟨i,hi,(div_lt_iff₀ hi).2 hcost⟩

#print axioms complete_t_bounds
#print axioms complete_t_smaller
#print axioms tensor_no_baseline
#print axioms tensor_yes_strict_gap
#print axioms section_ratio_small

end ShapleySigned.RoundFour
