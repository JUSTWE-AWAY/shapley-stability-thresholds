module
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Arithmetic core of the common-anchor CLIQUE reduction.  Only its natural
edge counts and explicit oriented slacks are inputs.  The graph/game bridge
in `Hardness.lean` proves these identities for the actual constructed game. -/

@[expose] public section

namespace ShapleySigned.RoundTwo.ReductionArithmetic

def eta (n : ℕ) : ℚ := 1 / (n : ℚ)^2
def alpha (n k : ℕ) : ℚ := eta n * (2*(k : ℚ)-3)/4
def outSlack (n k r e : ℕ) (d : ℚ) : ℚ := alpha n k*r - eta n*e + d/3
def inSlack (n k r e z : ℕ) : ℚ := alpha n k*r - eta n*e + z

theorem eta_pos {n : ℕ} (hn : 2 ≤ n) : 0 < eta n := by
  have h : 0 < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  exact div_pos (by norm_num) (pow_pos h _)

theorem alpha_nonneg {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) : 0 ≤ alpha n k := by
  unfold alpha
  have h : (2 : ℚ) ≤ k := by exact_mod_cast hk
  exact div_nonneg (mul_nonneg (eta_pos hn).le (by linarith)) (by norm_num)

theorem reward_bound {n e : ℕ} (hn : 2 ≤ n) (he : e ≤ n.choose 2) : eta n*e ≤ 1/2 := by
  have hnq : 0 < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : (e : ℚ) ≤ (n.choose 2 : ℚ) := by exact_mod_cast he
  apply le_trans (mul_le_mul_of_nonneg_left h1 (eta_pos hn).le)
  unfold eta
  rw [Nat.cast_choose_two ℚ]
  rw [div_mul_eq_mul_div, one_mul]
  apply (div_le_iff₀ (pow_pos hnq 2)).mpr
  nlinarith

theorem nonclique_positive {n k r e z : ℕ} {d : ℚ}
    (hn : 2 ≤ n) (hk : 2 ≤ k) (hr : r ≤ n)
    (hc : e+z = r.choose 2) (hz : z ≠ 0) (hd : 2*(z : ℚ) ≤ d) :
    0 < outSlack n k r e d ∧ 0 < inSlack n k r e z := by
  have he : e ≤ n.choose 2 := le_trans (by omega) (Nat.choose_le_choose 2 hr)
  have hw := reward_bound hn he
  have ha : 0 ≤ alpha n k*(r : ℚ) := mul_nonneg (alpha_nonneg hn hk) (Nat.cast_nonneg _)
  have hzq : (1 : ℚ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  unfold outSlack inSlack
  constructor <;> linarith

theorem clique_formula {n k r e : ℕ} (he : e = r.choose 2) :
    inSlack n k r e 0 = eta n*(r : ℚ)*(2*(k : ℚ)-1-2*(r : ℚ))/4 := by
  unfold inSlack alpha
  rw [he, Nat.cast_choose_two ℚ]
  push_cast
  ring

theorem clique_negative_iff {n k r e : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (he : e = r.choose 2) : inSlack n k r e 0 < 0 ↔ k ≤ r := by
  rw [clique_formula he]
  by_cases hr : r = 0
  · subst r
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, lt_irrefl, Nat.le_zero]
    exact ⟨False.elim,fun h => by omega⟩
  · have hrq : 0 < (r : ℚ) := by exact_mod_cast (Nat.pos_of_ne_zero hr)
    have hp : 0 < eta n*(r : ℚ)/4 := div_pos (mul_pos (eta_pos hn) hrq) (by norm_num)
    have hfactor : eta n*(r : ℚ)*(2*(k : ℚ)-1-2*(r : ℚ))/4 =
        (eta n*(r : ℚ)/4)*(2*(k : ℚ)-1-2*(r : ℚ)) := by ring
    rw [hfactor]
    constructor
    · intro h
      have hsign : (2*(k : ℚ)-1-2*(r : ℚ)) < 0 := by
        by_contra hnn
        exact (not_lt_of_ge (mul_nonneg hp.le (le_of_not_gt hnn))) h
      by_contra hnr
      have hq : (r : ℚ)+1 ≤ k := by exact_mod_cast (show r+1 ≤ k by omega)
      linarith
    · intro h
      have hq : (k : ℚ) ≤ r := by exact_mod_cast h
      apply mul_neg_of_pos_of_neg hp
      linarith

/-- All coalitions in both orientations give the exact same decision as
the CLIQUE condition. In the forward direction, the anchor may be either
present or absent; in the reverse direction the anchor-in orientation suffices. -/
theorem both_orientations_iff {n k r e z : ℕ} {d : ℚ}
    (hn : 2 ≤ n) (hk : 2 ≤ k) (hr : r ≤ n)
    (hc : e+z = r.choose 2) (hd : 2*(z : ℚ) ≤ d) :
    (outSlack n k r e d < 0 ∨ inSlack n k r e z < 0) ↔ z=0 ∧ k≤r := by
  by_cases hz : z = 0
  · subst z
    have he : e = r.choose 2 := by simpa using hc
    have hcomp : inSlack n k r e 0 ≤ outSlack n k r e d := by
      unfold inSlack outSlack
      simp only [Nat.cast_zero] at *
      linarith
    constructor
    · intro h
      have hneg : inSlack n k r e 0 < 0 := h.elim (lt_of_le_of_lt hcomp) id
      exact ⟨rfl,(clique_negative_iff hn hk he).mp hneg⟩
    · rintro ⟨_,h⟩
      exact Or.inr ((clique_negative_iff hn hk he).mpr h)
  · have hp := nonclique_positive hn hk hr hc hz hd
    constructor
    · rintro (h | h)
      · exact False.elim ((not_lt_of_ge hp.1.le) h)
      · exact False.elim ((not_lt_of_ge hp.2.le) h)
    · rintro ⟨h,_⟩
      exact False.elim (hz h)

theorem strict_spoke {n k : ℕ} {dw db : ℚ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hw : dw ≤ 1/2) (hb : 1 ≤ db) : 0 < 2*alpha n k-dw+4*db/3 := by
  have ha := alpha_nonneg hn hk
  linarith

#print axioms reward_bound
#print axioms both_orientations_iff
#print axioms strict_spoke

end ShapleySigned.RoundTwo.ReductionArithmetic
