module
public import RoundFour.Bounds
public import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section

/-! Exact factor-two endpoint, lattice identity, and the one-center obstruction.
The polynomial min-cut extraction from the lattice remains the paper argument. -/
namespace ShapleySigned.RoundFour

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem in_price_at_half_eq {r c d e : K} (hr : 0 < r) (hd : 0 < d)
    (he0 : 0 ≤ e) (he : e ≤ d) (hc : r*d ≤ c) :
    3*c/(d+3*e) = 3*r/4 ↔ c = r*d ∧ e = d := by
  have hden : 0 < d+3*e := by linarith
  constructor
  · intro h
    have hh := (div_eq_iff hden.ne').1 h
    have hmul := mul_le_mul_of_nonneg_left he hr.le
    have heq : c = r*d := by nlinarith only [hh,hmul,hc]
    have hzero : r*(d-e)=0 := by nlinarith only [hh,heq]
    have hde := (mul_eq_zero.mp hzero).resolve_left hr.ne'
    exact ⟨heq,by linarith⟩
  · rintro ⟨hc',he'⟩
    apply (div_eq_iff hden.ne').2
    rw [hc',he']
    ring

theorem one_center_ratio_lower {s L h B b : K} (hB : 0 < B) (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hsL : (4/3:K) ≤ s+L)
    (hempty : (4/3:K)*b ≤ 2*L*B+h)
    (hfull : (4/3:K)*b ≤ (2*s-2/3)*B+h) :
    (4/7:K) ≤ 3*((s+L)*B+h)/(4*(B+b)) := by
  have hden : 0 < 4*(B+b) := by linarith
  apply (le_div_iff₀ hden).2
  have hmul := mul_le_mul_of_nonneg_right hsL hB.le
  nlinarith only [hmul,hh,hempty,hfull]

variable {V : Type*} [DecidableEq V]

theorem zero_meet_join (R : Finset V → K) (hn : ∀ A, 0 ≤ R A)
    (hsub : ∀ A B, R (A ∩ B) + R (A ∪ B) ≤ R A + R B)
    {A B : Finset V} (hA : R A = 0) (hB : R B = 0) :
    R (A ∩ B) = 0 ∧ R (A ∪ B) = 0 := by
  have h := hsub A B
  rw [hA,hB] at h
  exact ⟨by linarith only [h,hn (A ∩ B),hn (A ∪ B)],
         by linarith only [h,hn (A ∩ B),hn (A ∪ B)]⟩

#print axioms in_price_at_half_eq
#print axioms one_center_ratio_lower
#print axioms zero_meet_join

end ShapleySigned.RoundFour
