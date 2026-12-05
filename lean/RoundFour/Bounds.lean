module
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Universal algebraic bounds and strict constants for the two cut interfaces.
The claims are over a linearly ordered field, without a numerical tolerance. -/

namespace ShapleySigned.RoundFour

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def baseline (M : K) : K := 3*M/2
def price (M q t : K) : K := 3*(M+q*t)/(1+3*t)
def lower (M g : K) : K := min (baseline M) (3*(M+g)/4)
def upper (M g : K) : K := min (baseline M) (6*M/5+3*g/5)
def uniformFactor (C : K) : K := max (8/5) (4*C/(2*C+1))
def symmetricFactor (C : K) : K := 2*C/(C+1)

theorem lower_mono (M : K) {g v : K} (h : g ≤ v) : lower M g ≤ lower M v := by
  unfold lower
  exact min_le_min le_rfl (by linarith)

theorem upper_mono (M : K) {g v : K} (h : g ≤ v) : upper M g ≤ upper M v := by
  unfold upper
  exact min_le_min le_rfl (by linarith)

theorem lower_le_price {M g q t : K} (hM : 0 ≤ M) (hq : g ≤ q)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : lower M g ≤ price M q t := by
  have hd : 0 < 1 + 3*t := by linarith
  unfold lower price
  have hqt := mul_le_mul_of_nonneg_right hq h0
  by_cases hg : g ≤ M
  · refine (min_le_right _ _).trans ((le_div_iff₀ hd).2 ?_)
    have hh := mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ 3*M-g by linarith)
    nlinarith only [hh,hqt]
  · refine (min_le_left _ _).trans ((le_div_iff₀ hd).2 ?_)
    unfold baseline
    have hh := mul_nonneg hM (show 0 ≤ 1-t by linarith)
    have hh' := mul_nonneg (show 0 ≤ g-M by linarith) h0
    nlinarith only [hh,hh',hqt]

theorem price_le_uniform_side {M g t : K} (hM : 0 ≤ M) (hg : g ≤ M/2)
    (ht : (1/2:K) ≤ t) : price M g t ≤ 6*M/5+3*g/5 := by
  unfold price
  have hd : 0 < 1+3*t := by linarith
  apply (div_le_iff₀ hd).2
  have hh := mul_nonneg (show 0 ≤ 2*t-1 by linarith) (show 0 ≤ 3*M-g by linarith)
  nlinarith only [hh]

theorem uniformFactor_bounds {C : K} (hC : 1 ≤ C) :
    1 ≤ uniformFactor C ∧ uniformFactor C < 2 := by
  have hd : 0 < 2*C+1 := by linarith
  unfold uniformFactor
  refine ⟨(show (1:K) ≤ 8/5 by norm_num).trans (le_max_left _ _), max_lt ?_ ?_⟩
  · norm_num
  · apply (div_lt_iff₀ hd).2
    linarith

theorem uniform_bracket_factor {M v C : K} (hM : 0 < M) (hv : 0 ≤ v) (hC : 1 ≤ C) :
    upper M v ≤ uniformFactor C * lower M (v/C) := by
  let r := uniformFactor C
  have hr : 1 ≤ r := (uniformFactor_bounds hC).1
  have hr0 : 0 ≤ r := by linarith
  have hc : 0 < C := by linarith
  have hd : 0 < 2*C+1 := by linarith
  have ha : (8/5:K) ≤ r := le_max_left _ _
  have hb : 4*C/(2*C+1) ≤ r := le_max_right _ _
  have hM2 : 0 ≤ 3*(M+M/2/C)/4 := by
    have h := div_nonneg (div_nonneg hM.le (by norm_num : (0:K) ≤ 2)) hc.le
    linarith
  have hend : 3*M/2 ≤ r * (3*(M+M/2/C)/4) := by
    calc
      3*M/2 = (4*C/(2*C+1)) * (3*(M+M/2/C)/4) := by
        field_simp
      _ ≤ r * (3*(M+M/2/C)/4) := mul_le_mul_of_nonneg_right hb hM2
  have hstart : 6*M/5 ≤ r*(3*M/4) := by
    have h := mul_le_mul_of_nonneg_right ha (show 0 ≤ 3*M/4 by linarith)
    linarith
  change upper M v ≤ r * lower M (v/C)
  unfold lower
  by_cases hlo : M ≤ v/C
  · rw [min_eq_left (by unfold baseline; linarith)]
    exact (min_le_left _ _).trans (by unfold baseline; nlinarith only [mul_nonneg (show 0 ≤ r-1 by linarith) hM.le])
  · rw [min_eq_right (by unfold baseline; linarith [le_of_not_ge hlo])]
    unfold upper
    by_cases hmid : M/2 ≤ v
    · refine (min_le_left _ _).trans ?_
      unfold baseline
      have h := div_le_div_of_nonneg_right hmid hc.le
      exact hend.trans (mul_le_mul_of_nonneg_left (by linarith) hr0)
    · refine (min_le_right _ _).trans ?_
      have hA : 0 ≤ M-2*v := by linarith [le_of_not_ge hmid]
      have hB : 0 ≤ 2*v := by linarith
      have hsum : 0 ≤ (M-2*v)*(r*(3*M/4)-6*M/5)+
          (2*v)*(r*(3*(M+M/2/C)/4)-3*M/2) :=
        add_nonneg (mul_nonneg hA (sub_nonneg.mpr hstart)) (mul_nonneg hB (sub_nonneg.mpr hend))
      have hid : (M-2*v)*(r*(3*M/4)-6*M/5)+(2*v)*(r*(3*(M+M/2/C)/4)-3*M/2) =
          M*(r*(3*(M+v/C)/4)-(6*M/5+3*v/5)) := by ring
      rw [hid] at hsum
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hsum hM)

theorem symmetricFactor_bounds {C : K} (hC : 1 ≤ C) :
    1 ≤ symmetricFactor C ∧ symmetricFactor C < 2 := by
  have hd : 0 < C+1 := by linarith
  unfold symmetricFactor
  constructor
  · exact (le_div_iff₀ hd).2 (by linarith)
  · exact (div_lt_iff₀ hd).2 (by linarith)

theorem symmetric_bracket_factor {M v C : K} (hM : 0 < M) (hv : 0 ≤ v) (hC : 1 ≤ C) :
    lower M v ≤ symmetricFactor C * lower M (v/C) := by
  let r := symmetricFactor C
  have hr : 1 ≤ r := (symmetricFactor_bounds hC).1
  have hr0 : 0 ≤ r := by linarith
  have hc : 0 < C := by linarith
  have hd : 0 < C+1 := by linarith
  have hend : r * (3*(M+M/C)/4) = 3*M/2 := by
    dsimp [r, symmetricFactor]
    field_simp
    ring
  have hstart : 3*M/4 ≤ r*(3*M/4) := by
    have h := mul_le_mul_of_nonneg_right hr (show 0 ≤ 3*M/4 by linarith)
    simpa using h
  change lower M v ≤ r * lower M (v/C)
  unfold lower
  by_cases hlo : M ≤ v/C
  · have hright : min (baseline M) (3*(M+v/C)/4) = baseline M :=
      min_eq_left (by unfold baseline; linarith)
    rw [hright]
    exact (min_le_left _ _).trans (by unfold baseline; nlinarith only [mul_nonneg (show 0 ≤ r-1 by linarith) hM.le])
  · have hright : min (baseline M) (3*(M+v/C)/4) = 3*(M+v/C)/4 :=
      min_eq_right (by unfold baseline; linarith [le_of_not_ge hlo])
    rw [hright]
    by_cases hmid : M ≤ v
    · refine (min_le_left _ _).trans ?_
      unfold baseline
      have h := div_le_div_of_nonneg_right hmid hc.le
      exact hend.ge.trans (mul_le_mul_of_nonneg_left (by linarith) hr0)
    · refine (min_le_right _ _).trans ?_
      have hA : 0 ≤ M-v := by linarith [le_of_not_ge hmid]
      have hsum : 0 ≤ (M-v)*(r*(3*M/4)-3*M/4)+
          v*(r*(3*(M+M/C)/4)-3*M/2) :=
        add_nonneg (mul_nonneg hA (sub_nonneg.mpr hstart)) (mul_nonneg hv (sub_nonneg.mpr hend.ge))
      have hid : (M-v)*(r*(3*M/4)-3*M/4)+v*(r*(3*(M+M/C)/4)-3*M/2) =
          M*(r*(3*(M+v/C)/4)-3*(M+v)/4) := by ring
      rw [hid] at hsum
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hsum hM)

theorem price_below_baseline_forces {M d e W : K} (hM : 0 ≤ M) (he : e ≤ d)
    (hp : 0 < d+3*e) (h : 3*(M*d+W)/(d+3*e) < baseline M) : W < M*e := by
  have hh := (div_lt_iff₀ hp).1 h
  unfold baseline at hh
  have hle := mul_le_mul_of_nonneg_left he hM
  nlinarith only [hh,hle]

#print axioms lower_le_price
#print axioms price_le_uniform_side
#print axioms uniform_bracket_factor
#print axioms symmetric_bracket_factor
#print axioms price_below_baseline_forces

end ShapleySigned.RoundFour
