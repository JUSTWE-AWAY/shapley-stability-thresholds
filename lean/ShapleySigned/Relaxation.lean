import ShapleySigned.Flow

/-! Monotonicity of the two-cut lower-bound problem even if weak balance
fails away from the proposed threshold. -/

open scoped BigOperators

namespace ShapleySigned.Anchored

variable {V E K : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (G : Anchored V E K)

private theorem pos_eq_add_neg (z : K) : max z 0 = z + max (-z) 0 := by
  by_cases hz : 0 ≤ z
  · simp [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz)]
  · have h : z ≤ 0 := le_of_lt (lt_of_not_ge hz)
    simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

def dropped (lam : K) (S : Finset V) : K :=
  ∑ e, max (-(G.gamma lam e)) 0 * (bit S (G.u e) * bit S (G.v e))

theorem relax_eq_actual_sub (lam : K) (S : Finset V) :
    G.R lam S = G.F1 lam S - G.dropped lam S := by
  unfold R F1 energy dropped posPart
  simp_rw [pos_eq_add_neg (G.gamma lam _), add_mul, Finset.sum_add_distrib]
  ring

omit [Fintype V] in
theorem dropped_mono (hb : ∀ e, 0 ≤ G.b e) {t z : K} (htz : t ≤ z) (S : Finset V) :
    G.dropped t S ≤ G.dropped z S := by
  unfold dropped
  apply Finset.sum_le_sum
  intro e _
  have h : -(G.gamma t e) ≤ -(G.gamma z e) := by
    unfold gamma
    have hh := mul_le_mul_of_nonneg_right htz (hb e)
    linarith
  exact mul_le_mul_of_nonneg_right (max_le_max h le_rfl)
    (mul_nonneg (bit_nonneg _ _) (bit_nonneg _ _))

theorem F0_decreases (hb : ∀ e, 0 ≤ G.b e) {t z : K} (htz : t ≤ z) (S : Finset V) :
    G.F0 z S ≤ G.F0 t S := by
  rw [G.F0_formula, G.F0_formula]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right htz (div_nonneg (G.outDemand_nonneg hb S) (by norm_num))) _

/-- Quantitative monotonicity: no structural hypothesis at either value. -/
theorem relax_decreases (hb : ∀ e, 0 ≤ G.b e) {t z : K} (htz : t ≤ z) (S : Finset V) :
    G.R z S ≤ G.R t S - (z-t) * G.outDemand S / 6 := by
  have hdrop := G.dropped_mono hb htz S
  have hq := mul_le_mul_of_nonneg_left (G.inDemand_ge_half hb S) (sub_nonneg.mpr htz)
  rw [G.relax_eq_actual_sub, G.relax_eq_actual_sub, G.F1_formula, G.F1_formula]
  linarith

theorem F0_strict_decreases {t z : K} (htz : t < z) (S : Finset V) (hd : 0 < G.outDemand S) :
    G.F0 z S < G.F0 t S := by
  rw [G.F0_formula, G.F0_formula]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_right htz (div_pos hd (by norm_num))) _

theorem relax_strict_decreases (hb : ∀ e, 0 ≤ G.b e) {t z : K} (htz : t < z)
    (S : Finset V) (hd : 0 < G.outDemand S) : G.R z S < G.R t S := by
  have h := G.relax_decreases hb htz.le S
  have hp := div_pos (mul_pos (sub_pos.mpr htz) hd) (by norm_num : (0:K) < 6)
  linarith

def relaxedFeasible (lam : K) : Prop := (∀ S, 0 ≤ G.F0 lam S) ∧ (∀ S, 0 ≤ G.R lam S)

/-- This certifies the exact threshold of the relaxation even on instances
where it is a strict lower bound for the original game. -/
theorem relaxed_threshold (t : K) (hb : ∀ e, 0 ≤ G.b e)
    (ht : G.relaxedFeasible t)
    (htight : (∃ S, G.F0 t S = 0 ∧ 0 < G.outDemand S) ∨
              (∃ S, G.R t S = 0 ∧ 0 < G.outDemand S)) :
    ∀ z : K, G.relaxedFeasible z ↔ z ≤ t := by
  intro z
  constructor
  · intro hz
    by_contra hn
    have htz : t < z := lt_of_not_ge hn
    rcases htight with ⟨S,hs,hd⟩ | ⟨S,hs,hd⟩
    · have h := G.F0_strict_decreases htz S hd
      rw [hs] at h
      exact (not_lt_of_ge (hz.1 S)) h
    · have h := G.relax_strict_decreases hb htz S hd
      rw [hs] at h
      exact (not_lt_of_ge (hz.2 S)) h
  · intro hz
    constructor
    · intro S
      exact le_trans (ht.1 S) (G.F0_decreases hb hz S)
    · intro S
      have h := G.relax_decreases hb hz S
      have hp : 0 ≤ (t-z) * G.outDemand S / 6 :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hz) (G.outDemand_nonneg hb S)) (by norm_num)
      linarith [ht.2 S]

theorem baseCut_nonneg (hs : ∀ i, 0 ≤ G.s i) (hw : ∀ e, 0 ≤ G.w e) (S : Finset V) :
    0 ≤ G.baseCut S := by
  unfold baseCut
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hs i) (bit_nonneg _ _)
  · apply Finset.sum_nonneg
    intro e _
    have he := hw e
    by_cases hu : G.u e ∈ S <;> by_cases hv : G.v e ∈ S <;> simp [bit, hu, hv, he]; norm_num

theorem relaxed_at_zero (hs : ∀ i, 0 ≤ G.s i) (hw : ∀ e, 0 ≤ G.w e) :
    G.relaxedFeasible 0 := by
  constructor
  · intro S
    rw [G.F0_formula]
    simpa using div_nonneg (G.baseCut_nonneg hs hw S) (by norm_num : (0:K) ≤ 2)
  · intro S
    rw [G.relax_eq_actual_sub, G.F1_formula]
    have hd : G.dropped 0 S = 0 := by
      unfold dropped gamma
      simp [max_eq_right (neg_nonpos.mpr (hw _))]
    rw [hd]
    simpa using div_nonneg (G.baseCut_nonneg hs hw S) (by norm_num : (0:K) ≤ 2)

end ShapleySigned.Anchored
