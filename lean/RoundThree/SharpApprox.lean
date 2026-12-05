import ShapleySigned.Relaxation

/-! A uniform sharp approximation bound for the common-anchor model.
The analytic sharpness family is in docs/SHARP_FACTOR_TWO.md; this file
checks the general inequality, stable half-out certificate and witnessed
threshold inequalities against the formal finite Shapley model. -/

open scoped BigOperators

namespace ShapleySigned.Anchored

variable {V E K : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (G : Anchored V E K)

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem unary1_as_doubled (lam : K) : G.unary1 lam = G.unary0 (2 * lam) := rfl

/-- Exact retained positive interaction at half the out-scale. -/
theorem relax_doubling_exact (lam : K) (S : Finset V) :
    G.R lam S - G.F0 (2 * lam) S =
      ∑ e, min (G.w e) (lam * G.b e) * (bit S (G.u e) * bit S (G.v e)) := by
  unfold R F0 energy
  rw [G.unary1_as_doubled]
  have he (e : E) : G.w e - posPart (G.gamma lam) e = min (G.w e) (lam * G.b e) := by
    unfold posPart gamma
    by_cases h : lam * G.b e ≤ G.w e
    · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]
      ring
    · have hh : G.w e ≤ lam * G.b e := (lt_of_not_ge h).le
      rw [max_eq_right (sub_nonpos.mpr hh), min_eq_left hh, sub_zero]
  have hh : (∑ e, G.w e * (bit S (G.u e) * bit S (G.v e))) -
      (∑ e, posPart (G.gamma lam) e * (bit S (G.u e) * bit S (G.v e))) =
      ∑ e, min (G.w e) (lam * G.b e) * (bit S (G.u e) * bit S (G.v e)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [← sub_mul, he]
  linarith only [hh]

theorem out_le_relax_doubling (hw : ∀ e, 0 ≤ G.w e) (hb : ∀ e, 0 ≤ G.b e)
    {lam : K} (hl : 0 ≤ lam) (S : Finset V) : G.F0 (2 * lam) S ≤ G.R lam S := by
  apply sub_nonneg.mp
  rw [G.relax_doubling_exact]
  apply Finset.sum_nonneg
  intro e _
  exact mul_nonneg (le_min (hw e) (mul_nonneg hl (hb e)))
    (mul_nonneg (bit_nonneg _ _) (bit_nonneg _ _))

/-- A single exact out-orientation all-coalition certificate suffices
for feasibility of the two-cut relaxation at half the supplied scale. -/
theorem half_out_is_relaxed (hw : ∀ e, 0 ≤ G.w e) (hb : ∀ e, 0 ≤ G.b e)
    {z : K} (hz : 0 ≤ z) (hout : ∀ S, 0 ≤ G.F0 z S) : G.relaxedFeasible (z / 2) := by
  constructor
  · intro S
    exact (hout S).trans (G.F0_decreases hb (show z / 2 ≤ z by linarith) S)
  · intro S
    have h := G.out_le_relax_doubling hw hb (show 0 ≤ z / 2 by linarith) S
    have he : 2 * (z / 2) = z := by ring
    rw [he] at h
    exact (hout S).trans h

theorem half_out_is_stable (hw : ∀ e, 0 ≤ G.w e) (hb : ∀ e, 0 ≤ G.b e)
    {z : K} (hz : 0 ≤ z) (hout : ∀ S, 0 ≤ G.F0 z S) : G.stable (z / 2) := by
  have h := G.half_out_is_relaxed hw hb hz hout
  exact G.relaxed_suffices _ h.1 h.2

/-- Threshold comparison; the hypotheses state the definitions of the
three attained endpoints by their feasible initial intervals. -/
theorem three_threshold_sandwich (hw : ∀ e, 0 ≤ G.w e) (hb : ∀ e, 0 ≤ G.b e)
    {r t o : K} (hr : 0 ≤ r) (ht : 0 ≤ t) (ho : 0 ≤ o)
    (hR : ∀ z : K, 0 ≤ z → (G.relaxedFeasible z ↔ z ≤ r))
    (hT : ∀ z : K, 0 ≤ z → (G.stable z ↔ z ≤ t))
    (hO : ∀ z : K, 0 ≤ z → ((∀ S, 0 ≤ G.F0 z S) ↔ z ≤ o)) :
    r ≤ t ∧ t ≤ o ∧ o ≤ 2 * r := by
  have hrel := (hR r hr).mpr le_rfl
  have hst := (hT t ht).mpr le_rfl
  have hout := (hO o ho).mpr le_rfl
  refine ⟨(hT r hr).mp (G.relaxed_suffices r hrel.1 hrel.2), ?_, ?_⟩
  · exact (hO t ht).mp ((G.stable_iff_energies t).mp hst).1
  · have h := (hR (o/2) (by linarith)).mp (G.half_out_is_relaxed hw hb ho hout)
    linarith

/-- A positive-demand tight relaxed coalition supplies an actual
blocking coalition at every scale strictly above twice its scale. -/
theorem relaxed_tight_out_blocker (hw : ∀ e, 0 ≤ G.w e) (hb : ∀ e, 0 ≤ G.b e)
    {lam z : K} (hl : 0 ≤ lam) (hz : 2 * lam < z) (S : Finset V)
    (hd : 0 < G.outDemand S) (hR : G.R lam S = 0) : G.slack z (outCoal S) < 0 := by
  rw [G.slack_out]
  have h := G.out_le_relax_doubling hw hb hl S
  rw [hR] at h
  exact (G.F0_strict_decreases hz S hd).trans_le h

#print axioms relax_doubling_exact
#print axioms out_le_relax_doubling
#print axioms half_out_is_stable
#print axioms three_threshold_sandwich
#print axioms relaxed_tight_out_blocker

end ShapleySigned.Anchored
