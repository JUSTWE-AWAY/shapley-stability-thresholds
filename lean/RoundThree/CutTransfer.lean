import ShapleySigned.Threshold

/-! The degree/cut identity and the local charging inequality used in the
conditional approximation-complexity argument. The externally sourced
complexity premise and iterative graph algorithm are not asserted here. -/

open scoped BigOperators

namespace ShapleySigned.Anchored

variable {V E K : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (G : Anchored V E K)

def penaltyCut (S : Finset V) : K :=
  ∑ e, G.b e * (bit S (G.u e) + bit S (G.v e) - 2 * bit S (G.u e) * bit S (G.v e))

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem twice_inDemand_eq_out_plus_cut (S : Finset V) :
    2 * G.inDemand S = G.outDemand S + 3 * G.penaltyCut S := by
  unfold inDemand outDemand penaltyCut
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

omit [Fintype V] in
theorem penaltyCut_nonneg (hb : ∀ e, 0 ≤ G.b e) (S : Finset V) :
    0 ≤ G.penaltyCut S := by
  unfold penaltyCut
  apply Finset.sum_nonneg
  intro e _
  have h1 : 0 ≤ (bit S (G.u e) : K) * (1 - bit S (G.v e)) :=
    mul_nonneg (bit_nonneg _ _) (sub_nonneg.mpr (bit_le_one _ _))
  have h2 : 0 ≤ (bit S (G.v e) : K) * (1 - bit S (G.u e)) :=
    mul_nonneg (bit_nonneg _ _) (sub_nonneg.mpr (bit_le_one _ _))
  exact mul_nonneg (hb e) (by nlinarith only [h1,h2])

omit [Fintype V] in
theorem penaltyCut_le_out (hb : ∀ e, 0 ≤ G.b e) (S : Finset V) :
    G.penaltyCut S ≤ G.outDemand S := by
  unfold penaltyCut outDemand
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (hb e)
  exact sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num : (0:K) ≤ 2)
    (bit_nonneg _ _)) (bit_nonneg _ _))

theorem out_safe_at_three_halves (M : K) (S : Finset V)
    (hbase : M * G.outDemand S ≤ G.baseCut S) : 0 ≤ G.F0 (3*M/2) S := by
  rw [G.F0_formula]
  nlinarith only [hbase]

/-- A genuine low-scale anchored-in blocker must pay less supply cost
than M times the penalty cut, if the advertised base cost bound holds. -/
theorem low_scale_blocker_charging (hb : ∀ e, 0 ≤ G.b e) {M B : K}
    (hM : 0 ≤ M) (S : Finset V)
    (hbase : M * G.outDemand S + B ≤ G.baseCut S)
    (hbad : G.slack (3*M/2) (inCoal S) < 0) : B < M * G.penaltyCut S := by
  rw [G.slack_in, G.F1_formula] at hbad
  have hmul := mul_le_mul_of_nonneg_left (G.penaltyCut_le_out hb S) hM
  have hid := congrArg (fun x : K => M*x) (G.twice_inDemand_eq_out_plus_cut S)
  nlinarith only [hbase, hbad, hmul, hid]

theorem low_scale_blocker_forces_positive_cut (hb : ∀ e, 0 ≤ G.b e) {M B : K}
    (hM : 0 ≤ M) (hB : 0 ≤ B) (S : Finset V)
    (hbase : M * G.outDemand S + B ≤ G.baseCut S)
    (hbad : G.slack (3*M/2) (inCoal S) < 0) : 0 < G.penaltyCut S := by
  have h := G.low_scale_blocker_charging hb hM S hbase hbad
  by_contra hn
  have hq := mul_nonpos_of_nonneg_of_nonpos hM (le_of_not_gt hn)
  linarith

/-- The opposing global cut domination criterion. -/
theorem cut_domination_stable (hb : ∀ e, 0 ≤ G.b e) {M : K} (hM : 0 ≤ M)
    (hbase : ∀ S, M * G.outDemand S + M * G.penaltyCut S ≤ G.baseCut S) :
    G.stable (3*M/2) := by
  apply (G.stable_iff_energies _).mpr
  constructor
  · intro S
    apply G.out_safe_at_three_halves
    have h := mul_nonneg hM (G.penaltyCut_nonneg hb S)
    linarith only [hbase S, h]
  · intro S
    rw [G.F1_formula]
    have hmul := mul_le_mul_of_nonneg_left (G.penaltyCut_le_out hb S) hM
    have hid := congrArg (fun x : K => M*x) (G.twice_inDemand_eq_out_plus_cut S)
    nlinarith only [hbase S, hmul, hid]

#print axioms twice_inDemand_eq_out_plus_cut
#print axioms low_scale_blocker_charging
#print axioms low_scale_blocker_forces_positive_cut
#print axioms cut_domination_stable

end ShapleySigned.Anchored
