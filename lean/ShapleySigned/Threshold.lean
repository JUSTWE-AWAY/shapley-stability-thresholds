import ShapleySigned.Anchor

/-! The one-parameter threshold certificate. Every hypothesis is explicit:
two cut lower bounds, a positive-demand tight set, nonnegative penalties,
and a cluster sign certificate at the single proposed threshold. -/

open scoped BigOperators

namespace ShapleySigned.Anchored

variable {V E L K : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [DecidableEq L] [Fintype L]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (G : Anchored V E K)

omit [Fintype V] in
theorem outDemand_nonneg (hb : ∀ e, 0 ≤ G.b e) (S : Finset V) : 0 ≤ G.outDemand S := by
  unfold outDemand
  apply Finset.sum_nonneg
  intro e _
  exact mul_nonneg (hb e) (add_nonneg (bit_nonneg _ _) (bit_nonneg _ _))

omit [Fintype V] in
theorem inDemand_ge_half (hb : ∀ e, 0 ≤ G.b e) (S : Finset V) :
    G.outDemand S / 2 ≤ G.inDemand S := by
  unfold outDemand inDemand
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro e _
  have he := hb e
  by_cases hu : G.u e ∈ S <;> by_cases hv : G.v e ∈ S <;>
    simp [bit,hu,hv] <;> linarith

omit [Fintype V] in
theorem inDemand_nonneg (hb : ∀ e, 0 ≤ G.b e) (S : Finset V) : 0 ≤ G.inDemand S :=
  le_trans (div_nonneg (G.outDemand_nonneg hb S) (by norm_num)) (G.inDemand_ge_half hb S)

omit [Fintype V] in
theorem inDemand_pos (hb : ∀ e, 0 ≤ G.b e) (S : Finset V) (hS : 0 < G.outDemand S) :
    0 < G.inDemand S :=
  lt_of_lt_of_le (div_pos hS (by norm_num)) (G.inDemand_ge_half hb S)

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem demand_partition (S : Finset V) (lab : V → L) :
    G.outDemand S = ∑ j : L, G.outDemand (part S lab j) := by
  classical
  unfold outDemand
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_bits_partition, sum_bits_partition]

omit [Fintype V] in
theorem exists_positive_demand_part (S : Finset V) (lab : V → L)
    (hS : 0 < G.outDemand S) : ∃ j : L, 0 < G.outDemand (part S lab j) := by
  classical
  by_contra hnone
  have hle : ∀ j : L, G.outDemand (part S lab j) ≤ 0 :=
    fun j => le_of_not_gt (fun hj => hnone ⟨j,hj⟩)
  rw [G.demand_partition S lab] at hS
  exact (not_lt_of_ge (Finset.sum_nonpos (fun j _ => hle j))) hS

theorem stable_of_le (hb : ∀ e, 0 ≤ G.b e) {t z : K} (hzt : z ≤ t)
    (ht : G.stable t) : G.stable z := by
  rcases (G.stable_iff_energies t).mp ht with ⟨h0,h1⟩
  apply (G.stable_iff_energies z).mpr
  constructor
  · intro S
    have hs := h0 S
    rw [G.F0_formula] at hs ⊢
    have h := mul_le_mul_of_nonneg_right hzt (div_nonneg (G.outDemand_nonneg hb S) (by norm_num : (0:K) ≤ 3))
    linarith
  · intro S
    have hs := h1 S
    rw [G.F1_formula] at hs ⊢
    have h := mul_le_mul_of_nonneg_right hzt (div_nonneg (G.inDemand_nonneg hb S) (by norm_num : (0:K) ≤ 3))
    linarith

theorem tight_out_blocks (t z : K) (S : Finset V) (hzt : t < z)
    (hS : G.F0 t S = 0) (hd : 0 < G.outDemand S) :
    (∑ i ∈ outCoal S, G.gameShapley z i) < G.gameWorth z (outCoal S) := by
  apply sub_neg.mp
  change G.slack z (outCoal S) < 0
  rw [G.slack_out, G.F0_formula]
  rw [G.F0_formula] at hS
  have hp := mul_lt_mul_of_pos_right hzt (div_pos hd (by norm_num : (0:K) < 3))
  linarith

theorem tight_in_blocks (t z : K) (S : Finset V) (hb : ∀ e, 0 ≤ G.b e)
    (hzt : t < z) (hS : G.F1 t S = 0) (hd : 0 < G.outDemand S) :
    (∑ i ∈ inCoal S, G.gameShapley z i) < G.gameWorth z (inCoal S) := by
  apply sub_neg.mp
  change G.slack z (inCoal S) < 0
  rw [G.slack_in, G.F1_formula]
  rw [G.F1_formula] at hS
  have hp := mul_lt_mul_of_pos_right hzt (div_pos (G.inDemand_pos hb S hd) (by norm_num : (0:K) < 3))
  linarith

theorem tight_relaxed_part (t : K) (lab : V → L) (h : GoodLabels G.u G.v (G.gamma t) lab)
    (hR : ∀ S, 0 ≤ G.R t S) (S : Finset V) (hS : G.R t S = 0)
    (hd : 0 < G.outDemand S) :
    ∃ j : L, G.F1 t (part S lab j) = 0 ∧ 0 < G.outDemand (part S lab j) := by
  obtain ⟨j,hj⟩ := G.exists_positive_demand_part S lab hd
  exact ⟨j, weak_balance_tight G.u G.v (G.unary1 t) (G.gamma t) lab h S hR hS j, hj⟩

/-- Main one-point result: at a feasible relaxed threshold `t`, a positive
demand tight relaxed set and weak-balance labels at `t` are sufficient to
produce one real coalition that blocks for *every* greater parameter. No
sign or structural hypothesis at other parameters is needed. -/
theorem threshold_of_tight (t : K) (hb : ∀ e, 0 ≤ G.b e)
    (h0 : ∀ S, 0 ≤ G.F0 t S) (hR : ∀ S, 0 ≤ G.R t S)
    (lab : V → L) (hlab : GoodLabels G.u G.v (G.gamma t) lab)
    (htight : (∃ S, G.F0 t S = 0 ∧ 0 < G.outDemand S) ∨
              (∃ S, G.R t S = 0 ∧ 0 < G.outDemand S)) :
    ∃ U : Finset (Option V),
      (∀ z : K, G.stable z ↔ z ≤ t) ∧
      (∀ z : K, t < z → (∑ i ∈ U, G.gameShapley z i) < G.gameWorth z U) := by
  have hstable := G.relaxed_suffices t h0 hR
  have hblock : ∃ U : Finset (Option V),
      ∀ z : K, t < z → (∑ i ∈ U, G.gameShapley z i) < G.gameWorth z U := by
    rcases htight with ⟨S,hs,hd⟩ | ⟨S,hs,hd⟩
    · exact ⟨outCoal S, fun z hz => G.tight_out_blocks t z S hz hs hd⟩
    · obtain ⟨j,hj,hjd⟩ := G.tight_relaxed_part t lab hlab hR S hs hd
      exact ⟨inCoal (part S lab j), fun z hz => G.tight_in_blocks t z _ hb hz hj hjd⟩
  obtain ⟨U,hU⟩ := hblock
  refine ⟨U, ?_, hU⟩
  intro z
  constructor
  · intro hz
    by_contra hn
    exact (not_lt_of_ge (hz.2 U)) (hU z (lt_of_not_ge hn))
  · intro hz
    exact G.stable_of_le hb hz hstable

/-- The same theorem stated directly in terms of the two directed cuts. -/
theorem threshold_of_two_cuts (t : K) (hb : ∀ e, 0 ≤ G.b e)
    (h0 : ∀ S, cutOffset G.u (G.unary0 t) G.w ≤ cutCost G.u G.v (G.unary0 t) G.w S)
    (hR : ∀ S, cutOffset G.u (G.unary1 t) (posPart (G.gamma t)) ≤
                cutCost G.u G.v (G.unary1 t) (posPart (G.gamma t)) S)
    (lab : V → L) (hlab : GoodLabels G.u G.v (G.gamma t) lab)
    (htight : (∃ S, G.F0 t S = 0 ∧ 0 < G.outDemand S) ∨
              (∃ S, G.R t S = 0 ∧ 0 < G.outDemand S)) :
    ∃ U : Finset (Option V),
      (∀ z : K, G.stable z ↔ z ≤ t) ∧
      (∀ z : K, t < z → (∑ i ∈ U, G.gameShapley z i) < G.gameWorth z U) := by
  exact G.threshold_of_tight t hb
    ((energy_nonneg_iff_cut G.u G.v (G.unary0 t) G.w).mpr h0)
    ((energy_nonneg_iff_cut G.u G.v (G.unary1 t) (posPart (G.gamma t))).mpr hR)
    lab hlab htight

end ShapleySigned.Anchored
