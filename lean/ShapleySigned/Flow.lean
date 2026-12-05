import ShapleySigned.Threshold
import ShapleySigned.RandomOrder

/-! A checkable feasible directed flow is enough to certify the cut lower
bound. No claim that a specific max-flow implementation is verified is
needed for these theorems: only its returned finite certificate is checked. -/

open scoped BigOperators

namespace ShapleySigned

variable {V E L K : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [DecidableEq L] [Fintype L]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Flow on the actual three types of arcs in the network `cutCost`.
Every flow is nonnegative and bounded by the corresponding nonnegative
capacity; flow conservation is required on each ordinary vertex. -/
structure CutFlow (u v : E → V) (A : V → K) (g : E → K) where
  edgeFlow : E → K
  sourceFlow : V → K
  sinkFlow : V → K
  edge_bound : ∀ e, 0 ≤ edgeFlow e ∧ edgeFlow e ≤ g e
  source_bound : ∀ i, 0 ≤ sourceFlow i ∧ sourceFlow i ≤ max (-(shifted u A g i)) 0
  sink_bound : ∀ i, 0 ≤ sinkFlow i ∧ sinkFlow i ≤ max (shifted u A g i) 0
  conserve : ∀ i, sourceFlow i + outgoing v edgeFlow i = sinkFlow i + outgoing u edgeFlow i

namespace CutFlow

variable {u v : E → V} {A : V → K} {g : E → K} (f : CutFlow u v A g)

def value : K := ∑ i, f.sourceFlow i

omit [IsStrictOrderedRing K] in
theorem scaled_conservation (S : Finset V) :
    (∑ i, f.sourceFlow i * bit S i) + (∑ e, f.edgeFlow e * bit S (v e)) =
      (∑ i, f.sinkFlow i * bit S i) + (∑ e, f.edgeFlow e * bit S (u e)) := by
  have hsum : (∑ i, (f.sourceFlow i + outgoing v f.edgeFlow i) * bit S i) =
      ∑ i, (f.sinkFlow i + outgoing u f.edgeFlow i) * bit S i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [f.conserve i]
  simp_rw [add_mul, Finset.sum_add_distrib, sum_outgoing] at hsum
  exact hsum

/-- Weak flow–cut duality for the explicit quadratic network. -/
theorem value_le_cut (S : Finset V) : f.value ≤ cutCost u v A g S := by
  have hsplit : f.value = (∑ i, f.sourceFlow i * (1 - bit S i)) +
      (∑ i, f.sourceFlow i * bit S i) := by
    unfold value
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hcon := f.scaled_conservation S
  have hdiff : (∑ e, f.edgeFlow e * bit S (u e)) - (∑ e, f.edgeFlow e * bit S (v e)) ≤
      ∑ e, f.edgeFlow e * (bit S (u e) * (1 - bit S (v e))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro e _
    have hn : 0 ≤ f.edgeFlow e * (bit S (v e) * (1 - bit S (u e))) :=
      mul_nonneg (f.edge_bound e).1 (mul_nonneg (bit_nonneg _ _) (sub_nonneg.mpr (bit_le_one _ _)))
    linarith only [hn]
  have hE : (∑ e, f.edgeFlow e * (bit S (u e) * (1 - bit S (v e)))) ≤
      ∑ e, g e * (bit S (u e) * (1 - bit S (v e))) := by
    apply Finset.sum_le_sum
    intro e _
    exact mul_le_mul_of_nonneg_right (f.edge_bound e).2
      (mul_nonneg (bit_nonneg _ _) (sub_nonneg.mpr (bit_le_one _ _)))
  have hSrc : (∑ i, f.sourceFlow i * (1 - bit S i)) ≤
      ∑ i, max (-(shifted u A g i)) 0 * (1 - bit S i) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (f.source_bound i).2 (sub_nonneg.mpr (bit_le_one _ _))
  have hSink : (∑ i, f.sinkFlow i * bit S i) ≤ ∑ i, max (shifted u A g i) 0 * bit S i := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (f.sink_bound i).2 (bit_nonneg _ _)
  unfold cutCost
  rw [Finset.sum_add_distrib]
  linarith

theorem certifies_nonnegative (h : cutOffset u A g ≤ f.value) (S : Finset V) :
    0 ≤ energy u v A g S := by
  rw [energy_eq_cut]
  exact sub_nonneg.mpr (le_trans h (f.value_le_cut S))

end CutFlow

namespace Anchored

variable (G : Anchored V E K)

theorem gameShapley_eq_random (lam : K) : G.gameShapley lam = randomShapley (G.gameWorth lam) := by
  funext i
  exact signedShapley_eq_random G.pairs G.triples G.pairWeight G.b lam G.pairs_card G.triples_card i

/-- End-to-end validity of a finite certificate for the common-anchor
threshold, using the standard random-order Shapley value of the actual
game. The certificate consists of two feasible flows, a tight positive-
demand coalition in one cut energy, and a valid weak-balance labeling at
the proposed threshold. All tests involve finite data at that one value. -/
theorem threshold_from_flows (t : K) (hb : ∀ e, 0 ≤ G.b e)
    (f0 : CutFlow G.u G.v (G.unary0 t) G.w)
    (fR : CutFlow G.u G.v (G.unary1 t) (posPart (G.gamma t)))
    (hv0 : cutOffset G.u (G.unary0 t) G.w ≤ f0.value)
    (hvR : cutOffset G.u (G.unary1 t) (posPart (G.gamma t)) ≤ fR.value)
    (lab : V → L) (hlab : GoodLabels G.u G.v (G.gamma t) lab)
    (htight : (∃ S, G.F0 t S = 0 ∧ 0 < G.outDemand S) ∨
              (∃ S, G.R t S = 0 ∧ 0 < G.outDemand S)) :
    ∃ U : Finset (Option V),
      (∀ z : K, inCore (G.gameWorth z) (randomShapley (G.gameWorth z)) ↔ z ≤ t) ∧
      (∀ z : K, t < z → (∑ i ∈ U, randomShapley (G.gameWorth z) i) < G.gameWorth z U) := by
  obtain ⟨U,hcore,hblock⟩ := G.threshold_of_tight t hb
    (f0.certifies_nonnegative hv0) (fR.certifies_nonnegative hvR) lab hlab htight
  refine ⟨U, ?_, ?_⟩
  · intro z
    rw [← G.gameShapley_eq_random]
    exact hcore z
  · intro z hz
    rw [← G.gameShapley_eq_random]
    exact hblock z hz

/-- When an actual positive-demand tight coalition is already supplied,
weak balance is unnecessary: the two flows still certify the lower
threshold, and the actual coalition supplies the matching upper bound. -/
theorem threshold_from_actual_flows (t : K) (hb : ∀ e, 0 ≤ G.b e)
    (f0 : CutFlow G.u G.v (G.unary0 t) G.w)
    (fR : CutFlow G.u G.v (G.unary1 t) (posPart (G.gamma t)))
    (hv0 : cutOffset G.u (G.unary0 t) G.w ≤ f0.value)
    (hvR : cutOffset G.u (G.unary1 t) (posPart (G.gamma t)) ≤ fR.value)
    (S : Finset V) (hd : 0 < G.outDemand S)
    (htight : G.F0 t S = 0 ∨ G.F1 t S = 0) :
    ∃ U : Finset (Option V),
      (∀ z : K, inCore (G.gameWorth z) (randomShapley (G.gameWorth z)) ↔ z ≤ t) ∧
      (∀ z : K, t < z → (∑ i ∈ U, randomShapley (G.gameWorth z) i) < G.gameWorth z U) := by
  have hs := G.relaxed_suffices t (f0.certifies_nonnegative hv0) (fR.certifies_nonnegative hvR)
  have hblock : ∃ U : Finset (Option V), ∀ z : K, t < z →
      (∑ i ∈ U, G.gameShapley z i) < G.gameWorth z U := by
    rcases htight with h | h
    · exact ⟨outCoal S, fun z hz => G.tight_out_blocks t z S hz h hd⟩
    · exact ⟨inCoal S, fun z hz => G.tight_in_blocks t z S hb hz h hd⟩
  obtain ⟨U,hU⟩ := hblock
  refine ⟨U, ?_, ?_⟩
  · intro z
    rw [← G.gameShapley_eq_random]
    change G.stable z ↔ z ≤ t
    constructor
    · intro hz
      by_contra hn
      exact (not_lt_of_ge (hz.2 U)) (hU z (lt_of_not_ge hn))
    · intro hz
      exact G.stable_of_le hb hz hs
  · intro z hz
    rw [← G.gameShapley_eq_random]
    exact hU z hz

end Anchored
end ShapleySigned
