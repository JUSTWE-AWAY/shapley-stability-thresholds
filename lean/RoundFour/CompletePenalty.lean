import RoundFour.ActualGap
import RoundFour.CompleteCounting

/-! Complete homogeneous loss graph as an actual anchored game. Ordered
distinct pairs carry half weight, exactly accounting for unordered pairs. -/

open scoped BigOperators

namespace ShapleySigned.RoundFour.CompletePenalty

variable {V E K : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open CompleteCounting (OffDiag)

structure SupplyGraph (V E K : Type*) where
  u : E → V
  v : E → V
  distinct : ∀ e, u e ≠ v e
  w : E → K

namespace SupplyGraph

variable (H : SupplyGraph V E K)

def supply (S : Finset V) : K :=
  ∑ e, H.w e * (ShapleySigned.bit S (H.u e) + ShapleySigned.bit S (H.v e) -
    2 * ShapleySigned.bit S (H.u e) * ShapleySigned.bit S (H.v e))

def game (M b : K) : Anchored V (E ⊕ OffDiag V) K where
  u := fun e => match e with
    | .inl x => H.u x
    | .inr x => x.1.1
  v := fun e => match e with
    | .inl x => H.v x
    | .inr x => x.1.2
  distinct := by
    intro e
    cases e with
    | inl x => exact H.distinct x
    | inr x => exact x.2
  s := fun _ => M*b*((Fintype.card V : K)-1)
  w := fun e => match e with
    | .inl x => H.w x
    | .inr _ => 0
  b := fun e => match e with
    | .inl _ => 0
    | .inr _ => b/2

omit [Fintype E] [DecidableEq V] in
theorem game_penalty_nonneg (M : K) {b : K} (hb : 0 ≤ b) :
    ∀ e, 0 ≤ (H.game M b).b e := by
  intro e
  cases e with
  | inl _ => simp [game]
  | inr _ => exact div_nonneg hb (by norm_num)

theorem game_degree (M b : K) (S : Finset V) :
    (H.game M b).outDemand S = b*((Fintype.card V : K)-1)*(S.card : K) := by
  unfold Anchored.outDemand
  rw [Fintype.sum_sum_type]
  simp only [game,zero_mul,Finset.sum_const_zero,zero_add]
  rw [← Finset.mul_sum]
  change b/2 * (∑ e : OffDiag V, (CompleteCounting.bit S e.1.1 + CompleteCounting.bit S e.1.2 : K)) = _
  rw [CompleteCounting.offdiag_degree]
  ring

theorem game_cut (M b : K) (S : Finset V) :
    (H.game M b).penaltyCut S = b*(S.card : K)*((Fintype.card V : K)-(S.card : K)) := by
  unfold Anchored.penaltyCut
  rw [Fintype.sum_sum_type]
  simp only [game,zero_mul,Finset.sum_const_zero,zero_add]
  rw [← Finset.mul_sum]
  change b/2 * (∑ e : OffDiag V, (CompleteCounting.cutBit S e.1.1 e.1.2 : K)) = _
  rw [CompleteCounting.offdiag_cut]
  ring

theorem game_base (M b : K) (S : Finset V) :
    (H.game M b).baseCut S = M*(H.game M b).outDemand S + H.supply S := by
  unfold Anchored.baseCut supply
  rw [Fintype.sum_sum_type,H.game_degree]
  simp only [game,zero_mul,Finset.sum_const_zero,add_zero]
  have hm : (∑ i : V, (M*b*((Fintype.card V : K)-1))*ShapleySigned.bit S i) =
      M*(b*((Fintype.card V : K)-1)*(S.card : K)) := by
    rw [← Finset.mul_sum]
    change (M*b*((Fintype.card V : K)-1))*(∑ i : V, (CompleteCounting.bit S i : K)) = _
    rw [CompleteCounting.bit_mass]
    ring
  rw [hm]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem supply_univ : H.supply (Finset.univ : Finset V) = 0 := by
  unfold supply
  apply Finset.sum_eq_zero
  intro e _
  norm_num [ShapleySigned.bit]

omit [Fintype V] in
theorem supply_nonneg (hw : ∀ e, 0 ≤ H.w e) (S : Finset V) : 0 ≤ H.supply S := by
  unfold supply
  apply Finset.sum_nonneg
  intro e _
  apply mul_nonneg (hw e)
  by_cases hu : H.u e ∈ S <;> by_cases hv : H.v e ∈ S <;> norm_num [ShapleySigned.bit,hu,hv]

/-- NO side with the actual complete penalties; the remaining analytic
premise is the stated bound on every normalized product supply cut. -/
theorem complete_no_threshold {M b : K} (hM : 0 < M) (hb : 0 < b) (hn : 2 ≤ Fintype.card V)
    (hW : ∀ S : Finset V, M*(b*(S.card : K)*((Fintype.card V : K)-(S.card : K))) ≤ H.supply S) :
    ∀ z : K, (H.game M b).stable z ↔ z ≤ baseline M := by
  let G := H.game M b
  have hb0 := H.game_penalty_nonneg M hb.le
  have hfull : G.baseCut Finset.univ = M*G.outDemand Finset.univ := by
    dsimp [G]
    rw [H.game_base,H.supply_univ,add_zero]
  have hd : 0 < G.outDemand Finset.univ := by
    dsimp [G]
    rw [H.game_degree,Finset.card_univ]
    have hn' : (2:K) ≤ (Fintype.card V : K) := by exact_mod_cast hn
    exact mul_pos (mul_pos hb (by linarith)) (by linarith)
  have hdom (S : Finset V) : M*G.outDemand S + M*G.penaltyCut S ≤ G.baseCut S := by
    dsimp [G]
    rw [H.game_base,H.game_cut]
    exact add_le_add_right (hW S) _
  exact (ActualGap.no_actual_baseline G hb0 hM.le hdom hfull hd).1

#print axioms game_degree
#print axioms game_cut
#print axioms game_base
#print axioms complete_no_threshold

end SupplyGraph

end ShapleySigned.RoundFour.CompletePenalty
