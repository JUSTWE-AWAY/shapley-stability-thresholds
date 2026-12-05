import ShapleySigned.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The rank-minus-one surrogate compares an arbitrary negatively weighted
support with its complementary coalition. An assigned reference in an anchor
cover is used for the computational linearity, not for this inequality. -/

open scoped BigOperators

namespace ShapleySigned.RoundThree.RankCover

variable {V H P K : Type*} [DecidableEq V] [Fintype V] [Fintype H] [Fintype P]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [Fintype V] in
theorem cutCount_le_pred (A S : Finset V) : cutCount A S ≤ A.card-1 := by
  unfold cutCount
  split
  · omega
  · rename_i h
    have hs : S ∩ A ⊆ A := Finset.inter_subset_right
    have hn : S ∩ A ≠ A := fun he => h (Finset.inter_eq_right.mp he)
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hn⟩)
    omega

theorem cutCount_zero_iff_compl (A S : Finset V) :
    cutCount A S = 0 ↔ cutCount A Sᶜ = 0 := by
  by_cases h : A ⊆ S
  · have he : Sᶜ ∩ A = ∅ := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_compl, Finset.notMem_empty, iff_false]
      exact fun hi => hi.1 (h hi.2)
    simp [cutCount, h, he]
  · by_cases hc : A ⊆ Sᶜ
    · have he : S ∩ A = ∅ := by
        ext i
        simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
        exact fun hi => (Finset.mem_compl.mp (hc hi.2)) hi.1
      simp [cutCount, hc, he]
    · obtain ⟨i,hi,his⟩ := Finset.not_subset.mp hc
      obtain ⟨j,hj,hjs⟩ := Finset.not_subset.mp h
      have hsi : i ∈ S := by simpa using his
      have hsj : j ∈ Sᶜ := Finset.mem_compl.mpr hjs
      have h1 : 0 < (S ∩ A).card := Finset.card_pos.mpr ⟨i,Finset.mem_inter.mpr ⟨hsi,hi⟩⟩
      have h2 : 0 < (Sᶜ ∩ A).card := Finset.card_pos.mpr ⟨j,Finset.mem_inter.mpr ⟨hsj,hj⟩⟩
      simp only [cutCount, ite_eq_right h, ite_eq_right hc]
      omega

theorem cutCount_le_pred_mul_compl (A S : Finset V) :
    cutCount A S ≤ (A.card-1) * cutCount A Sᶜ := by
  by_cases hz : cutCount A Sᶜ = 0
  · have h0 := (cutCount_zero_iff_compl A S).mpr hz
    simp [h0]
  · have h1 : 1 ≤ cutCount A Sᶜ := by omega
    have hmul := Nat.mul_le_mul_left (A.card-1) h1
    exact (cutCount_le_pred A S).trans (by simpa using hmul)

def overCount (A S : Finset V) (a : V) : ℕ :=
  if a ∈ S then (A.card-1)*cutCount A Sᶜ else cutCount A S

theorem cutCount_le_overCount (A S : Finset V) (a : V) :
    cutCount A S ≤ overCount A S a := by
  unfold overCount
  split
  · exact cutCount_le_pred_mul_compl A S
  · rfl

theorem overCount_le_mul_compl (A S : Finset V) (a : V) (k : ℕ)
    (hk : A.card-1 ≤ k) : overCount A S a ≤ k * cutCount A Sᶜ := by
  have hmul := Nat.mul_le_mul_right (cutCount A Sᶜ) hk
  unfold overCount
  split
  · exact hmul
  · exact (cutCount_le_pred_mul_compl A S).trans hmul

theorem pair_cutCount_compl (A S : Finset V) (hA : A.card = 2) :
    cutCount A S = cutCount A Sᶜ := by
  have h1 := pair_cutCount_le_one A S hA
  have h2 := pair_cutCount_le_one A Sᶜ hA
  have hz := cutCount_zero_iff_compl A S
  omega

def rankDemand (D : H → Finset V) (b : H → K) (S : Finset V) : K :=
  ∑ e, (cutCount (D e) S : K)*(b e/(D e).card)

def overDemand (D : H → Finset V) (b : H → K) (ref : H → V) (S : Finset V) : K :=
  ∑ e, (overCount (D e) S (ref e) : K)*(b e/(D e).card)

theorem rankDemand_le_over (D : H → Finset V) (b : H → K) (hb : ∀ e, 0 ≤ b e)
    (ref : H → V) (S : Finset V) : rankDemand D b S ≤ overDemand D b ref S := by
  unfold rankDemand overDemand
  apply Finset.sum_le_sum
  intro e _
  have h : (cutCount (D e) S : K) ≤ (overCount (D e) S (ref e) : K) := by
    exact_mod_cast cutCount_le_overCount (D e) S (ref e)
  exact mul_le_mul_of_nonneg_right h (div_nonneg (hb e) (Nat.cast_nonneg _))

theorem overDemand_le_compl (D : H → Finset V) (b : H → K) (hb : ∀ e, 0 ≤ b e)
    (ref : H → V) (k : ℕ) (hk : ∀ e, (D e).card-1 ≤ k) (S : Finset V) :
    overDemand D b ref S ≤ (k : K)*rankDemand D b Sᶜ := by
  unfold rankDemand overDemand
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have h : (overCount (D e) S (ref e) : K) ≤ (k : K)*(cutCount (D e) Sᶜ : K) := by
    exact_mod_cast overCount_le_mul_compl (D e) S (ref e) k (hk e)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (div_nonneg (hb e) (Nat.cast_nonneg _))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem pairExposure_compl (P₂ : P → Finset V) (w : P → K)
    (hp : ∀ e, (P₂ e).card = 2) (S : Finset V) :
    exposure P₂ w S = exposure P₂ w Sᶜ := by
  unfold exposure
  apply Finset.sum_congr rfl
  intro e _
  rw [pair_cutCount_compl (P₂ e) S (hp e)]

omit [Fintype V] in
theorem signed_rank_slack (P₂ : P → Finset V) (D : H → Finset V) (w : P → K) (b : H → K)
    (hp : ∀ e, (P₂ e).card = 2) (hd : ∀ e, (D e).Nonempty) (lam : K) (S : Finset V) :
    (∑ i ∈ S, signedShapley P₂ D w b lam i) - signedWorth P₂ D w b lam S =
      exposure P₂ w S / 2 - lam * rankDemand D b S := by
  unfold signedShapley signedWorth rankDemand
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2 := uniform_slack P₂ w 2 (by decide) hp S
  have h3 := indexed_slack D b hd S
  norm_num at h2
  linear_combination h2 - lam * h3

/-- Feasibility of actual Shapley at the original scale implies feasibility
of every surrogate slack at one over rank-minus-one of that scale. -/
theorem rank_fraction_surrogate (P₂ : P → Finset V) (D : H → Finset V) (w : P → K) (b : H → K)
    (hp : ∀ e, (P₂ e).card = 2) (hd : ∀ e, (D e).Nonempty) (hb : ∀ e, 0 ≤ b e)
    (ref : H → V) (k : ℕ) (hk0 : 0 < k) (hk : ∀ e, (D e).card-1 ≤ k)
    {lam : K} (hl : 0 ≤ lam)
    (hs : inCore (signedWorth P₂ D w b lam) (signedShapley P₂ D w b lam)) (S : Finset V) :
    0 ≤ exposure P₂ w S / 2 - (lam/(k : K))*overDemand D b ref S := by
  have ha := sub_nonneg.mpr (hs.2 Sᶜ)
  rw [signed_rank_slack P₂ D w b hp hd lam Sᶜ, ← pairExposure_compl P₂ w hp S] at ha
  have hkp : (0:K) < k := by exact_mod_cast hk0
  have h := mul_le_mul_of_nonneg_left (overDemand_le_compl D b hb ref k hk S)
    (div_nonneg hl hkp.le)
  rw [← mul_assoc, div_mul_cancel₀ _ hkp.ne'] at h
  linarith only [ha,h]

theorem rank_surrogate_suffices (P₂ : P → Finset V) (D : H → Finset V) (w : P → K) (b : H → K)
    (hp : ∀ e, (P₂ e).card = 2) (hd : ∀ e, (D e).Nonempty) (hb : ∀ e, 0 ≤ b e)
    (ref : H → V) {lam : K} (hl : 0 ≤ lam)
    (hs : ∀ S, 0 ≤ exposure P₂ w S / 2 - lam*overDemand D b ref S) :
    inCore (signedWorth P₂ D w b lam) (signedShapley P₂ D w b lam) := by
  have he := signed_rank_slack P₂ D w b hp hd lam Finset.univ
  simp [exposure, rankDemand, cutCount] at he
  refine ⟨sub_eq_zero.mp he, ?_⟩
  intro S
  apply sub_nonneg.mp
  rw [signed_rank_slack P₂ D w b hp hd lam S]
  have h := mul_le_mul_of_nonneg_left (rankDemand_le_over D b hb ref S) hl
  linarith only [hs S,h]

#print axioms cutCount_le_pred_mul_compl
#print axioms overDemand_le_compl
#print axioms signed_rank_slack
#print axioms rank_fraction_surrogate
#print axioms rank_surrogate_suffices

end ShapleySigned.RoundThree.RankCover
