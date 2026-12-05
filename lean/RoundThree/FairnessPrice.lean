import RoundThree.RankCover

/-! A core allocation at scale λ implies Shapley-core membership at
the rank-dependent fraction (k+1)/(2k) of λ, independent of anchors. -/

open scoped BigOperators

namespace ShapleySigned.RoundThree.RankCover

variable {V H P K : Type*} [DecidableEq V] [Fintype V] [Fintype H] [Fintype P]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Complementary core constraints imply an exact cut ceiling, derived
from the already checked directed Shapley-slack identities. -/
theorem any_core_implies_cut_ceiling (P₂ : P → Finset V) (D : H → Finset V)
    (w : P → K) (b : H → K) (hp : ∀ e, (P₂ e).card = 2)
    (hd : ∀ e, (D e).Nonempty) (lam : K) (p : V → K)
    (hc : inCore (signedWorth P₂ D w b lam) p) (S : Finset V) :
    lam*(rankDemand D b S + rankDemand D b Sᶜ) ≤ exposure P₂ w S := by
  have hpc := add_le_add (hc.2 S) (hc.2 Sᶜ)
  rw [Finset.sum_add_sum_compl, hc.1] at hpc
  have he := signed_rank_slack P₂ D w b hp hd lam Finset.univ
  simp [exposure, rankDemand, cutCount] at he
  have hsum := Finset.sum_add_sum_compl S (signedShapley P₂ D w b lam)
  rw [sub_eq_zero.mp he] at hsum
  have h1 := signed_rank_slack P₂ D w b hp hd lam S
  have h2 := signed_rank_slack P₂ D w b hp hd lam Sᶜ
  rw [← pairExposure_compl P₂ w hp S] at h2
  nlinarith only [hpc,hsum,h1,h2]

theorem any_core_implies_fraction_shapley (P₂ : P → Finset V) (D : H → Finset V)
    (w : P → K) (b : H → K) (hp : ∀ e, (P₂ e).card = 2)
    (hd : ∀ e, (D e).Nonempty) (hb : ∀ e, 0 ≤ b e)
    (k : ℕ) (hkpos : 0 < k) (hk : ∀ e, (D e).card-1 ≤ k)
    {lam : K} (hl : 0 ≤ lam) (p : V → K)
    (hc : inCore (signedWorth P₂ D w b lam) p) :
    inCore (signedWorth P₂ D w b (lam*((k:K)+1)/(2*(k:K))))
           (signedShapley P₂ D w b (lam*((k:K)+1)/(2*(k:K)))) := by
  let ref : H → V := fun e => Classical.choose (hd e)
  have hkq : (0:K) < k := by exact_mod_cast hkpos
  let t : K := lam*((k:K)+1)/(2*(k:K))
  change inCore (signedWorth P₂ D w b t) (signedShapley P₂ D w b t)
  have he := signed_rank_slack P₂ D w b hp hd t Finset.univ
  simp [exposure, rankDemand, cutCount] at he
  refine ⟨sub_eq_zero.mp he, ?_⟩
  intro S
  apply sub_nonneg.mp
  rw [signed_rank_slack P₂ D w b hp hd t S]
  have hcS := any_core_implies_cut_ceiling P₂ D w b hp hd lam p hc S
  have hQ := (rankDemand_le_over D b hb ref S).trans (overDemand_le_compl D b hb ref k hk S)
  have hratio : ((k:K)+1)*rankDemand D b S ≤ (k:K)*(rankDemand D b S + rankDemand D b Sᶜ) := by
    nlinarith only [hQ]
  have hmul := mul_le_mul_of_nonneg_left hratio
    (div_nonneg hl (mul_nonneg (by norm_num : (0:K) ≤ 2) hkq.le))
  have he1 : lam/(2*(k:K))*(((k:K)+1)*rankDemand D b S) = t*rankDemand D b S := by
    dsimp [t]
    ring
  have hcancel : lam/(2*(k:K))*(k:K) = lam/2 := by
    rw [← div_div, div_mul_cancel₀ _ hkq.ne']
  have he2 : lam/(2*(k:K))*((k:K)*(rankDemand D b S + rankDemand D b Sᶜ)) =
      lam*(rankDemand D b S + rankDemand D b Sᶜ)/2 := by
    rw [← mul_assoc, hcancel]
    ring
  rw [he1,he2] at hmul
  linarith only [hcS,hmul]

#print axioms any_core_implies_cut_ceiling
#print axioms any_core_implies_fraction_shapley

end ShapleySigned.RoundThree.RankCover
