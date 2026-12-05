import RoundThree.GeneralCore
import RoundThree.BalancedCertificate

/-! Actual-core connected component and modular directed-flow certificates.
No dependence on a numerical flow optimum or on the Shapley allocation. -/

open scoped BigOperators

namespace ShapleySigned.RoundThree.GeneralCore

variable {V E K : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (G : Anchored V E K)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem upper_eq_energy (lam : K) (p : Option V → K) (T : Finset V) :
    spoke G T+touching G (fun e => G.w e-lam*G.b e) T-satPay p T =
    energy G.u G.v (fun i => G.s i+G.incident (fun e => G.w e-lam*G.b e) i-p (some i))
      (fun e => G.w e-lam*G.b e) T := by
  let g : E→K := fun e => G.w e-lam*G.b e
  change spoke G T+touching G g T-satPay p T = energy G.u G.v
    (fun i=>G.s i+G.incident g i-p (some i)) g T
  have hTouch : touching G g T = (∑ e,g e*(bit T (G.u e)+bit T (G.v e))) -
      ∑ e,g e*(bit T (G.u e)*bit T (G.v e)) := by
    unfold touching
    simp_rw [mul_sub,Finset.sum_sub_distrib]
  have hUnary : (∑ i,(G.s i+G.incident g i-p (some i))*bit T i) =
      spoke G T+(∑ e,g e*(bit T (G.u e)+bit T (G.v e)))-satPay p T := by
    simp_rw [sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    rw [G.incident_sum]
    rfl
  rw [hTouch]
  unfold energy
  rw [hUnary]
  ring

section Connected

variable {L : Type*} [DecidableEq L] [Fintype L]

theorem actual_out_has_part (p : Option V → K) (S : Finset V) (lab : V → L)
    (hc : ∀ e, G.u e∈S → G.v e∈S → lab (G.u e)≠lab (G.v e) → G.w e≤0)
    (hbad : satPay p S < inside G G.w S) :
    ∃ j : L, satPay p (part S lab j) < inside G G.w (part S lab j) := by
  have he : energy G.u G.v (fun i=>p (some i)) G.w S < 0 := sub_neg.mpr hbad
  obtain ⟨j,hj⟩ := RoundThree.ConnectedEnergy.negative_has_part G.u G.v (fun i=>p (some i)) G.w S lab hc he
  exact ⟨j,sub_neg.mp hj⟩

theorem actual_in_has_part (lam : K) (hl : 0≤lam) (hb : ∀ e,0≤G.b e)
    (p : Option V → K) (S : Finset V) (lab : V → L)
    (hc : ∀ e, G.u e∈S → G.v e∈S → lab (G.u e)≠lab (G.v e) → G.w e≤0)
    (hbad : spoke G S+touching G (fun e=>G.w e-lam*G.b e) S < satPay p S) :
    ∃ j : L, spoke G (part S lab j)+touching G (fun e=>G.w e-lam*G.b e) (part S lab j) < satPay p (part S lab j) := by
  have he := sub_neg.mpr hbad
  rw [upper_eq_energy] at he
  have hg : ∀ e, G.u e∈S → G.v e∈S → lab (G.u e)≠lab (G.v e) → G.w e-lam*G.b e≤0 := by
    intro e hu hv hne
    exact sub_nonpos.mpr ((hc e hu hv hne).trans (mul_nonneg hl (hb e)))
  obtain ⟨j,hj⟩ := RoundThree.ConnectedEnergy.negative_has_part G.u G.v
    (fun i=>G.s i+G.incident (fun e=>G.w e-lam*G.b e) i-p (some i))
    (fun e=>G.w e-lam*G.b e) S lab hg he
  rw [← upper_eq_energy] at hj
  exact ⟨j,sub_neg.mp hj⟩

end Connected

def degreeMass (g : E → K) (T : Finset V) : K := ∑ e,g e*(bit T (G.u e)+bit T (G.v e))

omit [Fintype V] in
theorem touching_le_degree (g : E → K) (hg : ∀ e,0≤g e) (T : Finset V) :
    touching G g T ≤ degreeMass G g T := by
  unfold touching degreeMass
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (hg e)
  apply sub_le_self
  exact mul_nonneg (bit_nonneg _ _) (bit_nonneg _ _)

omit [Fintype V] in
theorem degree_le_twice_touching (g : E → K) (hg : ∀ e,0≤g e) (T : Finset V) :
    degreeMass G g T ≤ 2*touching G g T := by
  unfold touching degreeMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  by_cases hu : G.u e∈T <;> by_cases hv : G.v e∈T <;>
    simp [bit,hu,hv] <;> linarith only [hg e]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cut_eq_touch_sub_inside (T : Finset V) :
    G.baseCut T = spoke G T+touching G G.w T-inside G G.w T := by
  unfold Anchored.baseCut spoke touching inside
  rw [add_sub_assoc,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem any_core_cut_ceiling (lam : K) (p : Option V → K) (hc : inCore (G.gameWorth lam) p) (T : Finset V) :
    lam*touching G G.b T ≤ G.baseCut T := by
  have h := (inCore_iff_oriented G lam p hc.1).mp hc
  have h1 := h.1 T
  have h2 := h.2 T
  rw [touching_linear] at h2
  rw [cut_eq_touch_sub_inside]
  linarith only [h1,h2]

theorem modular_split_inCore (lam : K) (hl : 0≤lam) (hb : ∀ e,0≤G.b e)
    (x y : E→K) (hxy : ∀ e,x e+y e=G.w e) (hx : ∀e,0≤x e) (hy : ∀e,0≤y e)
    (h : ∀ T,lam*degreeMass G G.b T≤spoke G T+cutSplit G x y T) :
    inCore (G.gameWorth lam) (splitPay G lam x y) := by
  apply (split_inCore_iff_directed G lam x y hxy hx hy).mpr
  intro T
  exact (mul_le_mul_of_nonneg_left (touching_le_degree G G.b hb T) hl).trans (h T)

/-- A strict violation of the doubled modular cut bound itself rules
out every possible allocation, not just the fixed Shapley payoff. -/
theorem modular_cut_no_core (lam : K) (hl : 0≤lam) (hb : ∀ e,0≤G.b e) (T : Finset V)
    (hbad : 2*G.baseCut T < lam*degreeMass G G.b T) : ¬ ∃ p, inCore (G.gameWorth lam) p := by
  rintro ⟨p,hc⟩
  have h1 := any_core_cut_ceiling G lam p hc T
  have h2 := mul_le_mul_of_nonneg_left (degree_le_twice_touching G G.b hb T) hl
  nlinarith only [hbad,h1,h2]

#print axioms upper_eq_energy
#print axioms actual_out_has_part
#print axioms actual_in_has_part
#print axioms any_core_cut_ceiling
#print axioms modular_split_inCore
#print axioms modular_cut_no_core

end ShapleySigned.RoundThree.GeneralCore
