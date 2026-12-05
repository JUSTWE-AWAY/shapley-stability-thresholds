import RoundThree.StarGame
import RoundThree.BalancedCertificate

/-! Core existence (not fixed Shapley) for the actual reward-star game.
Theorem `core_exists_iff_Q` has only the model's supplied finite data,
nonnegative weights and scale as hypotheses. -/

open scoped BigOperators

namespace ShapleySigned.RoundThree.StarGame
open StarConstraints

variable {V E K : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Star
variable (G : Star V E K)

theorem payoff_inCore_iff (lam pa pc : K) (x : V → K) :
    inCore (G.value lam) (payoff pa pc x) ↔
      pa+pc+(∑ i,x i)=G.value lam Finset.univ ∧ payoffFeasible G.s G.w G.sc lam G.touch x pc := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · simpa only [payoff_grand] using h.1
    · have hup (cf : Bool) (U : Finset V) :
          (∑ j ∈ coalition false cf U, payoff pa pc x j) ≤
             G.value lam Finset.univ-G.value lam (coalition true (!cf) Uᶜ) := by
        have hC := h.2 ((coalition false cf U)ᶜ)
        have hs := Finset.sum_add_sum_compl (coalition false cf U) (payoff pa pc x)
        rw [h.1, coalition_compl] at hs
        rw [coalition_compl] at hC
        change G.value lam (coalition true (!cf) Uᶜ) ≤ _ at hC
        linarith only [hC,hs]
      intro U
      have h0 := h.2 (coalition false false U)
      have h1 := h.2 (coalition false true U)
      have hu0 := hup false U
      have hu1 := hup true U
      rw [G.value_coalition,payoff_coalition] at h0 h1
      rw [payoff_coalition,G.remaining_value] at hu0 hu1
      simp at h0 h1 hu0 hu1
      exact ⟨⟨h0,hu0⟩,⟨h1,hu1⟩⟩
  · rintro ⟨he,hf⟩
    have heff : (∑ j : Player V, payoff pa pc x j)=G.value lam Finset.univ := by
      rw [payoff_grand]; exact he
    have hlower (cf : Bool) (U : Finset V) : G.value lam (coalition false cf U) ≤
        ∑ j ∈ coalition false cf U, payoff pa pc x j := by
      cases cf
      · simpa [G.value_coalition,payoff_coalition] using (hf U).1.1
      · simpa [G.value_coalition,payoff_coalition] using (hf U).2.1
    have hupper (cf : Bool) (U : Finset V) :
        (∑ j ∈ coalition false cf U, payoff pa pc x j) ≤
          G.value lam Finset.univ-G.value lam ((coalition false cf U)ᶜ) := by
      rw [coalition_compl]
      change (∑ j ∈ coalition false cf U, payoff pa pc x j) ≤
        G.value lam Finset.univ-G.value lam (coalition true (!cf) Uᶜ)
      rw [payoff_coalition,G.remaining_value]
      cases cf
      · simpa using (hf U).1.2
      · simpa using (hf U).2.2
    refine ⟨heff,?_⟩
    intro S
    obtain ⟨af,cf,U,rfl⟩ := coalition_cases S
    cases af
    · exact hlower cf U
    · have hcomp : (coalition false (!cf) Uᶜ)ᶜ=coalition true cf U := by
        rw [coalition_compl]
        cases cf <;> simp
      have hu := hupper (!cf) Uᶜ
      have hs := Finset.sum_add_sum_compl (coalition false (!cf) Uᶜ) (payoff pa pc x)
      rw [hcomp] at hu
      rw [heff,hcomp] at hs
      linarith only [hu,hs]

def canonicalAnchor (lam : K) : K := G.sc+(∑ i,G.s i)-lam*G.totalPenalty

def canonicalPayoff (lam : K) : Player V → K :=
  payoff (G.canonicalAnchor lam) (centerCanonical G.s G.w G.degree lam) (leafCanonical G.s G.w G.degree lam)

theorem canonical_inCore_of_criterion (lam : K) (hw : ∀ i, 0 ≤ G.w i) (hb : ∀ e, 0 ≤ G.b e)
    (hl : 0 ≤ lam) (hc : criterion G.s G.w G.degree G.sc lam G.touch) :
    inCore (G.value lam) (G.canonicalPayoff lam) := by
  unfold canonicalPayoff
  apply (G.payoff_inCore_iff _ _ _ _).mpr
  constructor
  · unfold canonicalAnchor centerCanonical
    rw [Finset.sum_sub_distrib,G.value_grand]
    ring
  · exact criterion_implies_canonical G.s G.w G.degree G.sc lam G.touch hw hl (G.touch_le_degree hb) hc

theorem core_exists_iff_criterion (lam : K) (hw : ∀ i, 0 ≤ G.w i) (hb : ∀ e, 0 ≤ G.b e)
    (hl : 0 ≤ lam) : (∃ p : Player V → K, inCore (G.value lam) p) ↔
      criterion G.s G.w G.degree G.sc lam G.touch := by
  constructor
  · rintro ⟨p,hp⟩
    let pa := p none
    let pc := p (some none)
    let x : V → K := fun i => p (some (some i))
    have hform : p=payoff pa pc x := by
      funext j
      rcases j with _ | j
      · rfl
      · rcases j with _ | i <;> rfl
    rw [hform] at hp
    exact feasible_implies_criterion G.s G.w G.degree G.sc lam G.touch G.touch_singleton x pc
      ((G.payoff_inCore_iff lam pa pc x).mp hp).2
  · intro h
    exact ⟨G.canonicalPayoff lam,G.canonical_inCore_of_criterion lam hw hb hl h⟩

def qObjective (lam : K) (U : Finset V) : K :=
  (∑ i ∈ U, (lam*G.degree i-G.s i+leafCanonical G.s G.w G.degree lam i))-lam*G.insidePenalty U

def qBound (lam : K) : K := G.sc + ∑ i, leafCanonical G.s G.w G.degree lam i

theorem criterion_iff_Q (lam : K) : criterion G.s G.w G.degree G.sc lam G.touch ↔
    (∀ i, 0 ≤ leafUpper G.s G.w G.degree lam i) ∧ ∀ U, G.qObjective lam U ≤ G.qBound lam := by
  unfold criterion
  constructor
  · rintro ⟨h0,hU⟩
    refine ⟨h0,?_⟩
    intro U
    have hp := hU U
    rw [G.touch_eq_degree_sub_inside] at hp
    have hs := Finset.sum_add_sum_compl U (leafCanonical G.s G.w G.degree lam)
    unfold qObjective qBound
    simp_rw [Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith only [hp,hs]
  · rintro ⟨h0,hU⟩
    refine ⟨h0,?_⟩
    intro U
    have hp := hU U
    unfold qObjective qBound at hp
    simp_rw [Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.mul_sum] at hp
    rw [G.touch_eq_degree_sub_inside]
    have hs := Finset.sum_add_sum_compl U (leafCanonical G.s G.w G.degree lam)
    linarith only [hp,hs]

/-- Exact iff for true core nonemptiness in the actual reward-star game. -/
theorem core_exists_iff_Q (lam : K) (hw : ∀ i, 0 ≤ G.w i) (hb : ∀ e, 0 ≤ G.b e)
    (hl : 0 ≤ lam) : (∃ p : Player V → K, inCore (G.value lam) p) ↔
      (∀ i, 0 ≤ leafUpper G.s G.w G.degree lam i) ∧ ∀ U, G.qObjective lam U ≤ G.qBound lam :=
  (G.core_exists_iff_criterion lam hw hb hl).trans (G.criterion_iff_Q lam)

#print axioms payoff_inCore_iff
#print axioms canonical_inCore_of_criterion
#print axioms core_exists_iff_criterion
#print axioms core_exists_iff_Q

end Star
end ShapleySigned.RoundThree.StarGame
