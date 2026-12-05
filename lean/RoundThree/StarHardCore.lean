import RoundThree.StarAnchored
import RoundThree.SoftIndependent

/-! The actual core (not just fixed Shapley) Independent Set reduction
on the reward-star model, at price one. Source graph complexity classes
and the preprocessing of isolated vertices are paper-level. -/

open scoped BigOperators

namespace ShapleySigned.RoundThree.StarGame
open StarConstraints
open SoftIndependent

variable {V E K : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def degreeOne (u v : E→V) (i : V) : K := outgoing u (fun _=>1) i+outgoing v (fun _=>1) i

def hardCoreStar (u v : E→V) (hne : ∀ e,u e≠v e) (δ θ : K) : Star V E K where
  u:=u
  v:=v
  distinct:=hne
  w:=fun _=>δ
  s:=fun i=>degreeOne u v i-δ
  sc:=θ
  b:=fun _=>1

theorem hard_core_no_core_iff_soft (u v : E→V) (hne : ∀ e,u e≠v e) (δ θ : K) (hδ : 0≤δ) :
    (¬ ∃ p : Player V→K, inCore ((hardCoreStar u v hne δ θ).anchoredModel.gameWorth 1) p) ↔
    ∃ T : Finset V, θ<Q u v (fun _=>δ) (fun _=>1) T := by
  let G := hardCoreStar u v hne δ θ
  change (¬ ∃ p : Player V→K, inCore (G.anchoredModel.gameWorth 1) p) ↔ _
  have hupper (i : V) : leafUpper G.s G.w G.degree 1 i=0 := by
    simp [leafUpper,G,hardCoreStar,Star.degree,degreeOne]
  have hx (i : V) : leafCanonical G.s G.w G.degree 1 i=0 := by
    unfold leafCanonical
    rw [hupper]
    exact min_eq_right hδ
  have hr (i : V) : 1*G.degree i-G.s i+leafCanonical G.s G.w G.degree 1 i=δ := by
    rw [hx]
    simp [G,hardCoreStar,Star.degree,degreeOne]
  have hQ (T : Finset V) : G.qObjective 1 T=Q u v (fun _=>δ) (fun _=>1) T := by
    unfold Star.qObjective Q
    simp_rw [hr]
    simp [Star.insidePenalty,G,hardCoreStar,conflict]
  have hB : G.qBound 1=θ := by
    unfold Star.qBound
    simp_rw [hx]
    simp [G,hardCoreStar]
  have hC := G.anchored_core_exists_iff_Q 1 (fun _=>hδ) (fun _=>zero_le_one) (by norm_num)
  rw [hC]
  constructor
  · intro h
    by_contra! hgood
    apply h
    exact ⟨fun i=>by rw [hupper],fun T=>by rw [hQ,hB]; exact hgood T⟩
  · rintro ⟨T,hT⟩ h
    have hgood := h.2 T
    rw [hQ,hB] at hgood
    exact (not_lt_of_ge hgood) hT

theorem hard_core_no_core_iff_independent (u v : E→V) (hne : ∀ e,u e≠v e) (δ θ : K)
    (hδ : 0≤δ) (hd1 : δ≤1) :
    (¬ ∃ p : Player V→K, inCore ((hardCoreStar u v hne δ θ).anchoredModel.gameWorth 1) p) ↔
    ∃ T : Finset V, independent u v T ∧ θ<(T.card:K)*δ :=
  (hard_core_no_core_iff_soft u v hne δ θ hδ).trans
    (uniform_soft_gt_iff_independent_card u v δ 1 θ zero_le_one hd1)

/-- Exact integer Independent Set decision in the literal anchored
unanimity game with unit losses and positive satellite spokes whenever
the supplied source minimum degree is positive. -/
theorem hard_core_no_core_iff_card (u v : E→V) (hne : ∀ e,u e≠v e) (k : ℕ) :
    (¬ ∃ p : Player V→K, inCore ((hardCoreStar u v hne (1/4:K) ((1/4:K)*((k:K)-1/2))).anchoredModel.gameWorth 1) p) ↔
    ∃ T : Finset V, independent u v T ∧ k≤T.card := by
  rw [hard_core_no_core_iff_independent u v hne _ _ (by norm_num) (by norm_num)]
  constructor
  · rintro ⟨T,hi,hT⟩
    refine ⟨T,hi,?_⟩
    by_contra! hlt
    have H : ((T.card:K)+1)≤(k:K) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    linarith only [H,hT]
  · rintro ⟨T,hi,hT⟩
    refine ⟨T,hi,?_⟩
    have H : (k:K)≤(T.card:K) := by exact_mod_cast hT
    linarith only [H]

#print axioms hard_core_no_core_iff_soft
#print axioms hard_core_no_core_iff_independent
#print axioms hard_core_no_core_iff_card

end ShapleySigned.RoundThree.StarGame
