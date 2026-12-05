import RoundTwo.Residual
import RoundTwo.FrozenFiniteThreshold

/-! Necessity at a true threshold uses the previously proved attained
finite ratio theorem, not a guessed optimizer. The residual recognizer
therefore proves both exactness and strict-gap certificates. -/

open scoped BigOperators
open ShapleySigned
open ShapleySigned.RoundTwo.Residual

namespace ShapleySigned.RoundTwo.ThresholdBoundary

set_option linter.unusedSectionVars false

variable {V E K : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (G : Anchored V E K)

private theorem triple_exposure_out (S : Finset V) :
    exposure G.triples G.b (Anchored.outCoal S) = G.outDemand S := by
  unfold exposure Anchored.outDemand Anchored.triples
  apply Finset.sum_congr rfl
  intro e _
  rw [triple_count_formula _ _ _ (by simp) (by simp) (by simpa using G.distinct e)]
  simp only [Anchored.bit_out_none, Anchored.bit_out_some]
  ring

private theorem triple_exposure_in (S : Finset V) :
    exposure G.triples G.b (Anchored.inCoal S) = G.inDemand S := by
  unfold exposure Anchored.inDemand Anchored.triples
  apply Finset.sum_congr rfl
  intro e _
  rw [triple_count_formula _ _ _ (by simp) (by simp) (by simpa using G.distinct e)]
  simp only [Anchored.bit_in_none, Anchored.bit_in_some]
  ring

theorem inDemand_le_double (hb : ∀ e, 0 ≤ G.b e) (S : Finset V) :
    G.inDemand S ≤ 2*G.outDemand S := by
  unfold Anchored.inDemand Anchored.outDemand
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have he := hb e
  by_cases hu : G.u e ∈ S <;> by_cases hv : G.v e ∈ S <;>
    simp [bit,hu,hv] <;> linarith

/-- At the actual finite threshold, one of the oriented actual energies
has a zero witness with strictly positive penalty demand. -/
theorem actual_threshold_attains_tight (hs : ∀ i, 0 ≤ G.s i) (hw : ∀ e, 0 ≤ G.w e)
    (hb : ∀ e, 0 ≤ G.b e) (hpos : ∃ e, 0 < G.b e) :
    ∃ t : K, 0 ≤ t ∧
      (∀ z : K, inCore (G.gameWorth z) (randomShapley (G.gameWorth z)) ↔ z ≤ t) ∧
      ((∃ S, G.F0 t S = 0 ∧ 0 < G.outDemand S) ∨
       (∃ S, G.F1 t S = 0 ∧ 0 < G.outDemand S)) := by
  have hw' : ∀ e, 0 ≤ G.pairWeight e := by
    intro e
    cases e with
    | inl i => exact hs i
    | inr e => exact hw e
  obtain ⟨t,U,ht,hq,hfrac,_,hcore,_⟩ := FiniteThreshold.exact_finite_threshold
    G.pairs G.triples G.pairWeight G.b G.pairs_card G.triples_card hw' hb hpos
  have hden : (2 * exposure G.triples G.b U : K) ≠ 0 :=
    (mul_pos (by norm_num) hq).ne'
  have hm := (eq_div_iff hden).mp hfrac
  have hslack : G.slack t U = 0 := by
    unfold Anchored.slack Anchored.gameShapley Anchored.gameWorth
    rw [signed_slack G.pairs G.triples G.pairWeight G.b t G.pairs_card G.triples_card U]
    linear_combination -(1/6 : K) * hm
  refine ⟨t,ht,hcore,?_⟩
  rcases Anchored.coalition_cases U with ⟨S,rfl⟩ | ⟨S,rfl⟩
  · left
    exact ⟨S,(G.slack_out t S).symm.trans hslack,by simpa [triple_exposure_out G S] using hq⟩
  · right
    have hi : 0 < G.inDemand S := by simpa [triple_exposure_in G S] using hq
    have hd := inDemand_le_double G hb S
    exact ⟨S,(G.slack_in t S).symm.trans hslack,by linarith⟩

variable (t : K)
variable (f0 : CutFlow G.u G.v (G.unary0 t) G.w)
variable (fR : CutFlow G.u G.v (G.unary1 t) (posPart (G.gamma t)))

/-- Full two-sided theorem: at a feasible two-cut candidate and with at
least one genuine penalty, the true standard-Shapley threshold equals
the candidate iff one of the principal residual closures passes. -/
theorem exact_threshold_iff_principal (hs : ∀ i, 0 ≤ G.s i) (hw : ∀ e, 0 ≤ G.w e)
    (hb : ∀ e, 0 ≤ G.b e) (hpos : ∃ e, 0 < G.b e)
    (hv0 : cutOffset G.u (G.unary0 t) G.w ≤ f0.value)
    (hvR : cutOffset G.u (G.unary1 t) (posPart (G.gamma t)) ≤ fR.value) :
    (∀ z : K, inCore (G.gameWorth z) (randomShapley (G.gameWorth z)) ↔ z ≤ t) ↔
      PrincipalOut G t f0 ∨ PrincipalIn G t fR := by
  constructor
  · intro h
    obtain ⟨t',_,hstar,htight⟩ := actual_threshold_attains_tight G hs hw hb hpos
    have h1 : t ≤ t' := (hstar t).mp ((h t).mpr le_rfl)
    have h2 : t' ≤ t := (h t').mp ((hstar t').mpr le_rfl)
    have he : t' = t := le_antisymm h2 h1
    subst t'
    exact (actual_tight_iff_principal G t f0 fR hb hv0 hvR).mp htight
  · intro h
    obtain ⟨_,hcore,_⟩ := exact_threshold_of_principal G t f0 fR hb hv0 hvR h
    exact hcore

/-- Failure of both residual tests certifies a genuine strict gap: a
larger parameter is still actually Shapley-stable. -/
theorem strict_gap_of_no_principal (hs : ∀ i, 0 ≤ G.s i) (hw : ∀ e, 0 ≤ G.w e)
    (hb : ∀ e, 0 ≤ G.b e) (hpos : ∃ e, 0 < G.b e)
    (hv0 : cutOffset G.u (G.unary0 t) G.w ≤ f0.value)
    (hvR : cutOffset G.u (G.unary1 t) (posPart (G.gamma t)) ≤ fR.value)
    (hno : ¬ (PrincipalOut G t f0 ∨ PrincipalIn G t fR)) :
    ∃ z : K, t < z ∧ inCore (G.gameWorth z) (randomShapley (G.gameWorth z)) := by
  obtain ⟨t',_,hstar,htight⟩ := actual_threshold_attains_tight G hs hw hb hpos
  have hstable := G.relaxed_suffices t (f0.certifies_nonnegative hv0) (fR.certifies_nonnegative hvR)
  have hcore : inCore (G.gameWorth t) (randomShapley (G.gameWorth t)) := by
    rw [← G.gameShapley_eq_random]
    exact hstable
  have hle : t ≤ t' := (hstar t).mp hcore
  have hne : t ≠ t' := by
    intro he
    have hbad : (∀ z : K, inCore (G.gameWorth z) (randomShapley (G.gameWorth z)) ↔ z ≤ t) := by
      simpa [he] using hstar
    exact hno ((exact_threshold_iff_principal G t f0 fR hs hw hb hpos hv0 hvR).mp hbad)
  exact ⟨t',lt_of_le_of_ne hle hne,(hstar t').mpr le_rfl⟩

/-- The explicit anchor-out closure itself is the persistent blocker. -/
theorem principal_out_blocks (hb : ∀ e, 0 ≤ G.b e)
    (hv0 : cutOffset G.u (G.unary0 t) G.w ≤ f0.value) (i : V)
    (hD : Exposed G i) (ha : AvoidSink f0 (closure f0 i)) (z : K) (hz : t < z) :
    (∑ j ∈ Anchored.outCoal (closure f0 i), randomShapley (G.gameWorth z) j) <
      G.gameWorth z (Anchored.outCoal (closure f0 i)) := by
  have hF : G.F0 t (closure f0 i) = 0 :=
    (tight_iff_closed f0 hv0 _).mpr ⟨closure_closed f0 i,ha⟩
  have hd := (positive_demand_iff G hb _).mpr ⟨i,self_mem_closure f0 i,hD⟩
  rw [← G.gameShapley_eq_random]
  exact G.tight_out_blocks t z _ hz hF hd

/-- The explicit anchor-in complement of the closure is the persistent blocker. -/
theorem principal_in_blocks (hb : ∀ e, 0 ≤ G.b e)
    (hvR : cutOffset G.u (G.unary1 t) (posPart (G.gamma t)) ≤ fR.value) (i : V)
    (hD : Exposed G i) (ha : AvoidSink fR (closure fR i))
    (hn : NoNegative G t (closure fR i)) (z : K) (hz : t < z) :
    (∑ j ∈ Anchored.inCoal (closure fR i), randomShapley (G.gameWorth z) j) <
      G.gameWorth z (Anchored.inCoal (closure fR i)) := by
  have hR : G.R t (closure fR i) = 0 :=
    (tight_iff_closed fR hvR _).mpr ⟨closure_closed fR i,ha⟩
  have hF := (F1_tight_iff G t _ hR.ge).mpr ⟨hR,hn⟩
  have hd := (positive_demand_iff G hb _).mpr ⟨i,self_mem_closure fR i,hD⟩
  rw [← G.gameShapley_eq_random]
  exact G.tight_in_blocks t z _ hb hz hF hd

#print axioms actual_threshold_attains_tight
#print axioms exact_threshold_iff_principal
#print axioms strict_gap_of_no_principal
#print axioms principal_out_blocks
#print axioms principal_in_blocks

end ShapleySigned.RoundTwo.ThresholdBoundary
