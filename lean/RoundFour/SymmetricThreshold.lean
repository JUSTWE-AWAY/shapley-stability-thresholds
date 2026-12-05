import RoundFour.DoubleCut
import RoundFour.Bounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max

/-! The closed-form symmetric matching theorem stated for the actual finite
anchored Shapley-core predicate. The finite minimum is attained, not an axiom. -/

open scoped BigOperators

namespace ShapleySigned.RoundFour.SignedGraph

variable {V E K : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (H : SignedGraph V E K)

theorem attained_beta [Nonempty V] (hp : ∀ i, 0 < H.p i) (hw : ∀ e, 0 ≤ H.w e) :
    ∃ B : K, 0 ≤ B ∧
      (∀ x : V → Option Bool, (∃ i, x i ≠ none) → B * H.labMass x ≤ H.labCost x) ∧
      (∃ x : V → Option Bool, (∃ i, x i ≠ none) ∧ H.labCost x = B * H.labMass x) := by
  classical
  let A : Finset (V → Option Bool) := Finset.univ.filter (fun x => ∃ i, x i ≠ none)
  have hA : A.Nonempty := by
    obtain ⟨i⟩ := (inferInstance : Nonempty V)
    refine ⟨fun _ => some true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨i, by simp⟩
  obtain ⟨x0,hx0,hmin⟩ := A.exists_min_image H.labRatio hA
  have h0 : ∃ i, x0 i ≠ none := (Finset.mem_filter.mp hx0).2
  let B := H.labRatio x0
  have hmp := H.labMass_pos hp x0 h0
  have hB : 0 ≤ B := div_nonneg (H.labCost_nonneg hw x0) hmp.le
  refine ⟨B,hB,?_,x0,h0,?_⟩
  · intro x hx
    have hm : x ∈ A := by simp [A,hx]
    have hh : B ≤ H.labRatio x := hmin x hm
    exact (le_div_iff₀ (H.labMass_pos hp x hx)).1 hh
  · symm
    exact (eq_div_iff hmp.ne').1 (show B = H.labCost x0 / H.labMass x0 from rfl)

theorem stable_at_lower (hp : ∀ i, 0 < H.p i) (hw : ∀ e, 0 ≤ H.w e)
    {M B : K} (hM : 0 < M) (_hB : 0 ≤ B)
    (hmin : ∀ x : V → Option Bool, (∃ i, x i ≠ none) → B*H.labMass x ≤ H.labCost x) :
    (H.liftGame M).stable (lower M B) := by
  let G := H.liftGame M
  have hb := H.lift_penalty_nonneg (fun i => (hp i).le) M
  have hd (S : Finset (V × Bool)) : 0 ≤ G.outDemand S := G.outDemand_nonneg hb S
  have he (S : Finset (V × Bool)) : 0 ≤ G.penaltyCut S := G.penaltyCut_nonneg hb S
  have hed (S : Finset (V × Bool)) : G.penaltyCut S ≤ G.outDemand S := G.penaltyCut_le_out hb S
  have hbase (S : Finset (V × Bool)) : G.baseCut S = M*G.outDemand S + H.supply S := by
    dsimp [G]
    rw [H.liftBase, H.liftDemand]
  have hs (S : Finset (V × Bool)) : B*G.penaltyCut S ≤ H.supply S := by
    have h := he S
    by_cases hpos : 0 < G.penaltyCut S
    · have hpos' : 0 < H.matchCut S := by simpa only [G, H.liftCut] using hpos
      have hl := hmin (labOf S) (H.matchCut_pos_has_lab S hpos')
      have hc := H.lab_projection_le hw S
      have heq : G.penaltyCut S = H.labMass (labOf S) := by
        dsimp [G]
        rw [H.liftCut, H.matchCut_labMass]
      rw [heq]
      exact hl.trans hc
    · have hz : G.penaltyCut S = 0 := le_antisymm (le_of_not_gt hpos) h
      rw [hz,mul_zero]
      exact H.supply_nonneg hw S
  apply (G.stable_iff_energies _).mpr
  constructor
  · intro S
    rw [G.F0_formula,hbase S]
    have hz : lower M B ≤ baseline M := min_le_left _ _
    unfold baseline at hz
    have hh := mul_le_mul_of_nonneg_right hz (G.outDemand_nonneg hb S)
    nlinarith only [hh,H.supply_nonneg hw S]
  · intro S
    rw [G.F1_formula,hbase S]
    have hi : G.inDemand S = (G.outDemand S + 3*G.penaltyCut S)/2 := by
      linarith only [G.twice_inDemand_eq_out_plus_cut S]
    rw [hi]
    unfold lower baseline
    by_cases hBM : B ≤ M
    · rw [min_eq_right (by linarith only [hBM])]
      have hh := mul_nonneg (show 0 ≤ 3*M-B by linarith only [hM,hBM])
        (sub_nonneg.mpr (hed S))
      nlinarith only [hh,hs S]
    · have hMB : M ≤ B := le_of_not_ge hBM
      rw [min_eq_left (by linarith only [hMB])]
      have hh := mul_nonneg hM.le (sub_nonneg.mpr (hed S))
      have hh2 := mul_nonneg (sub_nonneg.mpr hMB) (he S)
      nlinarith only [hh,hh2,hs S]

theorem symmetric_threshold_of_beta [Nonempty V] (hp : ∀ i, 0 < H.p i)
    (hw : ∀ e, 0 ≤ H.w e) {M B : K} (hM : 0 < M) (hB : 0 ≤ B)
    (hmin : ∀ x : V → Option Bool, (∃ i, x i ≠ none) → B*H.labMass x ≤ H.labCost x)
    (hatt : ∃ x : V → Option Bool, (∃ i, x i ≠ none) ∧ H.labCost x = B*H.labMass x) :
    (∀ z : K, (H.liftGame M).stable z ↔ z ≤ lower M B) ∧
    (∃ U : Finset (Option (V × Bool)), ∀ z : K, lower M B < z →
      (∑ i ∈ U, (H.liftGame M).gameShapley z i) < (H.liftGame M).gameWorth z U) := by
  let G := H.liftGame M
  have hb := H.lift_penalty_nonneg (fun i => (hp i).le) M
  have hstable := H.stable_at_lower hp hw hM hB hmin
  have hblock : ∃ U : Finset (Option (V × Bool)), ∀ z : K, lower M B < z →
      (∑ i ∈ U, G.gameShapley z i) < G.gameWorth z U := by
    by_cases hBM : B ≤ M
    · obtain ⟨x,hx,hcost⟩ := hatt
      let S := encodeLab x
      have hd : G.outDemand S = H.labMass x := by
        dsimp [G,S]
        rw [H.liftDemand,H.encode_mass]
      have he : G.penaltyCut S = H.labMass x := by
        dsimp [G,S]
        rw [H.liftCut,H.encode_matchCut]
      have hi : G.inDemand S = 2*H.labMass x := by
        linarith only [G.twice_inDemand_eq_out_plus_cut S,hd,he]
      have hbase : G.baseCut S = M*H.labMass x + H.labCost x := by
        dsimp [G,S]
        rw [H.liftBase,H.encode_mass,H.encode_supply]
      have htight : G.F1 (lower M B) S = 0 := by
        rw [G.F1_formula,hbase,hi,hcost]
        unfold lower baseline
        rw [min_eq_right (by linarith only [hBM])]
        ring
      have hp0 : 0 < G.outDemand S := by rw [hd]; exact H.labMass_pos hp x hx
      exact ⟨Anchored.inCoal S, fun z hz => G.tight_in_blocks _ z S hb hz htight hp0⟩
    · let S : Finset (V × Bool) := Finset.univ
      have hd : 0 < H.mass S := H.full_mass hp
      have hout : G.outDemand S = H.mass S := H.liftDemand M S
      have hbase : G.baseCut S = M*H.mass S := by
        dsimp [G,S]
        rw [H.liftBase,H.full_supply,add_zero]
      have htight : G.F0 (lower M B) S = 0 := by
        rw [G.F0_formula,hbase,hout]
        unfold lower baseline
        rw [min_eq_left (by linarith only [le_of_not_ge hBM])]
        ring
      exact ⟨Anchored.outCoal S,fun z hz => G.tight_out_blocks _ z S hz htight (by rwa [hout])⟩
  obtain ⟨U,hU⟩ := hblock
  refine ⟨?_,U,hU⟩
  intro z
  constructor
  · intro hz
    by_contra hn
    exact (not_lt_of_ge (hz.2 U)) (hU z (lt_of_not_ge hn))
  · intro hz
    exact G.stable_of_le hb hz hstable

/-- Existence form of the exact signed-bipartiteness/Shapley-price theorem.
Both the ratio minimizer and the true game's persistent blocker are obtained. -/
theorem symmetric_threshold [Nonempty V] (hp : ∀ i, 0 < H.p i)
    (hw : ∀ e, 0 ≤ H.w e) {M : K} (hM : 0 < M) :
    ∃ B : K, 0 ≤ B ∧
      (∀ x : V → Option Bool, (∃ i, x i ≠ none) → B*H.labMass x ≤ H.labCost x) ∧
      (∃ x : V → Option Bool, (∃ i, x i ≠ none) ∧ H.labCost x = B*H.labMass x) ∧
      (∀ z : K, (H.liftGame M).stable z ↔ z ≤ lower M B) ∧
      (∃ U : Finset (Option (V × Bool)), ∀ z : K, lower M B < z →
        (∑ i ∈ U, (H.liftGame M).gameShapley z i) < (H.liftGame M).gameWorth z U) := by
  obtain ⟨B,hB,hmin,hatt⟩ := H.attained_beta hp hw
  obtain ⟨ht,hU⟩ := H.symmetric_threshold_of_beta hp hw hM hB hmin hatt
  exact ⟨B,hB,hmin,hatt,ht,hU⟩

theorem low_price_decode (hp : ∀ i, 0 < H.p i) (hw : ∀ e, 0 ≤ H.w e)
    {M : K} (hM : 0 < M) (S : Finset (V × Bool))
    (hbad : (H.liftGame M).slack (baseline M) (Anchored.inCoal S) < 0) :
    (∃ i, labOf S i ≠ none) ∧ H.labRatio (labOf S) < M := by
  let G := H.liftGame M
  have hb := H.lift_penalty_nonneg (fun i => (hp i).le) M
  have hbase : M*G.outDemand S+H.supply S ≤ G.baseCut S := by
    dsimp [G]
    rw [H.liftBase,H.liftDemand]
  have hh := G.low_scale_blocker_charging hb hM.le S hbase hbad
  change H.supply S < M * (H.liftGame M).penaltyCut S at hh
  rw [H.liftCut] at hh
  have hc : 0 < H.matchCut S := by
    by_contra hn
    have hle := mul_nonpos_of_nonneg_of_nonpos hM.le (le_of_not_gt hn)
    linarith only [hle,hh,H.supply_nonneg hw S]
  have hx := H.matchCut_pos_has_lab S hc
  refine ⟨hx,?_⟩
  have hcost := (H.lab_projection_le hw S).trans_lt hh
  rw [H.matchCut_labMass] at hcost
  exact (div_lt_iff₀ (H.labMass_pos hp _ hx)).2 hcost

theorem any_low_blocker_decode (hp : ∀ i, 0 < H.p i) (hw : ∀ e, 0 ≤ H.w e)
    {M : K} (hM : 0 < M) (U : Finset (Option (V × Bool)))
    (hbad : (H.liftGame M).slack (baseline M) U < 0) :
    ∃ S : Finset (V × Bool), U = Anchored.inCoal S ∧
      (∃ i, labOf S i ≠ none) ∧ H.labRatio (labOf S) < M := by
  let G := H.liftGame M
  rcases Anchored.coalition_cases U with ⟨S,hS⟩ | ⟨S,hS⟩
  · rw [hS,G.slack_out] at hbad
    have hbase : M*G.outDemand S ≤ G.baseCut S := by
      dsimp [G]
      rw [H.liftBase,H.liftDemand]
      linarith only [H.supply_nonneg hw S]
    exact False.elim ((not_lt_of_ge (G.out_safe_at_three_halves M S hbase)) hbad)
  · exact ⟨S,hS,H.low_price_decode hp hw hM S (by rwa [← hS])⟩

#print axioms attained_beta
#print axioms stable_at_lower
#print axioms symmetric_threshold_of_beta
#print axioms symmetric_threshold
#print axioms low_price_decode
#print axioms any_low_blocker_decode

end ShapleySigned.RoundFour.SignedGraph
