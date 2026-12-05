import RoundThree.CutTransfer
import RoundFour.UniformGap
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

/-! A finite, attained actual threshold without a relaxation/sign-switching
assumption, and a machine-checked YES/NO numerical gap from the explicit
aggregate inequalities of the Cartesian construction.  No hardness statement
and no product-variance premise is silently imported as an axiom. -/

open scoped BigOperators

namespace ShapleySigned.RoundFour.ActualGap

variable {V E K : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (G : Anchored V E K)

def demand (q : Bool × Finset V) : K :=
  if q.1 then G.inDemand q.2 else G.outDemand q.2

def energyAt (z : K) (q : Bool × Finset V) : K :=
  if q.1 then G.F1 z q.2 else G.F0 z q.2

def ratio (q : Bool × Finset V) : K := (G.baseCut q.2 / 2) / (demand G q / 3)

def coalition (q : Bool × Finset V) : Finset (Option V) :=
  if q.1 then Anchored.inCoal q.2 else Anchored.outCoal q.2

omit [Fintype V] in
theorem demand_nonneg (hb : ∀ e, 0 ≤ G.b e) (q : Bool × Finset V) :
    0 ≤ demand G q := by
  rcases q with ⟨b,S⟩
  cases b
  · simpa [demand] using G.outDemand_nonneg hb S
  · simpa [demand] using G.inDemand_nonneg hb S

theorem energy_formula (z : K) (q : Bool × Finset V) :
    energyAt G z q = G.baseCut q.2 / 2 - z * (demand G q / 3) := by
  rcases q with ⟨b,S⟩
  cases b
  · simpa [energyAt,demand] using G.F0_formula z S
  · simpa [energyAt,demand] using G.F1_formula z S

theorem energy_coalition (z : K) (q : Bool × Finset V) :
    G.slack z (coalition q) = energyAt G z q := by
  rcases q with ⟨b,S⟩
  cases b
  · simpa [energyAt,coalition] using G.slack_out z S
  · simpa [energyAt,coalition] using G.slack_in z S

theorem stable_iff_oriented (z : K) :
    G.stable z ↔ ∀ q : Bool × Finset V, 0 ≤ energyAt G z q := by
  rw [G.stable_iff_energies]
  constructor
  · intro h q
    rcases q with ⟨b,S⟩
    cases b
    · simpa [energyAt] using h.1 S
    · simpa [energyAt] using h.2 S
  · intro h
    exact ⟨fun S => by simpa [energyAt] using h (false,S),
      fun S => by simpa [energyAt] using h (true,S)⟩

theorem energy_ratio_iff {z : K} {q : Bool × Finset V} (hd : 0 < demand G q) :
    0 ≤ energyAt G z q ↔ z ≤ ratio G q := by
  rw [energy_formula]
  change 0 ≤ G.baseCut q.2 / 2 - z * (demand G q / 3) ↔
    z ≤ (G.baseCut q.2 / 2) / (demand G q / 3)
  rw [le_div_iff₀ (div_pos hd (by norm_num : (0:K) < 3))]
  exact sub_nonneg

/-- All positive-loss-demand coalition orientations are minimized over a finite
set. Zero-demand orientations are covered by nonnegative base reward cuts. -/
theorem actual_threshold_attained (hb : ∀ e, 0 ≤ G.b e)
    (hbase : ∀ S, 0 ≤ G.baseCut S) (hpos : ∃ S, 0 < G.outDemand S) :
    ∃ t : K, 0 ≤ t ∧ (∀ z : K, G.stable z ↔ z ≤ t) ∧
      ∃ U : Finset (Option V), ∀ z : K, t < z →
        (∑ i ∈ U, G.gameShapley z i) < G.gameWorth z U := by
  classical
  let A : Finset (Bool × Finset V) := Finset.univ.filter (fun q => 0 < demand G q)
  have hA : A.Nonempty := by
    obtain ⟨S,hS⟩ := hpos
    refine ⟨(false,S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [demand] using hS
  obtain ⟨q0,h0,hmin⟩ := A.exists_min_image (ratio G) hA
  have hd0 : 0 < demand G q0 := (Finset.mem_filter.mp h0).2
  let t := ratio G q0
  have ht0 : 0 ≤ t := div_nonneg (div_nonneg (hbase q0.2) (by norm_num))
    (div_nonneg hd0.le (by norm_num))
  refine ⟨t,ht0,?_,coalition q0,?_⟩
  · intro z
    rw [stable_iff_oriented]
    constructor
    · intro h
      exact (energy_ratio_iff G hd0).mp (h q0)
    · intro hz q
      by_cases hd : 0 < demand G q
      · have hqA : q ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩
        exact (energy_ratio_iff G hd).mpr (hz.trans (hmin q hqA))
      · have heq : demand G q = 0 := le_antisymm (le_of_not_gt hd) (demand_nonneg G hb q)
        rw [energy_formula,heq,zero_div,mul_zero,sub_zero]
        exact div_nonneg (hbase q.2) (by norm_num)
  · intro z hz
    apply sub_neg.mp
    change G.slack z (coalition q0) < 0
    rw [energy_coalition]
    exact lt_of_not_ge (fun h => (not_le_of_gt hz) ((energy_ratio_iff G hd0).mp h))

/-- NO-side common-anchor condition. Actual Shapley stability has precisely
the stated baseline, with an actual permanent blocker at larger prices. -/
theorem no_actual_baseline (hb : ∀ e, 0 ≤ G.b e) {M : K} (hM : 0 ≤ M)
    (hbase : ∀ S, M * G.outDemand S + M * G.penaltyCut S ≤ G.baseCut S)
    (hfull : G.baseCut Finset.univ = M * G.outDemand Finset.univ)
    (hd : 0 < G.outDemand Finset.univ) :
    (∀ z : K, G.stable z ↔ z ≤ baseline M) ∧
      (∀ z : K, baseline M < z →
        (∑ i ∈ Anchored.outCoal (Finset.univ : Finset V), G.gameShapley z i) <
          G.gameWorth z (Anchored.outCoal Finset.univ)) := by
  have hstable : G.stable (baseline M) := G.cut_domination_stable hb hM hbase
  have htight : G.F0 (baseline M) Finset.univ = 0 := by
    rw [G.F0_formula,hfull]
    unfold baseline
    ring
  have hbad z (hz : baseline M < z) := G.tight_out_blocks (baseline M) z _ hz htight hd
  refine ⟨?_,hbad⟩
  intro z
  constructor
  · intro hz
    by_contra hn
    exact (not_lt_of_ge (hz.2 _)) (hbad z (lt_of_not_ge hn))
  · intro hz
    exact G.stable_of_le hb hz hstable

/-- YES-side gap: at the baseline divided by the requested factor, an
explicit coalition already strictly blocks. Equivalently every feasible
actual price is below that value. -/
theorem yes_actual_gap (hb : ∀ e, 0 ≤ G.b e) {M a k r s W : K}
    (hM : 0 < M) (hr : 0 < r) (S : Finset V)
    (hd : 0 < G.outDemand S)
    (he : (1-s) * G.outDemand S ≤ G.penaltyCut S)
    (hW : W ≤ k*a*G.outDemand S)
    (hbase : G.baseCut S = M*G.outDemand S + W)
    (hgap : r*(M+k*a) < (M/2)*(4-3*s)) :
    G.slack (baseline M/r) (Anchored.inCoal S) < 0 ∧
      ∀ z : K, G.stable z → r*z < baseline M := by
  have hp := G.penaltyCut_nonneg hb S
  have hden : 0 < G.outDemand S + 3*G.penaltyCut S := by linarith
  have hineq := tensor_yes_strict_gap hM hr hd hden he hW hgap
  have hprice : 3*(M*G.outDemand S+W)/(G.outDemand S+3*G.penaltyCut S) < baseline M/r := by
    apply (lt_div_iff₀ hr).2
    rwa [mul_comm]
  have hmul := (div_lt_iff₀ hden).1 hprice
  have hi : G.inDemand S = (G.outDemand S+3*G.penaltyCut S)/2 := by
    linarith only [G.twice_inDemand_eq_out_plus_cut S]
  have hblock : G.slack (baseline M/r) (Anchored.inCoal S) < 0 := by
    rw [G.slack_in,G.F1_formula,hbase,hi]
    nlinarith only [hmul]
  refine ⟨hblock,?_⟩
  intro z hz
  have hz' : z < baseline M/r := by
    by_contra hn
    have hs := G.stable_of_le hb (le_of_not_gt hn) hz
    have hc := hs.2 (Anchored.inCoal S)
    exact (not_lt_of_ge (sub_nonneg.mpr hc)) hblock
  simpa only [mul_comm r z] using (lt_div_iff₀ hr).1 hz'

omit [IsStrictOrderedRing K] in
/-- This is the numerical-estimator interface, not a witness-oracle
assumption. It compares a one-sided estimate of the actual finite threshold. -/
theorem estimator_gap {M r t v : K}
    (ht : ∀ z : K, G.stable z ↔ z ≤ t) (hv0 : t ≤ v) (hv1 : v ≤ r*t) :
    (G.stable (baseline M) → baseline M ≤ v) ∧
    ((∀ z : K, G.stable z → r*z < baseline M) → v < baseline M) := by
  refine ⟨?_,?_⟩
  · intro h
    exact ((ht _).mp h).trans hv0
  · intro h
    exact hv1.trans_lt (h t ((ht t).mpr le_rfl))

#print axioms actual_threshold_attained
#print axioms no_actual_baseline
#print axioms yes_actual_gap
#print axioms estimator_gap

end ShapleySigned.RoundFour.ActualGap
