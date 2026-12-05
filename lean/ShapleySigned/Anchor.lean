import ShapleySigned.Quadratic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Lattice.Lemmas

/-! Specialize the finite TU game to a shared anchor and identify the two
oriented slack functions as quadratic cut energies. -/

open scoped BigOperators

namespace ShapleySigned

variable {V E L K : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [DecidableEq L] [Fintype L]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `none` will be the anchor in `Option V`; endpoints are distinct.
Edge indices may be parallel, with all sums interpreting their weights additively. -/
structure Anchored (V E K : Type*) where
  u : E → V
  v : E → V
  distinct : ∀ e, u e ≠ v e
  s : V → K
  w : E → K
  b : E → K

namespace Anchored

variable (G : Anchored V E K)

def pairs : Sum V E → Finset (Option V)
  | .inl i => {none, some i}
  | .inr e => {some (G.u e), some (G.v e)}

def triples (e : E) : Finset (Option V) := {none, some (G.u e), some (G.v e)}

def pairWeight : Sum V E → K
  | .inl i => G.s i
  | .inr e => G.w e

def gameWorth (lam : K) : Finset (Option V) → K :=
  signedWorth G.pairs G.triples G.pairWeight G.b lam

def gameShapley (lam : K) : Option V → K :=
  signedShapley G.pairs G.triples G.pairWeight G.b lam

def slack (lam : K) (S : Finset (Option V)) : K :=
  (∑ i ∈ S, G.gameShapley lam i) - G.gameWorth lam S

def stable (lam : K) : Prop := inCore (G.gameWorth lam) (G.gameShapley lam)

def outFlag (S : Finset V) : Option V → Bool
  | none => false
  | some i => decide (i ∈ S)

def inFlag (S : Finset V) : Option V → Bool
  | none => true
  | some i => decide (i ∉ S)

def outCoal (S : Finset V) : Finset (Option V) := Finset.univ.filter fun o => outFlag S o = true

def inCoal (S : Finset V) : Finset (Option V) := Finset.univ.filter fun o => inFlag S o = true

@[simp] theorem none_not_mem_out (S : Finset V) : (none : Option V) ∉ outCoal S := by
  rw [outCoal, Finset.mem_filter]
  simp [outFlag]

@[simp] theorem some_mem_out (S : Finset V) (i : V) : some i ∈ outCoal S ↔ i ∈ S := by
  rw [outCoal, Finset.mem_filter]
  simp [outFlag]

@[simp] theorem none_mem_in (S : Finset V) : (none : Option V) ∈ inCoal S := by
  simp [inCoal, inFlag]

@[simp] theorem some_mem_in (S : Finset V) (i : V) : some i ∈ inCoal S ↔ i ∉ S := by
  simp [inCoal, inFlag]

theorem coalition_cases (U : Finset (Option V)) :
    (∃ S : Finset V, U = outCoal S) ∨ ∃ S : Finset V, U = inCoal S := by
  classical
  by_cases h : none ∈ U
  · right
    refine ⟨Finset.univ.filter (fun i => some i ∉ U), ?_⟩
    ext i
    cases i <;> simp [h]
  · left
    refine ⟨Finset.univ.filter (fun i => some i ∈ U), ?_⟩
    ext i
    cases i <;> simp [h]

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem bit_out_none (S : Finset V) : (bit (outCoal S) none : K) = 0 := by
  simp [bit]

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem bit_out_some (S : Finset V) (i : V) :
    (bit (outCoal S) (some i) : K) = bit S i := by simp [bit]

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem bit_in_none (S : Finset V) : (bit (inCoal S) none : K) = 1 := by
  simp [bit]

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem bit_in_some (S : Finset V) (i : V) :
    (bit (inCoal S) (some i) : K) = 1 - bit S i := by
  by_cases h : i ∈ S <;> simp [bit, h]

omit [Fintype V] [Fintype E] [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem pairs_card (e : Sum V E) : (G.pairs e).card = 2 := by
  cases e with
  | inl i => simp [pairs]
  | inr e => simp [pairs, G.distinct e]

omit [Fintype V] [Fintype E] [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem triples_card (e : E) : (G.triples e).card = 3 := by
  simp [triples, Finset.card_insert_of_notMem, G.distinct e]

end Anchored

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_bit_inter (A S : Finset V) : (∑ i ∈ A, bit S i : K) = ((A ∩ S).card : K) := by
  unfold bit
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  simp [nsmul_eq_mul]

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem count_eq_sum (A S : Finset V) :
    (cutCount A S : K) = (∑ i ∈ A, bit S i) - (if A ⊆ S then (A.card : K) else 0) := by
  rw [sum_bit_inter]
  by_cases h : A ⊆ S
  · simp [cutCount, h]
  · simp [cutCount, h, Finset.inter_comm]

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem pair_count_formula (i j : V) (hij : i ≠ j) (S : Finset V) :
    (cutCount {i, j} S : K) = bit S i + bit S j - 2 * bit S i * bit S j := by
  rw [count_eq_sum, Finset.sum_insert (by simpa using hij), Finset.sum_singleton]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [bit, hi, hj, Finset.insert_subset_iff, Finset.card_pair hij]

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem triple_count_formula (a i j : V) (hai : a ≠ i) (haj : a ≠ j) (hij : i ≠ j)
    (S : Finset V) :
    (cutCount {a, i, j} S : K) = bit S a + bit S i + bit S j - 3 * bit S a * bit S i * bit S j := by
  have hnot : a ∉ ({i,j} : Finset V) := by simp [hai,haj]
  rw [count_eq_sum, Finset.sum_insert hnot, Finset.sum_insert (by simpa using hij), Finset.sum_singleton]
  by_cases ha : a ∈ S <;> by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [bit, ha, hi, hj, Finset.insert_subset_iff, Finset.card_insert_of_notMem hnot,
      Finset.card_pair hij]; norm_num

namespace Anchored

variable (G : Anchored V E K)

def incident (g : E → K) (i : V) : K := outgoing G.u g i + outgoing G.v g i

def unary0 (lam : K) (i : V) : K := G.s i / 2 + G.incident (fun e => G.w e / 2 - lam * G.b e / 3) i

def unary1 (lam : K) (i : V) : K := G.s i / 2 + G.incident (fun e => G.w e / 2 - 2 * lam * G.b e / 3) i

def gamma (lam : K) (e : E) : K := G.w e - lam * G.b e

def F0 (lam : K) (S : Finset V) : K := energy G.u G.v (G.unary0 lam) G.w S

def F1 (lam : K) (S : Finset V) : K := energy G.u G.v (G.unary1 lam) (G.gamma lam) S

def R (lam : K) (S : Finset V) : K := energy G.u G.v (G.unary1 lam) (posPart (G.gamma lam)) S

def baseCut (S : Finset V) : K :=
  (∑ i, G.s i * bit S i) + ∑ e, G.w e * (bit S (G.u e) + bit S (G.v e) - 2 * bit S (G.u e) * bit S (G.v e))

def outDemand (S : Finset V) : K :=
  ∑ e, G.b e * (bit S (G.u e) + bit S (G.v e))

def inDemand (S : Finset V) : K :=
  ∑ e, G.b e * (2 * (bit S (G.u e) + bit S (G.v e)) - 3 * bit S (G.u e) * bit S (G.v e))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem incident_sum (g : E → K) (S : Finset V) :
    (∑ i, G.incident g i * bit S i) = ∑ e, g e * (bit S (G.u e) + bit S (G.v e)) := by
  simp_rw [incident, add_mul]
  rw [Finset.sum_add_distrib, sum_outgoing, sum_outgoing, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem energy_incident (g c : E → K) (S : Finset V) :
    energy G.u G.v (fun i => G.s i / 2 + G.incident g i) c S =
      (∑ i, G.s i * bit S i / 2) +
      ∑ e, (g e * (bit S (G.u e) + bit S (G.v e)) - c e * (bit S (G.u e) * bit S (G.v e))) := by
  unfold energy
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib, G.incident_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem F0_formula (lam : K) (S : Finset V) :
    G.F0 lam S = G.baseCut S / 2 - lam * (G.outDemand S / 3) := by
  unfold F0 unary0
  rw [G.energy_incident]
  unfold baseCut outDemand
  rw [add_div, Finset.sum_div, Finset.sum_div, Finset.sum_div, Finset.mul_sum,
    add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem F1_formula (lam : K) (S : Finset V) :
    G.F1 lam S = G.baseCut S / 2 - lam * (G.inDemand S / 3) := by
  unfold F1 unary1 gamma
  rw [G.energy_incident]
  unfold baseCut inDemand
  rw [add_div, Finset.sum_div, Finset.sum_div, Finset.sum_div, Finset.mul_sum,
    add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem pair_exposure_out (S : Finset V) :
    exposure G.pairs G.pairWeight (outCoal S) = G.baseCut S := by
  unfold exposure baseCut
  rw [Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change (cutCount {none, some i} (outCoal S) : K) * G.s i = _
    rw [pair_count_formula _ _ (by simp)]
    simp [mul_comm]
  · apply Finset.sum_congr rfl
    intro e _
    change (cutCount {some (G.u e), some (G.v e)} (outCoal S) : K) * G.w e = _
    rw [pair_count_formula _ _ (by simpa using G.distinct e)]
    simp only [bit_out_some]
    ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem pair_exposure_in (S : Finset V) :
    exposure G.pairs G.pairWeight (inCoal S) = G.baseCut S := by
  unfold exposure baseCut
  rw [Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change (cutCount {none, some i} (inCoal S) : K) * G.s i = _
    rw [pair_count_formula _ _ (by simp)]
    simp only [bit_in_none, bit_in_some]
    ring
  · apply Finset.sum_congr rfl
    intro e _
    change (cutCount {some (G.u e), some (G.v e)} (inCoal S) : K) * G.w e = _
    rw [pair_count_formula _ _ (by simpa using G.distinct e)]
    simp only [bit_in_some]
    ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem triple_exposure_out (S : Finset V) :
    exposure G.triples G.b (outCoal S) = G.outDemand S := by
  unfold exposure outDemand triples
  apply Finset.sum_congr rfl
  intro e _
  rw [triple_count_formula _ _ _ (by simp) (by simp) (by simpa using G.distinct e)]
  simp only [bit_out_none, bit_out_some]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem triple_exposure_in (S : Finset V) :
    exposure G.triples G.b (inCoal S) = G.inDemand S := by
  unfold exposure inDemand triples
  apply Finset.sum_congr rfl
  intro e _
  rw [triple_count_formula _ _ _ (by simp) (by simp) (by simpa using G.distinct e)]
  simp only [bit_in_none, bit_in_some]
  ring

/-- Anchor absent: satellite coalition is the first quadratic energy. -/
theorem slack_out (lam : K) (S : Finset V) : G.slack lam (outCoal S) = G.F0 lam S := by
  unfold slack gameWorth gameShapley
  rw [signed_slack G.pairs G.triples G.pairWeight G.b lam G.pairs_card G.triples_card,
    G.pair_exposure_out, G.triple_exposure_out, G.F0_formula]

/-- Anchor present: excluded satellites are the second quadratic energy. -/
theorem slack_in (lam : K) (S : Finset V) : G.slack lam (inCoal S) = G.F1 lam S := by
  unfold slack gameWorth gameShapley
  rw [signed_slack G.pairs G.triples G.pairWeight G.b lam G.pairs_card G.triples_card,
    G.pair_exposure_in, G.triple_exposure_in, G.F1_formula]

theorem efficient (lam : K) : (∑ i, G.gameShapley lam i) = G.gameWorth lam Finset.univ := by
  have h := signed_slack G.pairs G.triples G.pairWeight G.b lam G.pairs_card G.triples_card Finset.univ
  simp [exposure, cutCount] at h
  simpa [gameShapley, gameWorth] using sub_eq_zero.mp h

/-- No coalition is lost when splitting the core constraints by its anchor bit. -/
theorem stable_iff_energies (lam : K) : G.stable lam ↔
    (∀ S, 0 ≤ G.F0 lam S) ∧ (∀ S, 0 ≤ G.F1 lam S) := by
  constructor
  · intro h
    constructor
    · intro S
      rw [← G.slack_out]
      exact sub_nonneg.mpr (h.2 _)
    · intro S
      rw [← G.slack_in]
      exact sub_nonneg.mpr (h.2 _)
  · rintro ⟨h0,h1⟩
    refine ⟨G.efficient lam, ?_⟩
    intro U
    apply sub_nonneg.mp
    change 0 ≤ G.slack lam U
    rcases coalition_cases U with ⟨S,rfl⟩ | ⟨S,rfl⟩
    · rw [G.slack_out]; exact h0 S
    · rw [G.slack_in]; exact h1 S

theorem relaxed_suffices (lam : K) (h0 : ∀ S, 0 ≤ G.F0 lam S)
    (hR : ∀ S, 0 ≤ G.R lam S) : G.stable lam := by
  apply (G.stable_iff_energies lam).mpr
  refine ⟨h0, ?_⟩
  intro S
  exact le_trans (hR S) (relax_le_energy G.u G.v (G.unary1 lam) (G.gamma lam) S)

/-- Main fixed-parameter structural theorem. The nonnegative capacities
come from `G.w ≥ 0` and the positive part of the signed effective weights. -/
theorem stable_iff_two_cuts (lam : K) (lab : V → L)
    (h : GoodLabels G.u G.v (G.gamma lam) lab) : G.stable lam ↔
    (∀ S, cutOffset G.u (G.unary0 lam) G.w ≤ cutCost G.u G.v (G.unary0 lam) G.w S) ∧
    (∀ S, cutOffset G.u (G.unary1 lam) (posPart (G.gamma lam)) ≤
            cutCost G.u G.v (G.unary1 lam) (posPart (G.gamma lam)) S) := by
  rw [G.stable_iff_energies]
  unfold F0 F1
  exact and_congr (energy_nonneg_iff_cut G.u G.v (G.unary0 lam) G.w)
    ((weak_balance_energy_iff G.u G.v (G.unary1 lam) (G.gamma lam) lab h).trans
       (energy_nonneg_iff_cut G.u G.v (G.unary1 lam) (posPart (G.gamma lam))))

/-- A strict negative relaxed cut under the structural condition returns
an actual coalition, not just a negative lower bound. -/
theorem blocker_of_relaxed_cut (lam : K) (lab : V → L)
    (h : GoodLabels G.u G.v (G.gamma lam) lab) (S : Finset V)
    (hS : G.R lam S < 0) : ∃ U : Finset (Option V),
        (∑ i ∈ U, G.gameShapley lam i) < G.gameWorth lam U := by
  obtain ⟨j,hj⟩ := weak_balance_witness G.u G.v (G.unary1 lam) (G.gamma lam) lab h S hS
  refine ⟨inCoal (part S lab j), ?_⟩
  apply sub_neg.mp
  change G.slack lam (inCoal (part S lab j)) < 0
  rw [G.slack_in]
  exact hj

end Anchored
end ShapleySigned
