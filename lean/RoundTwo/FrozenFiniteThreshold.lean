import ShapleySigned

/-! Existence and exact attainment of the unrestricted finite threshold.
This theorem is a characterization, not an enumeration-based algorithm.
The actual model is the random-order Shapley value on the characteristic
function, with no graph-structural restriction. -/

namespace ShapleySigned.FiniteThreshold

variable {V P H K : Type*} [DecidableEq V] [Fintype V]
variable [Fintype P] [Fintype H]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [Fintype V] in
theorem exposure_nonneg (D : H → Finset V) (d : H → K)
    (hn : ∀ e, 0 ≤ d e) (S : Finset V) : 0 ≤ exposure D d S := by
  unfold exposure
  exact Finset.sum_nonneg (fun e _ => mul_nonneg (Nat.cast_nonneg _) (hn e))

omit [Fintype V] in
theorem exists_positive_exposure_of_penalty (triples : H → Finset V) (b : H → K)
    (hb : ∀ e, 0 ≤ b e) (ht : ∀ e, (triples e).card = 3)
    (hpos : ∃ e, 0 < b e) : ∃ S : Finset V, 0 < exposure triples b S := by
  obtain ⟨e, he⟩ := hpos
  have hn : (triples e).Nonempty := Finset.card_ne_zero.mp (by rw [ht e]; decide)
  obtain ⟨i, hi⟩ := hn
  have hns : ¬ triples e ⊆ ({i} : Finset V) := by
    intro hs
    have hle := Finset.card_le_card hs
    rw [ht e, Finset.card_singleton] at hle
    omega
  have hcut : cutCount (triples e) ({i} : Finset V) = 1 := by
    unfold cutCount
    rw [ite_eq_right hns]
    have hi' : ({i} : Finset V) ∩ triples e = {i} := by
      ext j
      simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun hj => hj.1, fun h => ⟨h, h ▸ hi⟩⟩
    simp [hi']
  refine ⟨{i}, ?_⟩
  unfold exposure
  have hle : (cutCount (triples e) ({i} : Finset V) : K) * b e ≤
      ∑ x, (cutCount (triples x) ({i} : Finset V) : K) * b x :=
    Finset.single_le_sum (fun j _ => mul_nonneg
      (Nat.cast_nonneg (cutCount (triples j) ({i} : Finset V))) (hb j)) (Finset.mem_univ e)
  simpa [hcut] using lt_of_lt_of_le (show 0 < (1 : K) * b e by simpa using he)
    (by simpa [hcut] using hle)

theorem random_core_iff (pairs : P → Finset V) (triples : H → Finset V)
    (w : P → K) (b : H → K) (lam : K)
    (hp : ∀ e, (pairs e).card = 2) (ht : ∀ e, (triples e).card = 3) :
    inCore (signedWorth pairs triples w b lam)
      (randomShapley (signedWorth pairs triples w b lam)) ↔
      ∀ S, 2 * lam * exposure triples b S ≤ 3 * exposure pairs w S := by
  have heq := funext (signedShapley_eq_random pairs triples w b lam hp ht)
  rw [← heq]
  exact signed_core_iff pairs triples w b lam hp ht

/-- When a penalty has positive mass, there exists an attained nonnegative
critical ratio; its minimizing coalition strictly blocks at every parameter
larger than the threshold (even without a shared anchor). -/
theorem exact_finite_threshold (pairs : P → Finset V) (triples : H → Finset V)
    (w : P → K) (b : H → K) (hp : ∀ e, (pairs e).card = 2)
    (ht : ∀ e, (triples e).card = 3) (hw : ∀ e, 0 ≤ w e) (hb : ∀ e, 0 ≤ b e)
    (hpos : ∃ e, 0 < b e) :
    ∃ (t : K) (U : Finset V), 0 ≤ t ∧ 0 < exposure triples b U ∧
      t = 3 * exposure pairs w U / (2 * exposure triples b U) ∧
      (∀ S, 0 < exposure triples b S →
        t ≤ 3 * exposure pairs w S / (2 * exposure triples b S)) ∧
      (∀ lam, inCore (signedWorth pairs triples w b lam)
        (randomShapley (signedWorth pairs triples w b lam)) ↔ lam ≤ t) ∧
      (∀ lam, t < lam →
        (∑ i ∈ U, randomShapley (signedWorth pairs triples w b lam) i) <
          signedWorth pairs triples w b lam U) := by
  classical
  let coal : Finset (Finset V) := Finset.univ.filter (fun S => 0 < exposure triples b S)
  let ratio (S : Finset V) : K := 3 * exposure pairs w S / (2 * exposure triples b S)
  obtain ⟨S₀, hS₀⟩ := exists_positive_exposure_of_penalty triples b hb ht hpos
  have hn : coal.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀⟩⟩
  obtain ⟨U, hU, hmin⟩ := Finset.exists_min_image coal ratio hn
  have hqU : 0 < exposure triples b U := (Finset.mem_filter.mp hU).2
  have hdenU : 0 < 2 * exposure triples b U := mul_pos (by norm_num) hqU
  have hmin' : ∀ S : Finset V, 0 < exposure triples b S → ratio U ≤ ratio S :=
    fun S hS => hmin S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)
  refine ⟨ratio U, U, ?_, hqU, rfl, hmin', ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (by norm_num) (exposure_nonneg pairs w hw U)) hdenU.le
  · intro lam
    rw [random_core_iff pairs triples w b lam hp ht]
    constructor
    · intro h
      apply (le_div_iff₀ hdenU).mpr
      calc
        lam * (2 * exposure triples b U) = 2 * lam * exposure triples b U := by ring
        _ ≤ 3 * exposure pairs w U := h U
    · intro hlam S
      have hq := exposure_nonneg triples b hb S
      by_cases hS : 0 < exposure triples b S
      · have hd : 0 < 2 * exposure triples b S := mul_pos (by norm_num) hS
        have hl := (le_div_iff₀ hd).mp (le_trans hlam (hmin' S hS))
        calc
          2 * lam * exposure triples b S = lam * (2 * exposure triples b S) := by ring
          _ ≤ 3 * exposure pairs w S := hl
      · have hz := le_antisymm (le_of_not_gt hS) hq
        rw [hz, mul_zero]
        exact mul_nonneg (by norm_num) (exposure_nonneg pairs w hw S)
  · intro lam hlam
    have heq := funext (signedShapley_eq_random pairs triples w b lam hp ht)
    rw [← heq, signed_block_iff pairs triples w b lam hp ht U]
    have hh := (div_lt_iff₀ hdenU).mp hlam
    calc
      3 * exposure pairs w U < lam * (2 * exposure triples b U) := hh
      _ = 2 * lam * exposure triples b U := by ring

/-- If all penalty masses vanish, every parameter is feasible. -/
theorem no_penalty_core (pairs : P → Finset V) (triples : H → Finset V)
    (w : P → K) (b : H → K) (hp : ∀ e, (pairs e).card = 2)
    (ht : ∀ e, (triples e).card = 3) (hw : ∀ e, 0 ≤ w e) (hb : ∀ e, b e = 0)
    (lam : K) : inCore (signedWorth pairs triples w b lam)
      (randomShapley (signedWorth pairs triples w b lam)) := by
  apply (random_core_iff pairs triples w b lam hp ht).mpr
  intro S
  have hz : exposure triples b S = 0 := by simp [exposure, hb]
  rw [hz, mul_zero]
  exact mul_nonneg (by norm_num) (exposure_nonneg pairs w hw S)

#print axioms exists_positive_exposure_of_penalty
#print axioms random_core_iff
#print axioms exact_finite_threshold
#print axioms no_penalty_core

end ShapleySigned.FiniteThreshold
