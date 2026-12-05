import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Finite unanimity-dividend TU games, and their explicit Shapley formula.
The indexed family may contain repeated supports; their dividends then add.
`K` is an arbitrary ordered field (so in particular ℚ or ℝ). -/

open scoped BigOperators

namespace ShapleySigned

variable {V I P H K : Type*} [DecidableEq V] [Fintype V]
variable [Fintype I] [Fintype P] [Fintype H]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def termWorth (A S : Finset V) (d : K) : K := if A ⊆ S then d else 0

def termShare (A : Finset V) (d : K) (i : V) : K :=
  if i ∈ A then d / (A.card : K) else 0

def worth (D : I → Finset V) (d : I → K) (S : Finset V) : K :=
  ∑ e, termWorth (D e) S (d e)

/-- The Harsanyi/unanimity-dividend expression for the Shapley value. -/
def shapley (D : I → Finset V) (d : I → K) (i : V) : K :=
  ∑ e, termShare (D e) (d e) i

def inCore (v : Finset V → K) (p : V → K) : Prop :=
  (∑ i, p i) = v Finset.univ ∧ ∀ S, v S ≤ ∑ i ∈ S, p i

/-- The number of selected members of a cut support, zero for a fully
contained support (and automatically zero for a disjoint support). -/
def cutCount (A S : Finset V) : ℕ := if A ⊆ S then 0 else (S ∩ A).card

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem term_payout (A S : Finset V) (d : K) :
    (∑ i ∈ S, termShare A d i) = (↑(S ∩ A).card : K) * (d / (A.card : K)) := by
  unfold termShare
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  simp [nsmul_eq_mul]

omit [Fintype V] in
theorem term_slack (A S : Finset V) (d : K) (hA : A.Nonempty) :
    (∑ i ∈ S, termShare A d i) - termWorth A S d =
      (cutCount A S : K) * (d / (A.card : K)) := by
  rw [term_payout]
  by_cases h : A ⊆ S
  · have hc : (A.card : K) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA)
    simp [termWorth, cutCount, h, mul_div_cancel₀ d hc, mul_comm]
  · simp [termWorth, cutCount, h]

omit [Fintype V] in
theorem indexed_slack (D : I → Finset V) (d : I → K)
    (hD : ∀ e, (D e).Nonempty) (S : Finset V) :
    (∑ i ∈ S, shapley D d i) - worth D d S =
      ∑ e, (cutCount (D e) S : K) * (d e / ((D e).card : K)) := by
  unfold shapley worth
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  exact term_slack (D e) S (d e) (hD e)

theorem shapley_efficient (D : I → Finset V) (d : I → K)
    (hD : ∀ e, (D e).Nonempty) :
    (∑ i, shapley D d i) = worth D d Finset.univ := by
  have h := indexed_slack D d hD Finset.univ
  simp [cutCount] at h
  exact sub_eq_zero.mp h

def exposure (D : I → Finset V) (d : I → K) (S : Finset V) : K :=
  ∑ e, (cutCount (D e) S : K) * d e

omit [Fintype V] in
theorem uniform_slack (D : I → Finset V) (d : I → K) (k : ℕ)
    (hk : k ≠ 0) (hD : ∀ e, (D e).card = k) (S : Finset V) :
    (∑ i ∈ S, shapley D d i) - worth D d S = exposure D d S / (k : K) := by
  have hn : ∀ e, (D e).Nonempty := fun e => Finset.card_ne_zero.mp (by rw [hD e]; exact hk)
  rw [indexed_slack D d hn S, exposure, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  rw [hD e]
  ring

omit [Fintype V] in
theorem pair_cutCount_le_one (A S : Finset V) (hA : A.card = 2) :
    cutCount A S ≤ 1 := by
  unfold cutCount
  split
  · simp
  · rename_i h
    have hsub : S ∩ A ⊆ A := Finset.inter_subset_right
    have hne : S ∩ A ≠ A := fun he => h (Finset.inter_eq_right.mp he)
    have hlt : (S ∩ A).card < A.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    omega

def signedWorth (pairs : P → Finset V) (triples : H → Finset V)
    (w : P → K) (b : H → K) (lam : K) (S : Finset V) : K :=
  worth pairs w S - lam * worth triples b S

def signedShapley (pairs : P → Finset V) (triples : H → Finset V)
    (w : P → K) (b : H → K) (lam : K) (i : V) : K :=
  shapley pairs w i - lam * shapley triples b i

omit [Fintype V] in
/-- Exact directed deficit identity: pair exposure is the ordinary graph cut,
and a cut triple is weighted by the number of members on the selected side. -/
theorem signed_slack (pairs : P → Finset V) (triples : H → Finset V)
    (w : P → K) (b : H → K) (lam : K)
    (hp : ∀ e, (pairs e).card = 2) (ht : ∀ e, (triples e).card = 3) (S : Finset V) :
    (∑ i ∈ S, signedShapley pairs triples w b lam i) - signedWorth pairs triples w b lam S =
      exposure pairs w S / 2 - lam * (exposure triples b S / 3) := by
  unfold signedShapley signedWorth
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2 := uniform_slack pairs w 2 (by decide) hp S
  have h3 := uniform_slack triples b 3 (by decide) ht S
  norm_num at h2 h3
  linear_combination h2 - lam * h3

theorem signed_core_iff (pairs : P → Finset V) (triples : H → Finset V)
    (w : P → K) (b : H → K) (lam : K)
    (hp : ∀ e, (pairs e).card = 2) (ht : ∀ e, (triples e).card = 3) :
    inCore (signedWorth pairs triples w b lam) (signedShapley pairs triples w b lam) ↔
      ∀ S, 2 * lam * exposure triples b S ≤ 3 * exposure pairs w S := by
  have hS := signed_slack pairs triples w b lam hp ht
  have he := hS Finset.univ
  simp [exposure, cutCount] at he
  constructor
  · rintro ⟨_, h⟩ S
    have hs := h S
    linarith [hS S]
  · intro h
    refine ⟨sub_eq_zero.mp he, ?_⟩
    intro S
    have hs := h S
    linarith [hS S]

omit [Fintype V] in
theorem signed_block_iff (pairs : P → Finset V) (triples : H → Finset V)
    (w : P → K) (b : H → K) (lam : K)
    (hp : ∀ e, (pairs e).card = 2) (ht : ∀ e, (triples e).card = 3) (S : Finset V) :
    (∑ i ∈ S, signedShapley pairs triples w b lam i) < signedWorth pairs triples w b lam S ↔
      3 * exposure pairs w S < 2 * lam * exposure triples b S := by
  have hs := signed_slack pairs triples w b lam hp ht S
  constructor <;> intro h <;> linarith

end ShapleySigned
