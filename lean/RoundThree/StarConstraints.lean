import ShapleySigned.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.BooleanAlgebra

/-! Exact canonical-allocation theorem for the two oriented finite
star-core payoff constraints. A separate model bridge identifies these
constraints with the actual star unanimity game. -/

open scoped BigOperators

namespace ShapleySigned.RoundThree.StarConstraints

variable {V K : Type*} [DecidableEq V] [Fintype V]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def leafUpper (s w d : V → K) (lam : K) (i : V) : K := s i+w i-lam*d i

def leafCanonical (s w d : V → K) (lam : K) (i : V) : K := min (w i) (leafUpper s w d lam i)

def centerCanonical (s w d : V → K) (lam : K) : K := ∑ i, (w i - leafCanonical s w d lam i)

def payoffFeasible (s w : V → K) (sc lam : K) (touch : Finset V → K)
    (x : V → K) (pc : K) : Prop := ∀ U : Finset V,
    (0 ≤ (∑ i ∈ U, x i) ∧ (∑ i ∈ U, x i) ≤ (∑ i ∈ U, s i) + (∑ i ∈ U, w i) - lam*touch U) ∧
    ((∑ i ∈ U, w i) ≤ pc + (∑ i ∈ U, x i) ∧
      pc + (∑ i ∈ U, x i) ≤ (∑ i, w i) + sc + (∑ i ∈ U, s i) - lam*touch U)

def criterion (s w d : V → K) (sc lam : K) (touch : Finset V → K) : Prop :=
    (∀ i, 0 ≤ leafUpper s w d lam i) ∧
    ∀ U : Finset V, lam*touch U ≤ sc + (∑ i ∈ U, s i) + (∑ i ∈ Uᶜ, leafCanonical s w d lam i)

theorem feasible_implies_criterion (s w d : V → K) (sc lam : K) (touch : Finset V → K)
    (hsingle : ∀ i : V, touch {i} = d i)
    (x : V → K) (pc : K) (hf : payoffFeasible s w sc lam touch x pc) :
    criterion s w d sc lam touch := by
  have hu : ∀ i, x i ≤ leafUpper s w d lam i := by
    intro i
    have h := (hf {i}).1.2
    simpa [leafUpper, hsingle] using h
  have hx : ∀ i, 0 ≤ x i := by
    intro i
    simpa using (hf {i}).1.1
  refine ⟨fun i => (hx i).trans (hu i), ?_⟩
  let y : V → K := fun i => min (x i) (w i)
  have hyx (i : V) : y i ≤ x i := min_le_left _ _
  have hystar (i : V) : y i ≤ leafCanonical s w d lam i := by
    unfold y leafCanonical
    exact le_min (min_le_right _ _) ((min_le_left _ _).trans (hu i))
  let L : Finset V := Finset.univ.filter (fun i => x i < w i)
  have hsum : (∑ i, (w i - y i)) = ∑ i ∈ L, (w i - x i) := by
    unfold L
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : x i < w i
    · simp [y,h,min_eq_left h.le]
    · simp [y,h,min_eq_right (le_of_not_gt h)]
  have hpc : (∑ i, (w i - y i)) ≤ pc := by
    rw [hsum, Finset.sum_sub_distrib]
    linarith only [(hf L).2.1]
  rw [Finset.sum_sub_distrib] at hpc
  intro U
  have hyU : (∑ i ∈ U, y i) ≤ ∑ i ∈ U, x i := Finset.sum_le_sum (fun i _ => hyx i)
  have hyC : (∑ i ∈ Uᶜ, y i) ≤ ∑ i ∈ Uᶜ, leafCanonical s w d lam i :=
    Finset.sum_le_sum (fun i _ => hystar i)
  have hySum := Finset.sum_add_sum_compl U y
  linarith only [hpc,hyU,hyC,hySum,(hf U).2.2]

theorem criterion_implies_canonical (s w d : V → K) (sc lam : K) (touch : Finset V → K)
    (hw : ∀ i, 0 ≤ w i) (hl : 0 ≤ lam) (htouch : ∀ U, touch U ≤ ∑ i ∈ U, d i)
    (hc : criterion s w d sc lam touch) :
    payoffFeasible s w sc lam touch (leafCanonical s w d lam) (centerCanonical s w d lam) := by
  let y := leafCanonical s w d lam
  have hy0 (i : V) : 0 ≤ y i := le_min (hw i) (hc.1 i)
  have hyw (i : V) : y i ≤ w i := min_le_left _ _
  have hyu (i : V) : y i ≤ leafUpper s w d lam i := min_le_right _ _
  intro U
  change (0 ≤ (∑ i ∈ U, y i) ∧ (∑ i ∈ U, y i) ≤ (∑ i ∈ U, s i)+(∑ i ∈ U, w i)-lam*touch U) ∧
    ((∑ i ∈ U, w i) ≤ (∑ i, (w i-y i))+(∑ i ∈ U, y i) ∧
      (∑ i, (w i-y i))+(∑ i ∈ U, y i) ≤ (∑ i, w i)+sc+(∑ i ∈ U, s i)-lam*touch U)
  refine ⟨⟨Finset.sum_nonneg (fun i _ => hy0 i),?_⟩,?_⟩
  · have h := Finset.sum_le_sum (s := U) (fun i _ => hyu i)
    simp_rw [leafUpper, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
    have ht := mul_le_mul_of_nonneg_left (htouch U) hl
    linarith only [h,ht]
  · rw [Finset.sum_sub_distrib]
    have hys := Finset.sum_add_sum_compl U y
    have hws := Finset.sum_add_sum_compl U w
    have hyc : (∑ i ∈ Uᶜ, y i) ≤ ∑ i ∈ Uᶜ, w i := Finset.sum_le_sum (fun i _ => hyw i)
    constructor
    · linarith only [hys,hws,hyc]
    · have h := hc.2 U
      change lam*touch U ≤ sc + (∑ i ∈ U, s i)+(∑ i ∈ Uᶜ, y i) at h
      linarith only [hys,h]

theorem feasible_iff_criterion (s w d : V → K) (sc lam : K) (touch : Finset V → K)
    (hw : ∀ i, 0 ≤ w i) (hl : 0 ≤ lam) (htouch : ∀ U, touch U ≤ ∑ i ∈ U, d i)
    (hsingle : ∀ i : V, touch {i} = d i) :
    (∃ (x : V → K) (pc : K), payoffFeasible s w sc lam touch x pc) ↔ criterion s w d sc lam touch := by
  constructor
  · rintro ⟨x,pc,h⟩
    exact feasible_implies_criterion s w d sc lam touch hsingle x pc h
  · intro h
    exact ⟨_,_,criterion_implies_canonical s w d sc lam touch hw hl htouch h⟩

#print axioms feasible_implies_criterion
#print axioms criterion_implies_canonical
#print axioms feasible_iff_criterion

end ShapleySigned.RoundThree.StarConstraints
