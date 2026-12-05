import RoundThree.ProductLP
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Exact projection for a possibly unbounded disjoint loss-petal group.
The selected-state pivot argument is finite and independent of rank. -/

open scoped BigOperators

namespace ShapleySigned.RoundThree.SunflowerGroup

variable {J K : Type*} [DecidableEq J] [Fintype J]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def groupEnergy (a : J→K) (pen : K) (S : Finset J) : K :=
  (∑ j∈S,a j) - if S.Nonempty then pen else 0

def pivotValue (a : J→K) (i : J) : K := a i + ∑ j ∈ (Finset.univ : Finset J).erase i, min 0 (a j)

theorem pivot_le_selected (a : J→K) (S : Finset J) (i : J) (hi : i∈S) :
    pivotValue a i ≤ ∑ j∈S,a j := by
  have h : (∑ j ∈ (Finset.univ : Finset J).erase i, min 0 (a j)) ≤
      ∑ j ∈ (Finset.univ : Finset J).erase i, if j∈S then a j else 0 := by
    apply Finset.sum_le_sum
    intro j _
    split
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hset : ((Finset.univ : Finset J).erase i).filter (fun j=>j∈S) = S.erase i := by
    ext j
    simp [and_comm]
  rw [← Finset.sum_filter,hset] at h
  have hsum := Finset.sum_erase_add S a hi
  unfold pivotValue
  linarith only [h,hsum]

omit [IsStrictOrderedRing K] in
theorem pivot_attained (a : J→K) (i : J) : ∃ S : Finset J, i∈S ∧ (∑ j∈S,a j)=pivotValue a i := by
  let U := ((Finset.univ : Finset J).erase i).filter (fun j=>a j<0)
  have hn : i∉U := by simp [U]
  refine ⟨insert i U,by simp,?_⟩
  rw [Finset.sum_insert hn]
  unfold pivotValue U
  rw [Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : a j<0
  · simp [h,min_eq_right h.le]
  · have hl : 0≤a j := le_of_not_gt h
    simp [h,min_eq_left hl]

/-- The linear inequalities with an auxiliary variable per optional
vertex plus the pivot bounds project to every actual petal subset. -/
theorem group_projection (a : J→K) (pen m : K) :
    (∀ S : Finset J, m≤groupEnergy a pen S) ↔
    ∃ z : J→K, (∀ j,z j≤0 ∧ z j≤a j) ∧ m≤0 ∧
      ∀ i,m≤a i+(∑ j ∈ (Finset.univ : Finset J).erase i,z j)-pen := by
  constructor
  · intro hall
    have hzero : m≤0 := by simpa [groupEnergy] using hall ∅
    refine ⟨fun j=>min 0 (a j),fun j=>⟨min_le_left _ _,min_le_right _ _⟩,hzero,?_⟩
    intro i
    obtain ⟨S,hi,hS⟩ := pivot_attained a i
    have hnon : S.Nonempty := ⟨i,hi⟩
    simpa [groupEnergy,hnon,hS,pivotValue] using hall S
  · rintro ⟨z,hz,hzero,hpivot⟩ S
    by_cases hnon : S.Nonempty
    · obtain ⟨i,hi⟩ := hnon
      have hzsum : (∑ j ∈ (Finset.univ : Finset J).erase i,z j) ≤
          ∑ j ∈ (Finset.univ : Finset J).erase i,min 0 (a j) := by
        apply Finset.sum_le_sum
        intro j _
        exact le_min (hz j).1 (hz j).2
      have hh := pivot_le_selected a S i hi
      unfold pivotValue at hh
      have hnon' : S.Nonempty := ⟨i,hi⟩
      simp only [groupEnergy,hnon',ite_true]
      linarith only [hpivot i,hzsum,hh]
    · have hS : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
      simpa [hS,groupEnergy] using hzero

#print axioms pivot_le_selected
#print axioms pivot_attained
#print axioms group_projection

end ShapleySigned.RoundThree.SunflowerGroup
