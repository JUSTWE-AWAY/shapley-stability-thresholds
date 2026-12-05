import ShapleySigned.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Conflict deletion underlying the sparse coNP-completeness and the
joint numerical-threshold reduction, independently of the padding. -/

open scoped BigOperators

namespace ShapleySigned.RoundThree.SoftIndependent

variable {V E K : Type*} [DecidableEq V] [Fintype E]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (u v : E→V)

def independent (S : Finset V) : Prop := ∀ e, ¬ (u e∈S ∧ v e∈S)

def conflict (b : E→K) (S : Finset V) : K := ∑ e, if u e∈S ∧ v e∈S then b e else 0

def Q (r : V→K) (b : E→K) (S : Finset V) : K := (∑ i∈S,r i)-conflict u v b S

omit [DecidableEq V] [Fintype E] [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem independent_mono {S T : Finset V} (hST : S⊆T) (hind : independent u v T) : independent u v S := by
  intro e h
  exact hind e ⟨hST h.1,hST h.2⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem Q_of_independent (r : V→K) (b : E→K) (S : Finset V) (hind : independent u v S) :
    Q u v r b S = ∑ i∈S,r i := by
  have h : conflict u v b S = 0 := by
    unfold conflict
    apply Finset.sum_eq_zero
    intro e _
    simp [hind e]
  simp [Q,h]

theorem deletion_saves (b : E→K) (hb : ∀ e,0≤b e) (S : Finset V) (e : E)
    (hu : u e∈S) (hv : v e∈S) : b e≤conflict u v b S-conflict u v b (S.erase (u e)) := by
  let f : E→K := fun k => (if u k∈S ∧ v k∈S then b k else 0) -
    (if u k∈S.erase (u e) ∧ v k∈S.erase (u e) then b k else 0)
  have hf : ∀ k, 0≤f k := by
    intro k
    unfold f
    by_cases hs : u k∈S.erase (u e) ∧ v k∈S.erase (u e)
    · have ht : u k∈S ∧ v k∈S := ⟨Finset.erase_subset _ _ hs.1,Finset.erase_subset _ _ hs.2⟩
      simp [hs,ht]
    · by_cases ht : u k∈S ∧ v k∈S
      · simp only [hs,ite_false,ht,sub_zero]
        exact hb k
      · simp only [hs,ht,ite_false,sub_self,le_refl]
  have he : f e=b e := by simp [f,hu,hv]
  have h := Finset.single_le_sum (f:=f) (fun k _=>hf k) (Finset.mem_univ e)
  rw [he] at h
  unfold conflict
  rw [←Finset.sum_sub_distrib]
  exact h

theorem deletion_nonworse (r : V→K) (b : E→K) (hb : ∀ e,0≤b e) (S : Finset V) (e : E)
    (hu : u e∈S) (hv : v e∈S) (hr : r (u e)≤b e) : Q u v r b S ≤ Q u v r b (S.erase (u e)) := by
  have h := deletion_saves u v b hb S e hu hv
  have hs := Finset.sum_erase_add S r hu
  unfold Q
  linarith only [h,hs,hr]

/-- With every conflict at least as expensive as its selected reward,
an independent subset of any supplied selection is no worse. -/
theorem improve_to_independent (r : V→K) (b : E→K) (hb : ∀ e,0≤b e)
    (hr : ∀ e,r (u e)≤b e) (S : Finset V) :
    ∃ T⊆S, independent u v T ∧ Q u v r b S≤Q u v r b T := by
  classical
  refine S.strongInductionOn ?_
  intro S ih
  by_cases hs : independent u v S
  · exact ⟨S,Finset.Subset.rfl,hs,le_rfl⟩
  · unfold independent at hs
    push Not at hs
    obtain ⟨e,hu,hv⟩ := hs
    obtain ⟨T,hTS,hi,hq⟩ := ih (S.erase (u e)) (Finset.erase_ssubset hu)
    exact ⟨T,hTS.trans (Finset.erase_subset _ _),hi,
      (deletion_nonworse u v r b hb S e hu hv (hr e)).trans hq⟩

theorem soft_gt_iff_independent_gt (r : V→K) (b : E→K) (hb : ∀ e,0≤b e)
    (hr : ∀ e,r (u e)≤b e) (z : K) :
    (∃ S : Finset V, z<Q u v r b S) ↔
      ∃ T : Finset V, independent u v T ∧ z<∑ i∈T,r i := by
  constructor
  · rintro ⟨S,hs⟩
    obtain ⟨T,_,hi,hq⟩ := improve_to_independent u v r b hb hr S
    refine ⟨T,hi,?_⟩
    rw [←Q_of_independent u v r b T hi]
    exact hs.trans_le hq
  · rintro ⟨T,hi,hT⟩
    exact ⟨T,by rw [Q_of_independent u v r b T hi]; exact hT⟩

theorem uniform_soft_gt_iff_independent_card (δ lam B : K) (hl : 0≤lam) (hδ : δ≤lam) :
    (∃ S : Finset V, B<Q u v (fun _=>δ) (fun _=>lam) S) ↔
      ∃ T : Finset V, independent u v T ∧ B<(T.card:K)*δ := by
  rw [soft_gt_iff_independent_gt u v _ _ (fun _=>hl) (fun _=>hδ)]
  simp [nsmul_eq_mul]

#print axioms deletion_saves
#print axioms improve_to_independent
#print axioms soft_gt_iff_independent_gt
#print axioms uniform_soft_gt_iff_independent_card

end ShapleySigned.RoundThree.SoftIndependent
