import ShapleySigned.Anchor

/-! Selected-component (rather than globally fixed-component) reduction.
The labels may depend on the selected set. Only a positive interaction
between two selected vertices would defeat this inequality. -/

open scoped BigOperators

namespace ShapleySigned.RoundThree.ConnectedEnergy

variable {V E L K : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [DecidableEq L] [Fintype L]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A quadratic cut energy is superadditive over a partition of its
selected vertices with no positive interaction across selected parts. -/
theorem partition_le_energy (u v : E → V) (A : V → K) (g : E → K)
    (S : Finset V) (lab : V → L)
    (hcross : ∀ e, u e ∈ S → v e ∈ S → lab (u e) ≠ lab (v e) → g e ≤ 0) :
    (∑ j : L, energy u v A g (part S lab j)) ≤ energy u v A g S := by
  have hu : (∑ j : L, ∑ i : V, A i * bit (part S lab j) i) = ∑ i : V, A i * bit S i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum,sum_bits_partition]
  have he : (∑ e, g e * (bit S (u e) * bit S (v e))) ≤
      ∑ j : L, ∑ e, g e * (bit (part S lab j) (u e) * bit (part S lab j) (v e)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro e _
    rw [← Finset.mul_sum,sum_pairs_partition]
    by_cases h : lab (u e) = lab (v e)
    · simp [h]
    · simp only [h,ite_false,mul_zero]
      by_cases h1 : u e ∈ S <;> by_cases h2 : v e ∈ S
      · simpa [bit,h1,h2] using hcross e h1 h2 h
      · simp [bit,h2]
      · simp [bit,h1]
      · simp [bit,h1]
  unfold energy
  rw [Finset.sum_sub_distrib,hu]
  exact sub_le_sub_left he _

theorem negative_has_part (u v : E → V) (A : V → K) (g : E → K)
    (S : Finset V) (lab : V → L)
    (hcross : ∀ e, u e ∈ S → v e ∈ S → lab (u e) ≠ lab (v e) → g e ≤ 0)
    (hbad : energy u v A g S < 0) : ∃ j : L, energy u v A g (part S lab j) < 0 := by
  by_contra! hnone
  have hs : 0 ≤ ∑ j : L, energy u v A g (part S lab j) :=
    Finset.sum_nonneg (fun j _ => hnone j)
  exact (not_lt_of_ge (hs.trans (partition_le_energy u v A g S lab hcross))) hbad

variable (G : Anchored V E K)

theorem out_blocker_has_part (lam : K) (S : Finset V) (lab : V → L)
    (hcross : ∀ e, G.u e ∈ S → G.v e ∈ S → lab (G.u e) ≠ lab (G.v e) → G.w e ≤ 0)
    (hbad : G.slack lam (Anchored.outCoal S) < 0) :
    ∃ j : L, G.slack lam (Anchored.outCoal (part S lab j)) < 0 := by
  rw [G.slack_out] at hbad
  obtain ⟨j,hj⟩ := negative_has_part G.u G.v (G.unary0 lam) G.w S lab hcross hbad
  exact ⟨j,by rw [G.slack_out]; exact hj⟩

theorem in_blocker_has_part (lam : K) (hl : 0≤lam) (hb : ∀ e,0≤G.b e)
    (S : Finset V) (lab : V → L)
    (hcross : ∀ e, G.u e ∈ S → G.v e ∈ S → lab (G.u e) ≠ lab (G.v e) → G.w e ≤ 0)
    (hbad : G.slack lam (Anchored.inCoal S) < 0) :
    ∃ j : L, G.slack lam (Anchored.inCoal (part S lab j)) < 0 := by
  have hγ : ∀ e, G.u e ∈ S → G.v e ∈ S → lab (G.u e) ≠ lab (G.v e) → G.gamma lam e ≤ 0 := by
    intro e hu hv he
    unfold Anchored.gamma
    have h := mul_nonneg hl (hb e)
    linarith only [h,hcross e hu hv he]
  rw [G.slack_in] at hbad
  obtain ⟨j,hj⟩ := negative_has_part G.u G.v (G.unary1 lam) (G.gamma lam) S lab hγ hbad
  exact ⟨j,by rw [G.slack_in]; exact hj⟩

#print axioms partition_le_energy
#print axioms negative_has_part
#print axioms out_blocker_has_part
#print axioms in_blocker_has_part

end ShapleySigned.RoundThree.ConnectedEnergy
