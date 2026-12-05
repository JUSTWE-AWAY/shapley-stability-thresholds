import RoundThree.BlockLift
import RoundThree.RankCover

/-! Actual fixed-Shapley blocker transport under finite block coalescence.
The index redistribution lemma handles split positive spokes as repeated
copies with weights adding to the original weight; within-block ties have
zero exposure on respecting coalitions. -/

open scoped BigOperators

namespace ShapleySigned.RoundThree.BlockLift

section Preimage

variable {A B : Type*} [DecidableEq A] [Fintype B]

@[simp] theorem mem_preimageCoal (pi : B → A) (S : Finset A) (j : B) :
    j ∈ preimageCoal pi S ↔ pi j ∈ S := by simp [preimageCoal]

variable [DecidableEq B]

theorem cutCount_map_preimage (pi : B → A) (f : A ↪ B) (hsec : ∀ i, pi (f i) = i)
    (D S : Finset A) : cutCount (D.map f) (preimageCoal pi S) = cutCount D S := by
  have hsub : D.map f ⊆ preimageCoal pi S ↔ D ⊆ S := by
    constructor
    · intro h i hi
      have hmem : f i ∈ D.map f := Finset.mem_map.mpr ⟨i,hi,rfl⟩
      simpa [hsec] using h hmem
    · intro h j hj
      rcases Finset.mem_map.mp hj with ⟨i,hi,rfl⟩
      simpa [hsec] using h hi
  have hI : preimageCoal pi S ∩ D.map f = (S ∩ D).map f := by
    ext j
    constructor
    · intro h
      rcases Finset.mem_inter.mp h with ⟨hS,hD⟩
      rcases Finset.mem_map.mp hD with ⟨i,hi,rfl⟩
      exact Finset.mem_map.mpr ⟨i,Finset.mem_inter.mpr ⟨by simpa [hsec] using hS,hi⟩,rfl⟩
    · intro h
      rcases Finset.mem_map.mp h with ⟨i,hi,rfl⟩
      rcases Finset.mem_inter.mp hi with ⟨hS,hD⟩
      exact Finset.mem_inter.mpr ⟨by simpa [hsec] using hS,Finset.mem_map.mpr ⟨i,hD,rfl⟩⟩
  unfold cutCount
  rw [hI,Finset.card_map]
  simp only [hsub]

theorem same_block_cutCount_zero (pi : B → A) (D : Finset B) (S : Finset A)
    (i : A) (hf : ∀ j ∈ D, pi j = i) : cutCount D (preimageCoal pi S)=0 := by
  by_cases hi : i ∈ S
  · have hsub : D ⊆ preimageCoal pi S := by
      intro j hj
      simp [hf j hj,hi]
    simp [cutCount,hsub]
  · have hempty : preimageCoal pi S ∩ D = ∅ := by
      ext j
      simp only [Finset.mem_inter,mem_preimageCoal,Finset.notMem_empty,iff_false]
      rintro ⟨hs,hd⟩
      exact hi (hf j hd ▸ hs)
    simp [cutCount,hempty]

end Preimage

section Exposure

variable {A B E E' K : Type*} [DecidableEq A] [DecidableEq B] [Fintype B]
variable [DecidableEq E] [Fintype E] [Fintype E']
variable [Field K]

/-- A weighted redistribution creates any number of copies of an old
support, each mapped by a section of the projection, provided the
weights allocated to the fiber sum to its original weight. -/
theorem exposure_redistributed (pi : B → A) (origin : E' → E) (D : E → Finset A)
    (f : E' → A ↪ B) (hsec : ∀ j i, pi (f j i) = i)
    (w : E → K) (w' : E' → K)
    (hw : ∀ i, (∑ j, if origin j = i then w' j else 0) = w i) (S : Finset A) :
    exposure (fun j => (D (origin j)).map (f j)) w' (preimageCoal pi S) = exposure D w S := by
  unfold exposure
  simp_rw [cutCount_map_preimage pi _ (hsec _)]
  calc
    _ = ∑ j, ∑ i, if origin j = i then (cutCount (D i) S : K) * w' j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      simp
    _ = ∑ i, ∑ j, if origin j = i then (cutCount (D i) S : K) * w' j else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hw i, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp_all

omit [DecidableEq E] [Fintype E'] in
theorem exposure_internal_zero (pi : B → A) (D : E → Finset B) (w : E → K)
    (hf : ∀ e, ∃ i, ∀ j ∈ D e, pi j = i) (S : Finset A) :
    exposure D w (preimageCoal pi S) = 0 := by
  unfold exposure
  apply Finset.sum_eq_zero
  intro e _
  obtain ⟨i,hi⟩ := hf e
  rw [same_block_cutCount_zero pi _ _ _ hi]
  simp

end Exposure

section Transport

variable {A B P P' H H' K : Type*} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]
variable [Fintype P] [Fintype P'] [Fintype H] [Fintype H']
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [Fintype A] [Fintype B] [Fintype P] [Fintype P'] [Fintype H] in
theorem triple_exposure_le_twice (D : H' → Finset B) (b : H' → K)
    (hd : ∀ e, (D e).card=3) (hb : ∀ e, 0 ≤ b e) (S : Finset B) :
    exposure D b S ≤ 2*(∑ e, b e) := by
  unfold exposure
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have h := RoundThree.RankCover.cutCount_le_pred (D e) S
  rw [hd e] at h
  have h2 : (cutCount (D e) S : K) ≤ 2 := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right h2 (hb e)

variable (pi : B → A)
variable (DP : P → Finset A) (DH : H → Finset A) (w : P → K) (b : H → K)
variable (DP' : P' → Finset B) (DH' : H' → Finset B) (w' : P' → K) (b' : H' → K)

omit [Fintype A] in
/-- For a full-fiber coalition the real Shapley deficit is identical;
a nonrespecting one cannot block below the stated explicit tie screen.
The two exposure equalities can be discharged by `exposure_redistributed`
and `exposure_internal_zero`, rather than assuming coalition slack. -/
theorem blocker_decodes (hp : ∀ e, (DP e).card=2) (hh : ∀ e, (DH e).card=3)
    (hp' : ∀ e, (DP' e).card=2) (hh' : ∀ e, (DH' e).card=3) (hb' : ∀ e,0≤b' e)
    (hP : ∀ S, exposure DP' w' (preimageCoal pi S)=exposure DP w S)
    (hH : ∀ S, exposure DH' b' (preimageCoal pi S)=exposure DH b S)
    (lam L : K) (hl : 0≤lam) (hgap : 4*lam*(∑ e,b' e) < 3*L)
    (screen : ∀ S, (∃ T, S=preimageCoal pi T) ∨ L≤exposure DP' w' S)
    (S : Finset B)
    (hbad : (∑ j ∈ S, signedShapley DP' DH' w' b' lam j)<signedWorth DP' DH' w' b' lam S) :
    ∃ T, S=preimageCoal pi T ∧
      (∑ i ∈ T, signedShapley DP DH w b lam i)<signedWorth DP DH w b lam T := by
  have hbad' := (signed_block_iff DP' DH' w' b' lam hp' hh' S).mp hbad
  rcases screen S with ⟨T,rfl⟩ | hL
  · refine ⟨T,rfl,(signed_block_iff DP DH w b lam hp hh T).mpr ?_⟩
    simpa [hP T,hH T] using hbad'
  · have hB := triple_exposure_le_twice DH' b' hh' hb' S
    have hmul := mul_le_mul_of_nonneg_left hB (show 0≤2*lam by positivity)
    exfalso
    nlinarith only [hgap,hL,hbad',hmul]

theorem shapley_core_iff_block (hp : ∀ e, (DP e).card=2) (hh : ∀ e, (DH e).card=3)
    (hp' : ∀ e, (DP' e).card=2) (hh' : ∀ e, (DH' e).card=3) (hb' : ∀ e,0≤b' e)
    (hP : ∀ S, exposure DP' w' (preimageCoal pi S)=exposure DP w S)
    (hH : ∀ S, exposure DH' b' (preimageCoal pi S)=exposure DH b S)
    (lam L : K) (hl : 0≤lam) (hgap : 4*lam*(∑ e,b' e) < 3*L)
    (screen : ∀ S, (∃ T, S=preimageCoal pi T) ∨ L≤exposure DP' w' S) :
    inCore (signedWorth DP' DH' w' b' lam) (signedShapley DP' DH' w' b' lam) ↔
    inCore (signedWorth DP DH w b lam) (signedShapley DP DH w b lam) := by
  constructor
  · intro h
    apply (signed_core_iff DP DH w b lam hp hh).mpr
    intro T
    have hs := (signed_core_iff DP' DH' w' b' lam hp' hh').mp h (preimageCoal pi T)
    simpa [hP T,hH T] using hs
  · intro h
    apply (signed_core_iff DP' DH' w' b' lam hp' hh').mpr
    intro S
    by_contra! hbad
    have hb := (signed_block_iff DP' DH' w' b' lam hp' hh' S).mpr hbad
    obtain ⟨T,_,hT⟩ := blocker_decodes pi DP DH w b DP' DH' w' b' hp hh hp' hh' hb' hP hH lam L hl hgap screen S hb
    exact (not_lt_of_ge (h.2 T)) hT

end Transport

#print axioms cutCount_map_preimage
#print axioms exposure_redistributed
#print axioms exposure_internal_zero
#print axioms blocker_decodes
#print axioms shapley_core_iff_block

end ShapleySigned.RoundThree.BlockLift
