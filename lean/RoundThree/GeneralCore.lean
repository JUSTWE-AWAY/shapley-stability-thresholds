import RoundThree.ConnectedEnergy

/-! Both true-core oriented constraints in the actual anchored model,
and the capacity-split sufficient certificate for arbitrary reward graphs.
Unlike the Shapley-only identities, the payoff here is an arbitrary
efficient allocation. -/

open scoped BigOperators

namespace ShapleySigned.RoundThree.GeneralCore

variable {V E K : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (G : Anchored V E K)

def satPay (p : Option V → K) (T : Finset V) : K := ∑ i, p (some i) * bit T i

def inside (g : E → K) (T : Finset V) : K := ∑ e, g e * (bit T (G.u e) * bit T (G.v e))

def touching (g : E → K) (T : Finset V) : K :=
  ∑ e, g e * (bit T (G.u e) + bit T (G.v e) - bit T (G.u e) * bit T (G.v e))

def spoke (T : Finset V) : K := ∑ i, G.s i * bit T i

omit [Fintype E] [LinearOrder K] [IsStrictOrderedRing K] in
theorem sum_out_pay (p : Option V → K) (T : Finset V) :
    (∑ j ∈ Anchored.outCoal T, p j) = satPay p T := by
  unfold Anchored.outCoal satPay
  rw [Finset.sum_filter,Fintype.sum_option]
  simp only [Anchored.outFlag, Bool.false_eq_true, ite_false, zero_add, decide_eq_true_eq]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ T <;> simp [bit,h]

omit [Fintype E] [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem out_compl (T : Finset V) : (Anchored.outCoal T)ᶜ = Anchored.inCoal T := by
  ext j
  cases j <;> simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem worth_out (lam : K) (T : Finset V) : G.gameWorth lam (Anchored.outCoal T)=inside G G.w T := by
  unfold Anchored.gameWorth signedWorth worth inside
  rw [Fintype.sum_sum_type]
  have h1 (i : V) : termWorth (G.pairs (.inl i)) (Anchored.outCoal T) (G.pairWeight (.inl i)) = 0 := by
    simp [termWorth,Anchored.pairs,Finset.insert_subset_iff]
  have h2 (e : E) : termWorth (G.triples e) (Anchored.outCoal T) (G.b e) = 0 := by
    simp [termWorth,Anchored.triples,Finset.insert_subset_iff]
  have h3 (e : E) : termWorth (G.pairs (.inr e)) (Anchored.outCoal T) (G.pairWeight (.inr e)) =
      G.w e * (bit T (G.u e) * bit T (G.v e)) := by
    by_cases hu : G.u e ∈ T <;> by_cases hv : G.v e ∈ T <;>
      simp [termWorth,Anchored.pairs,Anchored.pairWeight,Finset.insert_subset_iff,bit,hu,hv]
  simp_rw [h1,h2,h3]
  simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem worth_in (lam : K) (T : Finset V) : G.gameWorth lam (Anchored.inCoal T)=
    (∑ i,G.s i*(1-bit T i)) + ∑ e,(G.w e-lam*G.b e)*((1-bit T (G.u e))*(1-bit T (G.v e))) := by
  unfold Anchored.gameWorth signedWorth worth
  rw [Fintype.sum_sum_type]
  have h1 (i : V) : termWorth (G.pairs (.inl i)) (Anchored.inCoal T) (G.pairWeight (.inl i)) =
      G.s i*(1-bit T i) := by
    by_cases h : i ∈ T <;> simp [termWorth,Anchored.pairs,Anchored.pairWeight,Finset.insert_subset_iff,bit,h]
  have h2 (e : E) : termWorth (G.triples e) (Anchored.inCoal T) (G.b e) =
      G.b e*((1-bit T (G.u e))*(1-bit T (G.v e))) := by
    by_cases hu : G.u e ∈ T <;> by_cases hv : G.v e ∈ T <;>
      simp [termWorth,Anchored.triples,Finset.insert_subset_iff,bit,hu,hv]
  have h3 (e : E) : termWorth (G.pairs (.inr e)) (Anchored.inCoal T) (G.pairWeight (.inr e)) =
      G.w e*((1-bit T (G.u e))*(1-bit T (G.v e))) := by
    by_cases hu : G.u e ∈ T <;> by_cases hv : G.v e ∈ T <;>
      simp [termWorth,Anchored.pairs,Anchored.pairWeight,Finset.insert_subset_iff,bit,hu,hv]
  simp_rw [h1,h2,h3]
  rw [add_sub_assoc,Finset.mul_sum,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem worth_grand (lam : K) : G.gameWorth lam Finset.univ = (∑ i,G.s i)+(∑ e,(G.w e-lam*G.b e)) := by
  have h : Anchored.inCoal (∅ : Finset V) = Finset.univ := by
    ext j
    cases j <;> simp
  simpa [h,bit,Finset.sum_sub_distrib] using worth_in G lam (∅ : Finset V)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem remaining_worth (lam : K) (T : Finset V) : G.gameWorth lam Finset.univ-G.gameWorth lam (Anchored.inCoal T) =
    spoke G T + touching G (fun e => G.w e-lam*G.b e) T := by
  rw [worth_grand,worth_in]
  unfold spoke touching
  rw [add_sub_add_comm,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl; intro i _; ring
  · apply Finset.sum_congr rfl; intro e _; ring

theorem inCore_iff_oriented (lam : K) (p : Option V → K)
    (heff : (∑ j,p j)=G.gameWorth lam Finset.univ) : inCore (G.gameWorth lam) p ↔
      (∀ T, inside G G.w T ≤ satPay p T) ∧
      (∀ T, satPay p T ≤ spoke G T+touching G (fun e => G.w e-lam*G.b e) T) := by
  have hcomp (T : Finset V) : (∑ j ∈ Anchored.inCoal T,p j)=G.gameWorth lam Finset.univ-satPay p T := by
    have h := Finset.sum_add_sum_compl (Anchored.outCoal T) p
    rw [out_compl,sum_out_pay,heff] at h
    linarith only [h]
  constructor
  · intro hc
    constructor
    · intro T
      simpa [worth_out,sum_out_pay] using hc.2 (Anchored.outCoal T)
    · intro T
      have h := hc.2 (Anchored.inCoal T)
      rw [hcomp] at h
      linarith only [h,remaining_worth G lam T]
  · rintro ⟨hlo,hup⟩
    refine ⟨heff,?_⟩
    intro U
    rcases Anchored.coalition_cases U with ⟨T,rfl⟩ | ⟨T,rfl⟩
    · simpa [worth_out,sum_out_pay] using hlo T
    · rw [hcomp]
      linarith only [hup T,remaining_worth G lam T]

def splitPay (lam : K) (x y : E → K) : Option V → K
  | none => (∑ i,G.s i)-lam*(∑ e,G.b e)
  | some i => outgoing G.u y i + outgoing G.v x i

def cutSplit (x y : E → K) (T : Finset V) : K := ∑ e,
   (x e*(bit T (G.u e)*(1-bit T (G.v e))) + y e*(bit T (G.v e)*(1-bit T (G.u e))))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem satPay_split (lam : K) (x y : E → K) (T : Finset V) : satPay (splitPay G lam x y) T =
    ∑ e, (y e*bit T (G.u e)+x e*bit T (G.v e)) := by
  unfold satPay
  simp only [splitPay,add_mul]
  rw [Finset.sum_add_distrib,sum_outgoing,sum_outgoing,← Finset.sum_add_distrib]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem split_eff (lam : K) (x y : E → K) (hxy : ∀ e,x e+y e=G.w e) :
    (∑ j,splitPay G lam x y j)=G.gameWorth lam Finset.univ := by
  have h := satPay_split G lam x y Finset.univ
  simp only [satPay,bit,Finset.mem_univ,ite_true,mul_one] at h
  rw [Fintype.sum_option,worth_grand,h]
  simp only [splitPay]
  simp_rw [add_comm (y _) (x _) ,hxy]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem touching_sub_pay (lam : K) (x y : E → K) (hxy : ∀ e,x e+y e=G.w e) (T : Finset V) :
    touching G G.w T-satPay (splitPay G lam x y) T = cutSplit G x y T := by
  rw [satPay_split]
  unfold touching cutSplit
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [← hxy e]
  ring

theorem split_lower (lam : K) (x y : E → K) (hxy : ∀ e,x e+y e=G.w e)
    (hx : ∀ e,0≤x e) (hy : ∀ e,0≤y e) (T : Finset V) :
    inside G G.w T ≤ satPay (splitPay G lam x y) T := by
  rw [satPay_split]
  unfold inside
  apply Finset.sum_le_sum
  intro e _
  rw [← hxy e]
  by_cases hu : G.u e ∈ T <;> by_cases hv : G.v e ∈ T <;>
    simp [bit,hu,hv,hx e,hy e,add_comm]

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem touching_linear (lam : K) (T : Finset V) :
    touching G (fun e => G.w e-lam*G.b e) T=touching G G.w T-lam*touching G G.b T := by
  unfold touching
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- Exact oriented capacity criterion for the concrete allocated split.
The global existence of an appropriate split from an arbitrary core is
proved via flow in the mathematical manuscript, not assumed here. -/
theorem split_inCore_iff_directed (lam : K) (x y : E → K) (hxy : ∀ e,x e+y e=G.w e)
    (hx : ∀ e,0≤x e) (hy : ∀ e,0≤y e) :
    inCore (G.gameWorth lam) (splitPay G lam x y) ↔
    ∀ T, lam*touching G G.b T ≤ spoke G T+cutSplit G x y T := by
  rw [inCore_iff_oriented G lam _ (split_eff G lam x y hxy)]
  constructor
  · rintro ⟨_,h⟩ T
    have he := h T
    rw [touching_linear] at he
    linarith only [he,touching_sub_pay G lam x y hxy T]
  · intro h; refine ⟨split_lower G lam x y hxy hx hy,?_⟩
    intro T
    rw [touching_linear]
    linarith only [h T,touching_sub_pay G lam x y hxy T]

#print axioms inCore_iff_oriented
#print axioms split_eff
#print axioms split_inCore_iff_directed

end ShapleySigned.RoundThree.GeneralCore
