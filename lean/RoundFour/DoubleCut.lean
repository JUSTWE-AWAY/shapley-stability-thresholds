import RoundThree.CutTransfer
import Mathlib.Data.Fintype.BigOperators

/-! Explicit construction of the signed two-sheet game and exact finite cut
identities. `Bool.true` is the positive copy; `neg` labels an opposite edge. -/

open scoped BigOperators

namespace ShapleySigned.RoundFour

structure SignedGraph (V E K : Type*) where
  u : E → V
  v : E → V
  distinct : ∀ e, u e ≠ v e
  neg : E → Bool
  w : E → K
  p : V → K

def valSign {K : Type*} [Zero K] [One K] [Neg K] : Option Bool → K
  | none => 0
  | some true => 1
  | some false => -1

def flipSign (neg v : Bool) : Bool := if neg then !v else v

def signedArg {K : Type*} [Neg K] (neg : Bool) (v : K) : K := if neg then -v else v

variable {V E K : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def cutBit (S : Finset V) (i j : V) : K :=
  bit S i + bit S j - 2 * bit S i * bit S j

omit [Fintype V] in
theorem cutBit_nonneg (S : Finset V) (i j : V) : 0 ≤ (cutBit S i j : K) := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> norm_num [cutBit, bit, hi, hj]

def labOf (S : Finset (V × Bool)) (i : V) : Option Bool :=
  if (i,true) ∈ S then (if (i,false) ∈ S then none else some true)
  else (if (i,false) ∈ S then some false else none)

def encodeLab (x : V → Option Bool) : Finset (V × Bool) :=
  Finset.univ.filter (fun z => x z.1 = some z.2)

namespace SignedGraph

variable (H : SignedGraph V E K)

def liftGame (M : K) : Anchored (V × Bool) (V ⊕ (E × Bool)) K where
  u := fun z => match z with
    | .inl i => (i, false)
    | .inr (e,j) => (H.u e, j)
  v := fun z => match z with
    | .inl i => (i, true)
    | .inr (e,j) => (H.v e, flipSign (H.neg e) j)
  distinct := by
    intro z
    cases z with
    | inl i => simp
    | inr z =>
      obtain ⟨e,j⟩ := z
      intro h
      exact H.distinct e (congrArg Prod.fst h)
  s := fun z => M * H.p z.1
  w := fun z => match z with
    | .inl _ => 0
    | .inr (e,_) => H.w e
  b := fun z => match z with
    | .inl i => H.p i
    | .inr _ => 0

def mass (S : Finset (V × Bool)) : K :=
  ∑ i, H.p i * (bit S (i,false) + bit S (i,true))

def matchCut (S : Finset (V × Bool)) : K :=
  ∑ i, H.p i * cutBit S (i,false) (i,true)

def supplyTerm (S : Finset (V × Bool)) (e : E) : K :=
  cutBit S (H.u e,true) (H.v e,flipSign (H.neg e) true) +
  cutBit S (H.u e,false) (H.v e,flipSign (H.neg e) false)

def supply (S : Finset (V × Bool)) : K := ∑ e, H.w e * H.supplyTerm S e

def labMass (x : V → Option Bool) : K := ∑ i, H.p i * |valSign (x i)|

def labCost (x : V → Option Bool) : K :=
  ∑ e, H.w e * |valSign (x (H.u e)) - signedArg (H.neg e) (valSign (x (H.v e)))|

def labRatio (x : V → Option Bool) : K := H.labCost x / H.labMass x

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem liftDemand (M : K) (S : Finset (V × Bool)) :
    (H.liftGame M).outDemand S = H.mass S := by
  unfold Anchored.outDemand mass
  simp [liftGame]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem liftCut (M : K) (S : Finset (V × Bool)) :
    (H.liftGame M).penaltyCut S = H.matchCut S := by
  unfold Anchored.penaltyCut matchCut cutBit
  simp [liftGame]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem liftBase (M : K) (S : Finset (V × Bool)) :
    (H.liftGame M).baseCut S = M * H.mass S + H.supply S := by
  unfold Anchored.baseCut
  have hsp : (∑ i : V × Bool, (H.liftGame M).s i * bit S i) = M * H.mass S := by
    rw [mass, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    simp only [liftGame]
    ring
  rw [hsp, supply, Fintype.sum_sum_type]
  simp only [liftGame, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  unfold supplyTerm cutBit
  ring

omit [DecidableEq V] [Fintype V] [Fintype E] [IsStrictOrderedRing K] in
theorem lift_penalty_nonneg (hp : ∀ i, 0 ≤ H.p i) (M : K) :
    ∀ e, 0 ≤ (H.liftGame M).b e := by
  intro e
  cases e <;> simp [liftGame, hp]

omit [Fintype V] in
theorem supply_nonneg (hw : ∀ e, 0 ≤ H.w e) (S : Finset (V × Bool)) :
    0 ≤ H.supply S := by
  unfold supply supplyTerm
  exact Finset.sum_nonneg (fun e _ => mul_nonneg (hw e) (add_nonneg
    (cutBit_nonneg _ _ _) (cutBit_nonneg _ _ _)))

omit [DecidableEq V] [Fintype E] in
theorem labMass_nonneg (hp : ∀ i, 0 ≤ H.p i) (x : V → Option Bool) : 0 ≤ H.labMass x := by
  unfold labMass
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (abs_nonneg _))

omit [DecidableEq V] [Fintype E] in
theorem labMass_pos (hp : ∀ i, 0 < H.p i) (x : V → Option Bool)
    (hx : ∃ i, x i ≠ none) : 0 < H.labMass x := by
  obtain ⟨i,hi⟩ := hx
  have hlocal : 0 < H.p i * |(valSign (x i) : K)| := by
    cases h : x i with
    | none => exact (hi h).elim
    | some j => cases j <;> simpa [h, valSign] using hp i
  unfold labMass
  apply hlocal.trans_le
  exact Finset.single_le_sum (f := fun j : V => H.p j * |(valSign (x j) : K)|)
    (s := Finset.univ) (fun j _ => mul_nonneg (hp j).le (abs_nonneg _)) (Finset.mem_univ i)

omit [DecidableEq V] [Fintype V] in
theorem labCost_nonneg (hw : ∀ e, 0 ≤ H.w e) (x : V → Option Bool) : 0 ≤ H.labCost x := by
  unfold labCost
  exact Finset.sum_nonneg (fun e _ => mul_nonneg (hw e) (abs_nonneg _))

omit [Fintype E] in
theorem matchCut_labMass (S : Finset (V × Bool)) :
    H.matchCut S = H.labMass (labOf S) := by
  unfold matchCut labMass
  apply Finset.sum_congr rfl
  intro i _
  by_cases ht : (i,true) ∈ S <;> by_cases hf : (i,false) ∈ S <;>
    norm_num [cutBit, bit, labOf, valSign, ht, hf]

omit [Fintype V] [Fintype E] in
theorem lab_projection_edge (S : Finset (V × Bool)) (e : E) :
    |(valSign (labOf S (H.u e)) : K) - signedArg (H.neg e) (valSign (labOf S (H.v e)))| ≤
    H.supplyTerm S e := by
  cases hsign : H.neg e <;>
    by_cases ht : (H.u e,true) ∈ S <;> by_cases hf : (H.u e,false) ∈ S <;>
    by_cases jt : (H.v e,true) ∈ S <;> by_cases jf : (H.v e,false) ∈ S <;>
    norm_num [cutBit, bit, labOf, valSign, supplyTerm, signedArg, flipSign, hsign, ht, hf, jt, jf]

omit [Fintype V] in
theorem lab_projection_le (hw : ∀ e, 0 ≤ H.w e) (S : Finset (V × Bool)) :
    H.labCost (labOf S) ≤ H.supply S := by
  unfold labCost supply
  exact Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (H.lab_projection_edge S e) (hw e))

omit [Fintype E] in
theorem encode_mass (x : V → Option Bool) : H.mass (encodeLab x) = H.labMass x := by
  unfold mass labMass
  apply Finset.sum_congr rfl
  intro i _
  cases hx : x i with
  | none => norm_num [encodeLab, bit, valSign, hx]
  | some j => cases j <;> norm_num [encodeLab, bit, valSign, hx]

omit [Fintype E] in
theorem encode_matchCut (x : V → Option Bool) : H.matchCut (encodeLab x) = H.labMass x := by
  unfold matchCut labMass
  apply Finset.sum_congr rfl
  intro i _
  cases hx : x i with
  | none => norm_num [encodeLab, cutBit, bit, valSign, hx]
  | some j => cases j <;> norm_num [encodeLab, cutBit, bit, valSign, hx]

theorem encodeLab_of (x : V → Option Bool) : labOf (encodeLab x) = x := by
  funext i
  cases hx : x i with
  | none => simp [encodeLab, labOf, hx]
  | some j => cases j <;> simp [encodeLab, labOf, hx]

omit [Fintype E] in
theorem encode_edge (x : V → Option Bool) (e : E) :
    H.supplyTerm (encodeLab x) e =
      |(valSign (x (H.u e)) : K) - signedArg (H.neg e) (valSign (x (H.v e)))| := by
  have hu : x (H.u e) = none ∨ x (H.u e) = some true ∨ x (H.u e) = some false := by
    cases h : x (H.u e) with
    | none => exact Or.inl rfl
    | some k => cases k <;> simp
  have hv : x (H.v e) = none ∨ x (H.v e) = some true ∨ x (H.v e) = some false := by
    cases h : x (H.v e) with
    | none => exact Or.inl rfl
    | some k => cases k <;> simp
  rcases hu with hu|hu|hu <;> rcases hv with hv|hv|hv <;> cases hs : H.neg e <;>
    norm_num [encodeLab, supplyTerm, cutBit, bit, signedArg, flipSign, valSign, hu, hv, hs]

theorem encode_supply (x : V → Option Bool) : H.supply (encodeLab x) = H.labCost x := by
  unfold supply labCost
  apply Finset.sum_congr rfl
  intro e _
  rw [H.encode_edge]

omit [Fintype E] in
theorem full_mass (hp : ∀ i, 0 < H.p i) [Nonempty V] :
    0 < H.mass (Finset.univ : Finset (V × Bool)) := by
  unfold mass
  simp only [bit, Finset.mem_univ, ite_true, one_add_one_eq_two]
  exact Finset.sum_pos (fun i _ => mul_pos (hp i) (by norm_num)) Finset.univ_nonempty

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem full_supply : H.supply (Finset.univ : Finset (V × Bool)) = 0 := by
  unfold supply
  apply Finset.sum_eq_zero
  intro e _
  have hc : H.supplyTerm (Finset.univ : Finset (V × Bool)) e = 0 := by
    unfold supplyTerm cutBit
    simp only [bit, Finset.mem_univ, ite_true]
    ring
  rw [hc,mul_zero]

omit [Fintype E] in
theorem matchCut_pos_has_lab (S : Finset (V × Bool)) (h : 0 < H.matchCut S) :
    ∃ i, labOf S i ≠ none := by
  rw [H.matchCut_labMass] at h
  by_contra hn
  have hall : ∀ i, labOf S i = none := by
    intro i
    by_contra hi
    exact hn ⟨i,hi⟩
  have hz : H.labMass (labOf S) = 0 := by simp [labMass, hall, valSign]
  linarith

#print axioms liftBase
#print axioms matchCut_labMass
#print axioms lab_projection_le
#print axioms encode_mass
#print axioms encode_matchCut
#print axioms encode_supply

end SignedGraph
end ShapleySigned.RoundFour
