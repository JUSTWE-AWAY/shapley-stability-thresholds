module
public import RoundFour.TensorEnergy
public import RoundFour.CompleteCounting
import Mathlib.Tactic.Ring

@[expose] public section

/-! Explicit recursive Cartesian supply graph.  The base edge weights may
already be normalized by |V|^2.  Each new copy carries exactly the inverse
fiber-size factor, and the kernel proves its energy is the section energy. -/

open scoped BigOperators

namespace ShapleySigned.RoundFour.Tensor

universe u v

structure Graph (V : Type u) (E : Type v) (K : Type*) where
  u : E → V
  v : E → V
  distinct : ∀ e, u e ≠ v e
  w : E → K

variable {V : Type u} {E : Type v} {K : Type*}
variable [Fintype V] [Fintype E] [Field K]

def Graph.energy (H : Graph V E K) (f : V → K) : K :=
  ∑ e, H.w e * (f (H.u e)+f (H.v e)-2*f (H.u e)*f (H.v e))

def EdgeDomain (V : Type u) (E : Type v) : Nat → Type (max u v)
  | 0 => PEmpty
  | n+1 => (E × Domain V n) ⊕ (V × EdgeDomain V E n)

instance edgeDomainFintype (n : Nat) : Fintype (EdgeDomain V E n) := by
  induction n with
  | zero => change Fintype PEmpty; infer_instance
  | succ n ih =>
    change Fintype ((E × Domain V n) ⊕ (V × EdgeDomain V E n))
    letI := ih
    infer_instance

def Graph.product (H : Graph V E K) : ∀ n, Graph (Domain V n) (EdgeDomain V E n) K
  | 0 => {u := fun e => PEmpty.elim e
          v := fun e => PEmpty.elim e
          distinct := fun e => PEmpty.elim e
          w := fun e => PEmpty.elim e}
  | n+1 =>
    let C := H.product n
    {u := fun e => match e with
      | .inl (z,t) => (H.u z,t)
      | .inr (i,z) => (i,C.u z)
     v := fun e => match e with
      | .inl (z,t) => (H.v z,t)
      | .inr (i,z) => (i,C.v z)
     distinct := by
      intro e
      cases e with
      | inl e => exact fun h => H.distinct e.1 (congrArg Prod.fst h)
      | inr e => exact fun h => C.distinct e.2 (congrArg Prod.snd h)
     w := fun e => match e with
      | .inl (z,_) => H.w z / (Fintype.card (Domain V n) : K)
      | .inr (_,z) => C.w z / (Fintype.card V : K)}

theorem Graph.product_energy (H : Graph V E K) (n : Nat) (f : Domain V n → K) :
    (H.product n).energy f = sectionEnergy H.energy n f := by
  induction n with
  | zero =>
    change (∑ e : PEmpty, _) = 0
    exact Finset.sum_eq_zero (fun e _ => PEmpty.elim e)
  | succ n ih =>
    unfold Graph.energy
    change (∑ e : ((E × Domain V n) ⊕ (V × EdgeDomain V E n)), _) = _
    rw [Fintype.sum_sum_type]
    simp only [Graph.product]
    rw [Fintype.sum_prod_type_right,Fintype.sum_prod_type]
    change _ = avg (fun t : Domain V n => H.energy (fun i : V => f (i,t))) +
      avg (fun i : V => sectionEnergy H.energy n (fun t : Domain V n => f (i,t)))
    congr 1
    · unfold avg
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro t _
      unfold Graph.energy
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro e _
      ring
    · unfold avg
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [← ih (fun t => f (i,t))]
      unfold Graph.energy
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro e _
      ring

theorem domain_card (n : Nat) : Fintype.card (Domain V n) = (Fintype.card V)^n := by
  induction n with
  | zero => change Fintype.card PUnit = _; simp
  | succ n ih =>
    change Fintype.card (V × Domain V n) = _
    rw [Fintype.card_prod,ih,pow_succ,mul_comm]

variable [LinearOrder K] [IsStrictOrderedRing K]

omit [Fintype E] in
theorem Graph.product_weight_nonneg (H : Graph V E K) (hw : ∀ e, 0 ≤ H.w e)
    (n : Nat) : ∀ e, 0 ≤ (H.product n).w e := by
  induction n with
  | zero => intro e; exact nomatch e
  | succ n ih =>
    intro e
    cases e with
    | inl e => exact div_nonneg (hw e.1) (Nat.cast_nonneg _)
    | inr e => exact div_nonneg (ih e.2) (Nat.cast_nonneg _)

theorem Graph.product_sound [Nonempty V] (H : Graph V E K) {σ : K} (hσ : 0 ≤ σ)
    (hE : ∀ f : V → K, binary f → σ*variance f ≤ H.energy f)
    (n : Nat) (f : Domain V n → K) (hf : binary f) :
    σ*variance f ≤ (H.product n).energy f := by
  rw [H.product_energy]
  exact tensor_energy_sound H.energy hσ hE n f hf

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem Graph.energy_zero (H : Graph V E K) : H.energy (fun _ => 0) = 0 := by
  simp [Graph.energy]

theorem Graph.product_box [Nonempty V] (H : Graph V E K) (a : V → K) (ha : binary a)
    (n : Nat) : (H.product (n+1)).energy (box a (n+1)) = (↑(n+1):K)*(avg a)^n*H.energy a := by
  rw [H.product_energy]
  exact box_energy_exact H.energy H.energy_zero a ha n

#print axioms Graph.product_energy
#print axioms domain_card
#print axioms Graph.product_weight_nonneg
#print axioms Graph.product_sound
#print axioms Graph.product_box

end ShapleySigned.RoundFour.Tensor
