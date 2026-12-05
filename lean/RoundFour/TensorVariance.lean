module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Finite product variance, proved from finite sums.  This uses no
asymptotic or probability-library result; it is the soundness inequality in
the Cartesian inverse reduction. -/

open scoped BigOperators

namespace ShapleySigned.RoundFour.Tensor

variable {A B K : Type*} [Fintype A] [Fintype B]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def avg (f : A → K) : K := (∑ i, f i) / (Fintype.card A : K)

def variance (f : A → K) : K := avg (fun i => (f i)^2) - (avg f)^2

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem avg_add (f g : A → K) : avg (fun i => f i+g i) = avg f+avg g := by
  simp [avg,Finset.sum_add_distrib,add_div]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem avg_sub (f g : A → K) : avg (fun i => f i-g i) = avg f-avg g := by
  simp [avg,Finset.sum_sub_distrib,sub_div]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem avg_mul_left (c : K) (f : A → K) : avg (fun i => c*f i) = c*avg f := by
  unfold avg
  rw [← Finset.mul_sum,mul_div_assoc]

theorem avg_const [Nonempty A] (c : K) : avg (fun _ : A => c) = c := by
  have h : (Fintype.card A : K) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [avg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

theorem avg_nonneg (f : A → K) (h : ∀ i, 0 ≤ f i) : 0 ≤ avg f := by
  exact div_nonneg (Finset.sum_nonneg (fun i _ => h i)) (Nat.cast_nonneg _)

theorem avg_mono {f g : A → K} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem avg_comm (f : A → B → K) : avg (fun a => avg (fun b => f a b)) =
    avg (fun b => avg (fun a => f a b)) := by
  calc
    _ = (∑ a : A, ∑ b : B, f a b) / ((Fintype.card B : K)*(Fintype.card A : K)) := by
      unfold avg
      rw [← Finset.sum_div,div_div]
    _ = (∑ b : B, ∑ a : A, f a b) / ((Fintype.card A : K)*(Fintype.card B : K)) := by
      rw [Finset.sum_comm,mul_comm]
    _ = _ := by
      unfold avg
      rw [← Finset.sum_div,div_div]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem avg_prod_left (f : A × B → K) : avg f = avg (fun a => avg (fun b => f (a,b))) := by
  unfold avg
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div,div_div]
  rw [mul_comm (Fintype.card A : K) (Fintype.card B : K)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem avg_prod_right (f : A × B → K) : avg f = avg (fun b => avg (fun a => f (a,b))) :=
  (avg_prod_left f).trans (avg_comm (fun a b => f (a,b)))

theorem variance_centered [Nonempty A] (f : A → K) :
    variance f = avg (fun a => (f a - avg f)^2) := by
  have hid : (fun a => (f a - avg f)^2) =
      (fun a => (f a)^2-(2*avg f)*f a+(avg f)^2) := by
    funext a
    ring
  rw [hid,avg_add,avg_sub,avg_mul_left,avg_const]
  unfold variance
  ring

theorem variance_nonneg [Nonempty A] (f : A → K) : 0 ≤ variance f := by
  rw [variance_centered]
  exact avg_nonneg _ (fun a => sq_nonneg _)

theorem avg_jensen_sq [Nonempty A] (f : A → K) : (avg f)^2 ≤ avg (fun a => (f a)^2) :=
  sub_nonneg.mp (variance_nonneg f)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem variance_split (f : A × B → K) : variance f =
    avg (fun b => variance (fun a => f (a,b))) + variance (fun b => avg (fun a => f (a,b))) := by
  unfold variance
  rw [avg_prod_right (fun x => (f x)^2),avg_prod_right f,avg_sub]
  ring

theorem variance_mean_le_mean_variance [Nonempty A] [Nonempty B] (f : A × B → K) :
    variance (fun b => avg (fun a => f (a,b))) ≤ avg (fun a => variance (fun b => f (a,b))) := by
  let μ : A → K := fun a => avg (fun b => f (a,b))
  let g : B → K := fun b => avg (fun a => f (a,b))
  have hμ : avg μ = avg g := avg_comm (fun a b => f (a,b))
  have hcenter (b : B) : avg (fun a => f (a,b)-μ a) = g b-avg g := by
    rw [avg_sub,hμ]
  change variance g ≤ _
  rw [variance_centered]
  calc
    _ ≤ avg (fun b => avg (fun a => (f (a,b)-μ a)^2)) := by
      apply avg_mono
      intro b
      rw [← hcenter b]
      exact avg_jensen_sq _
    _ = avg (fun a => avg (fun b => (f (a,b)-μ a)^2)) :=
      avg_comm (fun b a => (f (a,b)-μ a)^2)
    _ = _ := by
      apply congrArg avg
      funext a
      exact (variance_centered (fun b => f (a,b))).symm

theorem two_coordinate_variance [Nonempty A] [Nonempty B] (f : A × B → K) :
    variance f ≤ avg (fun b => variance (fun a => f (a,b))) +
      avg (fun a => variance (fun b => f (a,b))) := by
  rw [variance_split]
  exact add_le_add_right (variance_mean_le_mean_variance f) _

universe u

def Domain (V : Type u) : Nat → Type u
  | 0 => PUnit
  | n+1 => V × Domain V n

instance domainFintype {V : Type u} [Fintype V] (n : Nat) : Fintype (Domain V n) := by
  induction n with
  | zero => change Fintype PUnit; infer_instance
  | succ n ih =>
    change Fintype (V × Domain V n)
    letI := ih
    infer_instance

instance domainNonempty {V : Type u} [Nonempty V] (n : Nat) : Nonempty (Domain V n) := by
  induction n with
  | zero => change Nonempty PUnit; infer_instance
  | succ n ih =>
    change Nonempty (V × Domain V n)
    rcases ih with ⟨t⟩
    rcases (inferInstance : Nonempty V) with ⟨v⟩
    exact ⟨(v,t)⟩

def influence {V : Type u} [Fintype V] : ∀ n, (Domain V n → K) → K
  | 0, _ => 0
  | n+1, f => avg (fun t : Domain V n => variance (fun v : V => f (v,t))) +
      avg (fun v : V => influence n (fun t : Domain V n => f (v,t)))

/-- Finite Cartesian variance tensorization for every real-valued (or ordered
field-valued) function, not just set indicators. The sum over conditional
coordinate variances is represented recursively by `influence`. -/
theorem variance_tensor_le {V : Type u} [Fintype V] [Nonempty V]
    (n : Nat) (f : Domain V n → K) : variance f ≤ influence n f := by
  induction n with
  | zero =>
    have hf : f = fun _ => f (PUnit.unit : Domain V 0) := by
      funext x
      congr 1
    rw [hf]
    simp only [influence,variance,avg_const,sub_self]
    exact le_rfl
  | succ n ih =>
    change variance f ≤ avg (fun t : Domain V n => variance (fun v : V => f (v,t))) +
      avg (fun v : V => influence n (fun t : Domain V n => f (v,t)))
    refine (two_coordinate_variance f).trans ?_
    exact add_le_add_right (avg_mono (fun v => ih (fun t => f (v,t)))) _

#print axioms variance_centered
#print axioms variance_split
#print axioms variance_mean_le_mean_variance
#print axioms variance_tensor_le

end ShapleySigned.RoundFour.Tensor
