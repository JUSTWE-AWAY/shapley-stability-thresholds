module
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section

/-! Two-color completion yields an exact packing for fractional partial-color
covers. The edge identities are checked by the ordinary kernel on finite states;
the weighted graph inequalities hold for arbitrary linearly ordered fields. -/

open scoped BigOperators

namespace ShapleySigned.RoundFour.Fractional

def violates (neg a b : Bool) : ℕ := if a = (if neg then !b else b) then 0 else 1
def sel : Option Bool → ℕ | none => 0 | some _ => 1
def outside (x z : Option Bool) : ℕ := if x = none ∧ z = none then 1 else 0
def pcost (neg : Bool) (x z : Option Bool) : ℕ :=
  match x,z with
  | none,none => 0
  | some a,some b => 2 * violates neg a b
  | _,_ => 1
def replace (rev old : Bool) (x : Option Bool) : Bool :=
  match x with | none => old | some a => if rev then !a else a

theorem completion_identity (s a b : Bool) (x z : Option Bool) :
    violates s (replace false a x) (replace false b z) +
    violates s (replace true a x) (replace true b z) =
    2 * violates s a b * outside x z + pcost s x z := by
  cases x with
  | none =>
    cases z with
    | none => cases s <;> cases a <;> cases b <;> decide
    | some d => cases d <;> cases s <;> cases a <;> cases b <;> decide
  | some c =>
    cases z with
    | none => cases c <;> cases s <;> cases a <;> cases b <;> decide
    | some d => cases c <;> cases d <;> cases s <;> cases a <;> cases b <;> decide

theorem support_charge_bound (s a b : Bool) (x z : Option Bool) :
    violates s a b * (sel x + sel z) + 2 * violates s a b * outside x z ≤
    2 * violates s a b := by
  cases x <;> cases z <;> simp [sel, outside] <;> omega

variable {V E K : Type*} [Fintype E] [Fintype V]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (u v : E → V) (s : E → Bool) (w : E → K)

def fullCost (y : V → Bool) : K := ∑ e, w e * (violates (s e) (y (u e)) (y (v e)) : K)
def partialCost (x : V → Option Bool) : K := ∑ e, w e * (pcost (s e) (x (u e)) (x (v e)) : K)
def outerCost (y : V → Bool) (x : V → Option Bool) : K :=
  ∑ e, w e * ((violates (s e) (y (u e)) (y (v e)) * outside (x (u e)) (x (v e)) : ℕ) : K)
def packingMass (y : V → Bool) (x : V → Option Bool) : K :=
  ∑ e, w e * ((violates (s e) (y (u e)) (y (v e)) * (sel (x (u e)) + sel (x (v e))) : ℕ) : K)

omit [Fintype V] in
theorem sum_completion (y : V → Bool) (x : V → Option Bool) :
    fullCost u v s w (fun i => replace false (y i) (x i)) +
    fullCost u v s w (fun i => replace true (y i) (x i)) =
    2*outerCost u v s w y x + partialCost u v s w x := by
  unfold fullCost outerCost partialCost
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have h := congrArg (fun z : ℕ => (z : K)) (completion_identity (s e) (y (u e)) (y (v e)) (x (u e)) (x (v e)))
  push_cast at h ⊢
  nlinarith only [congrArg (fun z : K => w e * z) h]

omit [Fintype V] in
theorem sum_support_charge (hw : ∀ e, 0 ≤ w e) (y : V → Bool) (x : V → Option Bool) :
    packingMass u v s w y x + 2*outerCost u v s w y x ≤ 2*fullCost u v s w y := by
  unfold packingMass outerCost fullCost
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have hn := support_charge_bound (s e) (y (u e)) (y (v e)) (x (u e)) (x (v e))
  have h : (↑(violates (s e) (y (u e)) (y (v e)) * (sel (x (u e)) + sel (x (v e))) +
      2*violates (s e) (y (u e)) (y (v e)) * outside (x (u e)) (x (v e))) : K) ≤
      (↑(2*violates (s e) (y (u e)) (y (v e))) : K) := by exact_mod_cast hn
  push_cast at h ⊢
  have hh := mul_le_mul_of_nonneg_left h (hw e)
  nlinarith only [hh]

omit [Fintype V] in
theorem optimal_full_packing (hw : ∀ e, 0 ≤ w e) (y : V → Bool)
    (hopt : ∀ z : V → Bool, fullCost u v s w y ≤ fullCost u v s w z) (x : V → Option Bool) :
    packingMass u v s w y x ≤ partialCost u v s w x := by
  have h1 := hopt (fun i => replace false (y i) (x i))
  have h2 := hopt (fun i => replace true (y i) (x i))
  have hid := sum_completion u v s w y x
  have hc := sum_support_charge u v s w hw y x
  linarith only [h1,h2,hid,hc]

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem full_support_packing (y : V → Bool) :
    packingMass u v s w y (fun i => some (y i)) = 2*fullCost u v s w y := by
  unfold packingMass fullCost
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp [sel]
  ring

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem full_support_cost (y : V → Bool) :
    partialCost u v s w (fun i => some (y i)) = 2*fullCost u v s w y := by
  unfold partialCost fullCost
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp [pcost]
  ring

def badDegree [DecidableEq V] (y : V → Bool) (i : V) : K :=
  ∑ e, w e * (violates (s e) (y (u e)) (y (v e)) : K) *
    ((if i = u e then 1 else 0) + (if i = v e then 1 else 0))

omit [Fintype V] in
theorem badDegree_nonneg [DecidableEq V] (hw : ∀ e, 0 ≤ w e) (y : V → Bool) (i : V) :
    0 ≤ badDegree u v s w y i := by
  unfold badDegree
  apply Finset.sum_nonneg
  intro e _
  refine mul_nonneg (mul_nonneg (hw e) (Nat.cast_nonneg _)) ?_
  apply add_nonneg
  · split <;> norm_num
  · split <;> norm_num

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem vertex_packing_eq [DecidableEq V] (y : V → Bool) (x : V → Option Bool) :
    (∑ i, badDegree u v s w y i * (sel (x i) : K)) = packingMass u v s w y x := by
  classical
  unfold badDegree packingMass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have hsum : (∑ i, ((if i = u e then 1 else 0) + (if i = v e then 1 else 0)) *
      (sel (x i) : K)) = (sel (x (u e)) : K) + (sel (x (v e)) : K) := by
    simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, one_mul,zero_mul]
    simp
  calc
    _ = w e * (violates (s e) (y (u e)) (y (v e)) : K) *
        (∑ i, ((if i = u e then 1 else 0) + (if i = v e then 1 else 0)) * (sel (x i) : K)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [hsum]
      simp only [Nat.cast_mul, Nat.cast_add]
      ring

theorem exact_degree_packing [DecidableEq V] (hw : ∀ e, 0 ≤ w e) (y : V → Bool)
    (hopt : ∀ z : V → Bool, fullCost u v s w y ≤ fullCost u v s w z) :
    (∀ i, 0 ≤ badDegree u v s w y i) ∧
    (∑ i, badDegree u v s w y i) = 2 * fullCost u v s w y ∧
    (∀ x : V → Option Bool,
      (∑ i, badDegree u v s w y i * (sel (x i) : K)) ≤ partialCost u v s w x) := by
  refine ⟨badDegree_nonneg u v s w hw y,?_,?_⟩
  · have hh := vertex_packing_eq u v s w y (fun i => some (y i))
    simp only [sel, Nat.cast_one, mul_one] at hh
    exact hh.trans (full_support_packing u v s w y)
  · intro x
    rw [vertex_packing_eq]
    exact optimal_full_packing u v s w hw y hopt x

variable {A : Type*} [Fintype A]

/-- Weak packing/covering duality for an arbitrary finite indexed incidence
matrix, hence also for the support incidence matrix of the partial colorings. -/
theorem fractional_weak_duality (p : V → K) (theta c : A → K)
    (mem : A → V → K) (hp : ∀ i, 0 ≤ p i) (ht : ∀ a, 0 ≤ theta a)
    (hc : ∀ i, 1 ≤ ∑ a, theta a * mem a i)
    (hd : ∀ a, ∑ i, p i * mem a i ≤ c a) :
    (∑ i, p i) ≤ ∑ a, theta a * c a := by
  calc
    (∑ i, p i) ≤ ∑ i, p i * (∑ a, theta a * mem a i) := by
      apply Finset.sum_le_sum
      intro i _
      simpa using mul_le_mul_of_nonneg_left (hc i) (hp i)
    _ = ∑ a, theta a * (∑ i, p i * mem a i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ a, theta a * c a := Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hd a) (ht a))

omit [IsStrictOrderedRing K] in
theorem attained_full_cost : ∃ y : V → Bool, ∀ z : V → Bool,
    fullCost u v s w y ≤ fullCost u v s w z := by
  classical
  obtain ⟨y,_,hy⟩ := (Finset.univ : Finset (V → Bool)).exists_min_image
    (fullCost u v s w) Finset.univ_nonempty
  exact ⟨y,fun z => hy z (Finset.mem_univ z)⟩

/-- Every feasible partial-color fractional cover is at least twice the
optimal full uncut cost; the full optimum itself is a one-column cover. -/
theorem actual_fractional_cover_lower [DecidableEq V] (hw : ∀ e, 0 ≤ w e)
    (y : V → Bool) (hopt : ∀ z : V → Bool, fullCost u v s w y ≤ fullCost u v s w z)
    (col : A → (V → Option Bool)) (theta : A → K) (ht : ∀ a, 0 ≤ theta a)
    (hc : ∀ i, 1 ≤ ∑ a, theta a * (sel (col a i) : K)) :
    2 * fullCost u v s w y ≤ ∑ a, theta a * partialCost u v s w (col a) := by
  obtain ⟨hp,hm,hbound⟩ := exact_degree_packing u v s w hw y hopt
  rw [← hm]
  exact fractional_weak_duality (badDegree u v s w y) theta
    (fun a => partialCost u v s w (col a)) (fun a i => (sel (col a i) : K))
    hp ht hc (fun a => hbound (col a))

#print axioms completion_identity
#print axioms support_charge_bound
#print axioms optimal_full_packing
#print axioms full_support_packing
#print axioms full_support_cost
#print axioms exact_degree_packing
#print axioms fractional_weak_duality
#print axioms attained_full_cost
#print axioms actual_fractional_cover_lower

end ShapleySigned.RoundFour.Fractional
