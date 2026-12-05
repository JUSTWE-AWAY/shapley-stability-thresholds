import ShapleySigned.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exact finite weighted independent-set transfer via twice subdivision.
The variables for auxiliary gadget vertices are explicit Boolean pairs;
validity checks the three edges of each length-three path. The theorem
proves both directions and optimizer decoding at every terminal assignment. -/

open scoped BigOperators

namespace ShapleySigned.RoundThree.IndependentTransfer

variable {V E K : Type*} [Fintype V] [Fintype E]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def pathValid (x y : Bool) (z : Bool × Bool) : Prop :=
  (x && z.1) = false ∧ (z.1 && z.2) = false ∧ (z.2 && y) = false

def bestAux (x y : Bool) : Bool × Bool := if x then (false, !y) else (true, false)

def auxWeight (p : K) (z : Bool × Bool) : K :=
  (if z.1 then p else 0) + (if z.2 then p else 0)

def conflictWeight (p : K) (x y : Bool) : K := if x && y then p else 0

theorem bestAux_valid (x y : Bool) : pathValid x y (bestAux x y) := by
  cases x <;> cases y <;> simp [pathValid, bestAux]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem bestAux_weight (p : K) (x y : Bool) :
    auxWeight p (bestAux x y) = p - conflictWeight p x y := by
  cases x <;> cases y <;> simp [auxWeight, bestAux, conflictWeight]

theorem auxWeight_le (p : K) (hp : 0 ≤ p) (x y : Bool) (z : Bool × Bool)
    (hv : pathValid x y z) : auxWeight p z ≤ p - conflictWeight p x y := by
  rcases z with ⟨l,r⟩
  cases x <;> cases y <;> cases l <;> cases r <;>
    simp [pathValid, auxWeight, conflictWeight] at * <;> linarith

def extensionValid (u v : E → V) (S : V → Bool) (Z : E → Bool × Bool) : Prop :=
  ∀ e, pathValid (S (u e)) (S (v e)) (Z e)

def bestExtension (u v : E → V) (S : V → Bool) : E → Bool × Bool :=
  fun e => bestAux (S (u e)) (S (v e))

def softValue (u v : E → V) (r : V → K) (p : E → K) (S : V → Bool) : K :=
  (∑ i, if S i then r i else 0) - ∑ e, conflictWeight (p e) (S (u e)) (S (v e))

def extensionValue (r : V → K) (p : E → K) (S : V → Bool) (Z : E → Bool × Bool) : K :=
  (∑ i, if S i then r i else 0) + ∑ e, auxWeight (p e) (Z e)

omit [Fintype V] [Fintype E] in
theorem bestExtension_valid (u v : E → V) (S : V → Bool) :
    extensionValid u v S (bestExtension u v S) := by
  intro e
  exact bestAux_valid _ _

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Every fixed set of original terminals has a valid extension of this
exact weight, independent of graph size, signs of unaries or overlaps. -/
theorem bestExtension_weight (u v : E → V) (r : V → K) (p : E → K) (S : V → Bool) :
    extensionValue r p S (bestExtension u v S) = (∑ e, p e) + softValue u v r p S := by
  unfold extensionValue softValue bestExtension
  simp_rw [bestAux_weight, Finset.sum_sub_distrib]
  ring

/-- No valid auxiliary choice can beat the explicit per-edge optimum. -/
theorem extensionValue_le (u v : E → V) (r : V → K) (p : E → K) (hp : ∀ e, 0 ≤ p e)
    (S : V → Bool) (Z : E → Bool × Bool) (hv : extensionValid u v S Z) :
    extensionValue r p S Z ≤ (∑ e, p e) + softValue u v r p S := by
  have h : (∑ e, auxWeight (p e) (Z e)) ≤ ∑ e, (p e - conflictWeight (p e) (S (u e)) (S (v e))) := by
    apply Finset.sum_le_sum
    intro e _
    exact auxWeight_le _ (hp e) _ _ _ (hv e)
  rw [Finset.sum_sub_distrib] at h
  unfold extensionValue softValue
  linarith

/-- Exact threshold decision equivalence and decoding of any better
independent extension to a better original terminal assignment. -/
theorem soft_gt_iff_extension_gt (u v : E → V) (r : V → K) (p : E → K) (hp : ∀ e, 0 ≤ p e)
    (bound : K) : (∃ S : V → Bool, bound < softValue u v r p S) ↔
      ∃ (S : V → Bool) (Z : E → Bool × Bool), extensionValid u v S Z ∧
        (∑ e, p e) + bound < extensionValue r p S Z := by
  constructor
  · rintro ⟨S,hS⟩
    refine ⟨S,bestExtension u v S,bestExtension_valid u v S,?_⟩
    rw [bestExtension_weight]
    linarith only [hS]
  · rintro ⟨S,Z,hv,hZ⟩
    refine ⟨S,?_⟩
    have h := extensionValue_le u v r p hp S Z hv
    linarith

#print axioms bestAux_weight
#print axioms bestExtension_weight
#print axioms extensionValue_le
#print axioms soft_gt_iff_extension_gt

end ShapleySigned.RoundThree.IndependentTransfer
