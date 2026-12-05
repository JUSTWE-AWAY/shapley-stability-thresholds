import ShapleySigned.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite block transport for cores. The theorem works with actual game
functions and actual pair-unanimity tie shares. For the tree construction
in the paper, the `separation` premise is the connected-block cut fact
with sufficiently large ties; the worth identities hold on full fibers. -/

open scoped BigOperators

namespace ShapleySigned.RoundThree.BlockLift

variable {A B E K : Type*} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B] [Fintype E]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def preimageCoal (pi : B → A) (S : Finset A) : Finset B := Finset.univ.filter (fun j => pi j ∈ S)

omit [DecidableEq B] in
@[simp] theorem preimageCoal_univ (pi : B → A) :
    preimageCoal pi (Finset.univ : Finset A) = Finset.univ := by
  unfold preimageCoal
  simp

def fiberPay (pi : B → A) (p : B → K) (i : A) : K := ∑ j, if pi j = i then p j else 0

omit [Fintype A] [DecidableEq B] [LinearOrder K] [IsStrictOrderedRing K] in
theorem sum_fiberPay (pi : B → A) (p : B → K) (S : Finset A) :
    (∑ i ∈ S, fiberPay pi p i) = ∑ j ∈ preimageCoal pi S, p j := by
  unfold fiberPay preimageCoal
  rw [Finset.sum_comm, Finset.sum_filter]
  simp

def representativePay (pi : B → A) (rep : A → B) (p : A → K) (j : B) : K :=
  if j = rep (pi j) then p (pi j) else 0

omit [Fintype A] [LinearOrder K] [IsStrictOrderedRing K] in
theorem fiber_representative (pi : B → A) (rep : A → B) (hrep : ∀ i, pi (rep i) = i)
    (p : A → K) (i : A) : fiberPay pi (representativePay pi rep p) i = p i := by
  unfold fiberPay representativePay
  have h (j : B) : (if pi j=i then (if j=rep (pi j) then p (pi j) else 0) else 0) =
      if j=rep i then p i else 0 := by
    by_cases hji : pi j=i
    · simp [hji]
    · have hr : j ≠ rep i := fun he => hji (by rw [he,hrep])
      simp [hji,hr]
  simp_rw [h]
  simp

omit [DecidableEq B] in
/-- An actual core in the lifted game projects to one in the original
game after removing the additive block tie worths. -/
theorem project_core (pi : B → A) (v : Finset A → K) (vLift : Finset B → K) (t : A → K)
    (hrel : ∀ S, vLift (preimageCoal pi S)=v S+(∑ i ∈ S,t i))
    (p : B → K) (hc : inCore vLift p) : inCore v (fun i => fiberPay pi p i-t i) := by
  constructor
  · have h := hrel Finset.univ
    rw [preimageCoal_univ] at h
    rw [Finset.sum_sub_distrib,sum_fiberPay,preimageCoal_univ,hc.1,h]
    ring
  · intro S
    have h := hc.2 (preimageCoal pi S)
    rw [hrel] at h
    rw [Finset.sum_sub_distrib,sum_fiberPay]
    linarith only [h]

omit [DecidableEq A] [Fintype A] [Fintype B] [IsStrictOrderedRing K] in
theorem representative_nonneg (pi : B → A) (rep : A → B) (p : A → K)
    (hp : ∀ i, 0 ≤ p i) (j : B) : 0 ≤ representativePay pi rep p j := by
  unfold representativePay
  split
  · exact hp _
  · exact le_rfl

/-- Lift a core through large positive pair ties. `base` is the worth
after redistributing the original dividends but before adding the ties.
The nonrespecting case of `separation` asks that the actual tie cut
weight is at least twice the global upper bound for that base worth. -/
theorem lift_core (pi : B → A) (rep : A → B) (hrep : ∀ i, pi (rep i)=i)
    (v : Finset A → K) (base : Finset B → K)
    (D : E → Finset B) (w : E → K) (hd : ∀ e, (D e).card=2) (hw : ∀ e, 0 ≤ w e)
    (W : K) (hbase : ∀ S, base (preimageCoal pi S)=v S)
    (hupper : ∀ S, base S ≤ W)
    (separation : ∀ S, (∃ T, S=preimageCoal pi T) ∨ 2*W≤exposure D w S)
    (p : A → K) (hp0 : ∀ i,0≤p i) (hc : inCore v p) :
    inCore (fun S => base S+worth D w S)
      (fun j => representativePay pi rep p j+shapley D w j) := by
  have hnonempty : ∀ e, (D e).Nonempty := by
    intro e
    apply Finset.card_ne_zero.mp
    rw [hd e]
    decide
  have hrepSum (S : Finset A) : (∑ j ∈ preimageCoal pi S, representativePay pi rep p j) = ∑ i ∈ S,p i := by
    rw [← sum_fiberPay]
    simp_rw [fiber_representative pi rep hrep p]
  constructor
  · have hv := hbase Finset.univ
    rw [preimageCoal_univ] at hv
    have hs := hrepSum Finset.univ
    rw [preimageCoal_univ,hc.1] at hs
    rw [Finset.sum_add_distrib,hs,shapley_efficient D w hnonempty]
    exact congrArg (fun x : K => x+worth D w Finset.univ) hv.symm
  · intro S
    have ht := uniform_slack D w 2 (by decide) hd S
    have hcutnonneg : 0 ≤ exposure D w S := by
      unfold exposure
      apply Finset.sum_nonneg
      intro e _
      exact mul_nonneg (Nat.cast_nonneg _) (hw e)
    have htGood : 0 ≤ exposure D w S / (2:K) := div_nonneg hcutnonneg (by norm_num)
    rw [Finset.sum_add_distrib]
    change base S+worth D w S ≤
      (∑ j ∈ S, representativePay pi rep p j)+(∑ j ∈ S, shapley D w j)
    rcases separation S with ⟨T,rfl⟩ | hcut
    · have hb := hc.2 T
      rw [← hbase T,← hrepSum T] at hb
      linarith only [hb,ht,htGood]
    · have hp : 0≤∑ j ∈ S, representativePay pi rep p j :=
        Finset.sum_nonneg (fun j _ => representative_nonneg pi rep p hp0 j)
      linarith only [hp,hupper S,hcut,ht]

#print axioms sum_fiberPay
#print axioms fiber_representative
#print axioms project_core
#print axioms lift_core

end ShapleySigned.RoundThree.BlockLift
