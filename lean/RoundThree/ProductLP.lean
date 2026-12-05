import ShapleySigned.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exact auxiliary-variable projection for independent groups of states.
A single common finite state type suffices (pad singleton choices by
duplicates). The theorem does not assume a numerical LP solver. -/

open scoped BigOperators

namespace ShapleySigned.RoundThree.ProductLP

variable {G Z K : Type*} [Fintype G] [Fintype Z] [Nonempty Z]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [Fintype G] [Field K] [IsStrictOrderedRing K] in
theorem choose_group_min (f : G → Z → K) : ∃ x : G → Z, ∀ g z, f g (x g) ≤ f g z := by
  classical
  have h (g : G) : ∃ x : Z, ∀ z, f g x ≤ f g z := by
    obtain ⟨x,_,hx⟩ := Finset.exists_min_image (Finset.univ : Finset Z) (f g) Finset.univ_nonempty
    exact ⟨x,fun z => hx z (Finset.mem_univ z)⟩
  choose x hx using h
  exact ⟨x,hx⟩

/-- Projection of the independent-state auxiliary inequalities is
exact, including equality/zero cases, for any finite number of groups. -/
theorem product_constraints_iff_aux (c : K) (f : G → Z → K) :
    (∀ x : G → Z, 0 ≤ c + ∑ g, f g (x g)) ↔
    ∃ m : G → K, (∀ g z, m g ≤ f g z) ∧ 0 ≤ c + ∑ g, m g := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := choose_group_min f
    exact ⟨fun g => f g (x g),hx,h x⟩
  · rintro ⟨m,hm,hc⟩ x
    have hs : (∑ g, m g) ≤ ∑ g, f g (x g) := Finset.sum_le_sum (fun g _ => hm g (x g))
    linarith only [hc,hs]

theorem product_minimum_attained (c : K) (f : G → Z → K) :
    ∃ x : G → Z, ∀ y : G → Z, c + (∑ g, f g (x g)) ≤ c + ∑ g, f g (y g) := by
  obtain ⟨x,hx⟩ := choose_group_min f
  refine ⟨x,fun y => ?_⟩
  have h : (∑ g, f g (x g)) ≤ ∑ g, f g (y g) := Finset.sum_le_sum (fun g _ => hx g (y g))
  linarith only [h]

#print axioms choose_group_min
#print axioms product_constraints_iff_aux
#print axioms product_minimum_attained

end ShapleySigned.RoundThree.ProductLP
