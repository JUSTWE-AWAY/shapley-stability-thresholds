module
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation

/-! Reachability-only core of the hereditary principal-closure theorem.
Source and sink are included as ordinary vertices of the ambient finite
type. The explicit flow/energy identity is independent of this lemma. -/

@[expose] public section

namespace ShapleySigned.RoundTwo.PrincipalClosure

variable {V : Type*} [Fintype V]
variable (rel : V → V → Prop)

def Closed (A : Finset V) : Prop := ∀ x y, rel x y → x ∈ A → y ∈ A

noncomputable def principal (s i : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => Relation.ReflTransGen rel s x ∨
    Relation.ReflTransGen rel i x)

theorem mem_principal {s i x : V} : x ∈ principal rel s i ↔
    Relation.ReflTransGen rel s x ∨ Relation.ReflTransGen rel i x := by
  classical
  simp [principal]

theorem source_mem (s i : V) : s ∈ principal rel s i :=
  (mem_principal rel).mpr (Or.inl .refl)

theorem seed_mem (s i : V) : i ∈ principal rel s i :=
  (mem_principal rel).mpr (Or.inr .refl)

theorem principal_closed (s i : V) : Closed rel (principal rel s i) := by
  intro x y hxy hx
  rcases (mem_principal rel).mp hx with h | h
  · exact (mem_principal rel).mpr (Or.inl (h.tail hxy))
  · exact (mem_principal rel).mpr (Or.inr (h.tail hxy))

omit [Fintype V] in
theorem reach_mem_of_closed (A : Finset V) (hA : Closed rel A) {i x : V}
    (hi : i ∈ A) (hx : Relation.ReflTransGen rel i x) : x ∈ A := by
  induction hx with
  | refl => exact hi
  | tail _ hxy ih => exact hA _ _ hxy ih

theorem principal_subset (A : Finset V) (hA : Closed rel A) {s i : V}
    (hs : s ∈ A) (hi : i ∈ A) : principal rel s i ⊆ A := by
  intro x hx
  rcases (mem_principal rel).mp hx with h | h
  · exact reach_mem_of_closed rel A hA hs h
  · exact reach_mem_of_closed rel A hA hi h

/-- At most one principal closure per eligible vertex is sufficient for
an existential eligible-vertex condition and arbitrary hereditary set
predicate. No union-closure hypothesis on the predicate is required. -/
theorem hereditary_iff (s z : V) (D : V → Prop) (P : Finset V → Prop)
    (hP : ∀ A B, A ⊆ B → P B → P A) :
    (∃ A : Finset V, Closed rel A ∧ s ∈ A ∧ z ∉ A ∧
      (∃ i ∈ A, D i) ∧ P A) ↔
    ∃ i, D i ∧ z ∉ principal rel s i ∧ P (principal rel s i) := by
  constructor
  · rintro ⟨A,hA,hs,hz,⟨i,hi,hD⟩,hPA⟩
    have hsub := principal_subset rel A hA hs hi
    exact ⟨i,hD,fun hz' => hz (hsub hz'),hP _ _ hsub hPA⟩
  · rintro ⟨i,hD,hz,hPA⟩
    exact ⟨principal rel s i,principal_closed rel s i,source_mem rel s i,hz,
      ⟨i,seed_mem rel s i,hD⟩,hPA⟩

#print axioms principal_subset
#print axioms hereditary_iff

end ShapleySigned.RoundTwo.PrincipalClosure
