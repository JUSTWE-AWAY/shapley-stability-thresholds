module
public import Mathlib.Data.Finset.Sum
public import Mathlib.Logic.Relation

/-! The source graph padding for the connected/no-universal hardness
restriction: two disjoint copies and two universal-to-the-copies but
mutually nonadjacent connectors.  The graph transformation itself and
both clique implications are independent of cooperative-game notation. -/

@[expose] public section

namespace ShapleySigned.RoundTwo.GraphPadding

variable {V : Type*}

abbrev Pad (V : Type*) := V ⊕ (V ⊕ Bool)

def leftV (x : V) : Pad V := .inl x
def rightV (x : V) : Pad V := .inr (.inl x)
def connector (b : Bool) : Pad V := .inr (.inr b)

def padAdj (g : V → V → Prop) : Pad V → Pad V → Prop
  | .inl x, .inl y => g x y
  | .inr (.inl x), .inr (.inl y) => g x y
  | .inl _, .inr (.inl _) => False
  | .inr (.inl _), .inl _ => False
  | .inr (.inr _), .inr (.inr _) => False
  | .inr (.inr _), .inl _ => True
  | .inr (.inr _), .inr (.inl _) => True
  | .inl _, .inr (.inr _) => True
  | .inr (.inl _), .inr (.inr _) => True

def Clique (g : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → g x y

theorem pad_irrefl (g : V → V → Prop) (hg : ∀ x, ¬ g x x) (u : Pad V) : ¬ padAdj g u u := by
  rcases u with u | (u | u) <;> simp [padAdj,hg]

theorem pad_symm (g : V → V → Prop) (hg : ∀ x y, g x y → g y x) (u v : Pad V) :
    padAdj g u v → padAdj g v u := by
  rcases u with u | (u | u) <;> rcases v with v | (v | v) <;> simp [padAdj] <;> exact hg _ _

theorem no_universal (g : V → V → Prop) (u : Pad V) : ∃ v, u ≠ v ∧ ¬ padAdj g u v := by
  rcases u with u | (u | b)
  · exact ⟨rightV u,by simp [rightV],by simp [rightV,padAdj]⟩
  · exact ⟨leftV u,by simp [leftV],by simp [leftV,padAdj]⟩
  · cases b
    · exact ⟨connector true,by simp [connector],by simp [connector,padAdj]⟩
    · exact ⟨connector false,by simp [connector],by simp [connector,padAdj]⟩

theorem reachable_from_connector [Nonempty V] (g : V → V → Prop) (u : Pad V) :
    Relation.ReflTransGen (padAdj g) (connector false) u := by
  rcases u with u | (u | b)
  · exact .single (by trivial)
  · exact .single (by trivial)
  · cases b
    · exact .refl
    · let x : V := Classical.arbitrary V
      exact (Relation.ReflTransGen.single (b:=leftV x) (by trivial)).tail (by trivial)

theorem reachable_to_connector [Nonempty V] (g : V → V → Prop) (u : Pad V) :
    Relation.ReflTransGen (padAdj g) u (connector false) := by
  rcases u with u | (u | b)
  · exact .single (by trivial)
  · exact .single (by trivial)
  · cases b
    · exact .refl
    · let x : V := Classical.arbitrary V
      exact (Relation.ReflTransGen.single (b:=leftV x) (by trivial)).tail (by trivial)

theorem connected [Nonempty V] (g : V → V → Prop) (u v : Pad V) :
    Relation.ReflTransGen (padAdj g) u v :=
  (reachable_to_connector g u).trans (reachable_from_connector g v)

theorem exists_clique_iff (g : V → V → Prop) (k : ℕ) :
    (∃ S : Finset V, Clique g S ∧ k ≤ S.card) ↔
    ∃ T : Finset (Pad V), Clique (padAdj g) T ∧ k+1 ≤ T.card := by
  classical
  constructor
  · rintro ⟨S,hS,hk⟩
    let T : Finset (Pad V) := S.disjSum ((∅ : Finset V).disjSum ({false} : Finset Bool))
    have hcard : T.card = S.card+1 := by simp [T,Finset.card_disjSum]
    refine ⟨T,?_,by omega⟩
    intro u hu v hv hne
    rcases u with u | (u | u) <;> rcases v with v | (v | v)
    · have h1 : u ∈ S := by simpa [T] using hu
      have h2 : v ∈ S := by simpa [T] using hv
      exact hS u h1 v h2 (fun he => hne (congrArg (fun x => (Sum.inl x : Pad V)) he))
    · simp [T] at hv
    · trivial
    · simp [T] at hu
    · simp [T] at hu
    · simp [T] at hu
    · trivial
    · simp [T] at hv
    · have hu' : u = false := by simpa [T] using hu
      have hv' : v = false := by simpa [T] using hv
      exact False.elim (hne (by rw [hu',hv']))
  · rintro ⟨T,hT,hk⟩
    let L : Finset V := T.toLeft
    let R : Finset V := T.toRight.toLeft
    let C : Finset Bool := T.toRight.toRight
    have hcard : L.card + R.card + C.card = T.card := by
      have h1 := Finset.card_toLeft_add_card_toRight (u:=T)
      have h2 := Finset.card_toLeft_add_card_toRight (u:=T.toRight)
      change L.card + T.toRight.card = T.card at h1
      change R.card + C.card = T.toRight.card at h2
      omega
    have hc : C.card ≤ 1 := by
      apply Finset.card_le_one_iff.mpr
      intro a b ha hb
      by_contra hne
      have ha' : connector a ∈ T := by simpa [C,connector] using ha
      have hb' : connector b ∈ T := by simpa [C,connector] using hb
      exact hT (connector a) ha' (connector b) hb' (by simpa [connector] using hne)
    by_cases hL : L.Nonempty
    · obtain ⟨x,hx⟩ := hL
      have hR : R = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        have hx' : leftV x ∈ T := by simpa [L,leftV] using hx
        have hy' : rightV y ∈ T := by simpa [R,rightV] using hy
        exact hT (leftV x) hx' (rightV y) hy' (by simp [leftV,rightV])
      have hrc : R.card = 0 := by simp [hR]
      refine ⟨L,?_,by omega⟩
      intro a ha b hb hne
      have ha' : leftV a ∈ T := by simpa [L,leftV] using ha
      have hb' : leftV b ∈ T := by simpa [L,leftV] using hb
      exact hT (leftV a) ha' (leftV b) hb' (by simpa [leftV] using hne)
    · have hLc : L.card = 0 := by
        by_contra hne
        exact hL (Finset.card_pos.mp (Nat.pos_of_ne_zero hne))
      refine ⟨R,?_,by omega⟩
      intro a ha b hb hne
      have ha' : rightV a ∈ T := by simpa [R,rightV] using ha
      have hb' : rightV b ∈ T := by simpa [R,rightV] using hb
      exact hT (rightV a) ha' (rightV b) hb' (by simpa [rightV] using hne)

#print axioms pad_irrefl
#print axioms pad_symm
#print axioms no_universal
#print axioms connected
#print axioms exists_clique_iff

end ShapleySigned.RoundTwo.GraphPadding
