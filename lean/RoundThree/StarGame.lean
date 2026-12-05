import RoundThree.StarConstraints
import ShapleySigned.Quadratic
import Mathlib.Data.Fintype.Option

/-! Model bridge from actual coalition worth in the anchor/center/leaf
game to the two oriented constraints of the canonical core theorem. -/

open scoped BigOperators

namespace ShapleySigned.RoundThree.StarGame

variable {V E K : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev Player (V : Type*) := Option (Option V)

def flag (af cf : Bool) (U : Finset V) : Player V → Bool
  | none => af
  | some none => cf
  | some (some i) => decide (i ∈ U)

def coalition (af cf : Bool) (U : Finset V) : Finset (Player V) :=
  Finset.univ.filter (fun j => flag af cf U j = true)

def leaves (S : Finset (Player V)) : Finset V :=
  Finset.univ.filter (fun i => some (some i) ∈ S)

@[simp] theorem anchor_mem (af cf : Bool) (U : Finset V) :
    (none : Player V) ∈ coalition af cf U ↔ af = true := by
  rw [coalition, Finset.mem_filter]
  simp [flag]

@[simp] theorem center_mem (af cf : Bool) (U : Finset V) :
    (some none : Player V) ∈ coalition af cf U ↔ cf = true := by
  rw [coalition, Finset.mem_filter]
  simp [flag]

@[simp] theorem leaf_mem (af cf : Bool) (U : Finset V) (i : V) :
    (some (some i) : Player V) ∈ coalition af cf U ↔ i ∈ U := by
  rw [coalition, Finset.mem_filter]
  simp [flag]

@[simp] theorem leaves_coalition (af cf : Bool) (U : Finset V) :
    leaves (coalition af cf U) = U := by ext i; simp [leaves]

@[simp] theorem leaves_univ : leaves (Finset.univ : Finset (Player V)) = Finset.univ := by
  ext i; simp [leaves]

theorem coalition_cases (S : Finset (Player V)) :
    ∃ (af cf : Bool) (U : Finset V), S = coalition af cf U := by
  refine ⟨decide ((none : Player V) ∈ S), decide ((some none : Player V) ∈ S), leaves S, ?_⟩
  ext j
  rcases j with _ | j
  · simp
  · rcases j with _ | i
    · simp
    · simp [leaves]

theorem coalition_compl (af cf : Bool) (U : Finset V) :
    (coalition af cf U)ᶜ = coalition (!af) (!cf) Uᶜ := by
  ext j
  rcases j with _ | j
  · cases af <;> simp
  · rcases j with _ | i
    · cases cf <;> simp
    · simp

structure Star (V E K : Type*) where
  u : E → V
  v : E → V
  distinct : ∀ e, u e ≠ v e
  w : V → K
  s : V → K
  sc : K
  b : E → K

namespace Star

variable (G : Star V E K)

def insidePenalty (U : Finset V) : K := ∑ e, if G.u e ∈ U ∧ G.v e ∈ U then G.b e else 0

def touch (U : Finset V) : K := ∑ e, if G.u e ∈ U ∨ G.v e ∈ U then G.b e else 0

def degree (i : V) : K := outgoing G.u G.b i + outgoing G.v G.b i

def totalPenalty : K := ∑ e, G.b e

/-- Actual worth: rewards on center-leaf and anchor-vertex pairs, and
negative unanimity triples consisting of the anchor and two leaves. -/
def value (lam : K) (S : Finset (Player V)) : K :=
  (if (some none : Player V) ∈ S then ∑ i ∈ leaves S, G.w i else 0) +
  (if (none : Player V) ∈ S then
    (∑ i ∈ leaves S, G.s i) + (if (some none : Player V) ∈ S then G.sc else 0) -
      lam*G.insidePenalty (leaves S) else 0)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem value_coalition (lam : K) (af cf : Bool) (U : Finset V) :
    G.value lam (coalition af cf U) = (if cf then ∑ i ∈ U, G.w i else 0) +
      (if af then (∑ i ∈ U, G.s i)+(if cf then G.sc else 0)-lam*G.insidePenalty U else 0) := by
  simp [value]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem value_grand (lam : K) : G.value lam Finset.univ =
    (∑ i, G.w i)+(∑ i, G.s i)+G.sc-lam*G.totalPenalty := by
  unfold value insidePenalty totalPenalty
  simp
  ring

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem touch_singleton (i : V) : G.touch {i} = G.degree i := by
  unfold touch degree outgoing
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hu : G.u e = i
  · have hv : G.v e ≠ i := fun h => G.distinct e (hu.trans h.symm)
    simp [hu,hv]
  · by_cases hv : G.v e = i <;> simp [hu,hv]

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem outgoing_sum (f : E → V) (b : E → K) (U : Finset V) :
    (∑ i ∈ U, outgoing f b i) = ∑ e, if f e ∈ U then b e else 0 := by
  unfold outgoing
  rw [Finset.sum_comm]
  simp

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem touch_eq_degree_sub_inside (U : Finset V) :
    G.touch U = (∑ i ∈ U, G.degree i)-G.insidePenalty U := by
  unfold touch degree insidePenalty
  rw [Finset.sum_add_distrib, outgoing_sum, outgoing_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hu : G.u e ∈ U <;> by_cases hv : G.v e ∈ U <;> simp [hu,hv]

omit [Fintype V] in
theorem touch_le_degree (hb : ∀ e, 0 ≤ G.b e) (U : Finset V) :
    G.touch U ≤ ∑ i ∈ U, G.degree i := by
  rw [G.touch_eq_degree_sub_inside]
  apply sub_le_self
  unfold insidePenalty
  apply Finset.sum_nonneg
  intro e _
  split <;> simp [hb e]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem penalty_split (U : Finset V) : G.totalPenalty-G.insidePenalty Uᶜ=G.touch U := by
  unfold totalPenalty insidePenalty touch
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hu : G.u e ∈ U <;> by_cases hv : G.v e ∈ U <;> simp [hu,hv]

theorem remaining_value (lam : K) (cf : Bool) (U : Finset V) :
    G.value lam Finset.univ - G.value lam (coalition true (!cf) Uᶜ) =
      (if cf then (∑ i, G.w i)+G.sc+(∑ i ∈ U, G.s i)-lam*G.touch U else
        (∑ i ∈ U, G.s i)+(∑ i ∈ U, G.w i)-lam*G.touch U) := by
  rw [G.value_grand, G.value_coalition]
  have hs := Finset.sum_add_sum_compl U G.s
  have hw := Finset.sum_add_sum_compl U G.w
  have hb := congrArg (fun x : K => lam*x) (G.penalty_split U)
  cases cf <;> simp <;> nlinarith only [hs,hw,hb]

end Star

def payoff (pa pc : K) (x : V → K) : Player V → K
  | none => pa
  | some none => pc
  | some (some i) => x i

omit [DecidableEq V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem payoff_grand (pa pc : K) (x : V → K) : (∑ j : Player V, payoff pa pc x j) = pa+pc+(∑ i,x i) := by
  rw [Fintype.sum_option, Fintype.sum_option]
  simp [payoff]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem payoff_coalition (pa pc : K) (x : V → K) (af cf : Bool) (U : Finset V) :
    (∑ j ∈ coalition af cf U, payoff pa pc x j) =
      (if af then pa else 0)+(if cf then pc else 0)+(∑ i ∈ U,x i) := by
  unfold coalition
  rw [Finset.sum_filter, Fintype.sum_option, Fintype.sum_option]
  simp [flag,payoff]
  ac_rfl

#print axioms Star.value_coalition
#print axioms Star.touch_eq_degree_sub_inside
#print axioms Star.remaining_value
#print axioms payoff_coalition

end ShapleySigned.RoundThree.StarGame
