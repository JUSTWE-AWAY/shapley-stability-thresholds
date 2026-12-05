module
public import RoundFour.TensorVariance
import Mathlib.Tactic.Ring

@[expose] public section

/-! Recursive section-energy identities for the Cartesian cut construction.
The one-coordinate energy is an arbitrary supplied function; its binary
lower bound corresponds exactly to the source sparsest-cut lower bound. -/

open scoped BigOperators

namespace ShapleySigned.RoundFour.Tensor

universe u

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {V : Type u} [Fintype V]

def binary {A : Type*} (f : A → K) : Prop := ∀ i, f i = 0 ∨ f i = 1

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem variance_binary {A : Type*} [Fintype A] (f : A → K) (hf : binary f) :
    variance f = avg f * (1-avg f) := by
  have h : (fun i => (f i)^2) = f := by
    funext i
    rcases hf i with hi | hi <;> simp [hi]
  unfold variance
  rw [h]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem avg_mul_right (f : V → K) (c : K) : avg (fun v => f v*c) = avg f*c := by
  simpa only [mul_comm] using (avg_mul_left c f)

def sectionEnergy (E : (V → K) → K) : ∀ n, (Domain V n → K) → K
  | 0, _ => 0
  | n+1, f => avg (fun t : Domain V n => E (fun v : V => f (v,t))) +
      avg (fun v : V => sectionEnergy E n (fun t : Domain V n => f (v,t)))

theorem energy_ge_influence (E : (V → K) → K) (σ : K)
    (hE : ∀ g : V → K, binary g → σ*variance g ≤ E g)
    (n : Nat) (f : Domain V n → K) (hf : binary f) :
    σ*influence n f ≤ sectionEnergy E n f := by
  induction n with
  | zero => simp [influence,sectionEnergy]
  | succ n ih =>
    change σ*(avg (fun t : Domain V n => variance (fun v : V => f (v,t))) +
      avg (fun v : V => influence n (fun t : Domain V n => f (v,t)))) ≤
        avg (fun t : Domain V n => E (fun v : V => f (v,t))) +
        avg (fun v : V => sectionEnergy E n (fun t : Domain V n => f (v,t)))
    rw [mul_add,← avg_mul_left,← avg_mul_left]
    exact add_le_add (avg_mono (fun t => hE _ (fun v => hf (v,t))))
      (avg_mono (fun v => ih _ (fun t => hf (v,t))))

/-- The product energy obeys the same sparsity lower bound on every binary
cut function, regardless of the size of its support. -/
theorem tensor_energy_sound [Nonempty V] (E : (V → K) → K) {σ : K} (hσ : 0 ≤ σ)
    (hE : ∀ g : V → K, binary g → σ*variance g ≤ E g)
    (n : Nat) (f : Domain V n → K) (hf : binary f) :
    σ*variance f ≤ sectionEnergy E n f :=
  (mul_le_mul_of_nonneg_left (variance_tensor_le n f) hσ).trans
    (energy_ge_influence E σ hE n f hf)

def box (a : V → K) : ∀ n, Domain V n → K
  | 0, _ => 1
  | n+1, x => a x.1 * box a n x.2

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem box_binary (a : V → K) (ha : binary a) (n : Nat) : binary (box a n) := by
  induction n with
  | zero => intro x; exact Or.inr rfl
  | succ n ih =>
    intro x
    change a x.1 * box a n x.2 = 0 ∨ a x.1 * box a n x.2 = 1
    rcases ha x.1 with h | h <;> rcases ih x.2 with h' | h' <;> simp [h,h']

theorem avg_box [Nonempty V] (a : V → K) (n : Nat) :
    avg (box a n) = (avg a)^n := by
  induction n with
  | zero => change avg (fun _ : Domain V 0 => (1:K)) = (avg a)^0; rw [avg_const,pow_zero]
  | succ n ih =>
    change avg (fun x : V × Domain V n => a x.1 * box a n x.2) = (avg a)^(n+1)
    rw [avg_prod_left]
    simp_rw [avg_mul_left,ih]
    rw [avg_mul_right,pow_succ]
    ring

theorem energy_zero [Nonempty V] (E : (V → K) → K) (hE : E (fun _ => 0) = 0) (n : Nat) :
    sectionEnergy E n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change avg (fun _ : Domain V n => E (fun _ : V => 0)) +
      avg (fun _ : V => sectionEnergy E n (fun _ => 0)) = 0
    rw [hE,ih,avg_const,avg_const,add_zero]

theorem box_energy_recurrence [Nonempty V] (E : (V → K) → K) (hE : E (fun _ => 0) = 0)
    (a : V → K) (ha : binary a) (n : Nat) :
    sectionEnergy E (n+1) (box a (n+1)) = (avg a)^n * E a + avg a * sectionEnergy E n (box a n) := by
  change avg (fun t : Domain V n => E (fun v : V => a v*box a n t)) +
    avg (fun v : V => sectionEnergy E n (fun t : Domain V n => a v*box a n t)) = _
  have hleft : (fun t : Domain V n => E (fun v : V => a v*box a n t)) =
      (fun t => box a n t * E a) := by
    funext t
    rcases box_binary a ha n t with ht | ht <;> simp [ht,hE]
  have hright : (fun v : V => sectionEnergy E n (fun t : Domain V n => a v*box a n t)) =
      (fun v => a v * sectionEnergy E n (box a n)) := by
    funext v
    rcases ha v with hv | hv <;> simp [hv,energy_zero E hE n]
  rw [hleft,hright,avg_mul_right,avg_mul_right,avg_box]

/-- Energy of the Cartesian box of `n+1` copies of one binary cut. -/
theorem box_energy_exact [Nonempty V] (E : (V → K) → K) (hE : E (fun _ => 0) = 0)
    (a : V → K) (ha : binary a) (n : Nat) :
    sectionEnergy E (n+1) (box a (n+1)) = (↑(n+1) : K)*(avg a)^n*E a := by
  induction n with
  | zero => rw [box_energy_recurrence E hE a ha]; simp [sectionEnergy]
  | succ n ih =>
    rw [box_energy_recurrence E hE a ha,ih]
    simp only [Nat.cast_succ,pow_succ]
    ring

#print axioms variance_binary
#print axioms tensor_energy_sound
#print axioms avg_box
#print axioms box_energy_exact

end ShapleySigned.RoundFour.Tensor
