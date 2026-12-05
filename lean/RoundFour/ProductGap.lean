module
public import RoundFour.ProductGraph
public import RoundFour.UniformGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The explicit finite Cartesian graph, homogeneous penalty normalization,
and strict YES/NO price inequalities.  The source gap is a stated finite
graph hypothesis, not an axiom about computational complexity. -/

namespace ShapleySigned.RoundFour.Tensor

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def normalizedCut (N p : K) : K := p*(1-p)*N/(N-1)

theorem binary_avg_bounds {A : Type*} [Fintype A] [Nonempty A]
    (f : A → K) (hf : binary f) : 0 ≤ avg f ∧ avg f ≤ 1 := by
  constructor
  · apply avg_nonneg
    intro i
    rcases hf i with hi | hi <;> simp [hi]
  · have h := avg_mono (f := f) (g := fun _ => 1) (fun i => by
      rcases hf i with hi | hi <;> simp [hi])
    rwa [avg_const] at h

theorem normalized_cut_bounds {N p : K} (hN : 2 ≤ N) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    p*(1-p) ≤ normalizedCut N p ∧ normalizedCut N p ≤ 2*p*(1-p) := by
  have hd : 0 < N-1 := by linarith
  have hprod := mul_nonneg hp (sub_nonneg.mpr hp1)
  unfold normalizedCut
  constructor
  · apply (le_div_iff₀ hd).2
    nlinarith only [hprod]
  · apply (div_le_iff₀ hd).2
    have h := mul_nonneg hprod (show 0 ≤ N-2 by linarith)
    nlinarith only [h]

theorem normalized_degree_count {N m : K} (hN : 2 ≤ N) :
    (1/(N*(N-1)))*(N-1)*m = m/N := by
  have hn : N ≠ 0 := by linarith
  have hd : N-1 ≠ 0 := by linarith
  field_simp

theorem normalized_cut_count {N m : K} (hN : 2 ≤ N) :
    (1/(N*(N-1)))*m*(N-m) = normalizedCut N (m/N) := by
  have hn : N ≠ 0 := by linarith
  have hd : N-1 ≠ 0 := by linarith
  unfold normalizedCut
  field_simp

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [Nonempty V]

/-- Uniform NO control for every binary cut in the actual product graph. -/
theorem product_no_domination (H : Graph V E K) {M σ : K} (hM : 0 ≤ M) (hσ : 2*M ≤ σ)
    (hsource : ∀ f : V → K, binary f → σ*variance f ≤ H.energy f)
    (k : Nat) (hN : (2:K) ≤ (Fintype.card (Domain V k) : K))
    (f : Domain V k → K) (hf : binary f) :
    M*normalizedCut (Fintype.card (Domain V k) : K) (avg f) ≤ (H.product k).energy f := by
  obtain ⟨hp,hp1⟩ := binary_avg_bounds f hf
  have hprod := mul_nonneg hp (sub_nonneg.mpr hp1)
  have hσ0 : 0 ≤ σ := by linarith
  have hs := H.product_sound hσ0 hsource k f hf
  rw [variance_binary f hf] at hs
  have hbound := (normalized_cut_bounds hN hp hp1).2
  have h0 := mul_le_mul_of_nonneg_left hbound hM
  have h1 : M*(2*avg f*(1-avg f)) ≤ σ*(avg f*(1-avg f)) := by
    have h := mul_le_mul_of_nonneg_right hσ hprod
    nlinarith only [h]
  exact h0.trans (h1.trans hs)

/-- Uniform YES control on the explicit Cartesian box; this contains all
aggregate inequalities consumed by the anchored-game strict-gap theorem. -/
theorem product_box_yes_data (H : Graph V E K) {a : K} (ha : 0 ≤ a)
    (x : V → K) (hx : binary x) (hp : 0 < avg x) (hp1 : avg x ≤ 1/2)
    (hsource : H.energy x ≤ a*avg x*(1-avg x))
    (k : Nat) (hN : (2:K) ≤ (Fintype.card (Domain V (k+1)) : K)) :
    let p := avg (box x (k+1))
    let e := normalizedCut (Fintype.card (Domain V (k+1)) : K) p
    0 < p ∧ (1-(1/2:K)^(k+1))*p ≤ e ∧ 0 ≤ e ∧
      (H.product (k+1)).energy (box x (k+1)) ≤ (↑(k+1):K)*a*p := by
  dsimp
  let p := avg (box x (k+1))
  let e := normalizedCut (Fintype.card (Domain V (k+1)) : K) p
  have hdef : p = (avg x)^(k+1) := avg_box x (k+1)
  have hpos : 0 < p := by rw [hdef]; exact pow_pos hp _
  have hsmall : p ≤ (1/2:K)^(k+1) := by
    rw [hdef]
    exact pow_le_pow_left₀ hp.le hp1 _
  have hpupper : p ≤ 1 := (binary_avg_bounds (box x (k+1)) (box_binary x hx (k+1))).2
  have hcut : p*(1-p) ≤ e := (normalized_cut_bounds hN hpos.le hpupper).1
  have hl : (1-(1/2:K)^(k+1))*p ≤ p*(1-p) := by
    have h := mul_le_mul_of_nonneg_right (sub_le_sub_left hsmall 1) hpos.le
    nlinarith only [h]
  have hE : H.energy x ≤ a*avg x := hsource.trans
    (mul_le_of_le_one_right (mul_nonneg ha hp.le) (by linarith only [hp]))
  have hcoef : 0 ≤ (↑(k+1):K)*(avg x)^k :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.le _)
  refine ⟨hpos,hl.trans hcut,(mul_nonneg hpos.le (sub_nonneg.mpr hpupper)).trans hcut,?_⟩
  rw [H.product_box x hx k]
  calc
    _ ≤ ((↑(k+1):K)*(avg x)^k)*(a*avg x) := mul_le_mul_of_nonneg_left hE hcoef
    _ = _ := by rw [avg_box x (k+1),pow_succ]; ring

theorem product_box_price_gap (H : Graph V E K) {a M r : K}
    (ha : 0 ≤ a) (hM : 0 < M) (hr : 0 < r)
    (x : V → K) (hx : binary x) (hp : 0 < avg x) (hp1 : avg x ≤ 1/2)
    (hsource : H.energy x ≤ a*avg x*(1-avg x))
    (k : Nat) (hN : (2:K) ≤ (Fintype.card (Domain V (k+1)) : K))
    (hgap : r*(M+(↑(k+1):K)*a) < (M/2)*(4-3*(1/2:K)^(k+1))) :
    let p := avg (box x (k+1))
    let e := normalizedCut (Fintype.card (Domain V (k+1)) : K) p
    let W := (H.product (k+1)).energy (box x (k+1))
    r*(3*(M*p+W)/(p+3*e)) < baseline M := by
  dsimp
  obtain ⟨hpos,he,he0,hW⟩ := product_box_yes_data H ha x hx hp hp1 hsource k hN
  have hden : 0 < avg (box x (k+1)) +
      3*normalizedCut (Fintype.card (Domain V (k+1)) : K) (avg (box x (k+1))) := by
    linarith only [hpos,he0]
  exact tensor_yes_strict_gap hM hr hpos hden he hW hgap

#print axioms normalized_cut_count
#print axioms product_no_domination
#print axioms product_box_yes_data
#print axioms product_box_price_gap

end ShapleySigned.RoundFour.Tensor
