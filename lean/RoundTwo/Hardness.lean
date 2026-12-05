import ShapleySigned
import Mathlib.Data.Nat.Choose.Cast

/-! Exact finite graph to anchored-game CLIQUE reduction. The graph is
encoded by a Boolean on every unordered two-element subset. All counts
and coalition orientations are proved from the actual constructed game. -/

open scoped BigOperators
open ShapleySigned

namespace ShapleySigned.RoundTwo.Hardness

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [LinearOrder V]

abbrev Pair (V : Type*) [DecidableEq V] := {p : Finset V // p.card = 2}

theorem pairNonempty (p : Pair V) : p.1.Nonempty :=
  Finset.card_pos.mp (by rw [p.2]; decide)

def left (p : Pair V) : V := p.1.min' (pairNonempty p)
def right (p : Pair V) : V := p.1.max' (pairNonempty p)

theorem left_lt_right (p : Pair V) : left p < right p := by
  apply Finset.min'_lt_max'_of_card
  rw [p.2]
  decide

theorem left_ne_right (p : Pair V) : left p ≠ right p := (left_lt_right p).ne

theorem pair_eq_endpoints (p : Pair V) : p.1 = {left p, right p} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    rcases Finset.mem_insert.mp hi with h | h
    · subst i; exact Finset.min'_mem _ _
    · rw [Finset.mem_singleton] at h
      subst i; exact Finset.max'_mem _ _
  · rw [p.2, Finset.card_pair (left_ne_right p)]

def inside (S : Finset V) : Finset (Pair V) :=
  Finset.univ.filter (fun p => left p ∈ S ∧ right p ∈ S)

theorem mem_inside (S : Finset V) (p : Pair V) : p ∈ inside S ↔ p.1 ⊆ S := by
  rw [pair_eq_endpoints p]
  simp [inside, Finset.insert_subset_iff]

theorem inside_card (S : Finset V) : (inside S).card = S.card.choose 2 := by
  let emb : Pair V ↪ Finset V := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (inside S).map emb = S.powersetCard 2 := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,heq⟩ := Finset.mem_map.mp hp
      change q.1 = p at heq
      subst p
      exact Finset.mem_powersetCard.mpr ⟨(mem_inside S q).mp hq, q.2⟩
    · intro hp
      obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hp
      let q : Pair V := ⟨p,hc⟩
      exact Finset.mem_map.mpr ⟨q,(mem_inside S q).mpr hs,rfl⟩
  rw [← Finset.card_powersetCard 2 S, ← he, Finset.card_map]

theorem all_pair_card : Fintype.card (Pair V) = (Fintype.card V).choose 2 := by
  exact Fintype.card_finset_len 2

def goodIn (g : Pair V → Bool) (S : Finset V) := (inside S).filter (fun p => g p = true)
def badIn (g : Pair V → Bool) (S : Finset V) := (inside S).filter (fun p => ¬ g p = true)
def eCount (g : Pair V → Bool) (S : Finset V) : ℕ := (goodIn g S).card
def zCount (g : Pair V → Bool) (S : Finset V) : ℕ := (badIn g S).card
def Clique (g : Pair V → Bool) (S : Finset V) : Prop := ∀ p ∈ inside S, g p = true

theorem counts_sum (g : Pair V → Bool) (S : Finset V) :
    eCount g S + zCount g S = S.card.choose 2 := by
  unfold eCount zCount goodIn badIn
  rw [Finset.card_filter_add_card_filter_not, inside_card]

theorem z_zero_iff (g : Pair V → Bool) (S : Finset V) : zCount g S = 0 ↔ Clique g S := by
  unfold zCount badIn Clique
  rw [Finset.card_eq_zero]
  constructor
  · intro h p hp
    by_contra hn
    have hm : p ∈ (inside S).filter (fun p => ¬ g p = true) := Finset.mem_filter.mpr ⟨hp,hn⟩
    rw [h] at hm
    exact Finset.notMem_empty p hm
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hp
    exact hn (h p hs)

/-- Ordinary graph adjacency attached to the complete unordered-pair index. -/
def Adj (g : Pair V → Bool) (i j : V) : Prop :=
  ∃ p : Pair V, p.1 = {i,j} ∧ g p = true

theorem clique_iff_pairwise (g : Pair V → Bool) (S : Finset V) :
    Clique g S ↔ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Adj g i j := by
  constructor
  · intro h i hi j hj hij
    let p : Pair V := ⟨{i,j},Finset.card_pair hij⟩
    have hp : p.1 ⊆ S := by simpa [p, Finset.insert_subset_iff] using And.intro hi hj
    exact ⟨p,rfl,h p ((mem_inside S p).mpr hp)⟩
  · intro h p hp
    have hm := (Finset.mem_filter.mp hp).2
    obtain ⟨q,hq,hg⟩ := h (left p) hm.1 (right p) hm.2 (left_ne_right p)
    have he : q = p := Subtype.ext (hq.trans (pair_eq_endpoints p).symm)
    simpa [he] using hg

def eta (V : Type*) [Fintype V] : ℚ := 1 / (Fintype.card V : ℚ)^2
def alpha (V : Type*) [Fintype V] (k : ℕ) : ℚ := eta V * (2*(k : ℚ)-3) / 4

def reward (g : Pair V → Bool) (p : Pair V) : ℚ := if g p = true then eta V else 0
def penalty (g : Pair V → Bool) (p : Pair V) : ℚ := if g p = true then 0 else 1
def degree (f : Pair V → ℚ) (i : V) : ℚ := outgoing left f i + outgoing right f i

def spoke (g : Pair V → Bool) (k : ℕ) (i : V) : ℚ :=
  2 * alpha V k - degree (reward g) i + 4 * degree (penalty g) i / 3

def reducedGame (g : Pair V → Bool) (k : ℕ) : Anchored V (Pair V) ℚ where
  u := left
  v := right
  distinct := left_ne_right
  s := spoke g k
  w := reward g
  b := penalty g

theorem eta_pos (hn : 2 ≤ Fintype.card V) : 0 < eta V := by
  have hnq : 0 < (Fintype.card V : ℚ) := by
    exact_mod_cast (show 0 < Fintype.card V by omega)
  exact div_pos (by norm_num) (pow_pos hnq _)

theorem alpha_nonneg (hn : 2 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ alpha V k := by
  have hkq : (2 : ℚ) ≤ k := by exact_mod_cast hk
  exact div_nonneg (mul_nonneg (eta_pos hn).le (by linarith)) (by norm_num)

theorem reward_nonneg (hn : 2 ≤ Fintype.card V) (g : Pair V → Bool) (p : Pair V) :
    0 ≤ reward g p := by
  unfold reward; split <;> first | exact (eta_pos hn).le | norm_num

theorem penalty_nonneg (g : Pair V → Bool) (p : Pair V) : 0 ≤ penalty g p := by
  unfold penalty; split <;> norm_num

theorem all_weight_types (g : Pair V → Bool) (k : ℕ) (p : Pair V) :
    ((reducedGame g k).w p = eta V ∧ (reducedGame g k).b p = 0) ∨
    ((reducedGame g k).w p = 0 ∧ (reducedGame g k).b p = 1) := by
  by_cases h : g p = true <;> simp [reducedGame,reward,penalty,h]

private theorem outgoing_linear (q : Pair V → V) (f h : Pair V → ℚ) (a b : ℚ) (i : V) :
    outgoing q (fun p => a*f p+b*h p) i = a*outgoing q f i + b*outgoing q h i := by
  unfold outgoing
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases he : q p = i <;> simp [he]

private theorem degree_linear (f h : Pair V → ℚ) (a b : ℚ) (i : V) :
    degree (fun p => a*f p+b*h p) i = a*degree f i + b*degree h i := by
  unfold degree
  rw [outgoing_linear, outgoing_linear]
  ring

theorem unary1_const (g : Pair V → Bool) (k : ℕ) (i : V) :
    (reducedGame g k).unary1 1 i = alpha V k := by
  change spoke g k i / 2 + degree (fun p => reward g p / 2 - 2 * 1 * penalty g p / 3) i = _
  have hfun : (fun p => reward g p / 2 - 2 * 1 * penalty g p / 3) =
      fun p => (1/2 : ℚ) * reward g p + (-2/3 : ℚ) * penalty g p := by funext p; ring
  rw [hfun, degree_linear]
  unfold spoke; ring

theorem unary0_const (g : Pair V → Bool) (k : ℕ) (i : V) :
    (reducedGame g k).unary0 1 i = alpha V k + degree (penalty g) i / 3 := by
  change spoke g k i / 2 + degree (fun p => reward g p / 2 - 1 * penalty g p / 3) i = _
  have hfun : (fun p => reward g p / 2 - 1 * penalty g p / 3) =
      fun p => (1/2 : ℚ) * reward g p + (-1/3 : ℚ) * penalty g p := by funext p; ring
  rw [hfun, degree_linear]
  unfold spoke; ring

private theorem sum_indicator {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) (c : ℚ) :
    (∑ i, if i ∈ S then c else 0) = c * (S.card : ℚ) := by
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul, mul_comm]

private theorem bit_sum (S : Finset V) : (∑ i, bit S i : ℚ) = (S.card : ℚ) := by
  simp [bit]

private theorem bit_pair (S : Finset V) (p : Pair V) :
    (bit S (left p) : ℚ) * bit S (right p) = if p ∈ inside S then 1 else 0 := by
  by_cases hl : left p ∈ S <;> by_cases hr : right p ∈ S <;> simp [bit, inside, hl, hr]

theorem sum_reward_inside (g : Pair V → Bool) (S : Finset V) :
    (∑ p, reward g p * (bit S (left p) * bit S (right p))) = eta V * (eCount g S : ℚ) := by
  calc
    _ = ∑ p : Pair V, if p ∈ goodIn g S then eta V else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [bit_pair]
      by_cases hi : p ∈ inside S <;> by_cases hg : g p = true <;>
        simp [reward,goodIn,hi,hg]
    _ = _ := sum_indicator (goodIn g S) (eta V)

theorem sum_penalty_inside (g : Pair V → Bool) (S : Finset V) :
    (∑ p, penalty g p * (bit S (left p) * bit S (right p))) = (zCount g S : ℚ) := by
  calc
    _ = ∑ p : Pair V, if p ∈ badIn g S then (1:ℚ) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [bit_pair]
      by_cases hi : p ∈ inside S <;> by_cases hg : g p = true <;>
        simp [penalty,badIn,hi,hg]
    _ = _ := by simp [zCount]

theorem demand_ge_twice_bad (g : Pair V → Bool) (k : ℕ) (S : Finset V) :
    2*(zCount g S : ℚ) ≤ (reducedGame g k).outDemand S := by
  rw [← sum_penalty_inside g S, Finset.mul_sum]
  unfold Anchored.outDemand
  apply Finset.sum_le_sum
  intro p _
  change 2*(penalty g p * (bit S (left p)*bit S (right p))) ≤
    penalty g p * (bit S (left p)+bit S (right p))
  have hp := penalty_nonneg g p
  by_cases hl : left p ∈ S <;> by_cases hr : right p ∈ S <;>
    simp [bit,hl,hr] <;> linarith

theorem F1_expression (g : Pair V → Bool) (k : ℕ) (S : Finset V) :
    (reducedGame g k).F1 1 S = alpha V k*(S.card : ℚ) -
      eta V*(eCount g S : ℚ) + (zCount g S : ℚ) := by
  have hgamma : (∑ p, (reducedGame g k).gamma 1 p * (bit S (left p)*bit S (right p))) =
      eta V*(eCount g S : ℚ) - (zCount g S : ℚ) := by
    change (∑ p, (reward g p - 1*penalty g p)*(bit S (left p)*bit S (right p))) = _
    simp_rw [one_mul, sub_mul]
    rw [Finset.sum_sub_distrib, sum_reward_inside, sum_penalty_inside]
  unfold Anchored.F1 energy
  simp_rw [unary1_const]
  change (∑ i, alpha V k * bit S i) - (∑ p, (reducedGame g k).gamma 1 p *
    (bit S (left p)*bit S (right p))) = _
  rw [← Finset.mul_sum, bit_sum, hgamma]
  ring

theorem F0_expression (g : Pair V → Bool) (k : ℕ) (S : Finset V) :
    (reducedGame g k).F0 1 S = alpha V k*(S.card : ℚ) -
      eta V*(eCount g S : ℚ) + (reducedGame g k).outDemand S / 3 := by
  have hinc := (reducedGame g k).incident_sum (penalty g) S
  change (∑ i, degree (penalty g) i * bit S i) = (reducedGame g k).outDemand S at hinc
  unfold Anchored.F0 energy
  simp_rw [unary0_const]
  change (∑ i, (alpha V k + degree (penalty g) i / 3) * bit S i) -
    (∑ p, reward g p*(bit S (left p)*bit S (right p))) = _
  have hsum : (∑ i, (alpha V k + degree (penalty g) i / 3) * bit S i) =
      alpha V k*(S.card : ℚ) + (reducedGame g k).outDemand S / 3 := by
    calc
      _ = (∑ i, alpha V k * bit S i) + (∑ i, degree (penalty g) i * bit S i) / 3 := by
        rw [Finset.sum_div, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      _ = _ := by rw [← Finset.mul_sum, bit_sum, hinc]
  rw [hsum, sum_reward_inside]
  ring

theorem eta_choose_le_half (hn : 2 ≤ Fintype.card V) :
    eta V * ((Fintype.card V).choose 2 : ℚ) ≤ 1/2 := by
  have hnq : 0 < (Fintype.card V : ℚ) := by
    exact_mod_cast (show 0 < Fintype.card V by omega)
  have hp : 0 < (Fintype.card V : ℚ)^2 := pow_pos hnq _
  unfold eta
  rw [Nat.cast_choose_two ℚ]
  calc
    _ = ((Fintype.card V : ℚ)*((Fintype.card V : ℚ)-1)/2)/(Fintype.card V : ℚ)^2 := by ring
    _ ≤ 1/2 := (div_le_iff₀ hp).mpr (by nlinarith)

theorem reward_count_le_half (hn : 2 ≤ Fintype.card V) (g : Pair V → Bool) (S : Finset V) :
    eta V * (eCount g S : ℚ) ≤ 1/2 := by
  have h1 : eCount g S ≤ (inside S).card := Finset.card_filter_le _ _
  have h2 : S.card.choose 2 ≤ (Fintype.card V).choose 2 :=
    Nat.choose_le_choose 2 (Finset.card_le_univ S)
  rw [inside_card] at h1
  exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h1.trans h2) (eta_pos hn).le)
    (eta_choose_le_half hn)

/-- A nonclique cannot be a violation in either orientation. -/
theorem nonclique_positive (hn : 2 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k)
    (g : Pair V → Bool) (S : Finset V) (hcl : ¬ Clique g S) :
    0 < (reducedGame g k).F0 1 S ∧ 0 < (reducedGame g k).F1 1 S := by
  have hz : (1 : ℚ) ≤ zCount g S := by
    have hz0 : zCount g S ≠ 0 := fun h => hcl ((z_zero_iff g S).mp h)
    exact_mod_cast (show 1 ≤ zCount g S by omega)
  have ha : 0 ≤ alpha V k * (S.card : ℚ) := mul_nonneg (alpha_nonneg hn hk) (Nat.cast_nonneg _)
  have he := reward_count_le_half hn g S
  have hd := demand_ge_twice_bad g k S
  rw [F0_expression,F1_expression]
  constructor <;> linarith

theorem clique_F1_formula (g : Pair V → Bool) (k : ℕ) (S : Finset V) (h : Clique g S) :
    (reducedGame g k).F1 1 S = eta V*(S.card : ℚ)*(2*(k : ℚ)-1-2*(S.card : ℚ))/4 := by
  have hz := (z_zero_iff g S).mpr h
  have he := counts_sum g S
  rw [hz, Nat.add_zero] at he
  rw [F1_expression, hz, he, Nat.cast_zero, Nat.cast_choose_two ℚ]
  unfold alpha
  ring

theorem clique_F0_ge_F1 (g : Pair V → Bool) (k : ℕ) (S : Finset V) (h : Clique g S) :
    (reducedGame g k).F1 1 S ≤ (reducedGame g k).F0 1 S := by
  have hz := (z_zero_iff g S).mpr h
  have hd := (reducedGame g k).outDemand_nonneg (penalty_nonneg g) S
  rw [F0_expression,F1_expression,hz,Nat.cast_zero,add_zero]
  linarith

theorem F1_negative_iff (hn : 2 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k)
    (g : Pair V → Bool) (S : Finset V) :
    (reducedGame g k).F1 1 S < 0 ↔ Clique g S ∧ k ≤ S.card := by
  by_cases hc : Clique g S
  · rw [clique_F1_formula _ _ _ hc]
    simp only [hc, true_and]
    by_cases hr : S.card = 0
    · rw [hr]; norm_num
      omega
    · have hrq : (0 : ℚ) < S.card := by exact_mod_cast (Nat.pos_of_ne_zero hr)
      have hfac : 0 < eta V*(S.card : ℚ)/4 := div_pos (mul_pos (eta_pos hn) hrq) (by norm_num)
      have hf : eta V*(S.card : ℚ)*(2*(k : ℚ)-1-2*(S.card : ℚ))/4 =
          (eta V*(S.card : ℚ)/4)*(2*(k : ℚ)-1-2*(S.card : ℚ)) := by ring
      rw [hf]
      constructor
      · intro h
        have hsign : (2*(k : ℚ)-1-2*(S.card : ℚ)) < 0 := by
          by_contra hnn
          exact (not_lt_of_ge (mul_nonneg hfac.le (le_of_not_gt hnn))) h
        by_contra hh
        have hq : (S.card : ℚ)+1 ≤ (k : ℚ) := by exact_mod_cast (show S.card+1 ≤ k by omega)
        linarith
      · intro h
        have hq : (k : ℚ) ≤ S.card := by exact_mod_cast h
        apply mul_neg_of_pos_of_neg hfac
        linarith
  · have hf := (nonclique_positive hn hk g S hc).2
    simp [hc, not_lt_of_ge hf.le]

theorem F0_negative_implies (hn : 2 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k)
    (g : Pair V → Bool) (S : Finset V) (hF : (reducedGame g k).F0 1 S < 0) :
    Clique g S ∧ k ≤ S.card := by
  by_cases hc : Clique g S
  · exact (F1_negative_iff hn hk g S).mp (lt_of_le_of_lt (clique_F0_ge_F1 g k S hc) hF)
  · exact False.elim ((not_lt_of_ge (nonclique_positive hn hk g S hc).1.le) hF)

/-- The fixed-parameter reduction for the standard random-order Shapley
allocation and the actual signed characteristic function, covering both
orientations without any assumed edge counting identity. -/
theorem blocker_iff_clique (hn : 2 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k)
    (g : Pair V → Bool) :
    (∃ U : Finset (Option V),
      (∑ i ∈ U, randomShapley ((reducedGame g k).gameWorth 1) i) <
        (reducedGame g k).gameWorth 1 U) ↔ ∃ S : Finset V, Clique g S ∧ k ≤ S.card := by
  let G := reducedGame g k
  change (∃ U : Finset (Option V), (∑ i ∈ U, randomShapley (G.gameWorth 1) i) <
    G.gameWorth 1 U) ↔ _
  rw [← G.gameShapley_eq_random]
  constructor
  · rintro ⟨U,hU⟩
    have hs : G.slack 1 U < 0 := sub_neg.mpr hU
    rcases Anchored.coalition_cases U with ⟨S,rfl⟩ | ⟨S,rfl⟩
    · rw [G.slack_out] at hs
      exact ⟨S,F0_negative_implies hn hk g S hs⟩
    · rw [G.slack_in] at hs
      exact ⟨S,(F1_negative_iff hn hk g S).mp hs⟩
  · rintro ⟨S,hS⟩
    refine ⟨Anchored.inCoal S,?_⟩
    apply sub_neg.mp
    change G.slack 1 (Anchored.inCoal S) < 0
    rw [G.slack_in]
    exact (F1_negative_iff hn hk g S).mpr hS

private theorem degree_reward_le_half (hn : 2 ≤ Fintype.card V) (g : Pair V → Bool) (i : V) :
    degree (reward g) i ≤ 1/2 := by
  have hsum : degree (reward g) i ≤ ∑ p, reward g p := by
    unfold degree outgoing
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    have hp := reward_nonneg hn g p
    by_cases hu : left p = i <;> by_cases hv : right p = i
    · exact False.elim (left_ne_right p (hu.trans hv.symm))
    · simp [hu,hv]
    · simp [hu,hv]
    · simp [hu,hv,hp]
  have htotal : (∑ p, reward g p) ≤ eta V * (Fintype.card (Pair V) : ℚ) := by
    calc
      _ ≤ ∑ _p : Pair V, eta V := by
        apply Finset.sum_le_sum
        intro p _
        unfold reward
        split <;> first | exact le_rfl | exact (eta_pos hn).le
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  rw [all_pair_card] at htotal
  exact hsum.trans (htotal.trans (eta_choose_le_half hn))

def NoUniversal (g : Pair V → Bool) : Prop :=
  ∀ i : V, ∃ p : Pair V, (left p = i ∨ right p = i) ∧ ¬ g p = true

private theorem degree_penalty_ge_one (g : Pair V → Bool) (h : NoUniversal g) (i : V) :
    1 ≤ degree (penalty g) i := by
  obtain ⟨p,hp,hg⟩ := h i
  unfold degree outgoing
  rw [← Finset.sum_add_distrib]
  have hs := Finset.single_le_sum (f := fun q : Pair V =>
    (if left q = i then penalty g q else 0)+(if right q = i then penalty g q else 0))
    (fun q _ => add_nonneg (by split <;> first | exact penalty_nonneg g q | norm_num)
                            (by split <;> first | exact penalty_nonneg g q | norm_num)) (Finset.mem_univ p)
  rcases hp with hu | hv
  · have hne : right p ≠ i := by intro he; exact left_ne_right p (hu.trans he.symm)
    simpa [hu,hne,penalty,hg] using hs
  · have hne : left p ≠ i := by intro he; exact left_ne_right p (he.trans hv.symm)
    simpa [hv,hne,penalty,hg] using hs

/-- Every constructed spoke has strictly positive rational weight in the
source class with no universal vertex. -/
theorem spoke_strict_pos (hn : 2 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k)
    (g : Pair V → Bool) (h : NoUniversal g) (i : V) : 0 < (reducedGame g k).s i := by
  change 0 < spoke g k i
  unfold spoke
  have ha := alpha_nonneg hn hk
  have hw := degree_reward_le_half hn g i
  have hb := degree_penalty_ge_one g h i
  linarith

/-- Same result stated for the actual core membership decision. -/
theorem reduced_core_iff_no_clique (hn : 2 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k)
    (g : Pair V → Bool) :
    inCore ((reducedGame g k).gameWorth 1) (randomShapley ((reducedGame g k).gameWorth 1)) ↔
      ¬ ∃ S : Finset V, Clique g S ∧ k ≤ S.card := by
  let G := reducedGame g k
  have he := G.efficient 1
  change inCore (G.gameWorth 1) (randomShapley (G.gameWorth 1)) ↔ _
  have hred := blocker_iff_clique (V:=V) hn hk g
  classical
  constructor
  · intro hc hcl
    obtain ⟨U,hU⟩ := hred.mpr hcl
    exact (not_lt_of_ge (hc.2 U)) hU
  · intro hcl
    refine ⟨?_,?_⟩
    · rw [← G.gameShapley_eq_random]
      exact he
    · intro U
      by_contra hU
      exact hcl (hred.mp ⟨U,lt_of_not_ge hU⟩)

#print axioms inside_card
#print axioms clique_iff_pairwise
#print axioms nonclique_positive
#print axioms F1_negative_iff
#print axioms F0_negative_implies
#print axioms blocker_iff_clique
#print axioms spoke_strict_pos
#print axioms reduced_core_iff_no_clique

end ShapleySigned.RoundTwo.Hardness
