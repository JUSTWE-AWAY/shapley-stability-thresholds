module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The exact degree and cut counts of the homogeneous penalty graph,
counting each unordered pair as two distinct ordered pairs of half weight. -/

open scoped BigOperators

namespace ShapleySigned.RoundFour.CompleteCounting

variable {V K : Type*} [DecidableEq V] [Fintype V] [Field K]

abbrev OffDiag (V : Type*) := {z : V × V // z.1 ≠ z.2}

def bit (S : Finset V) (i : V) : K := if i ∈ S then 1 else 0

def cutBit (S : Finset V) (i j : V) : K := bit S i + bit S j - 2 * bit S i * bit S j

theorem sum_offdiag (f : V × V → K) :
    (∑ e : OffDiag V, f e.1) = ∑ i : V, ∑ j : V, if i ≠ j then f (i,j) else 0 := by
  classical
  have h : (Finset.univ : Finset {z : V × V // z.1 ≠ z.2}) =
      (Finset.univ : Finset (V × V)).subtype (fun z => z.1 ≠ z.2) := by
    ext e
    simp
  change (∑ e : {z : V × V // z.1 ≠ z.2}, f e.1) = _
  rw [h,Finset.sum_subtype_eq_sum_filter,Finset.sum_filter,Fintype.sum_prod_type]

theorem const_sum_except (i : V) (a : K) :
    (∑ j : V, if i ≠ j then a else 0) = ((Fintype.card V : K)-1)*a := by
  classical
  rw [← Finset.sum_filter]
  have h : (Finset.univ : Finset V).filter (fun j => i ≠ j) = Finset.univ.erase i := by
    ext j
    simp [ne_comm]
  rw [h,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),nsmul_eq_mul]
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [Finset.card_univ,Nat.cast_sub hn]
  simp

theorem offdiag_fst (f : V → K) :
    (∑ e : OffDiag V, f e.1.1) = ((Fintype.card V : K)-1) * (∑ i, f i) := by
  rw [sum_offdiag (fun z => f z.1)]
  simp_rw [const_sum_except]
  rw [← Finset.mul_sum]

theorem offdiag_snd (f : V → K) :
    (∑ e : OffDiag V, f e.1.2) = ((Fintype.card V : K)-1) * (∑ i, f i) := by
  rw [sum_offdiag (fun z => f z.2),Finset.sum_comm]
  calc
    _ = ∑ j : V, ∑ i : V, if j ≠ i then f j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = j
      · simp [h]
      · simp [h,Ne.symm h]
    _ = _ := by simp_rw [const_sum_except]; rw [← Finset.mul_sum]

theorem bit_mass (S : Finset V) : (∑ i : V, (bit S i : K)) = (S.card : K) := by
  classical
  unfold bit
  rw [← Finset.sum_filter]
  have h : (Finset.univ : Finset V).filter (fun i => i ∈ S) = S := by
    ext i
    simp
  rw [h]
  simp [nsmul_eq_mul]

theorem offdiag_degree (S : Finset V) :
    (∑ e : OffDiag V, (bit S e.1.1 + bit S e.1.2 : K)) =
      2*((Fintype.card V : K)-1)*(S.card : K) := by
  rw [Finset.sum_add_distrib,offdiag_fst,offdiag_snd,bit_mass]
  ring

theorem offdiag_cut (S : Finset V) :
    (∑ e : OffDiag V, (cutBit S e.1.1 e.1.2 : K)) =
      2*(S.card : K)*((Fintype.card V : K)-(S.card : K)) := by
  rw [sum_offdiag (fun e => cutBit S e.1 e.2)]
  have h : (∑ i : V, ∑ j : V, if i ≠ j then (cutBit S i j : K) else 0) =
      ∑ i : V, ∑ j : V, (cutBit S i j : K) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · subst j
      by_cases hi : i ∈ S <;> norm_num [cutBit,bit,hi]
    · simp [hij]
  rw [h]
  unfold cutBit
  simp_rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have ha : (∑ i : V, ∑ _j : V, (bit S i : K)) =
      (Fintype.card V : K)*(S.card : K) := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,bit_mass]
  have hb : (∑ _i : V, ∑ j : V, (bit S j : K)) =
      (Fintype.card V : K)*(S.card : K) := by
    simp [bit_mass,nsmul_eq_mul]
  have hc : (∑ i : V, ∑ j : V, (2*(bit S i : K))*bit S j) =
      2*(S.card : K)*(S.card : K) := by
    calc
      _ = ∑ i : V, (2*(bit S i : K)) * (∑ j : V, bit S j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      _ = (∑ i : V, 2*(bit S i : K)) * (∑ j : V, bit S j) := by
        rw [Finset.sum_mul]
      _ = _ := by rw [← Finset.mul_sum,bit_mass]
  rw [ha,hb,hc]
  ring

#print axioms bit_mass
#print axioms offdiag_degree
#print axioms offdiag_cut

end ShapleySigned.RoundFour.CompleteCounting
