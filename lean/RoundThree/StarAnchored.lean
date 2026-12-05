import RoundThree.StarCore
import ShapleySigned.Anchor

/-! Identifies the canonical reward-star core theorem with the same
indexed signed unanimity model used by the frozen Shapley theory. -/

open scoped BigOperators

namespace ShapleySigned.RoundThree.StarGame
open StarConstraints

variable {V E K : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Star
variable (G : Star V E K)

def anchoredModel : Anchored (Option V) (Sum V E) K where
  u := fun e => match e with | .inl _ => none | .inr i => some (G.u i)
  v := fun e => match e with | .inl i => some i | .inr i => some (G.v i)
  distinct := by
    intro e
    cases e with
    | inl i => simp
    | inr i => exact fun h => G.distinct i (Option.some.inj h)
  s := fun i => match i with | none => G.sc | some i => G.s i
  w := fun e => match e with | .inl i => G.w i | .inr _ => 0
  b := fun e => match e with | .inl _ => 0 | .inr i => G.b i

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem model_value_coalition (lam : K) (af cf : Bool) (U : Finset V) :
    G.anchoredModel.gameWorth lam (coalition af cf U) = G.value lam (coalition af cf U) := by
  rw [G.value_coalition]
  unfold Anchored.gameWorth signedWorth worth
  rw [Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_sum_type]
  cases af <;> cases cf <;>
    simp [anchoredModel, Anchored.pairs, Anchored.pairWeight, Anchored.triples, termWorth,
      Finset.insert_subset_iff, Finset.singleton_subset_iff, insidePenalty]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem model_value (lam : K) : G.anchoredModel.gameWorth lam = G.value lam := by
  funext S
  obtain ⟨af,cf,U,rfl⟩ := coalition_cases S
  exact G.model_value_coalition lam af cf U

theorem anchored_core_exists_iff_Q (lam : K) (hw : ∀ i, 0 ≤ G.w i) (hb : ∀ e, 0 ≤ G.b e)
    (hl : 0 ≤ lam) : (∃ p : Player V → K, inCore (G.anchoredModel.gameWorth lam) p) ↔
      (∀ i, 0 ≤ leafUpper G.s G.w G.degree lam i) ∧ ∀ U, G.qObjective lam U ≤ G.qBound lam := by
  rw [G.model_value]
  exact G.core_exists_iff_Q lam hw hb hl

#print axioms model_value
#print axioms anchored_core_exists_iff_Q

end Star
end ShapleySigned.RoundThree.StarGame
