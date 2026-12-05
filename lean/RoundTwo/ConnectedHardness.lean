import RoundTwo.Hardness
import RoundTwo.GraphPadding

/-! Connect the source padding literally to the actual anchored game.
The source graph may have any simple adjacency relation; the chosen
linear order on its padded finite vertex type only indexes unordered pairs.
Complexity theory and encoding bit bounds are handled in the paper. -/

open scoped BigOperators
open ShapleySigned
open ShapleySigned.RoundTwo.Hardness

namespace ShapleySigned.RoundTwo.ConnectedHardness

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [LinearOrder V]

noncomputable def fromAdj (R : V → V → Prop) : Pair V → Bool := by
  classical
  exact fun p => decide (R (left p) (right p))

theorem fromAdj_true (R : V → V → Prop) (p : Pair V) :
    fromAdj R p = true ↔ R (left p) (right p) := by
  classical
  simp [fromAdj]

private theorem endpoints_cases (p : Pair V) {i j : V} (h : p.1 = {i,j}) :
    (left p = i ∧ right p = j) ∨ (left p = j ∧ right p = i) := by
  have hl : left p = i ∨ left p = j := by
    have hm : left p ∈ p.1 := Finset.min'_mem _ _
    rw [h] at hm
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  have hr : right p = i ∨ right p = j := by
    have hm : right p ∈ p.1 := Finset.max'_mem _ _
    rw [h] at hm
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  rcases hl with hli | hlj <;> rcases hr with hri | hrj
  · exact False.elim (left_ne_right p (hli.trans hri.symm))
  · exact Or.inl ⟨hli,hrj⟩
  · exact Or.inr ⟨hlj,hri⟩
  · exact False.elim (left_ne_right p (hlj.trans hrj.symm))

theorem adj_from_iff (R : V → V → Prop) (hsym : ∀ i j, R i j → R j i)
    {i j : V} (hij : i ≠ j) : Adj (fromAdj R) i j ↔ R i j := by
  constructor
  · rintro ⟨p,hp,hg⟩
    have hr := (fromAdj_true R p).mp hg
    rcases endpoints_cases p hp with ⟨hl,hr'⟩ | ⟨hl,hr'⟩
    · simpa [hl,hr'] using hr
    · exact hsym j i (by simpa [hl,hr'] using hr)
  · intro h
    let p : Pair V := ⟨{i,j},Finset.card_pair hij⟩
    refine ⟨p,rfl,(fromAdj_true R p).mpr ?_⟩
    rcases endpoints_cases p rfl with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · simpa [hl,hr] using h
    · simpa [hl,hr] using hsym i j h

theorem graph_clique_iff (R : V → V → Prop) (hsym : ∀ i j, R i j → R j i)
    (S : Finset V) : Hardness.Clique (fromAdj R) S ↔ GraphPadding.Clique R S := by
  rw [clique_iff_pairwise]
  constructor
  · intro h i hi j hj hij
    exact (adj_from_iff R hsym hij).mp (h i hi j hj hij)
  · intro h i hi j hj hij
    exact (adj_from_iff R hsym hij).mpr (h i hi j hj hij)

theorem noUniversal_from (R : V → V → Prop) (hsym : ∀ i j, R i j → R j i)
    (h : ∀ i, ∃ j, i ≠ j ∧ ¬ R i j) : NoUniversal (fromAdj R) := by
  intro i
  obtain ⟨j,hij,hn⟩ := h i
  let p : Pair V := ⟨{i,j},Finset.card_pair hij⟩
  refine ⟨p,?_,?_⟩
  · rcases endpoints_cases p rfl with hp | hp
    · exact Or.inl hp.1
    · exact Or.inr hp.2
  · intro hp
    exact hn ((adj_from_iff R hsym hij).mp ⟨p,rfl,hp⟩)

def PositiveAdj (G : Anchored V (Pair V) ℚ) (i j : V) : Prop :=
  ∃ p : Pair V, p.1 = {i,j} ∧ 0 < G.gamma 1 p

theorem gamma_pos_iff (hn : 2 ≤ Fintype.card V) (g : Pair V → Bool) (k : ℕ) (p : Pair V) :
    0 < (reducedGame g k).gamma 1 p ↔ g p = true := by
  by_cases h : g p = true
  · simp [reducedGame,Anchored.gamma,reward,penalty,h,eta_pos hn]
  · simp [reducedGame,Anchored.gamma,reward,penalty,h]

theorem positiveAdj_iff (hn : 2 ≤ Fintype.card V) (R : V → V → Prop)
    (hsym : ∀ i j, R i j → R j i) (k : ℕ) {i j : V} (hij : i ≠ j) :
    PositiveAdj (reducedGame (fromAdj R) k) i j ↔ R i j := by
  unfold PositiveAdj
  simp_rw [gamma_pos_iff hn]
  exact adj_from_iff R hsym hij

section Pad

variable {W : Type*} [Fintype W] [LinearOrder (GraphPadding.Pad W)]

theorem padded_card_ge_two : 2 ≤ Fintype.card (GraphPadding.Pad W) := by
  simp only [GraphPadding.Pad,Fintype.card_sum,Fintype.card_bool]
  omega

noncomputable def paddedGame (R : W → W → Prop) (k : ℕ) :
    Anchored (GraphPadding.Pad W) (Pair (GraphPadding.Pad W)) ℚ :=
  reducedGame (fromAdj (GraphPadding.padAdj R)) (k+1)

private theorem padded_clique_iff (R : W → W → Prop) (hsym : ∀ i j, R i j → R j i) (k : ℕ) :
    (∃ T : Finset (GraphPadding.Pad W), Hardness.Clique (fromAdj (GraphPadding.padAdj R)) T ∧ k+1 ≤ T.card) ↔
      ∃ S : Finset W, GraphPadding.Clique R S ∧ k ≤ S.card := by
  rw [GraphPadding.exists_clique_iff R k]
  constructor
  · rintro ⟨T,hT,hc⟩
    exact ⟨T,(graph_clique_iff _ (GraphPadding.pad_symm R hsym) T).mp hT,hc⟩
  · rintro ⟨T,hT,hc⟩
    exact ⟨T,(graph_clique_iff _ (GraphPadding.pad_symm R hsym) T).mpr hT,hc⟩

/-- The explicitly padded anchored game's *actual* Shapley blocker exists
iff the original source graph contains a clique of the requested size. -/
theorem padded_blocker_iff_source (R : W → W → Prop) (hsym : ∀ i j, R i j → R j i)
    {k : ℕ} (hk : 2 ≤ k) :
    (∃ U : Finset (Option (GraphPadding.Pad W)),
      (∑ i ∈ U, randomShapley ((paddedGame R k).gameWorth 1) i) <
        (paddedGame R k).gameWorth 1 U) ↔
      ∃ S : Finset W, GraphPadding.Clique R S ∧ k ≤ S.card := by
  unfold paddedGame
  exact (blocker_iff_clique (V:=GraphPadding.Pad W) padded_card_ge_two
    (k:=k+1) (by omega) (fromAdj (GraphPadding.padAdj R))).trans (padded_clique_iff R hsym k)

/-- Actual standard random-order Shapley-core membership is the complement
of the original source CLIQUE decision. -/
theorem padded_core_iff_no_source_clique (R : W → W → Prop) (hsym : ∀ i j, R i j → R j i)
    {k : ℕ} (hk : 2 ≤ k) :
    inCore ((paddedGame R k).gameWorth 1) (randomShapley ((paddedGame R k).gameWorth 1)) ↔
      ¬ ∃ S : Finset W, GraphPadding.Clique R S ∧ k ≤ S.card := by
  unfold paddedGame
  exact (reduced_core_iff_no_clique (V:=GraphPadding.Pad W) padded_card_ge_two
    (k:=k+1) (by omega) (fromAdj (GraphPadding.padAdj R))).trans (not_congr (padded_clique_iff R hsym k))

theorem padded_spoke_pos (R : W → W → Prop) (hsym : ∀ i j, R i j → R j i)
    {k : ℕ} (hk : 2 ≤ k) (i : GraphPadding.Pad W) : 0 < (paddedGame R k).s i := by
  unfold paddedGame
  exact spoke_strict_pos (V:=GraphPadding.Pad W) padded_card_ge_two (k:=k+1)
    (by omega) (fromAdj (GraphPadding.padAdj R))
    (noUniversal_from _ (GraphPadding.pad_symm R hsym) (GraphPadding.no_universal R)) i

theorem padded_weight_types (R : W → W → Prop) (k : ℕ) (p : Pair (GraphPadding.Pad W)) :
    ((paddedGame R k).w p = eta (GraphPadding.Pad W) ∧ (paddedGame R k).b p = 0) ∨
    ((paddedGame R k).w p = 0 ∧ (paddedGame R k).b p = 1) :=
  all_weight_types _ _ p

/-- The game's positive effective satellite graph is indeed connected,
not just the unnamed source graph. -/
theorem padded_positive_connected [Nonempty W] (R : W → W → Prop) (hsym : ∀ i j, R i j → R j i)
    (hirr : ∀ i, ¬ R i i) (k : ℕ) (u v : GraphPadding.Pad W) :
    Relation.ReflTransGen (PositiveAdj (paddedGame R k)) u v := by
  have hsub : GraphPadding.padAdj R ≤ PositiveAdj (paddedGame R k) := by
    intro i j hij
    have hne : i ≠ j := by
      intro he
      subst j
      exact GraphPadding.pad_irrefl R hirr i hij
    unfold paddedGame
    exact (positiveAdj_iff padded_card_ge_two _ (GraphPadding.pad_symm R hsym) (k+1) hne).mpr hij
  exact Relation.ReflTransGen.mono hsub u v (GraphPadding.connected R u v)

end Pad

#print axioms padded_blocker_iff_source
#print axioms padded_core_iff_no_source_clique
#print axioms padded_spoke_pos
#print axioms padded_weight_types
#print axioms padded_positive_connected

end ShapleySigned.RoundTwo.ConnectedHardness
