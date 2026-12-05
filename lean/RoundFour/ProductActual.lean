import RoundFour.CompletePenalty
import RoundFour.ProductGap

/-! Complete finite bridge: the actual Cartesian supply/complete-loss game,
the source binary sparsest-cut gap, all coalition orientations, and an actual
one-sided estimator comparison. The theorem does not claim a machine-level
NP-hardness result or import the external hardness proof. -/

open scoped BigOperators

namespace ShapleySigned.RoundFour.ProductActual

open Tensor CompletePenalty

variable {V E K : Type*} [Fintype V] [Fintype E]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def fromGraph (H : Tensor.Graph V E K) : SupplyGraph V E K where
  u := H.u
  v := H.v
  distinct := H.distinct
  w := H.w

omit [Fintype V] [Fintype E] [LinearOrder K] [IsStrictOrderedRing K] in
theorem indicator_binary [DecidableEq V] (S : Finset V) :
    binary (CompleteCounting.bit S : V → K) := by
  intro i
  by_cases hi : i ∈ S <;> simp [CompleteCounting.bit,hi]

omit [Fintype E] [LinearOrder K] [IsStrictOrderedRing K] in
theorem indicator_avg [DecidableEq V] (S : Finset V) :
    avg (CompleteCounting.bit S : V → K) = (S.card:K)/(Fintype.card V:K) := by
  unfold avg
  rw [CompleteCounting.bit_mass]

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem energy_supply [DecidableEq V] (H : Tensor.Graph V E K) (S : Finset V) :
    (fromGraph H).supply S = H.energy (CompleteCounting.bit S) := rfl

def priceGame (H : Tensor.Graph V E K) (k : Nat) (M : K) :=
  (fromGraph (H.product k)).game M (1/((Fintype.card (Domain V k):K)*
    ((Fintype.card (Domain V k):K)-1)))

variable [Nonempty V]

/-- All actual coalitions are stable exactly up to the upper baseline in the
NO case of the normalized source graph gap. -/
theorem actual_product_no (H : Tensor.Graph V E K) {M σ : K} (hM : 0 < M) (hσ : 2*M ≤ σ)
    (hsource : ∀ f : V → K, binary f → σ*variance f ≤ H.energy f)
    (k : Nat) [DecidableEq (Domain V k)] (hsize : 2 ≤ Fintype.card (Domain V k)) :
    ∀ z : K, (priceGame H k M).stable z ↔ z ≤ baseline M := by
  let P := fromGraph (H.product k)
  let N : K := (Fintype.card (Domain V k):K)
  let b : K := 1/(N*(N-1))
  have hN : 2 ≤ N := by dsimp [N]; exact_mod_cast hsize
  have hb : 0 < b := div_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  have hW (S : Finset (Domain V k)) :
      M*(b*(S.card:K)*(N-(S.card:K))) ≤ P.supply S := by
    change M*((1/(N*(N-1)))*(S.card:K)*(N-(S.card:K))) ≤ (fromGraph (H.product k)).supply S
    rw [normalized_cut_count hN,energy_supply,← indicator_avg S]
    exact product_no_domination H hM.le hσ hsource k hN _ (indicator_binary S)
  exact P.complete_no_threshold hM hb hsize hW

/-- The YES box is an actual blocking coalition below the NO baseline by the
requested factor, with strictly separated feasible prices. -/
theorem actual_product_yes (H : Tensor.Graph V E K) {a M r : K}
    (ha : 0 ≤ a) (hM : 0 < M) (hr : 0 < r)
    (x : V → K) (hx : binary x) (hp : 0 < avg x) (hp1 : avg x ≤ 1/2)
    (hsource : H.energy x ≤ a*avg x*(1-avg x))
    (k : Nat) [DecidableEq (Domain V (k+1))] (hsize : 2 ≤ Fintype.card (Domain V (k+1)))
    (hgap : r*(M+(↑(k+1):K)*a) < (M/2)*(4-3*(1/2:K)^(k+1))) :
    ∃ U : Finset (Option (Domain V (k+1))),
      (priceGame H (k+1) M).slack (baseline M/r) U < 0 ∧
      ∀ z : K, (priceGame H (k+1) M).stable z → r*z < baseline M := by
  let P := fromGraph (H.product (k+1))
  let N : K := (Fintype.card (Domain V (k+1)):K)
  let b : K := 1/(N*(N-1))
  let G := P.game M b
  let S : Finset (Domain V (k+1)) := Finset.univ.filter (fun t => box x (k+1) t = 1)
  have hN : 2 ≤ N := by dsimp [N]; exact_mod_cast hsize
  have hb : 0 < b := div_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  have hi : (CompleteCounting.bit S : Domain V (k+1) → K) = box x (k+1) := by
    funext t
    rcases box_binary x hx (k+1) t with ht | ht <;> simp [CompleteCounting.bit,S,ht]
  have hd : G.outDemand S = avg (box x (k+1)) := by
    change (P.game M b).outDemand S = _
    rw [P.game_degree]
    change (1/(N*(N-1)))*(N-1)*(S.card:K) = _
    rw [normalized_degree_count hN,← hi,indicator_avg]
  have he : G.penaltyCut S = normalizedCut N (avg (box x (k+1))) := by
    change (P.game M b).penaltyCut S = _
    rw [P.game_cut]
    change (1/(N*(N-1)))*(S.card:K)*(N-(S.card:K)) = _
    rw [normalized_cut_count hN,← hi,indicator_avg]
  let W := (H.product (k+1)).energy (box x (k+1))
  have hsupply : P.supply S = W := by
    change (fromGraph (H.product (k+1))).supply S = _
    rw [energy_supply,hi]
  have hbase : G.baseCut S = M*G.outDemand S + W := by
    change (P.game M b).baseCut S = M*(P.game M b).outDemand S+W
    rw [P.game_base,hsupply]
  obtain ⟨hdpos,hebound,_,hwbound⟩ := product_box_yes_data H ha x hx hp hp1 hsource k hN
  have hd' : 0 < G.outDemand S := by rwa [hd]
  have he' : (1-(1/2:K)^(k+1))*G.outDemand S ≤ G.penaltyCut S := by rwa [hd,he]
  have hw' : W ≤ (↑(k+1):K)*a*G.outDemand S := by rwa [hd]
  obtain ⟨hblock,hstrict⟩ := ActualGap.yes_actual_gap G
    (P.game_penalty_nonneg M hb.le) hM hr S hd' he' hw' hbase hgap
  exact ⟨Anchored.inCoal S,hblock,hstrict⟩

omit [Nonempty V] in
theorem product_threshold_attained (H : Tensor.Graph V E K) (hw : ∀ e, 0 ≤ H.w e)
    {M : K} (hM : 0 < M) (k : Nat) [DecidableEq (Domain V k)]
    (hsize : 2 ≤ Fintype.card (Domain V k)) :
    ∃ t : K, 0 ≤ t ∧ (∀ z : K, (priceGame H k M).stable z ↔ z ≤ t) ∧
      ∃ U : Finset (Option (Domain V k)), ∀ z : K, t < z →
        (∑ i ∈ U, (priceGame H k M).gameShapley z i) < (priceGame H k M).gameWorth z U := by
  let P := fromGraph (H.product k)
  let N : K := (Fintype.card (Domain V k):K)
  let b : K := 1/(N*(N-1))
  let G := P.game M b
  have hN : 2 ≤ N := by dsimp [N]; exact_mod_cast hsize
  have hb : 0 < b := div_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  have hb0 := P.game_penalty_nonneg M hb.le
  have hwp : ∀ e, 0 ≤ P.w e := H.product_weight_nonneg hw k
  have hbase (S : Finset (Domain V k)) : 0 ≤ G.baseCut S := by
    change 0 ≤ (P.game M b).baseCut S
    rw [P.game_base]
    exact add_nonneg (mul_nonneg hM.le (G.outDemand_nonneg hb0 S)) (P.supply_nonneg hwp S)
  have hd : 0 < G.outDemand (Finset.univ : Finset (Domain V k)) := by
    change 0 < (P.game M b).outDemand Finset.univ
    rw [P.game_degree,Finset.card_univ]
    exact mul_pos (mul_pos hb (by linarith)) (by linarith)
  exact ActualGap.actual_threshold_attained G hb0 hbase ⟨_,hd⟩

/-- One theorem for the numerical interface: the exact finite actual-game
threshold exists, and *any* returned one-sided number within factor r must
separate the two source cut-gap promises. No coalition-output hypothesis. -/
theorem actual_product_numeric_gap (H : Tensor.Graph V E K) (hw : ∀ e, 0 ≤ H.w e)
    {a M r : K} (ha : 0 ≤ a) (hM : 0 < M) (hr : 0 < r)
    (k : Nat) [DecidableEq (Domain V (k+1))] (hsize : 2 ≤ Fintype.card (Domain V (k+1)))
    (hgap : r*(M+(↑(k+1):K)*a) < (M/2)*(4-3*(1/2:K)^(k+1))) :
    ∃ t : K, 0 ≤ t ∧ (∀ z : K, (priceGame H (k+1) M).stable z ↔ z ≤ t) ∧
      ∀ v : K, t ≤ v → v ≤ r*t →
        ((∀ f : V → K, binary f → (2*M)*variance f ≤ H.energy f) → baseline M ≤ v) ∧
        ((∃ x : V → K, binary x ∧ 0 < avg x ∧ avg x ≤ 1/2 ∧
          H.energy x ≤ a*avg x*(1-avg x)) → v < baseline M) := by
  obtain ⟨t,ht0,ht,_⟩ := product_threshold_attained H hw hM (k+1) hsize
  refine ⟨t,ht0,ht,?_⟩
  intro v hv0 hv1
  have hinterface := ActualGap.estimator_gap (priceGame H (k+1) M) (M := M) ht hv0 hv1
  constructor
  · intro hno
    exact hinterface.1 ((actual_product_no H hM le_rfl hno (k+1) hsize (baseline M)).mpr le_rfl)
  · intro hyes
    obtain ⟨x,hx,hpx,hpx1,hcut⟩ := hyes
    obtain ⟨_,_,hstrict⟩ := actual_product_yes H ha hM hr x hx hpx hpx1 hcut k hsize hgap
    exact hinterface.2 hstrict

#print axioms actual_product_no
#print axioms actual_product_yes
#print axioms product_threshold_attained
#print axioms actual_product_numeric_gap

end ShapleySigned.RoundFour.ProductActual
