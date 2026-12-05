import ShapleySigned
import Mathlib.Logic.Relation

/-! For a feasible two-cut certificate the source arcs are saturated. The
remaining residual graph characterizes exactly the tight satellite sets.
Principal residual closures decide existential hereditary exclusions with
a positive-demand vertex, including the actual tight Shapley witness. -/

open scoped BigOperators
open ShapleySigned

namespace ShapleySigned.RoundTwo.Residual

set_option linter.unusedSectionVars false

variable {V E K : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {u v : E → V} {A : V → K} {g : E → K}
variable (f : CutFlow u v A g)

def sourceCap (i : V) : K := max (-(shifted u A g i)) 0
def sinkCap (i : V) : K := max (shifted u A g i) 0

theorem value_eq_offset (hv : cutOffset u A g ≤ f.value) : f.value = cutOffset u A g := by
  apply le_antisymm _ hv
  simpa [cutCost, cutOffset, bit] using f.value_le_cut (∅ : Finset V)

theorem source_saturated (hv : cutOffset u A g ≤ f.value) (i : V) :
    sourceCap (u:=u) (A:=A) (g:=g) i = f.sourceFlow i := by
  have hnn : ∀ j : V, 0 ≤ sourceCap (u:=u) (A:=A) (g:=g) j - f.sourceFlow j :=
    fun j => sub_nonneg.mpr (f.source_bound j).2
  have heq : (∑ j : V, (sourceCap (u:=u) (A:=A) (g:=g) j - f.sourceFlow j)) = 0 := by
    rw [Finset.sum_sub_distrib]
    change cutOffset u A g - f.value = 0
    rw [value_eq_offset f hv, sub_self]
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp heq i (Finset.mem_univ i)
  exact sub_eq_zero.mp hi

def edgeResid (S : Finset V) (e : E) : K :=
  (g e-f.edgeFlow e)*(bit S (u e)*(1-bit S (v e))) +
    f.edgeFlow e*(bit S (v e)*(1-bit S (u e)))

def sinkResid (S : Finset V) (i : V) : K :=
  (sinkCap (u:=u) (A:=A) (g:=g) i-f.sinkFlow i)*bit S i

theorem edgeResid_nonneg (S : Finset V) (e : E) : 0 ≤ edgeResid f S e := by
  unfold edgeResid
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr (f.edge_bound e).2)
      (mul_nonneg (bit_nonneg _ _) (sub_nonneg.mpr (bit_le_one _ _))))
    (mul_nonneg (f.edge_bound e).1
      (mul_nonneg (bit_nonneg _ _) (sub_nonneg.mpr (bit_le_one _ _))))

theorem sinkResid_nonneg (S : Finset V) (i : V) : 0 ≤ sinkResid f S i :=
  mul_nonneg (sub_nonneg.mpr (f.sink_bound i).2) (bit_nonneg _ _)

private theorem edgeResid_sum (S : Finset V) :
    (∑ e, edgeResid f S e) =
      (∑ e, g e*(bit S (u e)*(1-bit S (v e)))) -
      ((∑ e, f.edgeFlow e*bit S (u e))-(∑ e, f.edgeFlow e*bit S (v e))) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold edgeResid
  ring

private theorem sinkResid_sum (S : Finset V) :
    (∑ i, sinkResid f S i) =
      (∑ i, sinkCap (u:=u) (A:=A) (g:=g) i*bit S i) - (∑ i, f.sinkFlow i*bit S i) := by
  unfold sinkResid
  simp_rw [sub_mul, Finset.sum_sub_distrib]

private theorem source_split (S : Finset V) :
    f.value = (∑ i, f.sourceFlow i*(1-bit S i))+(∑ i, f.sourceFlow i*bit S i) := by
  unfold CutFlow.value
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact residual-exit identity at any certified zero-boundary cut.
There is no assumed max-flow theorem or unidentified optimal cut here:
the explicit flow saturates the empty-cut offset. -/
theorem energy_eq_residual (hv : cutOffset u A g ≤ f.value) (S : Finset V) :
    energy u v A g S = (∑ e, edgeResid f S e)+(∑ i, sinkResid f S i) := by
  rw [energy_eq_cut, ← value_eq_offset f hv, edgeResid_sum, sinkResid_sum]
  unfold cutCost
  rw [Finset.sum_add_distrib]
  have hs : (∑ i, max (-(shifted u A g i)) 0 * (1-bit S i)) =
      ∑ i, f.sourceFlow i*(1-bit S i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show max (-(shifted u A g i)) 0 = f.sourceFlow i from source_saturated f hv i]
  rw [hs]
  have hc := f.scaled_conservation S
  have hsplit := source_split f S
  change _ = (∑ e, g e*(bit S (u e)*(1-bit S (v e)))) -
    ((∑ e, f.edgeFlow e*bit S (u e))-(∑ e, f.edgeFlow e*bit S (v e))) +
    ((∑ i, max (shifted u A g i) 0 * bit S i)-(∑ i, f.sinkFlow i*bit S i))
  linarith

def residualAdj (i j : V) : Prop :=
  ∃ e, (u e=i ∧ v e=j ∧ f.edgeFlow e < g e) ∨
       (v e=i ∧ u e=j ∧ 0 < f.edgeFlow e)

def Closed (S : Finset V) : Prop := ∀ i j, residualAdj f i j → i ∈ S → j ∈ S

def AvoidSink (S : Finset V) : Prop :=
  ∀ i ∈ S, sinkCap (u:=u) (A:=A) (g:=g) i = f.sinkFlow i

/-- With the source arcs saturated, energy zero is exactly closure under
positive satellite residual arcs and exclusion of unsaturated sink arcs. -/
theorem tight_iff_closed (hv : cutOffset u A g ≤ f.value) (S : Finset V) :
    energy u v A g S = 0 ↔ Closed f S ∧ AvoidSink f S := by
  rw [energy_eq_residual f hv]
  have heN : 0 ≤ ∑ e, edgeResid f S e := Finset.sum_nonneg (fun e _ => edgeResid_nonneg f S e)
  have hiN : 0 ≤ ∑ i, sinkResid f S i := Finset.sum_nonneg (fun i _ => sinkResid_nonneg f S i)
  constructor
  · intro h
    have heSum : (∑ e, edgeResid f S e) = 0 := by linarith
    have hiSum : (∑ i, sinkResid f S i) = 0 := by linarith
    have heZero : ∀ e, edgeResid f S e = 0 := fun e =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => edgeResid_nonneg f S e)).mp heSum e (Finset.mem_univ e)
    have hiZero : ∀ i, sinkResid f S i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sinkResid_nonneg f S i)).mp hiSum i (Finset.mem_univ i)
    constructor
    · intro i j hij hi
      by_contra hj
      rcases hij with ⟨e,⟨hu,hv',hf⟩ | ⟨hv',hu,hf⟩⟩
      · have hU : u e ∈ S := by simpa [hu] using hi
        have hV : v e ∉ S := by simpa [hv'] using hj
        have he := heZero e
        simp [edgeResid,bit,hU,hV] at he
        linarith
      · have hV : v e ∈ S := by simpa [hv'] using hi
        have hU : u e ∉ S := by simpa [hu] using hj
        have he := heZero e
        simp [edgeResid,bit,hU,hV] at he
        linarith
    · intro i hi
      have h := hiZero i
      simp [sinkResid,bit,hi] at h
      exact sub_eq_zero.mp h
  · rintro ⟨hc,hs⟩
    have heZero : ∀ e, edgeResid f S e = 0 := by
      intro e
      by_cases hu : u e ∈ S <;> by_cases hv' : v e ∈ S
      · simp [edgeResid,bit,hu,hv']
      · have hf : ¬ f.edgeFlow e < g e := fun hh => hv' (hc (u e) (v e) ⟨e,Or.inl ⟨rfl,rfl,hh⟩⟩ hu)
        have he : g e - f.edgeFlow e = 0 := sub_eq_zero.mpr (le_antisymm (le_of_not_gt hf) (f.edge_bound e).2)
        simp [edgeResid,bit,hu,hv',he]
      · have hf : ¬ 0 < f.edgeFlow e := fun hh => hu (hc (v e) (u e) ⟨e,Or.inr ⟨rfl,rfl,hh⟩⟩ hv')
        have he : f.edgeFlow e = 0 := le_antisymm (le_of_not_gt hf) (f.edge_bound e).1
        simp [edgeResid,bit,hu,hv',he]
      · simp [edgeResid,bit,hu,hv']
    have hiZero : ∀ i, sinkResid f S i = 0 := by
      intro i
      by_cases hi : i ∈ S
      · simp [sinkResid,bit,hi,hs i hi]
      · simp [sinkResid,bit,hi]
    simp [heZero,hiZero]

noncomputable def closure (i : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun j => Relation.ReflTransGen (residualAdj f) i j)

theorem mem_closure {i j : V} : j ∈ closure f i ↔ Relation.ReflTransGen (residualAdj f) i j := by
  classical
  simp [closure]

theorem self_mem_closure (i : V) : i ∈ closure f i := (mem_closure f).mpr .refl

theorem closure_closed (i : V) : Closed f (closure f i) := by
  intro x y hxy hx
  exact (mem_closure f).mpr (((mem_closure f).mp hx).tail hxy)

theorem closure_subset (S : Finset V) (hS : Closed f S) {i : V} (hi : i ∈ S) : closure f i ⊆ S := by
  intro j hj
  have hr := (mem_closure f).mp hj
  clear hj
  induction hr with
  | refl => exact hi
  | tail _ he ih => exact hS _ _ he ih

theorem avoid_mono {S T : Finset V} (hst : S ⊆ T) (hT : AvoidSink f T) : AvoidSink f S :=
  fun i hi => hT i (hst hi)

/-- Existence of tight sets with a hereditary predicate and a distinguished
kind of selected vertex reduces to at most one principal closure per
ordinary vertex. The property need not be closed under unions. -/
theorem principal_hereditary_iff (hv : cutOffset u A g ≤ f.value)
    (P : Finset V → Prop) (hP : ∀ S T, S ⊆ T → P T → P S) (D : V → Prop) :
    (∃ S : Finset V, energy u v A g S = 0 ∧ (∃ i ∈ S, D i) ∧ P S) ↔
      ∃ i, D i ∧ AvoidSink f (closure f i) ∧ P (closure f i) := by
  constructor
  · rintro ⟨S,hs,⟨i,hi,hd⟩,hp⟩
    obtain ⟨hc,ha⟩ := (tight_iff_closed f hv S).mp hs
    have hsub := closure_subset f S hc hi
    exact ⟨i,hd,avoid_mono f hsub ha,hP _ _ hsub hp⟩
  · rintro ⟨i,hd,ha,hp⟩
    exact ⟨closure f i,(tight_iff_closed f hv _).mpr ⟨closure_closed f i,ha⟩,
      ⟨i,self_mem_closure f i,hd⟩,hp⟩

section Anchored

variable (G : Anchored V E K)

def Exposed (i : V) : Prop := ∃ e, 0 < G.b e ∧ (G.u e=i ∨ G.v e=i)

theorem positive_demand_iff (hb : ∀ e, 0 ≤ G.b e) (S : Finset V) :
    0 < G.outDemand S ↔ ∃ i ∈ S, Exposed G i := by
  unfold Anchored.outDemand
  have hn : ∀ e ∈ (Finset.univ : Finset E), 0 ≤ G.b e * (bit S (G.u e)+bit S (G.v e)) :=
    fun e _ => mul_nonneg (hb e) (add_nonneg (bit_nonneg _ _) (bit_nonneg _ _))
  rw [Finset.sum_pos_iff_of_nonneg hn]
  constructor
  · rintro ⟨e,_,he⟩
    have heB : 0 < G.b e := by
      by_contra hh
      have hz : G.b e = 0 := le_antisymm (le_of_not_gt hh) (hb e)
      simp [hz] at he
    by_cases hu : G.u e ∈ S
    · exact ⟨G.u e,hu,e,heB,Or.inl rfl⟩
    · have hv' : G.v e ∈ S := by by_contra hh; simp [bit,hu,hh] at he
      exact ⟨G.v e,hv',e,heB,Or.inr rfl⟩
  · rintro ⟨i,hi,e,hbE,hu | hv'⟩
    · have hU : G.u e ∈ S := by simpa [hu] using hi
      have hbit : (bit S (G.u e) : K) = 1 := by simp [bit,hU]
      refine ⟨e,Finset.mem_univ _,mul_pos hbE ?_⟩
      rw [hbit]
      have := bit_nonneg (K:=K) S (G.v e)
      linarith
    · have hV : G.v e ∈ S := by simpa [hv'] using hi
      have hbit : (bit S (G.v e) : K) = 1 := by simp [bit,hV]
      refine ⟨e,Finset.mem_univ _,mul_pos hbE ?_⟩
      rw [hbit]
      have := bit_nonneg (K:=K) S (G.u e)
      linarith

def NoNegative (t : K) (S : Finset V) : Prop :=
  ∀ e, G.u e ∈ S → G.v e ∈ S → 0 ≤ G.gamma t e

theorem noNegative_hereditary (t : K) (S T : Finset V) (h : S ⊆ T) :
    NoNegative G t T → NoNegative G t S :=
  fun hp e hu hv => hp e (h hu) (h hv)

theorem dropped_nonneg (t : K) (S : Finset V) : 0 ≤ G.dropped t S := by
  unfold Anchored.dropped
  exact Finset.sum_nonneg (fun e _ => mul_nonneg (le_max_right _ _)
    (mul_nonneg (bit_nonneg _ _) (bit_nonneg _ _)))

theorem dropped_zero_iff (t : K) (S : Finset V) : G.dropped t S = 0 ↔ NoNegative G t S := by
  unfold Anchored.dropped
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun e _ => mul_nonneg (le_max_right _ _)
    (mul_nonneg (bit_nonneg _ _) (bit_nonneg _ _)))]
  constructor
  · intro h e hu hv
    have he := h e (Finset.mem_univ _)
    simp [bit,hu,hv] at he
    have hle : -G.gamma t e ≤ max (-G.gamma t e) 0 := le_max_left _ _
    linarith
  · intro h e _
    by_cases hu : G.u e ∈ S <;> by_cases hv : G.v e ∈ S
    · have hh := h e hu hv
      simp [bit,hu,hv,max_eq_right (neg_nonpos.mpr hh)]
    · simp [bit,hu,hv]
    · simp [bit,hu,hv]
    · simp [bit,hu,hv]

theorem F1_tight_iff (t : K) (S : Finset V) (hR : 0 ≤ G.R t S) :
    G.F1 t S = 0 ↔ G.R t S = 0 ∧ NoNegative G t S := by
  have he := G.relax_eq_actual_sub t S
  have hd := dropped_nonneg G t S
  constructor
  · intro h
    have hz : G.dropped t S = 0 := by linarith
    exact ⟨by linarith,(dropped_zero_iff G t S).mp hz⟩
  · rintro ⟨hr,hn⟩
    have hz := (dropped_zero_iff G t S).mpr hn
    linarith

variable (t : K)
variable (f0 : CutFlow G.u G.v (G.unary0 t) G.w)
variable (fR : CutFlow G.u G.v (G.unary1 t) (posPart (G.gamma t)))

def PrincipalOut : Prop := ∃ i, Exposed G i ∧ AvoidSink f0 (closure f0 i)
def PrincipalIn : Prop :=
  ∃ i, Exposed G i ∧ AvoidSink fR (closure fR i) ∧ NoNegative G t (closure fR i)

theorem actual_tight_out_iff (hb : ∀ e, 0 ≤ G.b e)
    (hv0 : cutOffset G.u (G.unary0 t) G.w ≤ f0.value) :
    (∃ S, G.F0 t S = 0 ∧ 0 < G.outDemand S) ↔ PrincipalOut G t f0 := by
  have h := principal_hereditary_iff f0 hv0 (fun _ => True) (fun _ _ _ _ => True.intro) (Exposed G)
  simp only [and_true] at h
  change (∃ S : Finset V, G.F0 t S = 0 ∧ (∃ i ∈ S, Exposed G i)) ↔ _ at h
  simp_rw [positive_demand_iff G hb]
  exact h

theorem actual_tight_in_iff (hb : ∀ e, 0 ≤ G.b e)
    (hvR : cutOffset G.u (G.unary1 t) (posPart (G.gamma t)) ≤ fR.value) :
    (∃ S, G.F1 t S = 0 ∧ 0 < G.outDemand S) ↔ PrincipalIn G t fR := by
  have h := principal_hereditary_iff fR hvR (NoNegative G t) (noNegative_hereditary G t) (Exposed G)
  constructor
  · rintro ⟨S,hF,hd⟩
    have hR : 0 ≤ G.R t S := fR.certifies_nonnegative hvR S
    obtain ⟨hr,hn⟩ := (F1_tight_iff G t S hR).mp hF
    exact h.mp ⟨S,hr,(positive_demand_iff G hb S).mp hd,hn⟩
  · intro hp
    obtain ⟨S,hr,hd,hn⟩ := h.mpr hp
    have hR : 0 ≤ G.R t S := fR.certifies_nonnegative hvR S
    exact ⟨S,(F1_tight_iff G t S hR).mpr ⟨hr,hn⟩,(positive_demand_iff G hb S).mpr hd⟩

/-- Exactness witness without any weak-balance labeling: the two families
of principal residual closures are a necessary and sufficient finite test
for an actual positive-demand tight coalition at a feasible candidate. -/
theorem actual_tight_iff_principal (hb : ∀ e, 0 ≤ G.b e)
    (hv0 : cutOffset G.u (G.unary0 t) G.w ≤ f0.value)
    (hvR : cutOffset G.u (G.unary1 t) (posPart (G.gamma t)) ≤ fR.value) :
    ((∃ S, G.F0 t S = 0 ∧ 0 < G.outDemand S) ∨
      (∃ S, G.F1 t S = 0 ∧ 0 < G.outDemand S)) ↔
      PrincipalOut G t f0 ∨ PrincipalIn G t fR :=
  or_congr (actual_tight_out_iff G t f0 hb hv0) (actual_tight_in_iff G t fR hb hvR)

theorem exact_threshold_of_principal (hb : ∀ e, 0 ≤ G.b e)
    (hv0 : cutOffset G.u (G.unary0 t) G.w ≤ f0.value)
    (hvR : cutOffset G.u (G.unary1 t) (posPart (G.gamma t)) ≤ fR.value)
    (h : PrincipalOut G t f0 ∨ PrincipalIn G t fR) :
    ∃ U : Finset (Option V),
      (∀ z : K, inCore (G.gameWorth z) (randomShapley (G.gameWorth z)) ↔ z ≤ t) ∧
      (∀ z : K, t < z → (∑ i ∈ U, randomShapley (G.gameWorth z) i) < G.gameWorth z U) := by
  rcases (actual_tight_iff_principal G t f0 fR hb hv0 hvR).mpr h with ⟨S,hS,hd⟩ | ⟨S,hS,hd⟩
  · exact G.threshold_from_actual_flows t hb f0 fR hv0 hvR S hd (Or.inl hS)
  · exact G.threshold_from_actual_flows t hb f0 fR hv0 hvR S hd (Or.inr hS)

end Anchored

#print axioms energy_eq_residual
#print axioms tight_iff_closed
#print axioms principal_hereditary_iff
#print axioms positive_demand_iff
#print axioms F1_tight_iff
#print axioms actual_tight_iff_principal
#print axioms exact_threshold_of_principal

end ShapleySigned.RoundTwo.Residual
