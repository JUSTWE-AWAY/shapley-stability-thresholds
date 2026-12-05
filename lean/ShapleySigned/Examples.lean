import ShapleySigned.Relaxation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset

/-! Finite exact certificates. All concrete numerical tests use ordinary
`decide +kernel`, not a native evaluator axiom; the parameterized conclusions follow by the
general theorems, not enumeration over parameter values. -/

open scoped BigOperators

namespace ShapleySigned.Examples

open Anchored

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private def zeroFlow {V E : Type*} [DecidableEq V] [Fintype E]
    (u v : E → V) (A : V → ℚ) (g : E → ℚ) (hg : ∀ e, 0 ≤ g e) : CutFlow u v A g where
  edgeFlow := fun _ => 0
  sourceFlow := fun _ => 0
  sinkFlow := fun _ => 0
  edge_bound := fun e => ⟨le_rfl, hg e⟩
  source_bound := fun _ => ⟨le_rfl, le_max_right _ _⟩
  sink_bound := fun _ => ⟨le_rfl, le_max_right _ _⟩
  conserve := by intro i; simp [outgoing]

def clusterU : Fin 15 → Fin 6 := ![0,0,0,0,0,1,1,1,1,2,2,2,3,3,4]
def clusterV : Fin 15 → Fin 6 := ![1,2,3,4,5,2,3,4,5,3,4,5,4,5,5]
def clusterLabel : Fin 6 → Fin 3 := ![0,0,1,1,2,2]

def clusterGame : Anchored (Fin 6) (Fin 15) ℚ where
  u := clusterU
  v := clusterV
  distinct := by decide +kernel
  s := fun _ => 6
  w := fun e => if clusterLabel (clusterU e) = clusterLabel (clusterV e) then 2 else 0
  b := fun _ => 1

def clusterTheta : ℚ := 18/17

def clusterFlow0 : CutFlow clusterGame.u clusterGame.v (clusterGame.unary0 clusterTheta) clusterGame.w :=
  zeroFlow _ _ _ _ (by decide +kernel)

-- Values are the independent integer-network receipt divided by scale 17:
-- arcs 0→1, 2→3, 4→5 each carry 8/17.
def clusterFlowR : CutFlow clusterGame.u clusterGame.v (clusterGame.unary1 clusterTheta)
    (posPart (clusterGame.gamma clusterTheta)) where
  edgeFlow := fun e => if clusterLabel (clusterU e) = clusterLabel (clusterV e) then 8/17 else 0
  sourceFlow := ![8/17,0,8/17,0,8/17,0]
  sinkFlow := ![0,8/17,0,8/17,0,8/17]
  edge_bound := by decide +kernel
  source_bound := by decide +kernel
  sink_bound := by decide +kernel
  conserve := by decide +kernel

theorem cluster_flow0_offset : cutOffset clusterGame.u (clusterGame.unary0 clusterTheta) clusterGame.w ≤ clusterFlow0.value := by decide +kernel
theorem cluster_flowR_offset : cutOffset clusterGame.u (clusterGame.unary1 clusterTheta)
    (posPart (clusterGame.gamma clusterTheta)) ≤ clusterFlowR.value := by decide +kernel

theorem cluster_labels : GoodLabels clusterGame.u clusterGame.v (clusterGame.gamma clusterTheta) clusterLabel := by
  unfold GoodLabels
  decide +kernel
theorem cluster_all_relaxed_tight : clusterGame.R clusterTheta Finset.univ = 0 := by decide +kernel
theorem cluster_all_demand : 0 < clusterGame.outDemand Finset.univ := by decide +kernel

-- The entire relaxed witness is tight but NOT actually tight; component
-- extraction is genuinely needed here.
theorem cluster_all_actual_positive : 0 < clusterGame.F1 clusterTheta Finset.univ := by decide +kernel

theorem cluster_certified : ∃ U : Finset (Option (Fin 6)),
    (∀ z : ℚ, inCore (clusterGame.gameWorth z) (randomShapley (clusterGame.gameWorth z)) ↔ z ≤ clusterTheta) ∧
    (∀ z : ℚ, clusterTheta < z → (∑ i ∈ U, randomShapley (clusterGame.gameWorth z) i) < clusterGame.gameWorth z U) :=
  clusterGame.threshold_from_flows clusterTheta (by decide +kernel) clusterFlow0 clusterFlowR
    cluster_flow0_offset cluster_flowR_offset clusterLabel cluster_labels
    (Or.inr ⟨Finset.univ, cluster_all_relaxed_tight, cluster_all_demand⟩)

theorem cluster_threshold_exact (z : ℚ) :
    inCore (clusterGame.gameWorth z) (randomShapley (clusterGame.gameWorth z)) ↔ z ≤ (18/17 : ℚ) := by
  obtain ⟨_,h,_⟩ := cluster_certified
  exact h z

def firstCluster : Finset (Fin 6) := {0,1}

theorem cluster_explicit_block (z : ℚ) (hz : (18/17 : ℚ) < z) :
    (∑ i ∈ inCoal firstCluster, randomShapley (clusterGame.gameWorth z) i) < clusterGame.gameWorth z (inCoal firstCluster) := by
  rw [← clusterGame.gameShapley_eq_random]
  exact clusterGame.tight_in_blocks clusterTheta z firstCluster (by decide +kernel) hz (by decide +kernel) (by decide +kernel)

theorem cluster_slack_example : clusterGame.slack (11/10) (inCoal firstCluster) = -7/30 := by decide +kernel

-- A false relaxation outside weak balance, expressed as an actual game.
def gapU : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
def gapV : Fin 6 → Fin 4 := ![1,2,3,2,3,3]

def gapGame : Anchored (Fin 4) (Fin 6) ℚ where
  u := gapU
  v := gapV
  distinct := by decide +kernel
  s := ![8/3,5/6,8/3,4]
  w := ![1,0,0,1,0,0]
  b := ![0,1,1,0,1,1]

def gapRelaxTheta : ℚ := 37/40
def gapSet : Finset (Fin 4) := {0,1,2}
def gapDummy : Finset (Fin 4) := {3}

def gapFlow0 : CutFlow gapGame.u gapGame.v (gapGame.unary0 gapRelaxTheta) gapGame.w := zeroFlow _ _ _ _ (by decide +kernel)

-- Integer receipt at scale 20: flows 0→1=8, 1→2=12, source 0=8,
-- source 1=4, sink 2=12.
def gapFlowR : CutFlow gapGame.u gapGame.v (gapGame.unary1 gapRelaxTheta) (posPart (gapGame.gamma gapRelaxTheta)) where
  edgeFlow := ![2/5,0,0,3/5,0,0]
  sourceFlow := ![2/5,1/5,0,0]
  sinkFlow := ![0,0,3/5,0]
  edge_bound := by decide +kernel
  source_bound := by decide +kernel
  sink_bound := by decide +kernel
  conserve := by decide +kernel

theorem gap_relaxed_exact (z : ℚ) : gapGame.relaxedFeasible z ↔ z ≤ (37/40 : ℚ) := by
  apply gapGame.relaxed_threshold gapRelaxTheta (by decide +kernel)
  · exact ⟨gapFlow0.certifies_nonnegative (by decide +kernel), gapFlowR.certifies_nonnegative (by decide +kernel)⟩
  · exact Or.inr ⟨gapSet, by decide +kernel, by decide +kernel⟩

-- This 16-subset check is only a finite example, not the algorithm.
theorem gap_stable_at_one : gapGame.stable 1 := by
  apply (gapGame.stable_iff_energies 1).mpr
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem gap_relax_false_at_one : gapGame.R 1 gapSet = -1/4 := by decide +kernel

theorem gap_actual_exact (z : ℚ) :
    inCore (gapGame.gameWorth z) (randomShapley (gapGame.gameWorth z)) ↔ z ≤ 1 := by
  rw [← gapGame.gameShapley_eq_random]
  change gapGame.stable z ↔ z ≤ 1
  constructor
  · intro hz
    by_contra hn
    have h := gapGame.tight_in_blocks 1 z gapDummy (by decide +kernel) (lt_of_not_ge hn) (by decide +kernel) (by decide +kernel)
    exact (not_lt_of_ge (hz.2 (inCoal gapDummy))) h
  · intro hz
    exact gapGame.stable_of_le (by decide +kernel) hz gap_stable_at_one

-- At the exact threshold the graph is weakly balanced, despite failing
-- that condition at an intermediate parameter.
def pointU : Fin 3 → Fin 3 := ![0,0,1]
def pointV : Fin 3 → Fin 3 := ![1,2,2]

def pointGame : Anchored (Fin 3) (Fin 3) ℚ where
  u := pointU
  v := pointV
  distinct := by decide +kernel
  s := fun _ => 10
  w := ![2,1,2]
  b := fun _ => 1

def pointTheta : ℚ := 39/8

def pointFlow0 : CutFlow pointGame.u pointGame.v (pointGame.unary0 pointTheta) pointGame.w :=
  zeroFlow _ _ _ _ (by decide +kernel)
def pointFlowR : CutFlow pointGame.u pointGame.v (pointGame.unary1 pointTheta) (posPart (pointGame.gamma pointTheta)) :=
  zeroFlow _ _ _ _ (by decide +kernel)

theorem point_exact (z : ℚ) :
    inCore (pointGame.gameWorth z) (randomShapley (pointGame.gameWorth z)) ↔ z ≤ (39/8 : ℚ) := by
  have h := pointGame.threshold_from_flows pointTheta (by decide +kernel) pointFlow0 pointFlowR
    (by decide +kernel) (by decide +kernel) (fun i : Fin 3 => i) (by unfold GoodLabels; decide +kernel)
    (Or.inr ⟨{0,2}, by decide +kernel, by decide +kernel⟩)
  obtain ⟨_,he,_⟩ := h
  exact he z

theorem point_not_global {L : Type*} (lab : Fin 3 → L) :
    ¬ GoodLabels pointGame.u pointGame.v (pointGame.gamma (3/2)) lab := by
  intro h
  have h01 : lab 0 = lab 1 := by
    by_contra hn
    have hl := (h 0).2 hn
    exact (not_lt_of_ge hl) (by decide +kernel)
  have h12 : lab 1 = lab 2 := by
    by_contra hn
    have hl := (h 2).2 hn
    exact (not_lt_of_ge hl) (by decide +kernel)
  have h02 := h01.trans h12
  have hl := (h 1).1 h02
  exact (not_lt_of_ge hl) (by decide +kernel)

end ShapleySigned.Examples
