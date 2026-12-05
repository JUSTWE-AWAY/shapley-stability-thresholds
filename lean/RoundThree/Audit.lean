import RoundThree.SharpApprox
import RoundThree.CutTransfer
import RoundThree.IndependentTransfer
import RoundThree.RankCover
import RoundThree.FairnessPrice
import RoundThree.BalancedCertificate
import RoundThree.StarConstraints
import RoundThree.StarGame
import RoundThree.StarCore
import RoundThree.StarAnchored
import RoundThree.BlockLift
import RoundThree.BlockShapley
import RoundThree.ConnectedEnergy
import RoundThree.ProductLP
import RoundThree.GeneralCore
import RoundThree.CoreCertificates
import RoundThree.SunflowerGroup
import RoundThree.SoftIndependent
import RoundThree.StarHardCore

/-! Integrated Round 3 declaration audit. This does not formalize
Turing-machine complexity, PCP, Unique Games, graph-width recognition,
or the abstract max-flow/LP solver correctness theorems. -/

open ShapleySigned
open ShapleySigned.RoundThree

#print axioms Anchored.relax_doubling_exact
#print axioms Anchored.three_threshold_sandwich
#print axioms Anchored.relaxed_tight_out_blocker
#print axioms Anchored.low_scale_blocker_charging
#print axioms Anchored.cut_domination_stable
#print axioms IndependentTransfer.soft_gt_iff_extension_gt
#print axioms RankCover.signed_rank_slack
#print axioms RankCover.rank_fraction_surrogate
#print axioms RankCover.rank_surrogate_suffices
#print axioms RankCover.any_core_implies_fraction_shapley
#print axioms BalancedCertificate.explicit_obstruction_no_core
#print axioms StarConstraints.feasible_iff_criterion
#print axioms StarGame.Star.core_exists_iff_Q
#print axioms StarGame.Star.anchored_core_exists_iff_Q
#print axioms BlockLift.project_core
#print axioms BlockLift.lift_core
#print axioms BlockLift.cutCount_map_preimage
#print axioms BlockLift.exposure_redistributed
#print axioms BlockLift.exposure_internal_zero
#print axioms BlockLift.blocker_decodes
#print axioms BlockLift.shapley_core_iff_block
#print axioms ConnectedEnergy.partition_le_energy
#print axioms ConnectedEnergy.out_blocker_has_part
#print axioms ConnectedEnergy.in_blocker_has_part
#print axioms ProductLP.product_constraints_iff_aux
#print axioms GeneralCore.inCore_iff_oriented
#print axioms GeneralCore.split_inCore_iff_directed
#print axioms GeneralCore.actual_out_has_part
#print axioms GeneralCore.actual_in_has_part
#print axioms GeneralCore.any_core_cut_ceiling
#print axioms GeneralCore.modular_split_inCore
#print axioms GeneralCore.modular_cut_no_core
#print axioms SunflowerGroup.group_projection
#print axioms SoftIndependent.improve_to_independent
#print axioms SoftIndependent.uniform_soft_gt_iff_independent_card
#print axioms StarGame.hard_core_no_core_iff_card
